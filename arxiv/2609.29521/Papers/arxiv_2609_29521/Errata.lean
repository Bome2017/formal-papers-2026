/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi and Dominique Orban, "Envelopt: Constrained Convex Composite Optimization",
arXiv:2609.29521 (2026), https://arxiv.org/abs/2609.29521. Original paper Copyright (c) 2026
Alberto De Marchi and Dominique Orban, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/, provided without
warranties (see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_29521.Complexity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Source Discrepancies in Envelopt

Self-contained one-dimensional counterexamples on `Problem ℝ ℝ ℝ` and real epigraph instances
satisfying the standing assumptions of *Envelopt: Constrained Convex Composite Optimization*
(`arXiv:2609.29521`, §§4.1, 4.3, and 5.4), documented in `README.md#formalization-notes`:

## Main declarations

* `Papers.arxiv_2609_29521.exists_counterexample_convergence_without_antitone`: without
  `Antitone A.μ`, `AlgEnvelopt.Safeguard` and `ε_k → 0` allow a feasible subsequential limit to
  fail `IsAsymptoticKKT` (`thm:convergence_AKKT`, `envelopt.tex:481-496`).
* `Papers.arxiv_2609_29521.exists_counterexample_complexity_mu_bounded_formula` and
  `Papers.arxiv_2609_29521.exists_counterexample_complexity_mu_bounded_reset`: illustrate why
  `U + (U + 1) * M` (for `U ∈ {0, 1}`) and post-penalty reset bounds on `ε_{k+1}` are needed in
  `thm:complexity-mu-bounded` (`envelopt.tex:705-720`).
* `Papers.arxiv_2609_29521.exists_counterexample_complexity_mu_zero_max_formula`: illustrates
  why an additive post-`Neps` term is needed in place of `max(Neps, P(ε) * U(ε^inf))` in
  `thm:complexity-mu-zero` (`envelopt.tex:747-782`).
* `Papers.arxiv_2609_29521.exists_counterexample_complexity_large_eta0`: shows that bounding
  `‖F(x_k) - u_k‖ ≤ ηbar` alone (even with zero penalty steps and `A.eps k ≤ ε0`) does not bound
  the iteration count in `thm:complexity-mu-bounded` or `thm:complexity-mu-zero` without an upper
  bound `R.η k ≤ ηbar` (`envelopt.tex:712, 753, 924`).
* `Papers.arxiv_2609_29521.exists_counterexample_compositeProx_nonconvex_g`: exhibits a proper,
  lower semicontinuous `g : ℝ → EReal` with nonempty closed proximal minimizer set at every `u : ℝ`
  whose epigraph is nonconvex, showing that convexity of `g` is needed to cast
  `\eqref{eq:prox_composite_sum}` into `\eqref{eq:constrained-convex-composite}`
  (`envelopt.tex:1038`).

## Source correspondence

* `envelopt.tex`: Theorem `\label{thm:convergence_AKKT}`,
  Theorem `\label{thm:complexity-mu-bounded}`, Theorem `\label{thm:complexity-mu-zero}`,
  `\eqref{eq:prox_composite_sum}`.

## Formalization Notes

Provides the formal counterexamples referenced by `README.md#formalization-notes`.
-/

open Filter Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

public section
noncomputable section
namespace Papers.arxiv_2609_29521

section Helpers1D

private def realIndProb (f F c : ℝ → ℝ) (S C : Set ℝ) (hf : ContDiff ℝ 1 f)
    (hF : ContDiff ℝ 1 F) (hc : ContDiff ℝ 1 c) (hSne : S.Nonempty) (hScl : IsClosed S)
    (hScv : Convex ℝ S) (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcv : Convex ℝ C) :
    Problem ℝ ℝ ℝ where
  f := f; F := F; c := c; h := TauCeti.erealIndicator S; C := C
  contDiff_f := hf; contDiff_F := hF; contDiff_c := hc
  isProper_h := TauCeti.isProper_erealIndicator_iff.2 hSne
  lsc_h := TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hScl
  convex_h := TauCeti.convex_epigraph_erealIndicator_iff.2 hScv
  nonempty_C := hCne; isClosed_C := hCcl; convex_C := hCcv

private lemma log_div_self_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.log a / Real.log a = 1 :=
  div_self (Real.log_neg ha0 ha1).ne

private lemma gradF_real_eq (P : Problem ℝ ℝ ℝ) {x d : ℝ} (hd : HasDerivAt P.f d x) :
    P.gradF x = d := by
  have hg := (hasGradientAt_iff_hasFDerivAt.1 (P.hasGradientAt_f x)).unique hd.hasFDerivAt
  simpa [InnerProductSpace.toDual_apply_apply] using ContinuousLinearMap.ext_iff.1 hg (1 : ℝ)

private lemma adjF_real_eq (P : Problem ℝ ℝ ℝ) {x d : ℝ} (hd : HasDerivAt P.F d x) (y : ℝ) :
    P.adjF x y = d * y := by
  have hin := P.inner_adjF_left x y 1
  rw [hd.hasFDerivAt.fderiv] at hin; simpa [mul_comm] using hin

private lemma adjC_real_eq (P : Problem ℝ ℝ ℝ) {x d : ℝ} (hd : HasDerivAt P.c d x) (z : ℝ) :
    P.adjC x z = d * z := by
  have hin := P.inner_adjC_left x z 1
  rw [hd.hasFDerivAt.fderiv] at hin; simpa [mul_comm] using hin

private lemma opNorm_adjF_real_le (P : Problem ℝ ℝ ℝ) {x d cF : ℝ}
    (hadj : ∀ y, P.adjF x y = d * y) (hcF : |d| ≤ cF) : ‖P.adjF x‖ ≤ cF :=
  (P.adjF x).opNorm_le_bound ((abs_nonneg d).trans hcF) fun y ↦ by
    rw [hadj y, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hcF (abs_nonneg y)

private lemma mem_convexNormalCone_real_iff {C : Set ℝ} {w z : ℝ} :
    z ∈ VariationalAnalysis.convexNormalCone C w ↔ w ∈ C ∧ ∀ t ∈ C, z * (t - w) ≤ 0 := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by simp [mul_comm]

private lemma mem_subdiff_ind_real_iff {C : Set ℝ} {u y : ℝ} (hu : u ∈ C) :
    y ∈ TauCeti.subdifferential (innerₗ ℝ) (TauCeti.erealIndicator C) u ↔
      ∀ t ∈ C, y * (t - u) ≤ 0 := by
  rw [TauCeti.mem_subdifferential_iff]
  simp only [TauCeti.erealIndicator_of_mem hu, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
    EReal.zero_ne_top, zero_add, innerₗ_apply_apply, true_and]
  refine ⟨fun h t ht ↦ ?_, fun h t ↦ ?_⟩
  · have h1 := h t
    rw [TauCeti.erealIndicator_of_mem ht, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
    linarith [show ⟪t - u, y⟫ = y * (t - u) by simp]
  · by_cases ht : t ∈ C
    · rw [TauCeti.erealIndicator_of_mem ht, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith [h t ht, show ⟪t - u, y⟫ = y * (t - u) by simp]
    · rw [TauCeti.erealIndicator_of_notMem ht]; exact le_top

private lemma prox_ind_real_eq {C : Set ℝ} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCcv : Convex ℝ C) {μ : ℝ≥0} (hμ : 0 < μ) {v p : ℝ} (hp : p ∈ C)
    (hopt : ∀ t ∈ C, (v - p) * (t - p) ≤ 0) :
    TauCeti.proximalMap (TauCeti.erealIndicator C) μ v = p := by
  have hφ := TauCeti.isProper_erealIndicator_iff.2 hCne
  have hconv := TauCeti.convex_epigraph_erealIndicator_iff.2 hCcv
  have hlsc := TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hCcl
  have hsub : ((μ : ℝ)⁻¹ • (v - p)) ∈
      TauCeti.subdifferential (innerₗ ℝ) (TauCeti.erealIndicator C) p := by
    rw [mem_subdiff_ind_real_iff hp]; intro t ht; simp only [smul_eq_mul, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 μ.coe_nonneg) (hopt t ht)
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hμ).2
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hμ).2 hsub)).symm

private lemma subprob_unconstrained (P : Problem ℝ ℝ ℝ) {S : Set ℝ}
    (hh : P.h = TauCeti.erealIndicator S) (hc : ∀ x, P.c x = 0) (hC : P.C = {0})
    (hSne : S.Nonempty) (hScl : IsClosed S) (hScv : Convex ℝ S)
    {yhat : ℝ} {μ : ℝ≥0} (hμ : 0 < μ) {eps x p : ℝ} (heps : 0 ≤ eps) (hp : p ∈ S)
    (hopt : ∀ t ∈ S, (P.F x + (μ : ℝ) * yhat - p) * (t - p) ≤ 0)
    (hgrad : |P.gradF x + P.adjF x (yhat + (μ : ℝ)⁻¹ * (P.F x - p))| ≤ eps) :
    P.proxSlack yhat μ x = p ∧ P.IsSubproblemEpsKKT yhat μ eps x := by
  have hprox : P.proxSlack yhat μ x = p := by
    rw [Problem.proxSlack_def, hh]
    exact prox_ind_real_eq hSne hScl hScv hμ hp fun t ht ↦ by simpa [smul_eq_mul] using hopt t ht
  refine ⟨hprox, (Problem.isSubproblemEpsKKT_iff P).2 ⟨0, 0, by simp [hC],
    by rw [hC]; exact VariationalAnalysis.zero_mem_convexNormalCone (mem_singleton 0), ?_,
    by simp [hc, heps]⟩⟩
  rw [Problem.dualUpdate_def, hprox, map_zero (P.adjC x), add_zero, Real.norm_eq_abs]
  simpa [smul_eq_mul] using hgrad

end Helpers1D

/-! ### 1. Counterexample to `thm:convergence_AKKT` without `Antitone A.μ` -/

section CounterexampleConvergence

private def akktProb : Problem ℝ ℝ ℝ :=
  realIndProb id id id (Icc 0 1) (Icc 0 1) contDiff_id contDiff_id contDiff_id
    ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 1) ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 1)

@[simp] private lemma akktProb_F (x : ℝ) : akktProb.F x = x := rfl
@[simp] private lemma akktProb_c (x : ℝ) : akktProb.c x = x := rfl
@[simp] private lemma akktProb_C : akktProb.C = Icc (0 : ℝ) 1 := rfl
@[simp] private lemma akktProb_h : akktProb.h = TauCeti.erealIndicator (Icc (0 : ℝ) 1) := rfl

private lemma akktProb_derivs (x y z : ℝ) :
    akktProb.gradF x = 1 ∧ akktProb.adjF x y = y ∧ akktProb.adjC x z = z :=
  ⟨gradF_real_eq akktProb (hasDerivAt_id x),
    by simpa using adjF_real_eq akktProb (hasDerivAt_id x) y,
    by simpa using adjC_real_eq akktProb (hasDerivAt_id x) z⟩

private lemma not_isAsymptoticKKT_akktProb_one : ¬ akktProb.IsAsymptoticKKT 1 := by
  rw [Problem.isAsymptoticKKT_def]
  rintro ⟨_, xk, uk, yk, wk, zk, hxk, huk_dom, hyk, _, hzk, hgrad, hF, hc⟩
  have huk_lim : Tendsto uk atTop (𝓝 1) := by
    simpa using (hxk.sub hF).congr fun k ↦ show xk k - (xk k - uk k) = uk k by ring
  have hwk_lim : Tendsto wk atTop (𝓝 1) := by
    simpa using (hxk.sub hc).congr fun k ↦ show xk k - (xk k - wk k) = wk k by ring
  have hgrad' : Tendsto (fun k ↦ 1 + yk k + zk k) atTop (𝓝 0) := hgrad.congr fun k ↦ by
    obtain ⟨hg, haF, haC⟩ := akktProb_derivs (xk k) (yk k) (zk k); rw [hg, haF, haC]
  obtain ⟨k, hu_gt, hw_gt, hg_lt⟩ :=
    ((huk_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      ((hwk_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
        (hgrad'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  have huk_mem : uk k ∈ Icc (0 : ℝ) 1 := by simpa using huk_dom k
  have hyk' : yk k ∈ TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.erealIndicator (Icc (0 : ℝ) 1)) (uk k) := by simpa using hyk k
  have hzk' : zk k ∈ VariationalAnalysis.convexNormalCone (Icc (0 : ℝ) 1) (wk k) := by
    simpa using hzk k
  have hy_nn : 0 ≤ yk k := by
    nlinarith [(mem_subdiff_ind_real_iff huk_mem).1 hyk' 0 (by norm_num)]
  have hz_nn : 0 ≤ zk k := by nlinarith [(mem_convexNormalCone_real_iff.1 hzk').2 0 (by norm_num)]
  linarith

private def akktAlg : akktProb.AlgEnvelopt where
  x k := if k % 2 = 0 then 1 else 0
  μ k := if k % 2 = 0 then 1 else (1 : ℝ≥0) / ((k : ℝ≥0) + 1)
  yhat k := if k % 2 = 0 then -2 else 0; eps k := 1 / ((k : ℝ) + 1)
  μ_pos k := (by split_ifs <;> positivity); eps_pos _ := (by positivity)
  subproblem_epsKKT k := by
    rw [Problem.isSubproblemEpsKKT_iff]
    have heps_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      have hprox : akktProb.proxSlack (-2) 1 1 = 0 := by
        rw [Problem.proxSlack_def, akktProb_h]; refine prox_ind_real_eq ⟨0, by norm_num⟩
          isClosed_Icc (convex_Icc 0 1) zero_lt_one (by norm_num) fun t ht ↦ ?_
        simp only [akktProb_F, NNReal.coe_one, one_smul]; nlinarith [ht.1]
      have hz0 : (0 : ℝ) ∈ VariationalAnalysis.convexNormalCone akktProb.C 1 := by
        rw [akktProb_C]; exact mem_convexNormalCone_real_iff.2 ⟨by norm_num, fun _ _ ↦ by simp⟩
      obtain ⟨hg, haF, haC⟩ := akktProb_derivs 1 (akktProb.dualUpdate (-2) 1 1) 0
      refine ⟨1, 0, by simp, hz0, ?_, by simpa using heps_nn⟩
      rw [hg, haF, haC, Problem.dualUpdate_def, hprox, akktProb_F]; norm_num; positivity
    · simp only [hk, ↓reduceIte]
      set μk : ℝ≥0 := (1 : ℝ≥0) / ((k : ℝ≥0) + 1)
      have hprox : akktProb.proxSlack 0 μk 0 = 0 := by
        rw [Problem.proxSlack_def, akktProb_h]; exact prox_ind_real_eq ⟨0, by norm_num⟩
          isClosed_Icc (convex_Icc 0 1) (by positivity) (by norm_num) fun _ _ ↦ by simp
      have hzm1 : (-1 : ℝ) ∈ VariationalAnalysis.convexNormalCone akktProb.C 0 := by
        rw [akktProb_C]
        exact mem_convexNormalCone_real_iff.2 ⟨by norm_num, fun t ht ↦ by nlinarith [ht.1]⟩
      obtain ⟨hg, haF, haC⟩ := akktProb_derivs 0 (akktProb.dualUpdate 0 μk 0) (-1)
      refine ⟨0, -1, by simp, hzm1, ?_, by simpa using heps_nn⟩
      rw [hg, haF, haC, Problem.dualUpdate_def, hprox, akktProb_F]; simpa using heps_nn

/-- **Counterexample to global AKKT convergence without `Antitone A.μ`.**
There exist a valid constrained convex composite problem `P : Problem ℝ ℝ ℝ` and an Envelopt
sequence `A : P.AlgEnvelopt` satisfying `A.Safeguard` and `A.eps k → 0` whose even subsequence
`A.x (2 * j)` converges to the feasible point `xbar = 1`, yet `¬ P.IsAsymptoticKKT xbar`. -/
theorem exists_counterexample_convergence_without_antitone :
    ∃ (P : Problem ℝ ℝ ℝ) (A : P.AlgEnvelopt) (xbar : ℝ) (φ : ℕ → ℕ),
      A.Safeguard ∧ Tendsto A.eps atTop (𝓝 0) ∧ P.IsFeasible xbar ∧
      StrictMono φ ∧ Tendsto (fun j ↦ A.x (φ j)) atTop (𝓝 xbar) ∧
      ¬ P.IsAsymptoticKKT xbar := by
  refine ⟨akktProb, akktAlg, 1, fun j ↦ 2 * j, ?_,
    by simpa [akktAlg] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
    by rw [Problem.isFeasible_iff]; simp, fun a b hab ↦ by dsimp; omega, ?_,
    not_isAsymptoticKKT_akktProb_one⟩
  · rw [Problem.AlgEnvelopt.safeguard_iff]
    refine ⟨fun ⟨μbar, hμbar_pos, hμbar⟩ ↦ ?_, fun φ _ hμ_lim ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (μbar : ℝ))
      have hle : (μbar : ℝ) ≤ 1 / (((2 * m + 1 : ℕ) : ℝ) + 1) := by
        simpa [akktAlg, show (2 * m + 1) % 2 ≠ 0 by omega] using
          NNReal.coe_le_coe.2 (hμbar (2 * m + 1))
      have hm' : 1 / (μbar : ℝ) < ((2 * m + 1 : ℕ) : ℝ) + 1 :=
        hm.trans (by exact_mod_cast (by omega : m < (2 * m + 1) + 1))
      have hgt := (div_lt_iff₀ (NNReal.coe_pos.2 hμbar_pos)).1 hm'
      linarith [(le_div_iff₀ (show (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) + 1 by positivity)).1 hle]
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hyhat_bd (j : ℕ) : ‖akktAlg.yhat (φ j)‖ ≤ 2 := by
        dsimp [akktAlg]; split_ifs <;> norm_num
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa using hμ_lim.mul_const (2 : ℝ))
      rw [norm_smul, Real.norm_of_nonneg (akktAlg.μ (φ j)).coe_nonneg]
      exact mul_le_mul_of_nonneg_left (hyhat_bd j) (akktAlg.μ (φ j)).coe_nonneg
  · have hev : (fun j : ℕ ↦ akktAlg.x (2 * j)) = fun _ ↦ (1 : ℝ) := by ext j; simp [akktAlg]
    rw [hev]; exact tendsto_const_nhds

end CounterexampleConvergence

/-! ### 2. Counterexamples to `thm:complexity-mu-bounded` (formula and reset) -/

section CounterexampleComplexityBounded

private def bddProb : Problem ℝ ℝ ℝ :=
  realIndProb id id (fun _ ↦ 0) (Ici 0) {0} contDiff_id contDiff_id contDiff_const
    ⟨0, le_rfl⟩ isClosed_Ici (convex_Ici 0) (singleton_nonempty 0) isClosed_singleton
    (convex_singleton 0)

@[simp] private lemma bddProb_F (x : ℝ) : bddProb.F x = x := rfl
@[simp] private lemma bddProb_c (x : ℝ) : bddProb.c x = 0 := rfl
@[simp] private lemma bddProb_C : bddProb.C = {(0 : ℝ)} := rfl
@[simp] private lemma bddProb_h : bddProb.h = TauCeti.erealIndicator (Ici (0 : ℝ)) := rfl

private lemma bddProb_derivs (x y : ℝ) : bddProb.gradF x = 1 ∧ bddProb.adjF x y = y :=
  ⟨gradF_real_eq bddProb (hasDerivAt_id x),
    by simpa using adjF_real_eq bddProb (hasDerivAt_id x) y⟩

private lemma not_isEpsKKT_bddProb {ε : ℝ} (hε : ε ≤ 1 / 2) {x : ℝ} (hx : x = 1 ∨ x = -1) :
    ¬ bddProb.IsEpsKKT ε x := by
  rw [Problem.isEpsKKT_iff]; rintro ⟨u, y, -, z, hu_dom, hy, -, -, hgrad, hF, -⟩
  have hu_mem : u ∈ Ici (0 : ℝ) := by simpa using hu_dom
  have hF' : |x - u| ≤ ε := by simpa [Real.norm_eq_abs] using hF
  rcases hx with rfl | rfl
  · have hy' : y ∈ TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.erealIndicator (Ici (0 : ℝ))) u := by simpa using hy
    have hy0 := (mem_subdiff_ind_real_iff hu_mem).1 hy' 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
    have hy_nn : 0 ≤ y := by nlinarith [(abs_le.1 hF').2]
    have haC : bddProb.adjC 1 z = 0 := by
      simpa using adjC_real_eq bddProb (hasDerivAt_const 1 (0 : ℝ)) z
    rw [(bddProb_derivs 1 y).1, (bddProb_derivs 1 y).2, haC, add_zero, Real.norm_eq_abs] at hgrad
    linarith [(abs_le.1 hgrad).2]
  · linarith [show (0 : ℝ) ≤ u from hu_mem, (abs_le.1 hF').1]

private lemma subprob_bddProb_one {μ : ℝ≥0} (hμ : 0 < μ) {eps : ℝ} (heps : 1 ≤ eps) :
    bddProb.proxSlack 0 μ 1 = 1 ∧ bddProb.IsSubproblemEpsKKT 0 μ eps 1 :=
  subprob_unconstrained bddProb bddProb_h bddProb_c bddProb_C ⟨0, le_rfl⟩ isClosed_Ici
    (convex_Ici 0) hμ (by linarith) (by norm_num) (fun _ _ ↦ by simp)
    (by rw [(bddProb_derivs 1 0).1, (bddProb_derivs 1 _).2]; simpa using heps)

private lemma subprob_bddProb_neg_one {eps : ℝ} (heps : 0 ≤ eps) :
    bddProb.proxSlack 0 1 (-1) = 0 ∧ bddProb.IsSubproblemEpsKKT 0 1 eps (-1) :=
  subprob_unconstrained bddProb bddProb_h bddProb_c bddProb_C ⟨0, le_rfl⟩ isClosed_Ici
    (convex_Ici 0) zero_lt_one heps le_rfl (fun t ht ↦ by simp; linarith [show (0 : ℝ) ≤ t from ht])
    (by rw [(bddProb_derivs (-1) 0).1, (bddProb_derivs (-1) _).2]; norm_num; exact heps)

private lemma subprob_bddProb_zero {μ : ℝ≥0} (hμ : 0 < μ) {eps : ℝ} (heps : 0 ≤ eps) :
    bddProb.proxSlack (-1) μ 0 = 0 ∧ bddProb.IsSubproblemEpsKKT (-1) μ eps 0 :=
  subprob_unconstrained bddProb bddProb_h bddProb_c bddProb_C ⟨0, le_rfl⟩ isClosed_Ici
    (convex_Ici 0) hμ heps le_rfl
    (fun t ht ↦ by simp; nlinarith [NNReal.coe_pos.2 hμ, show (0 : ℝ) ≤ t from ht])
    (by rw [(bddProb_derivs 0 0).1, (bddProb_derivs 0 _).2]; simp [heps])

private def bddGenAlg (N s : ℕ) : bddProb.AlgEnvelopt where
  x k := if k + s = 1 then -1 else if k + s ≤ N + 2 then 1 else 0
  μ k := if k + s ≤ 1 then 1 else (1 / 2 : ℝ≥0); yhat k := if k + s ≤ N + 2 then 0 else -1
  eps k := if k + s ≤ 1 then (1 / 2 : ℝ) ^ (k + s) else (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + s - 2)
  μ_pos k := (by split_ifs <;> norm_num); eps_pos k := (by split_ifs <;> positivity)
  subproblem_epsKKT k := by
    set m := k + s
    rcases eq_or_ne m 1 with hm1 | hm1
    · simp only [hm1, ↓reduceIte, le_rfl, show 1 ≤ N + 2 by omega]
      exact (subprob_bddProb_neg_one (by positivity)).2
    by_cases hmN : m ≤ N + 2
    · simp only [hm1, hmN, ↓reduceIte]
      refine (subprob_bddProb_one (by split_ifs <;> norm_num) ?_).2
      by_cases hm_le1 : m ≤ 1
      · simp [show m = 0 by omega]
      · simp only [hm_le1, ↓reduceIte]
        have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ (m - 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity)
        rwa [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow] at hmul
    · simp only [hm1, hmN, show ¬ m ≤ 1 by omega, ↓reduceIte]
      exact (subprob_bddProb_zero (by norm_num) (by positivity)).2

private lemma bddGenAlg_res (N s k : ℕ) :
    ‖bddProb.F ((bddGenAlg N s).x k) - (bddGenAlg N s).u k‖ = if k + s = 1 then 1 else 0 := by
  rw [Problem.AlgEnvelopt.u_def]; dsimp only [bddGenAlg]; set m := k + s
  rcases eq_or_ne m 1 with hm1 | hm1
  · simp only [hm1, ↓reduceIte, le_rfl, show 1 ≤ N + 2 by omega]
    rw [(subprob_bddProb_neg_one (le_rfl : (0 : ℝ) ≤ 0)).1]; norm_num
  by_cases hmN : m ≤ N + 2
  · simp only [hm1, hmN, ↓reduceIte]
    rw [(subprob_bddProb_one (by split_ifs <;> norm_num) le_rfl).1]; simp
  · simp only [hm1, hmN, show ¬ m ≤ 1 by omega, ↓reduceIte]
    rw [(subprob_bddProb_zero (by norm_num) (le_rfl : (0 : ℝ) ≤ 0)).1]; simp

private def bddGenRule (N s : ℕ) : (bddGenAlg N s).ComplexityRule where
  η k := if k + s ≤ 1 then (1 / 2 : ℝ) ^ (k + s) else (1 / 2 : ℝ) ^ (k + s - 2)
  η_pos k := (by split_ifs <;> positivity)
  κμ := 1 / 2; κη := 1 / 2; κε := 1 / 2
  κμ_pos := (by norm_num); κμ_lt_one := (by norm_num); κη_pos := (by norm_num)
  κη_lt_one := (by norm_num); κε_pos := (by norm_num); κε_lt_one := (by norm_num)
  penalty_step k hk := by
    rw [bddGenAlg_res] at hk; rcases eq_or_ne (k + s) 1 with h1 | h1
    · norm_num [bddGenAlg, h1, show k + 1 + s = 2 by omega]
    · simp only [h1, ↓reduceIte] at hk
      have hpos : 0 < if k + s ≤ 1 then (1 / 2 : ℝ) ^ (k + s) else (1 / 2 : ℝ) ^ (k + s - 2) := by
        split_ifs <;> positivity
      linarith
  subproblem_step k hk := by
    rw [bddGenAlg_res] at hk
    rcases eq_or_ne (k + s) 0 with h0 | h0
    · norm_num [bddGenAlg, h0, show k + 1 + s = 1 by omega]
    rcases eq_or_ne (k + s) 1 with h1 | h1
    · simp only [h1, ↓reduceIte, le_rfl, pow_one] at hk; norm_num at hk
    have hsub : k + 1 + s - 2 = (k + s - 2) + 1 := by omega
    have hle1 : ¬ k + s ≤ 1 := by omega
    have hle1' : ¬ k + 1 + s ≤ 1 := by omega
    refine ⟨by simp [bddGenAlg, hle1, hle1'], ?_, ?_⟩
    · simp only [hle1, hle1', ↓reduceIte, hsub, pow_succ']; exact le_rfl
    · simp only [bddGenAlg, hle1, hle1', ↓reduceIte, hsub, pow_succ']; linarith

private lemma bddGenRule_η_le_one (N s k : ℕ) : (bddGenRule N s).η k ≤ 1 := by
  dsimp [bddGenRule]; split_ifs <;> exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma bddGenAlg_res_le_one (N s k : ℕ) :
    ‖bddProb.F ((bddGenAlg N s).x k) - (bddGenAlg N s).u k‖ ≤ 1 := by
  rw [bddGenAlg_res]; split_ifs <;> norm_num

/-- **Counterexample to the multiplicative bound `U * M` when `μ_k` is bounded away from zero.**
For both `U = 0` (`μbar = μ_0`, where `U * M = 0` fails at `k = 0`) and `U = 1` (`U * M = 1`,
where every `k < 3 = U + (U + 1) * M` fails `ε`-KKT), there exist a valid `Problem ℝ ℝ ℝ`, an
iterate sequence `A : P.AlgEnvelopt`, and a `ComplexityRule` satisfying `∀ k, ‖F(x_k) - u_k‖ ≤ ηbar`
as well as post-penalty reset boundedness for which no `k ≤ U * M` is `ε`-stationary, establishing
sharpness of `U + (U + 1) * M`. -/
theorem exists_counterexample_complexity_mu_bounded_formula :
    ∀ U ≤ 1, ∃ (P : Problem ℝ ℝ ℝ) (A : P.AlgEnvelopt) (R : A.ComplexityRule)
      (ε ε0 ηbar : ℝ) (μbar : ℝ≥0),
      0 < ε ∧ ε ≤ ε0 ∧ ε ≤ ηbar ∧ A.eps 0 = ε0 ∧ R.η 0 ≤ ηbar ∧
      (∀ k, R.η k < ‖P.F (A.x k) - A.u k‖ → R.η (k + 1) ≤ ηbar ∧ A.eps (k + 1) ≤ ε0) ∧
      0 < μbar ∧ (∀ k, μbar ≤ A.μ k) ∧ (∀ k, ‖P.F (A.x k) - A.u k‖ ≤ ηbar) ∧
      Nat.ceil (Real.log ((μbar : ℝ) / (A.μ 0 : ℝ)) / Real.log R.κμ) = U ∧
      let M := max (Nat.ceil (Real.log (ε / ε0) / Real.log R.κε))
        (Nat.ceil (Real.log (ε / ηbar) / Real.log R.κη))
      0 < M ∧ (∀ k < U + (U + 1) * M, ¬ P.IsEpsKKT ε (A.x k)) ∧
      ¬ ∃ k ≤ U * M, P.IsEpsKKT ε (A.x k) := by
  intro U hU
  obtain ⟨s, hs⟩ : ∃ s, (U = 0 ∧ s = 2) ∨ (U = 1 ∧ s = 0) := ⟨2 - 2 * U, by omega⟩
  refine ⟨bddProb, bddGenAlg 0 s, bddGenRule 0 s, 1 / 2, 1, 1, (1 / 2 : ℝ≥0),
    by norm_num, by norm_num, by norm_num,
    (by rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [bddGenAlg]),
    bddGenRule_η_le_one 0 s 0, ?_, by norm_num,
    (fun k ↦ by dsimp [bddGenAlg]; split_ifs <;> norm_num),
    bddGenAlg_res_le_one 0 s, ?_, ?_⟩
  · intro k hk; rw [bddGenAlg_res] at hk; rcases eq_or_ne (k + s) 1 with h1 | h1
    · exact ⟨bddGenRule_η_le_one 0 s (k + 1),
        by norm_num [bddGenAlg, show k + 1 + s = 2 by omega]⟩
    · simp only [h1, ↓reduceIte] at hk; linarith [(bddGenRule 0 s).η_pos k]
  · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (((1 / 2 : ℝ≥0) : ℝ) / ((bddGenAlg 0 2).μ 0 : ℝ)) = 1 by norm_num [bddGenAlg],
        Real.log_one, zero_div]; exact Nat.ceil_zero
    · rw [show (((1 / 2 : ℝ≥0) : ℝ) / ((bddGenAlg 0 0).μ 0 : ℝ)) = 1 / 2 by norm_num [bddGenAlg],
        show (bddGenRule 0 0).κμ = 1 / 2 from rfl,
        log_div_self_of_lt_one (by norm_num) (by norm_num)]; exact Nat.ceil_one
  · dsimp only
    have hM : max (Nat.ceil (Real.log ((1 / 2 : ℝ) / 1) / Real.log (bddGenRule 0 s).κε))
        (Nat.ceil (Real.log ((1 / 2 : ℝ) / 1) / Real.log (bddGenRule 0 s).κη)) = 1 := by
      dsimp [bddGenRule]; rw [div_one, log_div_self_of_lt_one (by norm_num) (by norm_num), max_self]
      exact Nat.ceil_one
    rw [hM]
    have hall (k : ℕ) (hk : k < U + (U + 1) * 1) :
        ¬ bddProb.IsEpsKKT (1 / 2) ((bddGenAlg 0 s).x k) := by
      have hks : k + s ≤ 2 := by rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      refine not_isEpsKKT_bddProb le_rfl ?_
      dsimp [bddGenAlg]; split_ifs with h1; · exact Or.inr rfl
      · exact Or.inl rfl
    exact ⟨zero_lt_one, hall, fun ⟨k, hk, hkkt⟩ ↦ hall k (by omega) hkkt⟩

/-- **Counterexample to bounded-`μ` complexity without post-penalty reset bounds.**
Fixing a single problem `P : Problem ℝ ℝ ℝ` and fixed positive parameters
`(ε, ε0, ηbar, κμ, κη, κε, μ0, μbar)`, for every `N : ℕ` there exist `A : P.AlgEnvelopt` and
`R : A.ComplexityRule` satisfying `∀ k, ‖F(x_k) - u_k‖ ≤ ηbar` and `∀ k, R.η k ≤ ηbar` such that
`¬ P.IsEpsKKT ε (A.x k)` for all `k ≤ N`, because `ComplexityRule` leaves `A.eps 1` unconstrained
on the penalty-update step `k = 0`. -/
theorem exists_counterexample_complexity_mu_bounded_reset :
    ∃ (P : Problem ℝ ℝ ℝ) (ε ε0 ηbar κμ κη κε : ℝ) (μ0 μbar : ℝ≥0),
      0 < ε ∧ ε ≤ ε0 ∧ ε ≤ ηbar ∧ 0 < μbar ∧
      ∀ N : ℕ, ∃ (A : P.AlgEnvelopt) (R : A.ComplexityRule),
        A.μ 0 = μ0 ∧ A.eps 0 = ε0 ∧ (∀ k, R.η k ≤ ηbar) ∧
        R.κμ = κμ ∧ R.κη = κη ∧ R.κε = κε ∧
        (∀ k, μbar ≤ A.μ k) ∧ (∀ k, ‖P.F (A.x k) - A.u k‖ ≤ ηbar) ∧
        ∀ k ≤ N, ¬ P.IsEpsKKT ε (A.x k) := by
  refine ⟨bddProb, 1 / 4, 1 / 2, 1, 1 / 2, 1 / 2, 1 / 2, 1, (1 / 2 : ℝ≥0),
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun N ↦ ⟨bddGenAlg N 1, bddGenRule N 1, rfl, by norm_num [bddGenAlg],
      bddGenRule_η_le_one N 1, rfl, rfl, rfl,
      fun k ↦ by dsimp [bddGenAlg]; split_ifs <;> norm_num,
      bddGenAlg_res_le_one N 1, fun k hkN ↦ not_isEpsKKT_bddProb (by norm_num) ?_⟩⟩
  have hle : k + 1 ≤ N + 2 := by omega
  dsimp [bddGenAlg]; split_ifs with h1; · exact Or.inr rfl
  · exact Or.inl rfl

end CounterexampleComplexityBounded

/-! ### 3. Counterexample to `max(Neps, P(ε) * U(ε^inf))` in `thm:complexity-mu-zero` -/

section CounterexampleComplexityMuZero

private def muZeroProb : Problem ℝ ℝ ℝ :=
  realIndProb (fun x ↦ (3 / 4 : ℝ) * x) (fun x ↦ x ^ 2) (fun _ ↦ 0) (Ici 1) {0}
    (contDiff_const.mul contDiff_id) (contDiff_id.pow 2) contDiff_const
    ⟨1, le_rfl⟩ isClosed_Ici (convex_Ici 1) (singleton_nonempty 0) isClosed_singleton
    (convex_singleton 0)

@[simp] private lemma muZeroProb_F (x : ℝ) : muZeroProb.F x = x ^ 2 := rfl
@[simp] private lemma muZeroProb_c (x : ℝ) : muZeroProb.c x = 0 := rfl
@[simp] private lemma muZeroProb_C : muZeroProb.C = {(0 : ℝ)} := rfl
@[simp] private lemma muZeroProb_h : muZeroProb.h = TauCeti.erealIndicator (Ici (1 : ℝ)) := rfl

private lemma muZeroProb_derivs (x y z : ℝ) :
    muZeroProb.gradF x = 3 / 4 ∧ muZeroProb.adjF x y = (2 * x) * y ∧ muZeroProb.adjC x z = 0 :=
  ⟨by simpa using gradF_real_eq muZeroProb ((hasDerivAt_id x).const_mul (3 / 4)),
    by simpa using adjF_real_eq muZeroProb (hasDerivAt_pow 2 x) y,
    by simpa using adjC_real_eq muZeroProb (hasDerivAt_const x (0 : ℝ)) z⟩

private lemma exists_valley_root {μ : ℝ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) :
    ∃ x ∈ Icc (0 : ℝ) (1 / 2), 2 * x * (1 - x ^ 2) = (3 / 4 : ℝ) * μ := by
  let g : ℝ → ℝ := fun x ↦ 2 * x * (1 - x ^ 2)
  exact intermediate_value_Icc (by norm_num) (by fun_prop : ContinuousOn g (Icc 0 (1 / 2)))
    (by dsimp [g]; exact ⟨by nlinarith, by nlinarith⟩)

private lemma muZeroMu_pos (k : ℕ) : 0 < (1 / 24 : ℝ≥0) ^ (k - 2) := pow_pos (by norm_num) _
private lemma muZeroMu_le_one (k : ℕ) : (((1 / 24 : ℝ≥0) ^ (k - 2) : ℝ≥0) : ℝ) ≤ 1 := by
  rw [NNReal.coe_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)

private def vRoot (k : ℕ) : ℝ :=
  (exists_valley_root (NNReal.coe_pos.2 (muZeroMu_pos k)) (muZeroMu_le_one k)).choose

private lemma vRoot_spec (k : ℕ) :
    vRoot k ∈ Icc (0 : ℝ) (1 / 2) ∧
      2 * vRoot k * (1 - vRoot k ^ 2) = (3 / 4 : ℝ) * ((1 / 24 : ℝ≥0) ^ (k - 2) : ℝ≥0) :=
  (exists_valley_root (NNReal.coe_pos.2 (muZeroMu_pos k)) (muZeroMu_le_one k)).choose_spec

private lemma vRoot_sq_le (k : ℕ) : vRoot k ^ 2 ≤ 1 / 4 := by
  nlinarith [(vRoot_spec k).1.1, (vRoot_spec k).1.2]

private lemma subprob_muZero_neg_one {μ : ℝ≥0} (hμ : 0 < μ) {eps : ℝ} (heps : 3 / 4 ≤ eps) :
    muZeroProb.proxSlack 0 μ (-1) = 1 ∧ muZeroProb.IsSubproblemEpsKKT 0 μ eps (-1) :=
  subprob_unconstrained muZeroProb muZeroProb_h muZeroProb_c muZeroProb_C ⟨1, le_rfl⟩
    isClosed_Ici (convex_Ici 1) hμ (by linarith) le_rfl (fun _ _ ↦ by simp)
    (by rw [(muZeroProb_derivs (-1) 0 0).1, (muZeroProb_derivs (-1) _ 0).2.1]; norm_num; exact heps)

private lemma subprob_muZero_valley (k : ℕ) {eps : ℝ} (heps : 0 ≤ eps) :
    muZeroProb.proxSlack 0 ((1 / 24 : ℝ≥0) ^ (k - 2)) (vRoot k) = 1 ∧
      muZeroProb.IsSubproblemEpsKKT 0 ((1 / 24 : ℝ≥0) ^ (k - 2)) eps (vRoot k) := by
  obtain ⟨-, hx_eq⟩ := vRoot_spec k
  have hx_sq_le := vRoot_sq_le k
  have hμ' : (0 : ℝ) < ((1 / 24 : ℝ≥0) ^ (k - 2) : ℝ≥0) := NNReal.coe_pos.2 (muZeroMu_pos k)
  refine subprob_unconstrained muZeroProb muZeroProb_h muZeroProb_c muZeroProb_C ⟨1, le_rfl⟩
    isClosed_Ici (convex_Ici 1) (muZeroMu_pos k) heps le_rfl (fun t ht ↦ ?_) ?_
  · simp only [muZeroProb_F, mul_zero, add_zero]; have ht' : (1 : ℝ) ≤ t := ht
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [(muZeroProb_derivs (vRoot k) 0 0).1, (muZeroProb_derivs (vRoot k) _ 0).2.1, muZeroProb_F]
    have h0 : (3 / 4 : ℝ) +
        2 * vRoot k * (0 + (((1 / 24 : ℝ≥0) ^ (k - 2) : ℝ≥0) : ℝ)⁻¹ * (vRoot k ^ 2 - 1)) = 0 := by
      field_simp; linarith
    rw [h0, abs_zero]; exact heps

private def muZeroAlg : muZeroProb.AlgEnvelopt where
  x k := if k ≤ 1 then -1 else vRoot k
  μ k := (1 / 24 : ℝ≥0) ^ (k - 2); yhat _ := 0; eps k := 32 * (1 / 32 : ℝ) ^ k
  μ_pos := muZeroMu_pos; eps_pos _ := (by positivity)
  subproblem_epsKKT k := by
    by_cases hk : k ≤ 1
    · simp only [hk, ↓reduceIte]; refine (subprob_muZero_neg_one (muZeroMu_pos k) ?_).2
      rcases eq_or_ne k 0 with rfl | _; · norm_num
      obtain rfl : k = 1 := by omega
      norm_num
    · simp only [hk, ↓reduceIte]; exact (subprob_muZero_valley k (by positivity)).2

private lemma muZeroAlg_u_eq_one (k : ℕ) : muZeroAlg.u k = 1 := by
  rw [Problem.AlgEnvelopt.u_def]; by_cases hk : k ≤ 1
  · simp only [muZeroAlg, hk, ↓reduceIte]
    exact (subprob_muZero_neg_one (muZeroMu_pos k) (le_rfl : (3 / 4 : ℝ) ≤ 3 / 4)).1
  · simp only [muZeroAlg, hk, ↓reduceIte]; exact (subprob_muZero_valley k (le_rfl : (0 : ℝ) ≤ 0)).1

private lemma muZeroAlg_res_bounds (k : ℕ) :
    (k ≤ 1 → ‖muZeroProb.F (muZeroAlg.x k) - muZeroAlg.u k‖ = 0) ∧
    (2 ≤ k → (3 / 4 : ℝ) ≤ ‖muZeroProb.F (muZeroAlg.x k) - muZeroAlg.u k‖ ∧
      ‖muZeroProb.F (muZeroAlg.x k) - muZeroAlg.u k‖ ≤ 1) := by
  rw [muZeroAlg_u_eq_one]; refine ⟨fun hk ↦ by simp [muZeroAlg, hk], fun hk ↦ ?_⟩
  simp only [muZeroAlg, show ¬ k ≤ 1 by omega, ↓reduceIte, muZeroProb_F, Real.norm_eq_abs]
  have hx_sq_nn := sq_nonneg (vRoot k)
  have hx_sq_le := vRoot_sq_le k
  rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩

private def muZeroRule : muZeroAlg.ComplexityRule where
  η k := (1 / 8 : ℝ) ^ k; η_pos _ := (by positivity)
  κμ := 1 / 24; κη := 1 / 8; κε := 1 / 32
  κμ_pos := (by norm_num); κμ_lt_one := (by norm_num); κη_pos := (by norm_num)
  κη_lt_one := (by norm_num); κε_pos := (by norm_num); κε_lt_one := (by norm_num)
  penalty_step k hk := by
    by_cases hle1 : k ≤ 1
    · rw [(muZeroAlg_res_bounds k).1 hle1] at hk
      linarith [show (0 : ℝ) < (1 / 8 : ℝ) ^ k by positivity]
    · simp only [muZeroAlg, show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ', NNReal.coe_mul]
      norm_num
  subproblem_step k hk := by
    have hk_le1 : k ≤ 1 := by
      by_contra hgt; have hlb := ((muZeroAlg_res_bounds k).2 (by omega)).1
      linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
        (by omega : 2 ≤ k)]
    refine ⟨by simp [muZeroAlg, show k + 1 - 2 = 0 by omega, show k - 2 = 0 by omega],
      by rw [pow_succ'], by dsimp [muZeroAlg]; rw [pow_succ']; linarith⟩

/-- **Counterexample to the `max(Neps, P(ε) * U(ε^inf))` bound for vanishing `μ_k`.**
There exist a valid `Problem ℝ ℝ ℝ`, an iterate sequence `A : P.AlgEnvelopt`, and a
`ComplexityRule` satisfying boundedness of residuals, gradients, Jacobians, post-`Neps` tolerances,
multiplier products, and `∀ k, R.η k ≤ ηbar` such that for every `k ≤ max Neps (Peps * Uinf)`,
`A.x k` is neither `ε`-KKT nor `(ε, εinf)`-proxy-infeasible. -/
theorem exists_counterexample_complexity_mu_zero_max_formula :
    ∃ (P : Problem ℝ ℝ ℝ) (A : P.AlgEnvelopt) (R : A.ComplexityRule)
      (ε εinf ηbar cf cF ρ0 κρ : ℝ) (Neps : ℕ),
      0 < ε ∧ 0 < εinf ∧ εinf ≤ ε ∧ ε ≤ A.eps 0 ∧ ε ≤ ηbar ∧
      (∀ k, ‖P.F (A.x k) - A.u k‖ ≤ ηbar) ∧ (∀ k, R.η k ≤ ηbar) ∧
      0 < cf ∧ 0 < cF ∧ (∀ k, ‖P.gradF (A.x k)‖ ≤ cf) ∧ (∀ k, ‖P.adjF (A.x k)‖ ≤ cF) ∧
      (∀ k, Neps ≤ k → A.eps k ≤ min ε (εinf / 4)) ∧
      0 < ρ0 ∧ 0 < κρ ∧ κρ < 1 ∧ (∀ k, (A.μ k : ℝ) * ‖A.yhat k‖ ≤ ρ0 * κρ ^ R.omega k) ∧
      let Peps := Nat.ceil (Real.log (ε / ηbar) / Real.log R.κη)
      let Uinf := Nat.ceil (max 1 (max (Real.log (εinf / (4 * cF * ρ0)) / Real.log κρ)
        (Real.log (min 1 (εinf / (4 * cf)) / (A.μ 0 : ℝ)) / Real.log R.κμ)))
      ∀ k ≤ max Neps (Peps * Uinf),
        ¬ P.IsEpsKKT ε (A.x k) ∧ ¬ P.IsProxyInfeasible ε εinf (A.u k) (A.x k) := by
  refine ⟨muZeroProb, muZeroAlg, muZeroRule, 1 / 8, 1 / 8, 1, 3 / 4, 2, 1 / 32, 1 / 2, 2,
    by norm_num, by norm_num, le_rfl, by norm_num [muZeroAlg], by norm_num,
    ?_, fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num),
    by norm_num, by norm_num, fun k ↦ by rw [(muZeroProb_derivs (muZeroAlg.x k) 0 0).1]; norm_num,
    ?_, ?_, by norm_num, by norm_num, by norm_num,
    fun k ↦ by simp only [muZeroAlg, norm_zero, mul_zero]; positivity, ?_⟩
  · intro k; by_cases hk : k ≤ 1
    · rw [(muZeroAlg_res_bounds k).1 hk]; norm_num
    · exact ((muZeroAlg_res_bounds k).2 (by omega)).2
  · intro k
    refine opNorm_adjF_real_le muZeroProb (fun y ↦ (muZeroProb_derivs (muZeroAlg.x k) y 0).2.1) ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; by_cases hk : k ≤ 1
    · simp [muZeroAlg, hk]
    · simp only [muZeroAlg, hk, ↓reduceIte]
      rw [abs_of_nonneg (vRoot_spec k).1.1]; linarith [(vRoot_spec k).1.2]
  · intro k hk; dsimp [muZeroAlg]
    rw [show min (1 / 8 : ℝ) ((1 / 8 : ℝ) / 4) = 1 / 32 by norm_num]
    linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num) hk]
  · dsimp only
    have hPeps : Nat.ceil (Real.log ((1 / 8 : ℝ) / 1) / Real.log muZeroRule.κη) = 1 := by
      dsimp [muZeroRule]; rw [div_one, log_div_self_of_lt_one (by norm_num) (by norm_num)]
      exact Nat.ceil_one
    have hUinf :
        Nat.ceil (max 1 (max (Real.log ((1 / 8 : ℝ) / (4 * 2 * (1 / 32 : ℝ))) /
            Real.log (1 / 2 : ℝ))
          (Real.log (min 1 ((1 / 8 : ℝ) / (4 * (3 / 4 : ℝ))) / (muZeroAlg.μ 0 : ℝ)) /
            Real.log muZeroRule.κμ))) = 1 := by
      have harg2 : min 1 ((1 / 8 : ℝ) / (4 * (3 / 4 : ℝ))) / (muZeroAlg.μ 0 : ℝ) = 1 / 24 := by
        simp [muZeroAlg]; norm_num
      dsimp only [muZeroRule]
      rw [show (1 / 8 : ℝ) / (4 * 2 * (1 / 32 : ℝ)) = 1 / 2 by norm_num, harg2,
        log_div_self_of_lt_one (by norm_num) (by norm_num),
        log_div_self_of_lt_one (by norm_num) (by norm_num), max_self, max_self]
      exact Nat.ceil_one
    rw [hPeps, hUinf]
    intro k hk2; by_cases hk : k ≤ 1
    · refine ⟨?_, fun h ↦ by
        have hlt := (Problem.isProxyInfeasible_iff _).1 h |>.2
        rw [(muZeroAlg_res_bounds k).1 hk] at hlt; norm_num at hlt⟩
      rw [Problem.isEpsKKT_iff]; rintro ⟨u, y, -, z, hu_dom, hy, -, -, hgrad, -, -⟩
      have hu_mem : u ∈ Ici (1 : ℝ) := by simpa using hu_dom
      have hy' : y ∈ TauCeti.subdifferential (innerₗ ℝ)
          (TauCeti.erealIndicator (Ici (1 : ℝ))) u := by simpa using hy
      have hy_le : y ≤ 0 := by
        linarith [(mem_subdiff_ind_real_iff hu_mem).1 hy' (u + 1)
          (by change (1 : ℝ) ≤ u + 1; linarith [show (1 : ℝ) ≤ u from hu_mem])]
      simp only [muZeroAlg, hk, ↓reduceIte] at hgrad
      obtain ⟨hg, haF, haC⟩ := muZeroProb_derivs (-1) y z
      rw [hg, haF, haC, add_zero, Real.norm_eq_abs] at hgrad; linarith [(abs_le.1 hgrad).2]
    · obtain rfl : k = 2 := by omega
      refine ⟨?_, ?_⟩
      · rw [Problem.isEpsKKT_iff]; rintro ⟨u, -, -, -, hu_dom, -, -, -, -, hF, -⟩
        have hu_ge : (1 : ℝ) ≤ u := by simpa using hu_dom
        simp only [muZeroAlg, hk, ↓reduceIte, muZeroProb_F, Real.norm_eq_abs] at hF
        linarith [vRoot_sq_le 2, (abs_le.1 hF).1]
      · rw [Problem.isProxyInfeasible_iff, Problem.isProxyFeasibilityEpsKKT_iff]
        rintro ⟨⟨-, z, -, -, hprox_grad, -⟩, -⟩
        obtain ⟨-, haF, haC⟩ :=
          muZeroProb_derivs (muZeroAlg.x 2) (muZeroProb.F (muZeroAlg.x 2) - 1) z
        rw [muZeroAlg_u_eq_one, haF, haC, add_zero] at hprox_grad
        simp only [muZeroAlg, hk, ↓reduceIte, muZeroProb_F, Real.norm_eq_abs] at hprox_grad
        have hx_eq := (vRoot_spec 2).2
        rw [show 2 * vRoot 2 * (vRoot 2 ^ 2 - 1) = -(3 / 4 : ℝ) by
          norm_num at hx_eq; linarith] at hprox_grad
        norm_num at hprox_grad

end CounterexampleComplexityMuZero

/-! ### 4. Counterexample to `‖F(x_k) - u_k‖ ≤ ηbar` without `R.η k ≤ ηbar` -/

section CounterexampleLargeEta0

private def largeEtaAlg (N : ℕ) : bddProb.AlgEnvelopt where
  x k := if k ≤ N then -1 else 0
  μ _ := 1; yhat k := if k ≤ N then 0 else -1
  eps k := (1 / 2 : ℝ) ^ k
  μ_pos _ := zero_lt_one; eps_pos _ := (by positivity)
  subproblem_epsKKT k := by
    by_cases hk : k ≤ N
    · simp only [hk, ↓reduceIte]
      exact (subprob_bddProb_neg_one (by positivity)).2
    · simp only [hk, ↓reduceIte]
      exact (subprob_bddProb_zero zero_lt_one (by positivity)).2

private lemma largeEtaAlg_u_eq_zero (N k : ℕ) : (largeEtaAlg N).u k = 0 := by
  rw [Problem.AlgEnvelopt.u_def]; dsimp only [largeEtaAlg]
  by_cases hk : k ≤ N
  · simp only [hk, ↓reduceIte]; exact (subprob_bddProb_neg_one (le_rfl : (0 : ℝ) ≤ 0)).1
  · simp only [hk, ↓reduceIte]; exact (subprob_bddProb_zero zero_lt_one (le_rfl : (0 : ℝ) ≤ 0)).1

private lemma largeEtaAlg_res (N k : ℕ) :
    ‖bddProb.F ((largeEtaAlg N).x k) - (largeEtaAlg N).u k‖ = if k ≤ N then 1 else 0 := by
  rw [largeEtaAlg_u_eq_zero]; dsimp only [largeEtaAlg]
  split_ifs <;> norm_num

private def largeEtaRule (N : ℕ) : (largeEtaAlg N).ComplexityRule where
  η k := (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k
  η_pos _ := (by positivity)
  κμ := 1 / 2; κη := 1 / 2; κε := 1 / 2
  κμ_pos := (by norm_num); κμ_lt_one := (by norm_num)
  κη_pos := (by norm_num); κη_lt_one := (by norm_num)
  κε_pos := (by norm_num); κε_lt_one := (by norm_num)
  penalty_step k hk := by
    exfalso; rw [largeEtaAlg_res] at hk
    by_cases hkN : k ≤ N
    · simp only [hkN, ↓reduceIte] at hk
      have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkN
      have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity)
      rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow] at hmul
      linarith
    · simp only [hkN, ↓reduceIte] at hk
      linarith [show (0 : ℝ) < (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k by positivity]
  subproblem_step k _ :=
    ⟨rfl, by rw [pow_succ']; linarith, by dsimp [largeEtaAlg]; rw [pow_succ']⟩

/-- **Counterexample showing `‖F(x_k) - u_k‖ ≤ ηbar` alone cannot replace `R.η k ≤ ηbar`.**
For fixed problem data `(P, ε, εinf, ε0, ηbar, cf, cF, ρ0, κρ, κμ, κη, κε, μ0, μbar, Neps)` with
`ε ≤ ε0` and `A.eps 0 = ε0`, and for every `N : ℕ`, there exist `A : P.AlgEnvelopt` and
`R : A.ComplexityRule` with zero penalty updates (`A.μ k = μ0 ≥ μbar`) satisfying
`∀ k, ‖P.F (A.x k) - u_k‖ ≤ ηbar`, `∀ k, A.eps k ≤ ε0`,
`∀ k ≥ Neps, A.eps k ≤ min ε (εinf / 4)`, bounded derivatives, and multiplier-product decay, yet
`¬ P.IsEpsKKT ε (A.x k)` and `¬ P.IsProxyInfeasible ε εinf (A.u k) (A.x k)` for every `k ≤ N`
because `R.η 0 = 2 ^ N` is unbounded in `N`. -/
theorem exists_counterexample_complexity_large_eta0 :
    ∃ (P : Problem ℝ ℝ ℝ) (ε εinf ε0 ηbar cf cF ρ0 κρ κμ κη κε : ℝ) (μ0 μbar : ℝ≥0) (Neps : ℕ),
      0 < ε ∧ 0 < εinf ∧ εinf ≤ ε ∧ ε ≤ ε0 ∧ ε ≤ ηbar ∧
      0 < cf ∧ 0 < cF ∧ 0 < ρ0 ∧ 0 < κρ ∧ κρ < 1 ∧ 0 < μbar ∧
      ∀ N : ℕ, ∃ (A : P.AlgEnvelopt) (R : A.ComplexityRule),
        A.μ 0 = μ0 ∧ (∀ k, A.μ k = μ0) ∧ (∀ k, μbar ≤ A.μ k) ∧
        A.eps 0 = ε0 ∧ (∀ k, A.eps k ≤ ε0) ∧ (∀ k, Neps ≤ k → A.eps k ≤ min ε (εinf / 4)) ∧
        R.κμ = κμ ∧ R.κη = κη ∧ R.κε = κε ∧
        (∀ k, ‖P.F (A.x k) - A.u k‖ ≤ ηbar) ∧
        (∀ k, ‖P.gradF (A.x k)‖ ≤ cf) ∧ (∀ k, ‖P.adjF (A.x k)‖ ≤ cF) ∧
        (∀ k, (A.μ k : ℝ) * ‖A.yhat k‖ ≤ ρ0 * κρ ^ R.omega k) ∧
        ∀ k ≤ N, ¬ P.IsEpsKKT ε (A.x k) ∧ ¬ P.IsProxyInfeasible ε εinf (A.u k) (A.x k) := by
  refine ⟨bddProb, 1 / 2, 1 / 2, 1, 1, 1, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 1, 3,
    by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one, fun N ↦ ?_⟩
  refine ⟨largeEtaAlg N, largeEtaRule N, rfl, fun _ ↦ rfl, fun _ ↦ le_rfl,
    by simp [largeEtaAlg], ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp [largeEtaAlg]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro k hk3; dsimp [largeEtaAlg]
    rw [show min (1 / 2 : ℝ) ((1 / 2 : ℝ) / 4) = (1 / 2 : ℝ) ^ 3 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3
  · intro k; rw [largeEtaAlg_res]; split_ifs <;> norm_num
  · intro k; rw [(bddProb_derivs _ 0).1]; norm_num
  · intro k; exact opNorm_adjF_real_le bddProb
      (fun y ↦ by rw [(bddProb_derivs _ y).2, one_mul]) (by norm_num)
  · intro k
    have hω0 : (largeEtaRule N).omega k = 0 := by
      rw [Problem.AlgEnvelopt.ComplexityRule.omega_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _; rw [not_lt, largeEtaAlg_res]; dsimp [largeEtaRule]
      by_cases hi : i ≤ N
      · simp only [hi, ↓reduceIte]
        have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ i :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
        have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity)
        rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow] at hmul
        linarith
      · simp only [hi, ↓reduceIte]; positivity
    rw [hω0, pow_zero, mul_one]; dsimp [largeEtaAlg]; split_ifs <;> norm_num
  · intro k hkN
    have hx : (largeEtaAlg N).x k = -1 := by simp [largeEtaAlg, hkN]
    refine ⟨hx ▸ not_isEpsKKT_bddProb le_rfl (.inr rfl), ?_⟩
    rw [Problem.isProxyInfeasible_iff, Problem.isProxyFeasibilityEpsKKT_iff]
    rintro ⟨⟨_, z, -, -, hprox, -⟩, -⟩
    have haC : bddProb.adjC (-1) z = 0 := by
      simpa using adjC_real_eq bddProb (hasDerivAt_const (-1) (0 : ℝ)) z
    rw [largeEtaAlg_u_eq_zero, hx, (bddProb_derivs (-1) _).2, haC, add_zero, bddProb_F, sub_zero,
      Real.norm_eq_abs] at hprox
    norm_num at hprox

end CounterexampleLargeEta0

/-! ### 5. Counterexample to nonconvex `g` in the composite-sum proximal problem (`§5.4`) -/

section CounterexampleNonconvexProxSum

/-- **Counterexample showing that proper lower semicontinuous `g` with nonempty proximal map need
not have a convex epigraph.**
The two-point indicator `g = TauCeti.erealIndicator {-1, 1}` on `ℝ` is proper, lower semicontinuous,
and admits a nonempty set of global proximal minimizers for every `u : ℝ` and `λ > 0`, yet its real
epigraph `{p : ℝ × ℝ | g p.1 ≤ p.2}` is not convex, so casting the composite-sum proximal problem
into the constrained convex composite framework requires `g` to be convex. -/
theorem exists_counterexample_compositeProx_nonconvex_g :
    ∃ g : ℝ → EReal,
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
      (∀ (lam : ℝ) (_ : 0 < lam) (u : ℝ),
        ∃ p : ℝ, IsMinOn (fun x : ℝ ↦ (((2 * lam)⁻¹ * ‖x - u‖ ^ 2 : ℝ) : EReal) + g x) univ p) ∧
      ¬ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := by
  let S : Set ℝ := {-1, 1}
  have hSne : S.Nonempty := ⟨-1, by simp [S]⟩
  have hScl : IsClosed S := isClosed_singleton.union isClosed_singleton
  refine ⟨TauCeti.erealIndicator S, TauCeti.isProper_erealIndicator_iff.2 hSne,
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hScl, fun lam _ u ↦ ?_, ?_⟩
  · by_cases hle : ((2 * lam)⁻¹ * ‖(-1 : ℝ) - u‖ ^ 2 : ℝ) ≤ (2 * lam)⁻¹ * ‖(1 : ℝ) - u‖ ^ 2
    · refine ⟨-1, isMinOn_univ_iff.2 fun x ↦ ?_⟩
      rw [TauCeti.erealIndicator_of_mem (by simp [S] : (-1 : ℝ) ∈ S), add_zero]
      by_cases hx : x ∈ S
      · rw [TauCeti.erealIndicator_of_mem hx, add_zero, EReal.coe_le_coe_iff]
        rcases hx with rfl | rfl
        · exact le_rfl
        · exact hle
      · rw [TauCeti.erealIndicator_of_notMem hx, EReal.coe_add_top]; exact le_top
    · refine ⟨1, isMinOn_univ_iff.2 fun x ↦ ?_⟩
      rw [TauCeti.erealIndicator_of_mem (by simp [S] : (1 : ℝ) ∈ S), add_zero]
      by_cases hx : x ∈ S
      · rw [TauCeti.erealIndicator_of_mem hx, add_zero, EReal.coe_le_coe_iff]
        rcases hx with rfl | rfl
        · exact le_of_not_ge hle
        · exact le_rfl
      · rw [TauCeti.erealIndicator_of_notMem hx, EReal.coe_add_top]; exact le_top
  · intro hconv
    have hm1 : ((-1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | TauCeti.erealIndicator S p.1 ≤ p.2} := by
      simp [S]
    have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | TauCeti.erealIndicator S p.1 ≤ p.2} := by
      simp [S]
    have hmid := hconv hm1 hp1 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hpt :
        (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) = (0, 0) := by
      ext <;> norm_num
    rw [hpt] at hmid
    have h0_not : (0 : ℝ) ∉ S := by simp [S]
    simp [TauCeti.erealIndicator_of_notMem h0_not] at hmid

end CounterexampleNonconvexProxSum

end Papers.arxiv_2609_29521
end
end

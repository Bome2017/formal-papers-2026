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

public import Papers.arxiv_2609_29521.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Local Minimizers Imply Asymptotic KKT Stationarity

Formalization of the sequential optimality condition (De Marchi 2023, Proposition 2.5) for
*Envelopt: Constrained Convex Composite Optimization* (`arXiv:2609.29521`, §2): every feasible
local minimizer of the constrained convex composite problem is asymptotically KKT (`AKKT`)
stationary without requiring any constraint qualification.

## Main declarations

* `Papers.arxiv_2609_29521.Problem.isAsymptoticKKT_of_isLocalMin`: every feasible local
  minimizer of `P.compositeObj` satisfies `P.IsAsymptoticKKT`.
* `Papers.arxiv_2609_29521.Problem.isAsymptoticKKT_of_isLocalMinOn`: equivalent statement
  expressed with `IsLocalMinOn` on `{x | P.IsFeasible x}`.

## Source correspondence

* `envelopt.tex`: Proposition 2.5 (lines 319–321).

## Formalization Notes

None.
-/

open Filter Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

public section

noncomputable section

namespace Papers.arxiv_2609_29521

section LocalMinAKKT

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **Local minimizers are asymptotically stationary.**
Every feasible local minimizer `xbar` of `P.compositeObj` satisfies `P.IsAsymptoticKKT xbar`,
without any constraint qualification. -/
theorem Problem.isAsymptoticKKT_of_isLocalMin (P : Problem X Y Z) {xbar : X}
    (hmin : IsLocalMin P.compositeObj xbar) (hfeas : P.IsFeasible xbar) :
    P.IsAsymptoticKKT xbar := by
  obtain ⟨hfeas_h, hfeas_c⟩ := P.isFeasible_iff.1 hfeas
  change ∀ᶠ x in 𝓝 xbar, P.compositeObj xbar ≤ P.compositeObj x at hmin
  rw [Metric.eventually_nhds_iff] at hmin
  obtain ⟨r₀, hr₀, hball_min⟩ := hmin
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hsub : closedBall xbar r ⊆ ball xbar r₀ := fun x hx ↦
    lt_of_le_of_lt (mem_closedBall.1 hx) (by dsimp only [r]; linarith)
  have hmin_closed : ∀ x ∈ closedBall xbar r, P.compositeObj xbar ≤ P.compositeObj x :=
    fun x hx ↦ hball_min (hsub hx)
  -- Affine minorant `⟨v₀, y⟩ + c₀ ≤ h y` for `h`
  have ht_lt : (((P.h (P.F xbar)).toReal - 1 : ℝ) : EReal) < P.h (P.F xbar) :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq
      (EReal.coe_toReal hfeas_h (P.isProper_h.ne_bot _))
  obtain ⟨ℓ₀, c₀, hℓ₀, -⟩ :=
    TauCeti.exists_affine_le_of_lt P.convex_h P.lsc_h P.isProper_h.ne_bot ht_lt
  set v₀ : Y := (InnerProductSpace.toDual ℝ Y).symm ℓ₀
  have hv₀_le (y : Y) : ((⟪v₀, y⟫ + c₀ : ℝ) : EReal) ≤ P.h y := by
    simpa only [v₀, InnerProductSpace.toDual_symm_apply] using hℓ₀ y
  -- Compact ball `closedBall xbar r` bounds on `f` and `F`
  have hK : IsCompact (closedBall xbar r) := isCompact_closedBall xbar r
  have hK_ne : (closedBall xbar r).Nonempty := ⟨xbar, mem_closedBall_self hr.le⟩
  obtain ⟨xfmin, -, hxfmin⟩ :=
    hK.exists_isMinOn hK_ne P.contDiff_f.continuous.continuousOn
  obtain ⟨xFmax, -, hxFmax⟩ :=
    hK.exists_isMaxOn hK_ne (continuous_norm.comp P.contDiff_F.continuous).continuousOn
  set m_f : ℝ := P.f xfmin
  set M_F : ℝ := ‖P.F xFmax‖
  have hf_lb : ∀ x ∈ closedBall xbar r, m_f ≤ P.f x := fun x hx ↦ hxfmin hx
  have hF_ub : ∀ x ∈ closedBall xbar r, ‖P.F x‖ ≤ M_F := fun x hx ↦ hxFmax hx
  -- Penalty parameters `τ k = 1 / (k + 1)` and smooth penalized objectives `M k`
  let τ : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hτ_pos (k : ℕ) : 0 < τ k := by change (0 : ℝ) < 1 / ((k : ℝ) + 1); positivity
  have hτ_coe (k : ℕ) : (τ k : ℝ) = 1 / ((k : ℝ) + 1) := rfl
  let M : ℕ → X → ℝ := fun k x ↦
    P.f x + (1 / 2 : ℝ) * ‖x - xbar‖ ^ 2 +
      TauCeti.moreauEnvelope P.h (τ k) (P.F x) +
      ((k : ℝ) + 1) * VariationalAnalysis.halfInfDistSq P.C (P.c x)
  have hM_grad (k : ℕ) (x : X) :
      HasGradientAt (M k)
        (P.gradF x + (x - xbar) +
          P.adjF x (((τ k : ℝ)⁻¹) • (P.F x - TauCeti.proximalMap P.h (τ k) (P.F x))) +
          P.adjC x (((k : ℝ) + 1) •
            (P.c x - Metric.nearestPointProj P.C (P.c x)))) x := by
    have hg1 := P.hasGradientAt_f x
    have hg2 : HasGradientAt (fun z : X ↦ (1 / 2 : ℝ) * ‖z - xbar‖ ^ 2) (x - xbar) x := by
      have h0 : HasFDerivAt (fun z : X ↦ z - xbar) (ContinuousLinearMap.id ℝ X) x :=
        (hasFDerivAt_id x).sub_const xbar
      have h1 := ((hasStrictFDerivAt_norm_sq (x - xbar)).hasFDerivAt.const_mul
        (1 / 2 : ℝ)).comp x h0
      rw [hasGradientAt_iff_hasFDerivAt]
      have heq : ((1 / 2 : ℝ) • (2 : ℕ) • innerSL ℝ (x - xbar)).comp
          (ContinuousLinearMap.id ℝ X) = InnerProductSpace.toDual ℝ X (x - xbar) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
          nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply,
          InnerProductSpace.toDual_apply_apply]
        ring
      exact heq ▸ h1
    have hg3 : HasGradientAt (fun z ↦ TauCeti.moreauEnvelope P.h (τ k) (P.F z))
        (P.adjF x (((τ k : ℝ)⁻¹) • (P.F x - TauCeti.proximalMap P.h (τ k) (P.F x)))) x :=
      P.hasGradientAt_comp_F
        (TauCeti.hasGradientAt_moreauEnvelope P.isProper_h P.convex_h P.lsc_h (hτ_pos k) (P.F x))
    have hg4 :
        HasGradientAt (fun z ↦ ((k : ℝ) + 1) * VariationalAnalysis.halfInfDistSq P.C (P.c z))
          (P.adjC x (((k : ℝ) + 1) • (P.c x - Metric.nearestPointProj P.C (P.c x)))) x := by
      have hc := P.hasGradientAt_comp_c
        (VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex P.nonempty_C
          P.isClosed_C P.convex_C (P.c x))
      rw [hasGradientAt_iff_hasFDerivAt] at hc ⊢
      have heq : ((k : ℝ) + 1) • InnerProductSpace.toDual ℝ X
          (P.adjC x (P.c x - Metric.nearestPointProj P.C (P.c x))) =
          InnerProductSpace.toDual ℝ X
            (P.adjC x (((k : ℝ) + 1) • (P.c x - Metric.nearestPointProj P.C (P.c x)))) := by
        ext v
        simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, map_smul]
      exact heq ▸ hc.const_mul ((k : ℝ) + 1)
    rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 hg3 hg4 ⊢
    have heq :
        ((InnerProductSpace.toDual ℝ X (P.gradF x) +
          InnerProductSpace.toDual ℝ X (x - xbar)) +
          InnerProductSpace.toDual ℝ X
            (P.adjF x (((τ k : ℝ)⁻¹) • (P.F x - TauCeti.proximalMap P.h (τ k) (P.F x))))) +
          InnerProductSpace.toDual ℝ X
            (P.adjC x (((k : ℝ) + 1) • (P.c x - Metric.nearestPointProj P.C (P.c x)))) =
        InnerProductSpace.toDual ℝ X
          (P.gradF x + (x - xbar) +
            P.adjF x (((τ k : ℝ)⁻¹) • (P.F x - TauCeti.proximalMap P.h (τ k) (P.F x))) +
            P.adjC x (((k : ℝ) + 1) • (P.c x - Metric.nearestPointProj P.C (P.c x)))) := by
      ext v
      simp only [add_apply, map_add]
    exact heq ▸ ((hg1.add hg2).add hg3).add hg4
  have hM_cont (k : ℕ) : Continuous (M k) :=
    continuous_iff_continuousAt.2 fun x ↦ (hM_grad k x).continuousAt
  -- Choose `xk k ∈ closedBall xbar r` minimizing `M k` on `closedBall xbar r`
  have hex (k : ℕ) : ∃ x ∈ closedBall xbar r, IsMinOn (M k) (closedBall xbar r) x :=
    hK.exists_isMinOn hK_ne (hM_cont k).continuousOn
  choose xk hxk_mem hxk_min using hex
  let uk : ℕ → Y := fun k ↦ TauCeti.proximalMap P.h (τ k) (P.F (xk k))
  let yk : ℕ → Y := fun k ↦ (τ k : ℝ)⁻¹ • (P.F (xk k) - uk k)
  let wk : ℕ → Z := fun k ↦ Metric.nearestPointProj P.C (P.c (xk k))
  let zk : ℕ → Z := fun k ↦ ((k : ℝ) + 1) • (P.c (xk k) - wk k)
  -- Upper bound `M k (xk k) ≤ M k xbar ≤ f xbar + (h (F xbar)).toReal`
  set val_bar : ℝ := P.f xbar + (P.h (P.F xbar)).toReal
  have hM_xbar (k : ℕ) : M k xbar ≤ val_bar := by
    have henv := TauCeti.moreauEnvelope_le_toReal_add_div P.isProper_h P.convex_h P.lsc_h
      (hτ_pos k) (P.F xbar) hfeas_h
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] at henv
    have hdist : VariationalAnalysis.halfInfDistSq P.C (P.c xbar) = 0 :=
      VariationalAnalysis.halfInfDistSq_of_mem hfeas_c
    simp only [M, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, hdist]
    dsimp only [val_bar]; linarith
  have hM_le (k : ℕ) : M k (xk k) ≤ val_bar :=
    (hxk_min k (mem_closedBall_self hr.le)).trans (hM_xbar k)
  have huk_top (k : ℕ) : P.h (uk k) ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top P.isProper_h P.convex_h P.lsc_h (hτ_pos k) (P.F (xk k))
  have huk_lb (k : ℕ) : ⟪v₀, uk k⟫ + c₀ ≤ (P.h (uk k)).toReal := by
    have h := hv₀_le (uk k)
    rwa [← EReal.coe_toReal (huk_top k) (P.isProper_h.ne_bot _), EReal.coe_le_coe_iff] at h
  have hM_eq (k : ℕ) :
      M k (xk k) = P.f (xk k) + (1 / 2 : ℝ) * ‖xk k - xbar‖ ^ 2 +
        ((P.h (uk k)).toReal + (((k : ℝ) + 1) / 2) * ‖P.F (xk k) - uk k‖ ^ 2) +
        (((k : ℝ) + 1) / 2) * Metric.infDist (P.c (xk k)) P.C ^ 2 := by
    have henv := TauCeti.moreauEnvelope_eq_toReal_add_div P.isProper_h P.convex_h P.lsc_h
      (hτ_pos k) (P.F (xk k))
    change P.f (xk k) + (1 / 2 : ℝ) * ‖xk k - xbar‖ ^ 2 +
        TauCeti.moreauEnvelope P.h (τ k) (P.F (xk k)) +
        ((k : ℝ) + 1) * VariationalAnalysis.halfInfDistSq P.C (P.c (xk k)) = _
    rw [VariationalAnalysis.halfInfDistSq_def]
    dsimp only [uk] at henv ⊢
    rw [henv, hτ_coe k]
    have hdiv : ‖P.F (xk k) - TauCeti.proximalMap P.h (τ k) (P.F (xk k))‖ ^ 2 /
          (2 * (1 / ((k : ℝ) + 1))) =
        (((k : ℝ) + 1) / 2) *
          ‖P.F (xk k) - TauCeti.proximalMap P.h (τ k) (P.F (xk k))‖ ^ 2 := by
      field_simp
    rw [hdiv]
    ring
  -- Show `F(xk) - uk → 0` and `c(xk) - wk → 0` using the affine minorant `⟪v₀, ·⟫ + c₀`
  have hsq_sum_bd : ∃ B : ℝ, ∀ k : ℕ,
      ((k : ℝ) + 1) / 4 * ‖P.F (xk k) - uk k‖ ^ 2 +
        ((k : ℝ) + 1) / 2 * Metric.infDist (P.c (xk k)) P.C ^ 2 ≤ B := by
    refine ⟨val_bar - m_f - c₀ + ‖v₀‖ * M_F + ‖v₀‖ ^ 2, fun k ↦ ?_⟩
    have hm := hM_le k
    rw [hM_eq k] at hm
    have hf_k : m_f ≤ P.f (xk k) := hf_lb (xk k) (hxk_mem k)
    have hF_k : ‖P.F (xk k)‖ ≤ M_F := hF_ub (xk k) (hxk_mem k)
    have hinner_bd : -‖v₀‖ * M_F - ‖v₀‖ * ‖P.F (xk k) - uk k‖ ≤ ⟪v₀, uk k⟫ := by
      have htri : ‖uk k‖ ≤ ‖P.F (xk k)‖ + ‖P.F (xk k) - uk k‖ := by
        calc ‖uk k‖ = ‖P.F (xk k) - (P.F (xk k) - uk k)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖P.F (xk k)‖ + ‖P.F (xk k) - uk k‖ := norm_sub_le _ _
      have hcs : |⟪v₀, uk k⟫| ≤ ‖v₀‖ * ‖uk k‖ := by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v₀ (uk k)
      have h1 : ‖v₀‖ * ‖uk k‖ ≤ ‖v₀‖ * M_F + ‖v₀‖ * ‖P.F (xk k) - uk k‖ := by
        nlinarith [norm_nonneg v₀]
      linarith [neg_abs_le ⟪v₀, uk k⟫]
    have hyoung : ‖v₀‖ * ‖P.F (xk k) - uk k‖ ≤
        ((k : ℝ) + 1) / 4 * ‖P.F (xk k) - uk k‖ ^ 2 + ‖v₀‖ ^ 2 / ((k : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsq :
          0 ≤ ((k : ℝ) + 1) / 4 * (‖P.F (xk k) - uk k‖ - 2 * ‖v₀‖ / ((k : ℝ) + 1)) ^ 2 := by
        positivity
      have hid : ((k : ℝ) + 1) / 4 * (‖P.F (xk k) - uk k‖ - 2 * ‖v₀‖ / ((k : ℝ) + 1)) ^ 2 =
          ((k : ℝ) + 1) / 4 * ‖P.F (xk k) - uk k‖ ^ 2 - ‖v₀‖ * ‖P.F (xk k) - uk k‖ +
            ‖v₀‖ ^ 2 / ((k : ℝ) + 1) := by
        field_simp; ring
      linarith
    have hinv_le : ‖v₀‖ ^ 2 / ((k : ℝ) + 1) ≤ ‖v₀‖ ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have huk_r := huk_lb k
    have hnorm_sq_nn : 0 ≤ (1 / 2 : ℝ) * ‖xk k - xbar‖ ^ 2 := by positivity
    linarith
  obtain ⟨B, hB⟩ := hsq_sum_bd
  have hk_add_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hF_diff_zero : Tendsto (fun k ↦ P.F (xk k) - uk k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq0 : Tendsto (fun k ↦ ‖P.F (xk k) - uk k‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((tendsto_const_nhds (x := max B 0 * 4)).div_atTop hk_add_top)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h2 : 0 ≤ ((k : ℝ) + 1) / 2 * Metric.infDist (P.c (xk k)) P.C ^ 2 := by positivity
      have h1 : ((k : ℝ) + 1) / 4 * ‖P.F (xk k) - uk k‖ ^ 2 ≤ max B 0 := by
        have hB' := hB k
        have hlt := le_max_left B 0
        linarith
      rw [le_div_iff₀ hk_pos]; linarith
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0
  have hdist_zero : Tendsto (fun k ↦ Metric.infDist (P.c (xk k)) P.C) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k ↦ Metric.infDist (P.c (xk k)) P.C ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((tendsto_const_nhds (x := max B 0 * 2)).div_atTop hk_add_top)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : 0 ≤ ((k : ℝ) + 1) / 4 * ‖P.F (xk k) - uk k‖ ^ 2 := by positivity
      have h2 : ((k : ℝ) + 1) / 2 * Metric.infDist (P.c (xk k)) P.C ^ 2 ≤ max B 0 := by
        have hB' := hB k
        have hlt := le_max_left B 0
        linarith
      rw [le_div_iff₀ hk_pos]; linarith
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq Metric.infDist_nonneg] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0
  have hunp : ∀ z : Z, z ∈ Metric.unpSet P.C := fun z ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex P.nonempty_C P.isClosed_C P.convex_C]; trivial
  have hwk_mem (k : ℕ) : wk k ∈ P.C :=
    Metric.nearestPointProj_mem_of_mem_unpSet (hunp (P.c (xk k)))
  have hwk_dist (k : ℕ) : ‖P.c (xk k) - wk k‖ = Metric.infDist (P.c (xk k)) P.C := by
    rw [← dist_eq_norm]; exact Metric.dist_nearestPointProj_of_mem_unpSet (hunp (P.c (xk k)))
  have hc_diff_zero : Tendsto (fun k ↦ P.c (xk k) - wk k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hwk_dist] using hdist_zero
  -- Prove `xk → xbar` via compactness of `closedBall xbar r` by contradiction
  have hxk_tendsto : Tendsto xk atTop (𝓝 xbar) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ k in atTop, ε ≤ dist (xk k) xbar :=
      Filter.frequently_atTop.2 hfreq
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := Filter.extraction_of_frequently_atTop hfreq'
    obtain ⟨xstar, hxstar_mem, ψ, hψ_mono, hψ_lim⟩ :=
      hK.tendsto_subseq fun j ↦ hxk_mem (φ j)
    have hφψ : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have hF_lim : Tendsto (fun j ↦ P.F (xk ((φ ∘ ψ) j))) atTop (𝓝 (P.F xstar)) :=
      (P.contDiff_F.continuous.tendsto xstar).comp hψ_lim
    have hu_lim : Tendsto (fun j ↦ uk ((φ ∘ ψ) j)) atTop (𝓝 (P.F xstar)) := by
      simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
        hF_lim.sub (hF_diff_zero.comp hφψ.tendsto_atTop)
    have hc_lim : Tendsto (fun j ↦ P.c (xk ((φ ∘ ψ) j))) atTop (𝓝 (P.c xstar)) :=
      (P.contDiff_c.continuous.tendsto xstar).comp hψ_lim
    have hw_lim : Tendsto (fun j ↦ wk ((φ ∘ ψ) j)) atTop (𝓝 (P.c xstar)) := by
      simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using
        hc_lim.sub (hc_diff_zero.comp hφψ.tendsto_atTop)
    have hxstar_C : P.c xstar ∈ P.C := P.isClosed_C.mem_of_tendsto hw_lim
      (Eventually.of_forall fun j ↦ hwk_mem ((φ ∘ ψ) j))
    have hh_liminf : P.h (P.F xstar) ≤ liminf (fun j ↦ P.h (uk ((φ ∘ ψ) j))) atTop :=
      (P.lsc_h.le_liminf (P.F xstar)).trans (hu_lim.liminf_le_liminf_comp (u := P.h))
    have hcmp_le (j : ℕ) :
        ((P.f (xk ((φ ∘ ψ) j)) + (1 / 2 : ℝ) * ‖xk ((φ ∘ ψ) j) - xbar‖ ^ 2 : ℝ) : EReal) +
            P.h (uk ((φ ∘ ψ) j)) ≤
          (val_bar : EReal) := by
      have hm := hM_le ((φ ∘ ψ) j)
      rw [hM_eq ((φ ∘ ψ) j)] at hm
      have hpen1 : 0 ≤ ((((φ ∘ ψ) j : ℝ) + 1) / 2) *
          ‖P.F (xk ((φ ∘ ψ) j)) - uk ((φ ∘ ψ) j)‖ ^ 2 := by positivity
      have hpen2 : 0 ≤ ((((φ ∘ ψ) j : ℝ) + 1) / 2) *
          Metric.infDist (P.c (xk ((φ ∘ ψ) j))) P.C ^ 2 := by
        positivity
      rw [← EReal.coe_toReal (huk_top ((φ ∘ ψ) j)) (P.isProper_h.ne_bot _), ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith
    have hf_lim : Tendsto (fun j ↦
        ((P.f (xk ((φ ∘ ψ) j)) + (1 / 2 : ℝ) * ‖xk ((φ ∘ ψ) j) - xbar‖ ^ 2 : ℝ) : EReal))
        atTop (𝓝 ((P.f xstar + (1 / 2 : ℝ) * ‖xstar - xbar‖ ^ 2 : ℝ) : EReal)) := by
      refine EReal.tendsto_coe.2 ?_
      have h1 := (P.contDiff_f.continuous.tendsto xstar).comp hψ_lim
      have h2 : Tendsto (fun j ↦ (1 / 2 : ℝ) * ‖xk ((φ ∘ ψ) j) - xbar‖ ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) * ‖xstar - xbar‖ ^ 2)) :=
        tendsto_const_nhds.mul (((hψ_lim.sub tendsto_const_nhds).norm).pow 2)
      exact h1.add h2
    have hsum_le :
        ((P.f xstar + (1 / 2 : ℝ) * ‖xstar - xbar‖ ^ 2 : ℝ) : EReal) + P.h (P.F xstar) ≤
          (val_bar : EReal) := by
      calc ((P.f xstar + (1 / 2 : ℝ) * ‖xstar - xbar‖ ^ 2 : ℝ) : EReal) + P.h (P.F xstar)
          ≤ liminf (fun j ↦ ((P.f (xk ((φ ∘ ψ) j)) +
              (1 / 2 : ℝ) * ‖xk ((φ ∘ ψ) j) - xbar‖ ^ 2 : ℝ) : EReal))
              atTop + liminf (fun j ↦ P.h (uk ((φ ∘ ψ) j))) atTop := by
            rw [hf_lim.liminf_eq]; exact add_le_add le_rfl hh_liminf
        _ ≤ liminf (fun j ↦ ((P.f (xk ((φ ∘ ψ) j)) +
              (1 / 2 : ℝ) * ‖xk ((φ ∘ ψ) j) - xbar‖ ^ 2 : ℝ) : EReal)
              + P.h (uk ((φ ∘ ψ) j))) atTop := EReal.le_liminf_add
        _ ≤ (val_bar : EReal) :=
            (liminf_le_liminf (Eventually.of_forall hcmp_le)).trans_eq (liminf_const _)
    have hxstar_h : P.h (P.F xstar) ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.coe_add_top] at hsum_le
      exact not_top_lt ((EReal.coe_lt_coe_iff.2 (lt_add_one val_bar)).trans_le' hsum_le)
    have hxstar_feas : P.IsFeasible xstar := P.isFeasible_iff.2 ⟨hxstar_h, hxstar_C⟩
    have hmin_at := hmin_closed xstar hxstar_mem
    rw [P.compositeObj_eq_coe_of_isFeasible hfeas,
      P.compositeObj_eq_coe_of_isFeasible hxstar_feas, EReal.coe_le_coe_iff] at hmin_at
    rw [← EReal.coe_toReal hxstar_h (P.isProper_h.ne_bot _), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hsum_le
    have hsq_zero : ‖xstar - xbar‖ ^ 2 ≤ 0 := by dsimp only [val_bar] at hsum_le; linarith
    have hnorm0 : ‖xstar - xbar‖ = 0 := by nlinarith [sq_nonneg ‖xstar - xbar‖]
    have hxstar_eq : xstar = xbar := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    rw [hxstar_eq] at hψ_lim
    have hdist_lim : Tendsto (fun j ↦ dist (xk (φ (ψ j))) xbar) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 hψ_lim
    have hlt := (hdist_lim.eventually (gt_mem_nhds hε)).exists
    obtain ⟨j, hj⟩ := hlt
    exact (hj.trans_le (hφ_dist (ψ j))).false
  -- For large `k`, `xk k ∈ ball xbar r`, so `xk k` is an unconstrained local min of `M k`
  have hev_grad_zero : ∀ᶠ k in atTop,
      P.gradF (xk k) + (xk k - xbar) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k) = 0 := by
    filter_upwards [hxk_tendsto.eventually (Metric.ball_mem_nhds xbar hr)] with k hk_ball
    have hloc : IsLocalMin (M k) (xk k) := by
      filter_upwards [Metric.ball_mem_nhds (xk k) (sub_pos.2 (Metric.mem_ball.1 hk_ball))]
        with z hz
      exact hxk_min k (Metric.mem_closedBall.2 (by
        have htri := dist_triangle z (xk k) xbar
        have h1 : dist z (xk k) < r - dist (xk k) xbar := Metric.mem_ball.1 hz
        linarith))
    have hfd : (InnerProductSpace.toDual ℝ X)
        (P.gradF (xk k) + (xk k - xbar) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k)) = 0 :=
      hloc.hasFDerivAt_eq_zero (hM_grad k (xk k)).hasFDerivAt
    exact (InnerProductSpace.toDual ℝ X).injective (by simpa only [map_zero] using hfd)
  have hgrad_zero :
      Tendsto (fun k ↦ P.gradF (xk k) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k))
        atTop (𝓝 0) := by
    have hdiff_zero : Tendsto (fun k ↦ -(xk k - xbar)) atTop (𝓝 0) := by
      simpa only [sub_self, neg_zero] using
        (hxk_tendsto.sub (tendsto_const_nhds (x := xbar))).neg
    refine hdiff_zero.congr' (hev_grad_zero.mono fun k hk ↦ ?_)
    have h1 :
        P.gradF (xk k) + (xk k - xbar) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k) = 0 := hk
    have h2 : (xk k - xbar) +
        (P.gradF (xk k) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k)) = 0 := by
      calc (xk k - xbar) + (P.gradF (xk k) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k))
          = P.gradF (xk k) + (xk k - xbar) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k) := by
              abel
        _ = 0 := h1
    exact (eq_neg_of_add_eq_zero_right h2).symm
  rw [Problem.isAsymptoticKKT_def]
  refine ⟨hfeas, xk, uk, yk, wk, zk, hxk_tendsto, huk_top, ?_, hwk_mem, ?_,
    hgrad_zero, hF_diff_zero, hc_diff_zero⟩
  · intro k
    exact TauCeti.smul_sub_proximalMap_mem_subdifferential P.isProper_h P.convex_h P.lsc_h
      (hτ_pos k) (P.F (xk k))
  · intro k
    exact VariationalAnalysis.smul_mem_convexNormalCone (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj P.nonempty_C P.isClosed_C
        P.convex_C (P.c (xk k)))

/-- Constrained `IsLocalMinOn` form of `Problem.isAsymptoticKKT_of_isLocalMin`:
if `xbar` is feasible and minimizes `(P.f x : EReal) + P.h (P.F x)` locally over
`{x | P.IsFeasible x}`, then `xbar` is asymptotically stationary for `P`. -/
theorem Problem.isAsymptoticKKT_of_isLocalMinOn (P : Problem X Y Z) {xbar : X}
    (hmin : IsLocalMinOn (fun x ↦ (P.f x : EReal) + P.h (P.F x)) {x | P.IsFeasible x} xbar)
    (hfeas : P.IsFeasible xbar) : P.IsAsymptoticKKT xbar := by
  refine P.isAsymptoticKKT_of_isLocalMin ?_ hfeas
  change ∀ᶠ x in 𝓝[{x | P.IsFeasible x}] xbar,
    (P.f xbar : EReal) + P.h (P.F xbar) ≤ (P.f x : EReal) + P.h (P.F x) at hmin
  rw [eventually_nhdsWithin_iff] at hmin
  refine hmin.mono fun x hx ↦ ?_
  by_cases hfx : P.IsFeasible x
  · rw [P.compositeObj_eq_coe_of_isFeasible hfeas, P.compositeObj_eq_coe_of_isFeasible hfx]
    have h1 := hx hfx
    obtain ⟨hfeas_h, _⟩ := P.isFeasible_iff.1 hfeas
    obtain ⟨hfx_h, _⟩ := P.isFeasible_iff.1 hfx
    rwa [← EReal.coe_toReal hfeas_h (P.isProper_h.ne_bot _),
      ← EReal.coe_toReal hfx_h (P.isProper_h.ne_bot _), ← EReal.coe_add, ← EReal.coe_add] at h1
  · rw [P.compositeObj_eq_top_of_not_isFeasible hfx]
    exact le_top

end LocalMinAKKT

end Papers.arxiv_2609_29521

end

end

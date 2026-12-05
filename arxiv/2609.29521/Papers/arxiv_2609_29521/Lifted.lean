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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2609_29521.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lifted Reformulation and AKKT Equivalence

The lifted optimization problem (`eq:lifted-problem`) in `(x, u) ∈ WithLp 2 (X × Y)` and its
exact equivalence of asymptotic KKT stationarity (`Lemma 3.1` of De Marchi 2023) for
*Envelopt: Constrained Convex Composite Optimization* (`arXiv:2609.29521`, §3).

## Main declarations

* `Papers.arxiv_2609_29521.Problem.lifted`: lifted problem in `(x, u) ∈ WithLp 2 (X × Y)`
  with hard constraint `(F x - u, c x) ∈ {0} × C`.
* `Papers.arxiv_2609_29521.Problem.isAsymptoticKKT_iff_lifted`: AKKT equivalence between
  `P` at `xbar` and `P.lifted` at `(xbar, P.F xbar)`.

## Source correspondence

* `envelopt.tex`: `\eqref{eq:lifted-problem}`,
  Lemma 3.1 (lines 351–353).

## Formalization Notes

None.
-/

open Filter Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

public section

noncomputable section

namespace Papers.arxiv_2609_29521

section LiftedProblem

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

private local instance instFiniteDimensionalWithLpTwo (A B : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] :
    FiniteDimensional ℝ (WithLp 2 (A × B)) :=
  (WithLp.linearEquiv 2 ℝ (A × B)).symm.finiteDimensional

/-- Lifts `(f, h, F, c, C)` to `(WithLp 2 (X × Y), Y, WithLp 2 (Y × Z))` representing
the lifted reformulation `min_{x, u} f(x) + h(u) s.t. (F(x) - u, c(x)) ∈ {0} × C`. -/
def Problem.lifted (P : Problem X Y Z) :
    Problem (WithLp 2 (X × Y)) Y (WithLp 2 (Y × Z)) where
  f p := P.f p.fst
  F p := p.snd
  c p := WithLp.toLp 2 (P.F p.fst - p.snd, P.c p.fst)
  h := P.h
  C := {q : WithLp 2 (Y × Z) | q.fst = 0 ∧ q.snd ∈ P.C}
  contDiff_f := P.contDiff_f.comp (WithLp.fstL 2 ℝ X Y).contDiff
  contDiff_F := (WithLp.sndL 2 ℝ X Y).contDiff
  contDiff_c := by
    have hc1 : ContDiff ℝ 1 (fun p : WithLp 2 (X × Y) ↦ P.F p.fst - p.snd) :=
      (P.contDiff_F.comp (WithLp.fstL 2 ℝ X Y).contDiff).sub (WithLp.sndL 2 ℝ X Y).contDiff
    have hc2 : ContDiff ℝ 1 (fun p : WithLp 2 (X × Y) ↦ P.c p.fst) :=
      P.contDiff_c.comp (WithLp.fstL 2 ℝ X Y).contDiff
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.contDiff.comp (hc1.prodMk hc2)
  isProper_h := P.isProper_h
  lsc_h := P.lsc_h
  convex_h := P.convex_h
  nonempty_C :=
    let ⟨z₀, hz₀⟩ := P.nonempty_C
    ⟨WithLp.toLp 2 (0, z₀), rfl, hz₀⟩
  isClosed_C := by
    have h1 : IsClosed ({q : WithLp 2 (Y × Z) | q.fst = 0}) :=
      isClosed_eq (WithLp.continuous_fst 2 Y Z) continuous_const
    have h2 : IsClosed ({q : WithLp 2 (Y × Z) | q.snd ∈ P.C}) :=
      P.isClosed_C.preimage (WithLp.continuous_snd 2 Y Z)
    exact h1.inter h2
  convex_C := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    rcases hq₁ with ⟨hq₁1, hq₁2⟩
    rcases hq₂ with ⟨hq₂1, hq₂2⟩
    refine ⟨?_, ?_⟩
    · simp [WithLp.add_fst, WithLp.smul_fst, hq₁1, hq₂1]
    · simp only [WithLp.add_snd, WithLp.smul_snd]
      exact P.convex_C hq₁2 hq₂2 ha hb hab

/-- Exact derivative formulas for `P.lifted`. -/
private lemma lifted_gradF (P : Problem X Y Z) (p : WithLp 2 (X × Y)) :
    P.lifted.gradF p = WithLp.toLp 2 (P.gradF p.fst, 0) := by
  have hfg : HasGradientAt P.lifted.f (WithLp.toLp 2 (P.gradF p.fst, 0)) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := (P.hasGradientAt_f p.fst).hasFDerivAt.comp p (WithLp.fstL 2 ℝ X Y).hasFDerivAt
    have heq : (InnerProductSpace.toDual ℝ X (P.gradF p.fst)).comp (WithLp.fstL 2 ℝ X Y) =
        InnerProductSpace.toDual ℝ (WithLp 2 (X × Y)) (WithLp.toLp 2 (P.gradF p.fst, 0)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        WithLp.fstL_apply, WithLp.prod_inner_apply, inner_zero_left, add_zero]
      rfl
    exact heq ▸ hd
  rw [Problem.gradF_def]
  exact hfg.gradient

private lemma lifted_adjF (P : Problem X Y Z) (p : WithLp 2 (X × Y)) (y : Y) :
    P.lifted.adjF p y = WithLp.toLp 2 (0, y) := by
  apply ext_inner_right ℝ
  intro v
  rw [P.lifted.inner_adjF_left]
  have hdf : fderiv ℝ P.lifted.F p = WithLp.sndL 2 ℝ X Y :=
    (WithLp.sndL 2 ℝ X Y).hasFDerivAt.fderiv
  rw [hdf]
  simp [WithLp.prod_inner_apply]

private lemma lifted_adjC (P : Problem X Y Z) (p : WithLp 2 (X × Y)) (q : WithLp 2 (Y × Z)) :
    P.lifted.adjC p q = WithLp.toLp 2 (P.adjF p.fst q.fst + P.adjC p.fst q.snd, -q.fst) := by
  apply ext_inner_right ℝ
  intro v
  rw [P.lifted.inner_adjC_left]
  have hdc : HasFDerivAt P.lifted.c
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.toContinuousLinearMap.comp
        (((fderiv ℝ P.F p.fst).comp (WithLp.fstL 2 ℝ X Y) - WithLp.sndL 2 ℝ X Y).prod
          ((fderiv ℝ P.c p.fst).comp (WithLp.fstL 2 ℝ X Y)))) p := by
    have h1 : HasFDerivAt (fun r : WithLp 2 (X × Y) ↦ P.F r.fst - r.snd)
        ((fderiv ℝ P.F p.fst).comp (WithLp.fstL 2 ℝ X Y) - WithLp.sndL 2 ℝ X Y) p :=
      ((P.contDiff_F.differentiable one_ne_zero p.fst).hasFDerivAt.comp p
        (WithLp.fstL 2 ℝ X Y).hasFDerivAt).sub (WithLp.sndL 2 ℝ X Y).hasFDerivAt
    have h2 : HasFDerivAt (fun r : WithLp 2 (X × Y) ↦ P.c r.fst)
        ((fderiv ℝ P.c p.fst).comp (WithLp.fstL 2 ℝ X Y)) p :=
      (P.contDiff_c.differentiable one_ne_zero p.fst).hasFDerivAt.comp p
        (WithLp.fstL 2 ℝ X Y).hasFDerivAt
    exact
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Y Z).symm.toContinuousLinearMap.hasFDerivAt).comp
        p (h1.prodMk h2)
  rw [hdc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    sub_apply, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.prod_inner_apply]
  change ⟪q.fst, fderiv ℝ P.F p.fst v.fst - v.snd⟫ + ⟪q.snd, fderiv ℝ P.c p.fst v.fst⟫ =
      ⟪P.adjF p.fst q.fst + P.adjC p.fst q.snd, v.fst⟫ + ⟪-q.fst, v.snd⟫
  rw [inner_sub_right, inner_neg_left, inner_add_left, P.inner_adjF_left, P.inner_adjC_left]
  ring

/-- Helper lemma: normal cone to `P.lifted.C` at `(w1, w2)` splits cleanly into `Y × N_C(w2)`. -/
private lemma mem_lifted_normalCone_iff (P : Problem X Y Z) {w q : WithLp 2 (Y × Z)}
    (hw1 : w.fst = 0) :
    q ∈ VariationalAnalysis.convexNormalCone P.lifted.C w ↔
      q.snd ∈ VariationalAnalysis.convexNormalCone P.C w.snd := by
  have heq : P.lifted.C = {z : WithLp 2 (Y × Z) | z.fst ∈ ({(0 : Y)} : Set Y) ∧ z.snd ∈ P.C} := by
    ext z; rfl
  rw [heq, VariationalAnalysis.convexNormalCone_prodLp]
  have h0 : q.fst ∈ VariationalAnalysis.convexNormalCone ({(0 : Y)} : Set Y) w.fst := by
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨hw1, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff.1 hy, hw1, sub_self, inner_zero_right]
  exact and_iff_right h0

/-- **Lifted AKKT equivalence.**
A feasible point `xbar` of `P` is asymptotically stationary for `P` if and only if
`(xbar, P.F xbar)` is asymptotically stationary for `P.lifted`. -/
theorem Problem.isAsymptoticKKT_iff_lifted (P : Problem X Y Z) {xbar : X}
    (hfeas : P.IsFeasible xbar) :
    P.IsAsymptoticKKT xbar ↔ P.lifted.IsAsymptoticKKT (WithLp.toLp 2 (xbar, P.F xbar)) := by
  obtain ⟨hfeas_h, hfeas_c⟩ := P.isFeasible_iff.1 hfeas
  have hfeas_lift : P.lifted.IsFeasible (WithLp.toLp 2 (xbar, P.F xbar)) :=
    P.lifted.isFeasible_iff.2 ⟨hfeas_h, ⟨sub_self (P.F xbar), hfeas_c⟩⟩
  rw [Problem.isAsymptoticKKT_def, Problem.isAsymptoticKKT_def]
  constructor
  · rintro ⟨-, xk, uk, yk, wk, zk, hxk, huk_top, hyk_sub, hwk_mem, hzk_norm, hgrad_lim, hF_lim,
      hc_lim⟩
    refine ⟨hfeas_lift, fun k ↦ WithLp.toLp 2 (xk k, uk k), uk, yk,
      fun k ↦ WithLp.toLp 2 (0, wk k), fun k ↦ WithLp.toLp 2 (yk k, zk k), ?_, huk_top, hyk_sub,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hF_xk : Tendsto (fun k ↦ P.F (xk k)) atTop (𝓝 (P.F xbar)) :=
        (P.contDiff_F.continuous.tendsto xbar).comp hxk
      have hu_lim : Tendsto uk atTop (𝓝 (P.F xbar)) := by
        have hs := hF_xk.sub hF_lim
        rw [sub_zero] at hs
        refine hs.congr fun k ↦ ?_
        abel
      exact (WithLp.prod_continuous_toLp (p := 2) (α := X) (β := Y)).continuousAt.tendsto.comp
        (hxk.prodMk_nhds hu_lim)
    · intro k; exact ⟨rfl, hwk_mem k⟩
    · intro k
      exact (mem_lifted_normalCone_iff P rfl).2 (hzk_norm k)
    · have hgrad_eq (k : ℕ) :
          P.lifted.gradF (WithLp.toLp 2 (xk k, uk k)) +
            P.lifted.adjF (WithLp.toLp 2 (xk k, uk k)) (yk k) +
            P.lifted.adjC (WithLp.toLp 2 (xk k, uk k)) (WithLp.toLp 2 (yk k, zk k)) =
          WithLp.toLp 2
            (P.gradF (xk k) + P.adjF (xk k) (yk k) + P.adjC (xk k) (zk k), (0 : Y)) := by
        rw [lifted_gradF, lifted_adjF, lifted_adjC]
        apply (WithLp.equiv 2 (X × Y)).injective
        ext
        · simp [add_assoc]
        · simp
      simp_rw [hgrad_eq]
      exact (WithLp.prod_continuous_toLp (p := 2) (α := X) (β := Y)).continuousAt.tendsto.comp
        (hgrad_lim.prodMk_nhds tendsto_const_nhds)
    · have hzero : (fun k ↦ P.lifted.F (WithLp.toLp 2 (xk k, uk k)) - uk k) = fun _ ↦ 0 := by
        funext k; simp [Problem.lifted]
      rw [hzero]
      exact tendsto_const_nhds
    · have hprod : Tendsto (fun k ↦ (P.F (xk k) - uk k, P.c (xk k) - wk k)) atTop
          (𝓝 ((0 : Y), (0 : Z))) := hF_lim.prodMk_nhds hc_lim
      have hsub : (fun k ↦
          P.lifted.c (WithLp.toLp 2 (xk k, uk k)) - WithLp.toLp 2 ((0 : Y), wk k)) =
          fun k ↦ WithLp.toLp 2 (P.F (xk k) - uk k, P.c (xk k) - wk k) := by
        funext k; apply (WithLp.equiv 2 (Y × Z)).injective; ext <;> simp [Problem.lifted]
      rw [hsub]
      exact (WithLp.prod_continuous_toLp (p := 2) (α := Y) (β := Z)).continuousAt.tendsto.comp
        hprod
  · rintro ⟨-, pk, uk, yk, wk, zk, hpk, huk_top, hyk_sub, hwk_mem, hzk_norm, hgrad_lim, hF_lim,
      hc_lim⟩
    let xk : ℕ → X := fun k ↦ (pk k).fst
    have hxk_lim : Tendsto xk atTop (𝓝 xbar) :=
      (WithLp.continuous_fst 2 X Y).continuousAt.tendsto.comp hpk
    let wk2 : ℕ → Z := fun k ↦ (wk k).snd
    let zk2 : ℕ → Z := fun k ↦ (zk k).snd
    have hwk1 (k : ℕ) : (wk k).fst = 0 := (hwk_mem k).1
    have hwk2_mem (k : ℕ) : wk2 k ∈ P.C := (hwk_mem k).2
    have hzk2_norm (k : ℕ) : zk2 k ∈ VariationalAnalysis.convexNormalCone P.C (wk2 k) :=
      (mem_lifted_normalCone_iff P (hwk1 k)).1 (hzk_norm k)
    have hr1 :
        Tendsto (fun k ↦ P.gradF (xk k) + P.adjF (xk k) (zk k).fst + P.adjC (xk k) (zk2 k))
          atTop (𝓝 0) := by
      have h1 := (WithLp.continuous_fst 2 X Y).continuousAt.tendsto.comp hgrad_lim
      refine h1.congr fun k ↦ ?_
      change (P.lifted.gradF (pk k) + P.lifted.adjF (pk k) (yk k) +
        P.lifted.adjC (pk k) (zk k)).fst = _
      rw [lifted_gradF, lifted_adjF, lifted_adjC]
      simp [xk, zk2, add_assoc]
    have hr2 : Tendsto (fun k ↦ yk k - (zk k).fst) atTop (𝓝 0) := by
      have h2 := (WithLp.continuous_snd 2 X Y).continuousAt.tendsto.comp hgrad_lim
      refine h2.congr fun k ↦ ?_
      change (P.lifted.gradF (pk k) + P.lifted.adjF (pk k) (yk k) +
        P.lifted.adjC (pk k) (zk k)).snd = _
      rw [lifted_gradF, lifted_adjF, lifted_adjC]
      simp [sub_eq_add_neg]
    have hadj_lim : Tendsto (fun k ↦ P.adjF (xk k)) atTop (𝓝 (P.adjF xbar)) :=
      (P.continuous_adjF.tendsto xbar).comp hxk_lim
    have hadj_diff_zero : Tendsto (fun k ↦ P.adjF (xk k) (yk k - (zk k).fst)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_lim : Tendsto (fun k ↦ ‖P.adjF (xk k)‖ * ‖yk k - (zk k).fst‖) atTop (𝓝 0) := by
        simpa using hadj_lim.norm.mul (tendsto_zero_iff_norm_tendsto_zero.1 hr2)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (P.adjF (xk k)).le_opNorm _) hnorm_lim
    refine ⟨hfeas, xk, uk, yk, wk2, zk2, hxk_lim, huk_top, hyk_sub, hwk2_mem, hzk2_norm, ?_, ?_, ?_⟩
    · have hsum := hr1.add hadj_diff_zero
      rw [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      rw [map_sub]
      abel
    · have h1 := (WithLp.continuous_fst 2 Y Z).continuousAt.tendsto.comp hc_lim
      have hsum := h1.add hF_lim
      rw [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      change (P.lifted.c (pk k) - wk k).fst + (P.lifted.F (pk k) - uk k) = P.F (xk k) - uk k
      have hcfst : (P.lifted.c (pk k) - wk k).fst = P.F (xk k) - (pk k).snd := by
        change (WithLp.toLp 2 (P.F (pk k).fst - (pk k).snd, P.c (pk k).fst)).fst - (wk k).fst = _
        rw [hwk1 k, sub_zero]
        rfl
      have hFfst : P.lifted.F (pk k) = (pk k).snd := rfl
      rw [hcfst, hFfst]
      abel
    · have h2 := (WithLp.continuous_snd 2 Y Z).continuousAt.tendsto.comp hc_lim
      refine h2.congr fun k ↦ ?_
      change (P.lifted.c (pk k) - wk k).snd = P.c (xk k) - wk2 k
      simp [Problem.lifted, xk, wk2]

end LiftedProblem

end Papers.arxiv_2609_29521

end

end

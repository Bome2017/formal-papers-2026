/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcef Askoura, "The Dunford-Choquet
   integral", arXiv:2606.15170, https://arxiv.org/abs/2606.15170v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2606_15170.Defs

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Weak* Continuity of the Dunford-Choquet Integral

This module formalizes Theorem 1 and its post-Theorem 1 remark from Askoura's preprint *The
Dunford-Choquet integral* (`arXiv:2606.15170v1`, Section 2, lines 205–263) under standard Lean
axioms, together with sharp topological continuity repairs and a genuine-carrier Hilbert-space
counterexample refuting unguarded global weak* continuity on infinite-dimensional dual spaces:

1. **Capacity continuity upgrade and tail-envelope `limsup`/`liminf` derivation**:
   every monotone, subadditive capacity that is continuous from above is also continuous from
   below and order-continuous (`isContinuousFromBelow_and_isContinuous_of_subadditive`). For any
   norm-bounded sequence `xStarSeq : ℕ → StrongDual ℝ X` converging pointwise to `xStar`, we
   define the upper and lower tail envelopes `upperWeakEnvelope` and `lowerWeakEnvelope` and
   establish both explicit `limsup` and `liminf` inequalities (`limsup_dunfordChoquetIntegral_le`
   and `dunfordChoquetIntegral_le_liminf`).
2. **Sequential weak* continuity and Choquet dominated convergence**:
   on every real Banach space `X`, sequential weak* convergence in `WeakDual ℝ X` implies uniform
   operator-norm boundedness by Banach-Steinhaus, yielding sequential continuity of
   `dunfordChoquetIntegral ν f E` on all of `WeakDual ℝ X`
   (`tendsto_dunfordChoquetIntegral_of_tendsto_weakDual`), while
   `tendsto_dunfordChoquetIntegral_via_dominated` gives the alternative Choquet-DCT derivation
   for norm-bounded pointwise-convergent sequences in `StrongDual ℝ X`.
3. **Sharp topological continuity statements**:
   - global operator-norm continuity on `StrongDual ℝ X` for every real normed space `X`
     (`continuous_dunfordChoquetIntegral_strongDual`);
   - topological weak* continuity on every norm-bounded set and closed ball
     `WeakDual.toStrongDual ⁻¹' Metric.closedBall xStar₀ r` (including the closed unit ball) when
     `X` is separable (`continuousOn_dunfordChoquetIntegral_weakDual_closedBall`,
     `continuousOn_dunfordChoquetIntegral_weakDual_unitClosedBall`,
     `continuousOn_dunfordChoquetIntegral_weakDual_of_isBounded`);
   - global weak* continuity on `WeakDual ℝ X` when `X` is finite-dimensional
     (`continuous_dunfordChoquetIntegral_weakDual_of_finiteDimensional`).
4. **Counterexample to unguarded global weak* continuity**:
   on `Ω = ℕ`, `X = lp (fun _ : ℕ ↦ ℝ) 2`, and `E = Set.univ` with the submodular, continuous
   sup-weight capacity `lpTwoCounterexampleCap` of weights `(n + 1)^{-1/2}` and canonical unit
   vectors `lpTwoBasisMap n = lp.single 2 n 1`, all hypotheses of Theorem 1 hold (along with
   completeness and separability of `X`), yet `dunfordChoquetIntegral` evaluates to `1` on the
   scaled coordinate functionals `lpTwoScaledCoord m` whose weak* closure contains `0`, where the
   integral vanishes (`not_continuousAt_dunfordChoquetIntegral_weakDual_lpTwo_zero`,
   `not_continuous_dunfordChoquetIntegral_weakDual_lpTwo`).

## Main declarations

- `Papers.arxiv_2606_15170.isContinuousFromBelow_and_isContinuous_of_subadditive`
- `Papers.arxiv_2606_15170.upperWeakEnvelope`, `Papers.arxiv_2606_15170.lowerWeakEnvelope`
- `Papers.arxiv_2606_15170.antitone_upperWeakEnvelope`,
  `Papers.arxiv_2606_15170.monotone_lowerWeakEnvelope`,
  `Papers.arxiv_2606_15170.tendsto_upperWeakEnvelope`,
  `Papers.arxiv_2606_15170.tendsto_lowerWeakEnvelope`
- `Papers.arxiv_2606_15170.abs_choquetIntegral_upperWeakEnvelope_le`,
  `Papers.arxiv_2606_15170.abs_choquetIntegral_lowerWeakEnvelope_le`
- `Papers.arxiv_2606_15170.limsup_dunfordChoquetIntegral_le`
- `Papers.arxiv_2606_15170.dunfordChoquetIntegral_le_liminf`
- `Papers.arxiv_2606_15170.tendsto_dunfordChoquetIntegral_of_forall_tendsto`
- `Papers.arxiv_2606_15170.tendsto_dunfordChoquetIntegral_of_tendsto_weakDual`
- `Papers.arxiv_2606_15170.seqContinuous_dunfordChoquetIntegral_weakDual`
- `Papers.arxiv_2606_15170.tendsto_dunfordChoquetIntegral_via_dominated`
- `Papers.arxiv_2606_15170.continuous_dunfordChoquetIntegral_strongDual`
- `Papers.arxiv_2606_15170.continuousOn_dunfordChoquetIntegral_weakDual_closedBall`
- `Papers.arxiv_2606_15170.continuousOn_dunfordChoquetIntegral_weakDual_unitClosedBall`
- `Papers.arxiv_2606_15170.continuousOn_dunfordChoquetIntegral_weakDual_of_isBounded`
- `Papers.arxiv_2606_15170.continuous_dunfordChoquetIntegral_weakDual_of_finiteDimensional`
- `Papers.arxiv_2606_15170.lpTwoCounterexampleCap`, `Papers.arxiv_2606_15170.lpTwoBasisMap`,
  `Papers.arxiv_2606_15170.lpTwoScaledCoord`
- `Papers.arxiv_2606_15170.not_isAdditive_lpTwoCounterexampleCap`
- `Papers.arxiv_2606_15170.zero_mem_closure_range_lpTwoScaledCoord`
- `Papers.arxiv_2606_15170.not_continuousAt_dunfordChoquetIntegral_weakDual_lpTwo_zero`
- `Papers.arxiv_2606_15170.not_continuous_dunfordChoquetIntegral_weakDual_lpTwo`
- `Papers.arxiv_2606_15170.lpTwoCounterexample_summary`

## Source correspondence

Compiled source `Dunford-Choquet22122018_copie_ArXiv.tex`
(`arXiv:2606.15170v1`, lines 205–263):
- `\label{DCBT}` and condition `\label{DCB}` (Theorem 1, lines 205–220) —
  `isContinuousFromBelow_and_isContinuous_of_subadditive`,
  `tendsto_dunfordChoquetIntegral_of_tendsto_weakDual`,
  `seqContinuous_dunfordChoquetIntegral_weakDual`,
  `continuous_dunfordChoquetIntegral_strongDual`,
  `continuousOn_dunfordChoquetIntegral_weakDual_closedBall`,
  `continuousOn_dunfordChoquetIntegral_weakDual_unitClosedBall`,
  `continuousOn_dunfordChoquetIntegral_weakDual_of_isBounded`,
  `continuous_dunfordChoquetIntegral_weakDual_of_finiteDimensional`.
- Tail envelopes and `\label{LS}`, `\label{LI}` (lines 220–258) — `upperWeakEnvelope`,
  `lowerWeakEnvelope`, `measurable_upperWeakEnvelope`, `measurable_lowerWeakEnvelope`,
  `antitone_upperWeakEnvelope`, `monotone_lowerWeakEnvelope`, `tendsto_upperWeakEnvelope`,
  `tendsto_lowerWeakEnvelope`, `isChoquetIntegrableOn_upperWeakEnvelope`,
  `isChoquetIntegrableOn_lowerWeakEnvelope`, `abs_choquetIntegral_upperWeakEnvelope_le`,
  `abs_choquetIntegral_lowerWeakEnvelope_le`, `limsup_dunfordChoquetIntegral_le`,
  `dunfordChoquetIntegral_le_liminf`, `tendsto_dunfordChoquetIntegral_of_forall_tendsto`.
- Post-Theorem 1 remark (lines 261–263) — `tendsto_dunfordChoquetIntegral_via_dominated`.

## Formalization Notes

In Theorem 1 (`\label{DCBT}`, line 210 and line 220), the proof invokes Eberlein-Šmulian to reduce
topological weak* continuity of `I_f(E) : X^* → ℝ` on the entire dual space `X^*` to sequential
weak* continuity. On an infinite-dimensional Banach space `X`, the weak* topology on `X^*` is not
sequential (and Eberlein-Šmulian characterizes weak compactness in `X`, whereas weak*
metrizability holds on norm-bounded subsets of `X^*` when `X` is separable). Sequential weak*
continuity holds unconditionally on all of `X^*` for every Banach space, and topological weak*
continuity holds on norm-bounded subsets / closed balls when `X` is separable (as well as globally
when `X` is finite-dimensional), whereas global weak* continuity at `0 ∈ X^*` fails on
`X = lp (fun _ : ℕ ↦ ℝ) 2` (`not_continuousAt_dunfordChoquetIntegral_weakDual_lpTwo_zero`).
-/

public section

namespace Papers.arxiv_2606_15170

open Filter MeasureTheory Set
open scoped ENNReal Topology

section TailEnvelopes

variable {Ω X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Upper tail envelope `u_n(ω) = ⨆_{k ≥ n} x_k^*(f(ω))` of a sequence of continuous linear
functionals composed with `f : Ω → X`. -/
noncomputable def upperWeakEnvelope (f : Ω → X) (xStarSeq : ℕ → StrongDual ℝ X)
    (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω)

theorem upperWeakEnvelope_def (f : Ω → X) (xStarSeq : ℕ → StrongDual ℝ X) :
    upperWeakEnvelope f xStarSeq = fun n ω ↦ ⨆ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω) := by
  rfl

@[simp, grind =]
theorem upperWeakEnvelope_apply (f : Ω → X) (xStarSeq : ℕ → StrongDual ℝ X) (n : ℕ) (ω : Ω) :
    upperWeakEnvelope f xStarSeq n ω = ⨆ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω) := by
  rfl

/-- Lower tail envelope `l_n(ω) = ⨅_{k ≥ n} x_k^*(f(ω))` of a sequence of continuous linear
functionals composed with `f : Ω → X`. -/
noncomputable def lowerWeakEnvelope (f : Ω → X) (xStarSeq : ℕ → StrongDual ℝ X)
    (n : ℕ) (ω : Ω) : ℝ :=
  ⨅ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω)

theorem lowerWeakEnvelope_def (f : Ω → X) (xStarSeq : ℕ → StrongDual ℝ X) :
    lowerWeakEnvelope f xStarSeq = fun n ω ↦ ⨅ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω) := by
  rfl

@[simp, grind =]
theorem lowerWeakEnvelope_apply (f : Ω → X) (xStarSeq : ℕ → StrongDual ℝ X) (n : ℕ) (ω : Ω) :
    lowerWeakEnvelope f xStarSeq n ω = ⨅ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω) := by
  rfl

private lemma exists_nonneg_norm_bound_of_isBounded {xStarSeq : ℕ → StrongDual ℝ X}
    (hbdd : Bornology.IsBounded (Set.range xStarSeq)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖xStarSeq k‖ ≤ M := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  exact ⟨max C 0, le_max_right C 0, fun k ↦ (hC _ ⟨k, rfl⟩).trans (le_max_left C 0)⟩

private lemma bddAbove_tail_eval {f : Ω → X} {xStarSeq : ℕ → StrongDual ℝ X} {M : ℝ}
    (hM : ∀ k, ‖xStarSeq k‖ ≤ M) (n : ℕ) (ω : Ω) :
    BddAbove (Set.range fun k : {k : ℕ // n ≤ k} ↦ xStarSeq k.1 (f ω)) :=
  ⟨M * ‖f ω‖, by
    rintro _ ⟨k, rfl⟩
    exact (le_abs_self _).trans ((xStarSeq k.1).le_opNorm (f ω) |>.trans
      (mul_le_mul_of_nonneg_right (hM k.1) (norm_nonneg _)))⟩

private lemma bddBelow_tail_eval {f : Ω → X} {xStarSeq : ℕ → StrongDual ℝ X} {M : ℝ}
    (hM : ∀ k, ‖xStarSeq k‖ ≤ M) (n : ℕ) (ω : Ω) :
    BddBelow (Set.range fun k : {k : ℕ // n ≤ k} ↦ xStarSeq k.1 (f ω)) :=
  ⟨-(M * ‖f ω‖), by
    rintro _ ⟨k, rfl⟩
    have h1 : |xStarSeq k.1 (f ω)| ≤ M * ‖f ω‖ :=
      (xStarSeq k.1).le_opNorm (f ω) |>.trans
        (mul_le_mul_of_nonneg_right (hM k.1) (norm_nonneg _))
    exact (abs_le.mp h1).1⟩

private lemma abs_upperWeakEnvelope_le {f : Ω → X} {xStarSeq : ℕ → StrongDual ℝ X} {M : ℝ}
    (hM : ∀ k, ‖xStarSeq k‖ ≤ M) (n : ℕ) (ω : Ω) :
    |upperWeakEnvelope f xStarSeq n ω| ≤ M * ‖f ω‖ := by
  rw [upperWeakEnvelope_apply, abs_le]
  have hle : xStarSeq n (f ω) ≤ ⨆ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω) :=
    le_ciSup (bddAbove_tail_eval hM n ω) ⟨n, le_rfl⟩
  have hn : |xStarSeq n (f ω)| ≤ M * ‖f ω‖ :=
    (xStarSeq n).le_opNorm (f ω) |>.trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
  refine ⟨(abs_le.mp hn).1.trans hle, ciSup_le fun k ↦ ?_⟩
  exact (le_abs_self _).trans ((xStarSeq k.1).le_opNorm (f ω) |>.trans
    (mul_le_mul_of_nonneg_right (hM k.1) (norm_nonneg _)))

private lemma abs_lowerWeakEnvelope_le {f : Ω → X} {xStarSeq : ℕ → StrongDual ℝ X} {M : ℝ}
    (hM : ∀ k, ‖xStarSeq k‖ ≤ M) (n : ℕ) (ω : Ω) :
    |lowerWeakEnvelope f xStarSeq n ω| ≤ M * ‖f ω‖ := by
  rw [lowerWeakEnvelope_apply, abs_le]
  have hle : (⨅ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω)) ≤ xStarSeq n (f ω) :=
    ciInf_le (bddBelow_tail_eval hM n ω) ⟨n, le_rfl⟩
  have hn : |xStarSeq n (f ω)| ≤ M * ‖f ω‖ :=
    (xStarSeq n).le_opNorm (f ω) |>.trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
  refine ⟨le_ciInf fun k ↦ ?_, hle.trans (abs_le.mp hn).2⟩
  have hk : |xStarSeq k.1 (f ω)| ≤ M * ‖f ω‖ :=
    (xStarSeq k.1).le_opNorm (f ω) |>.trans (mul_le_mul_of_nonneg_right (hM k.1) (norm_nonneg _))
  exact (abs_le.mp hk).1

/-- For a norm-bounded sequence `xStarSeq`, `n ↦ upperWeakEnvelope f xStarSeq n ω` is decreasing
(`Antitone`). -/
theorem antitone_upperWeakEnvelope (f : Ω → X) {xStarSeq : ℕ → StrongDual ℝ X}
    (hbdd : Bornology.IsBounded (Set.range xStarSeq)) (ω : Ω) :
    Antitone (fun n ↦ upperWeakEnvelope f xStarSeq n ω) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  intro m n hmn
  dsimp only
  rw [upperWeakEnvelope_apply, upperWeakEnvelope_apply]
  exact ciSup_le fun k ↦ le_ciSup (bddAbove_tail_eval hM m ω) ⟨k.1, hmn.trans k.2⟩

/-- For a norm-bounded sequence `xStarSeq`, `n ↦ lowerWeakEnvelope f xStarSeq n ω` is increasing
(`Monotone`). -/
theorem monotone_lowerWeakEnvelope (f : Ω → X) {xStarSeq : ℕ → StrongDual ℝ X}
    (hbdd : Bornology.IsBounded (Set.range xStarSeq)) (ω : Ω) :
    Monotone (fun n ↦ lowerWeakEnvelope f xStarSeq n ω) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  intro m n hmn
  dsimp only
  rw [lowerWeakEnvelope_apply, lowerWeakEnvelope_apply]
  exact le_ciInf fun k ↦ ciInf_le (bddBelow_tail_eval hM m ω) ⟨k.1, hmn.trans k.2⟩

/-- When `xStarSeq` is norm-bounded and converges pointwise to `xStar`, `upperWeakEnvelope`
converges pointwise to `ω ↦ xStar (f ω)`. -/
theorem tendsto_upperWeakEnvelope (f : Ω → X) {xStarSeq : ℕ → StrongDual ℝ X}
    {xStar : StrongDual ℝ X} (hbdd : Bornology.IsBounded (Set.range xStarSeq))
    (htend : ∀ x : X, Tendsto (fun k ↦ xStarSeq k x) atTop (𝓝 (xStar x))) (ω : Ω) :
    Tendsto (fun n ↦ upperWeakEnvelope f xStarSeq n ω) atTop (𝓝 (xStar (f ω))) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend (f ω)) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [upperWeakEnvelope_apply, Real.dist_eq, abs_sub_lt_iff]
  have h_le_u := le_ciSup (bddAbove_tail_eval (f := f) hM n ω) ⟨n, le_rfl⟩
  have hlow := (abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using hN n hn)).2
  have hup : (⨆ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω)) ≤ xStar (f ω) + ε / 2 :=
    ciSup_le fun k ↦ by
      have hk := (abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using hN k.1 (hn.trans k.2))).1
      linarith
  constructor <;> linarith

/-- When `xStarSeq` is norm-bounded and converges pointwise to `xStar`, `lowerWeakEnvelope`
converges pointwise to `ω ↦ xStar (f ω)`. -/
theorem tendsto_lowerWeakEnvelope (f : Ω → X) {xStarSeq : ℕ → StrongDual ℝ X}
    {xStar : StrongDual ℝ X} (hbdd : Bornology.IsBounded (Set.range xStarSeq))
    (htend : ∀ x : X, Tendsto (fun k ↦ xStarSeq k x) atTop (𝓝 (xStar x))) (ω : Ω) :
    Tendsto (fun n ↦ lowerWeakEnvelope f xStarSeq n ω) atTop (𝓝 (xStar (f ω))) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend (f ω)) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [lowerWeakEnvelope_apply, Real.dist_eq, abs_sub_lt_iff]
  have hl_le := ciInf_le (bddBelow_tail_eval (f := f) hM n ω) ⟨n, le_rfl⟩
  have hup := (abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using hN n hn)).1
  have hlow : xStar (f ω) - ε / 2 ≤ ⨅ k : {k : ℕ // n ≤ k}, xStarSeq k.1 (f ω) :=
    le_ciInf fun k ↦ by
      have hk := (abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using hN k.1 (hn.trans k.2))).2
      linarith
  constructor <;> linarith

private lemma tendsto_indicator_upperWeakEnvelope {f : Ω → X} {xStarSeq : ℕ → StrongDual ℝ X}
    {xStar : StrongDual ℝ X} (hbdd : Bornology.IsBounded (Set.range xStarSeq))
    (htend : ∀ x : X, Tendsto (fun k ↦ xStarSeq k x) atTop (𝓝 (xStar x))) (E : Set Ω) (ω : Ω) :
    Tendsto (fun n ↦ E.indicator (upperWeakEnvelope f xStarSeq n) ω) atTop
      (𝓝 (E.indicator (fun ω ↦ xStar (f ω)) ω)) := by
  by_cases hω : ω ∈ E
  · simpa only [indicator_of_mem hω] using tendsto_upperWeakEnvelope f hbdd htend ω
  · simp [hω]

private lemma tendsto_indicator_lowerWeakEnvelope {f : Ω → X} {xStarSeq : ℕ → StrongDual ℝ X}
    {xStar : StrongDual ℝ X} (hbdd : Bornology.IsBounded (Set.range xStarSeq))
    (htend : ∀ x : X, Tendsto (fun k ↦ xStarSeq k x) atTop (𝓝 (xStar x))) (E : Set Ω) (ω : Ω) :
    Tendsto (fun n ↦ E.indicator (lowerWeakEnvelope f xStarSeq n) ω) atTop
      (𝓝 (E.indicator (fun ω ↦ xStar (f ω)) ω)) := by
  by_cases hω : ω ∈ E
  · simpa only [indicator_of_mem hω] using tendsto_lowerWeakEnvelope f hbdd htend ω
  · simp [hω]

end TailEnvelopes

section TailEnvelopesAndSequential

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If a monotone capacity `ν` is subadditive and continuous from above, then `ν` is also
continuous from below and hence order-continuous. -/
theorem isContinuousFromBelow_and_isContinuous_of_subadditive {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) :
    SetCapacity.IsContinuousFromBelow ν ∧ SetCapacity.IsContinuous ν :=
  ⟨hν.isContinuousFromBelow_of_isSubadditive_of_isContinuousFromAbove hsub hcont,
    hν.isContinuous_of_isSubadditive_of_isContinuousFromAbove hsub hcont⟩

/-- When `f` is weakly measurable, each upper tail envelope `upperWeakEnvelope f xStarSeq n` is
measurable. -/
theorem measurable_upperWeakEnvelope {f : Ω → X} (hf : IsWeaklyMeasurable f)
    (xStarSeq : ℕ → StrongDual ℝ X) (n : ℕ) :
    Measurable (upperWeakEnvelope f xStarSeq n) := by
  rw [upperWeakEnvelope_def]
  exact Measurable.iSup fun k ↦ isWeaklyMeasurable_iff.mp hf (xStarSeq k.1)

/-- When `f` is weakly measurable, each lower tail envelope `lowerWeakEnvelope f xStarSeq n` is
measurable. -/
theorem measurable_lowerWeakEnvelope {f : Ω → X} (hf : IsWeaklyMeasurable f)
    (xStarSeq : ℕ → StrongDual ℝ X) (n : ℕ) :
    Measurable (lowerWeakEnvelope f xStarSeq n) := by
  rw [lowerWeakEnvelope_def]
  exact Measurable.iInf fun k ↦ isWeaklyMeasurable_iff.mp hf (xStarSeq k.1)

/-- For a norm-bounded sequence `xStarSeq`, each upper tail envelope is Choquet integrable on `E`
whenever `‖f‖` is Choquet integrable on `E`. -/
theorem isChoquetIntegrableOn_upperWeakEnvelope {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E)
    {xStarSeq : ℕ → StrongDual ℝ X} (hbdd : Bornology.IsBounded (Set.range xStarSeq)) (n : ℕ) :
    IsChoquetIntegrableOn ν (upperWeakEnvelope f xStarSeq n) E := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  rw [isChoquetIntegrableOn_iff] at hnorm ⊢
  refine IsChoquetIntegrable.of_abs_le hν hsub
    ((measurable_upperWeakEnvelope hf xStarSeq n).indicator hE)
    (hnorm.smul_of_nonneg hν.isCapacity hM0) fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · simpa [hω] using abs_upperWeakEnvelope_le hM n ω
  · simp [hω]

/-- For a norm-bounded sequence `xStarSeq`, each lower tail envelope is Choquet integrable on `E`
whenever `‖f‖` is Choquet integrable on `E`. -/
theorem isChoquetIntegrableOn_lowerWeakEnvelope {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E)
    {xStarSeq : ℕ → StrongDual ℝ X} (hbdd : Bornology.IsBounded (Set.range xStarSeq)) (n : ℕ) :
    IsChoquetIntegrableOn ν (lowerWeakEnvelope f xStarSeq n) E := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  rw [isChoquetIntegrableOn_iff] at hnorm ⊢
  refine IsChoquetIntegrable.of_abs_le hν hsub
    ((measurable_lowerWeakEnvelope hf xStarSeq n).indicator hE)
    (hnorm.smul_of_nonneg hν.isCapacity hM0) fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · simpa [hω] using abs_lowerWeakEnvelope_le hM n ω
  · simp [hω]

/-- Modulus bound `|∫_Ω u_n χ_E dν| ≤ M * ∫_Ω ‖f‖ χ_E dν` when `∀ k, ‖xStarSeq k‖ ≤ M` (`0 ≤ M`). -/
theorem abs_choquetIntegral_upperWeakEnvelope_le {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E)
    {xStarSeq : ℕ → StrongDual ℝ X} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k, ‖xStarSeq k‖ ≤ M) (n : ℕ) :
    |choquetIntegral ν (E.indicator (upperWeakEnvelope f xStarSeq n))| ≤
      M * choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖) := by
  rw [← hν.isCapacity.choquetIntegral_smul_of_nonneg hM0]
  refine abs_choquetIntegral_le_of_le hν hsub
    ((measurable_upperWeakEnvelope hf xStarSeq n).indicator hE)
    ((isChoquetIntegrableOn_iff.mp hnorm).smul_of_nonneg hν.isCapacity hM0) fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · simpa [hω] using abs_upperWeakEnvelope_le hM n ω
  · simp [hω]

/-- Modulus bound `|∫_Ω l_n χ_E dν| ≤ M * ∫_Ω ‖f‖ χ_E dν` when `∀ k, ‖xStarSeq k‖ ≤ M` (`0 ≤ M`). -/
theorem abs_choquetIntegral_lowerWeakEnvelope_le {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω}
    (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E)
    {xStarSeq : ℕ → StrongDual ℝ X} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k, ‖xStarSeq k‖ ≤ M) (n : ℕ) :
    |choquetIntegral ν (E.indicator (lowerWeakEnvelope f xStarSeq n))| ≤
      M * choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖) := by
  rw [← hν.isCapacity.choquetIntegral_smul_of_nonneg hM0]
  refine abs_choquetIntegral_le_of_le hν hsub
    ((measurable_lowerWeakEnvelope hf xStarSeq n).indicator hE)
    ((isChoquetIntegrableOn_iff.mp hnorm).smul_of_nonneg hν.isCapacity hM0) fun ω ↦ ?_
  by_cases hω : ω ∈ E
  · simpa [hω] using abs_lowerWeakEnvelope_le hM n ω
  · simp [hω]

private lemma isBoundedUnder_dunfordChoquetIntegral {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {f : Ω → X}
    (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E)
    (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) {xStarSeq : ℕ → StrongDual ℝ X}
    (hbdd : Bornology.IsBounded (Set.range xStarSeq)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  let B := M * choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖)
  have hnn : 0 ≤ choquetIntegral ν (E.indicator fun ω ↦ ‖f ω‖) :=
    hν.choquetIntegral_nonneg (isChoquetIntegrableOn_iff.mp hnorm).measurable fun ω ↦
      indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω
  have habs : ∀ n, |dunfordChoquetIntegral ν f E (xStarSeq n)| ≤ B := fun n ↦
    (abs_dunfordChoquetIntegral_le_mul_choquetIntegral_norm hν hsub hf hE hnorm
      (xStarSeq n)).trans (mul_le_mul_of_nonneg_right (hM n) hnn)
  exact ⟨⟨B, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (habs n)).2)⟩,
    ⟨-B, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (habs n)).1)⟩⟩

private lemma tendsto_choquetIntegral_of_profile_tendsto {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν) {φ : ℕ → Ω → ℝ}
    {g : Ω → ℝ} (hφ : ∀ n, Measurable (φ n)) (hg0 : ∀ ω, 0 ≤ g ω) (hg : IsChoquetIntegrable ν g)
    (habs : ∀ n ω, |φ n ω| ≤ g ω) {p : ℝ → ℝ}
    (hp : ∀ t : ℝ, Tendsto (fun n ↦ ν {ω | t < φ n ω}) atTop (𝓝 (p t))) :
    Tendsto (fun n ↦ choquetIntegral ν (φ n)) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), p t) + ∫ t in Set.Iio (0 : ℝ), (p t - ν Set.univ))) := by
  have hneg_g : IsChoquetIntegrable ν (-g) :=
    IsChoquetIntegrable.of_abs_le hν hsub hg.measurable.neg hg fun ω ↦ by
      simp [abs_of_nonneg (hg0 ω)]
  have hup := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun n t ↦ choquetUpperProfile ν (φ n) t) (f := p) (bound := choquetUpperProfile ν g)
    (fun n ↦ (measurable_choquetUpperProfile hν (hφ n)).aestronglyMeasurable) hg.integrableOn_upper
    (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (choquetUpperProfile_nonneg hν (hφ n) t)]
      exact hν.mono (measurableSet_lt measurable_const (hφ n))
        (measurableSet_lt measurable_const hg.measurable)
        fun ω hω ↦ hω.trans_le ((le_abs_self _).trans (habs n ω)))
    (Filter.Eventually.of_forall hp)
  have hlow := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Iio (0 : ℝ)))
    (F := fun n t ↦ choquetLowerProfile ν (φ n) t) (f := fun t ↦ p t - ν Set.univ)
    (bound := fun t ↦ ‖choquetLowerProfile ν (-g) t‖)
    (fun n ↦ (measurable_choquetLowerProfile hν (hφ n)).aestronglyMeasurable)
    hneg_g.integrableOn_lower.norm
    (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (choquetLowerProfile_nonpos hν (hφ n) t),
        abs_of_nonpos (choquetLowerProfile_nonpos hν hg.measurable.neg t),
        choquetLowerProfile_apply, choquetLowerProfile_apply]
      have hm := hν.mono (measurableSet_lt (measurable_const (a := t)) hg.measurable.neg)
        (measurableSet_lt (measurable_const (a := t)) (hφ n))
        fun ω hω ↦ hω.trans_le (abs_le.mp (habs n ω)).1
      linarith)
    (Filter.Eventually.of_forall fun t ↦ by
      simpa only [choquetLowerProfile_apply] using (hp t).sub tendsto_const_nhds)
  have h_eq : ∀ n, choquetIntegral ν (φ n) =
      (∫ t in Set.Ioi (0 : ℝ), choquetUpperProfile ν (φ n) t) +
        ∫ t in Set.Iio (0 : ℝ), choquetLowerProfile ν (φ n) t := fun n ↦
    choquetIntegral_eq_add_profiles hν (hφ n)
  simpa only [← h_eq] using hup.add hlow

/-- Explicit upper tail-envelope `limsup` inequality: for any norm-bounded sequence `xStarSeq`
converging pointwise to `xStar`, the `limsup` of `dunfordChoquetIntegral ν f E (xStarSeq n)` is
at most `dunfordChoquetIntegral ν f E xStar`. -/
theorem limsup_dunfordChoquetIntegral_le {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E)
    (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) {xStarSeq : ℕ → StrongDual ℝ X}
    {xStar : StrongDual ℝ X} (hbdd : Bornology.IsBounded (Set.range xStarSeq))
    (htend : ∀ x : X, Tendsto (fun k ↦ xStarSeq k x) atTop (𝓝 (xStar x))) :
    Filter.limsup (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) atTop ≤
      dunfordChoquetIntegral ν f E xStar := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  have hbu := isBoundedUnder_dunfordChoquetIntegral hν hsub hf hE hnorm hbdd
  let g : Ω → ℝ := M • E.indicator fun ω ↦ ‖f ω‖
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦
    smul_nonneg hM0 (indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω)
  have hg_int : IsChoquetIntegrable ν g :=
    (isChoquetIntegrableOn_iff.mp hnorm).smul_of_nonneg hν.isCapacity hM0
  have hneg_g_int : IsChoquetIntegrable ν (-g) :=
    IsChoquetIntegrable.of_abs_le hν hsub hg_int.measurable.neg hg_int fun ω ↦ by
      simp [abs_of_nonneg (hg_nonneg ω)]
  let hLim : Ω → ℝ := E.indicator fun ω ↦ xStar (f ω)
  have hhLim_int : IsChoquetIntegrable ν hLim :=
    isChoquetIntegrableOn_iff.mp
      ((isWeaklyChoquetIntegrableOn_of_norm hν hsub hf hE hnorm).isChoquetIntegrableOn xStar)
  let uInd : ℕ → Ω → ℝ := fun n ↦ E.indicator (upperWeakEnvelope f xStarSeq n)
  have hu_meas : ∀ n, Measurable (uInd n) := fun n ↦
    (measurable_upperWeakEnvelope hf xStarSeq n).indicator hE
  have hu_int : ∀ n, IsChoquetIntegrable ν (uInd n) := fun n ↦
    isChoquetIntegrableOn_iff.mp (isChoquetIntegrableOn_upperWeakEnvelope hν hsub hf hE hnorm
      hbdd n)
  have hu_abs : ∀ n ω, |uInd n ω| ≤ g ω := fun n ω ↦ by
    by_cases hω : ω ∈ E
    · simpa [uInd, g, hω] using abs_upperWeakEnvelope_le hM n ω
    · simp [uInd, g, hω]
  have hu_anti : ∀ ω, Antitone (fun n ↦ uInd n ω) := fun ω m n hmn ↦ by
    by_cases hω : ω ∈ E
    · simpa [uInd, hω] using antitone_upperWeakEnvelope f hbdd ω hmn
    · simp [uInd, hω]
  let A : ℝ → Set Ω := fun t ↦ ⋂ n, {ω | t < uInd n ω}
  have hA_meas : ∀ t : ℝ, MeasurableSet (A t) := fun t ↦
    MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const (hu_meas n)
  have hA_tend : ∀ t : ℝ, Tendsto (fun n ↦ ν {ω | t < uInd n ω}) atTop (𝓝 (ν (A t))) :=
    fun t ↦ hcont.tendsto (fun n ↦ measurableSet_lt measurable_const (hu_meas n))
      fun _ _ hmn _ hω ↦ hω.trans_le (hu_anti _ hmn)
  have hA_anti : Antitone (fun t ↦ ν (A t)) := fun _ _ hst ↦
    hν.mono (hA_meas _) (hA_meas _) (iInter_mono fun n _ hω ↦ hst.trans_lt hω)
  have hu_tend_int :=
    tendsto_choquetIntegral_of_profile_tendsto hν hsub hu_meas hg_nonneg hg_int hu_abs hA_tend
  have hA_low_int :
      IntegrableOn (fun t ↦ ν (A t) - ν Set.univ) (Set.Iio (0 : ℝ)) volume :=
    hneg_g_int.integrableOn_lower.norm.mono'
      (hA_anti.measurable.sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        have hnonpos : ν (A t) - ν Set.univ ≤ 0 :=
          sub_nonpos.mpr (hν.mono (hA_meas t) MeasurableSet.univ (subset_univ _))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hnonpos,
          abs_of_nonpos (choquetLowerProfile_nonpos hν hg_int.measurable.neg t),
          choquetLowerProfile_apply]
        have hm := hν.mono (measurableSet_lt (measurable_const (a := t)) hg_int.measurable.neg)
          (hA_meas t) fun ω hω ↦ mem_iInter.mpr fun n ↦ hω.trans_le (abs_le.mp (hu_abs n ω)).1
        linarith)
  have h_eps : ∀ ε > 0,
      Filter.limsup (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) atTop ≤
        dunfordChoquetIntegral ν f E xStar + ε * ν Set.univ + ε := by
    intro ε hε
    have hA_sub : ∀ t : ℝ, A t ⊆ {ω | t < hLim ω + ε} := fun t ω hω ↦ by
      have hle_t : t ≤ hLim ω := ge_of_tendsto (tendsto_indicator_upperWeakEnvelope hbdd htend E ω)
        (Filter.Eventually.of_forall fun n ↦ (Set.mem_ofPred_eq.mp (mem_iInter.mp hω n)).le)
      rw [Set.mem_ofPred_eq]
      linarith
    have hA_up_int : IntegrableOn (fun t ↦ ν (A t)) (Set.Ioi (0 : ℝ)) volume :=
      (hhLim_int.add_const hν ε).integrableOn_upper.mono'
        hA_anti.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hν.nonneg (hA_meas t))]
          exact hν.mono (hA_meas t)
            (measurableSet_lt measurable_const (hhLim_int.measurable.add_const ε)) (hA_sub t))
    have h1 := setIntegral_mono hA_up_int (hhLim_int.add_const hν ε).integrableOn_upper fun t ↦
      hν.mono (hA_meas t)
        (measurableSet_lt measurable_const (hhLim_int.measurable.add_const ε)) (hA_sub t)
    have h2 := setIntegral_mono hA_low_int (hhLim_int.add_const hν ε).integrableOn_lower fun t ↦
      sub_le_sub_right (hν.mono (hA_meas t)
        (measurableSet_lt measurable_const (hhLim_int.measurable.add_const ε)) (hA_sub t)) _
    have hconst := hhLim_int.choquetIntegral_add_const hν ε
    rw [choquetIntegral_eq_add_profiles hν (hhLim_int.measurable.add_const ε)] at hconst
    have hlim_le : (∫ t in Set.Ioi (0 : ℝ), ν (A t)) +
        (∫ t in Set.Iio (0 : ℝ), (ν (A t) - ν Set.univ)) <
        dunfordChoquetIntegral ν f E xStar + ε * ν Set.univ + ε := by
      rw [dunfordChoquetIntegral_apply]
      linarith
    refine limsup_le_of_le (IsBounded.isCobounded_le hbu.2) ?_
    filter_upwards [hu_tend_int.eventually (gt_mem_nhds hlim_le)] with n hn
    have hseq_int : IsChoquetIntegrable ν (E.indicator fun ω ↦ xStarSeq n (f ω)) :=
      isChoquetIntegrableOn_iff.mp
        ((isWeaklyChoquetIntegrableOn_of_norm hν hsub hf hE hnorm).isChoquetIntegrableOn
          (xStarSeq n))
    have hle_u : (E.indicator fun ω ↦ xStarSeq n (f ω)) ≤ uInd n := fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [uInd, indicator_of_mem hω, upperWeakEnvelope_apply]
        exact le_ciSup (bddAbove_tail_eval hM n ω) ⟨n, le_rfl⟩
      · simp [uInd, hω]
    exact ((hseq_int).choquetIntegral_mono hν (hu_int n) hle_u).trans hn.le
  by_contra hlt
  push Not at hlt
  set δ := Filter.limsup (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) atTop -
    dunfordChoquetIntegral ν f E xStar
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hv : 0 ≤ ν Set.univ := hν.nonneg MeasurableSet.univ
  let ε := δ / (2 * (ν Set.univ + 1))
  have hε : 0 < ε := by positivity
  have hmul : ε * (ν Set.univ + 1) = δ / 2 := by dsimp only [ε]; field_simp
  have hbound := h_eps ε hε
  linarith

/-- Explicit lower tail-envelope `liminf` inequality: for any norm-bounded sequence `xStarSeq`
converging pointwise to `xStar`, `dunfordChoquetIntegral ν f E xStar` is at most the `liminf` of
`dunfordChoquetIntegral ν f E (xStarSeq n)`. -/
theorem dunfordChoquetIntegral_le_liminf {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E)
    (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) {xStarSeq : ℕ → StrongDual ℝ X}
    {xStar : StrongDual ℝ X} (hbdd : Bornology.IsBounded (Set.range xStarSeq))
    (htend : ∀ x : X, Tendsto (fun k ↦ xStarSeq k x) atTop (𝓝 (xStar x))) :
    dunfordChoquetIntegral ν f E xStar ≤
      Filter.liminf (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) atTop := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  have hcont_below := (isContinuousFromBelow_and_isContinuous_of_subadditive hν hsub hcont).1
  have hbu := isBoundedUnder_dunfordChoquetIntegral hν hsub hf hE hnorm hbdd
  let g : Ω → ℝ := M • E.indicator fun ω ↦ ‖f ω‖
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω ↦
    smul_nonneg hM0 (indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω)
  have hg_int : IsChoquetIntegrable ν g :=
    (isChoquetIntegrableOn_iff.mp hnorm).smul_of_nonneg hν.isCapacity hM0
  let hLim : Ω → ℝ := E.indicator fun ω ↦ xStar (f ω)
  let lInd : ℕ → Ω → ℝ := fun n ↦ E.indicator (lowerWeakEnvelope f xStarSeq n)
  have hl_meas : ∀ n, Measurable (lInd n) := fun n ↦
    (measurable_lowerWeakEnvelope hf xStarSeq n).indicator hE
  have hl_int : ∀ n, IsChoquetIntegrable ν (lInd n) := fun n ↦
    isChoquetIntegrableOn_iff.mp (isChoquetIntegrableOn_lowerWeakEnvelope hν hsub hf hE hnorm
      hbdd n)
  have hl_abs : ∀ n ω, |lInd n ω| ≤ g ω := fun n ω ↦ by
    by_cases hω : ω ∈ E
    · simpa [lInd, g, hω] using abs_lowerWeakEnvelope_le hM n ω
    · simp [lInd, g, hω]
  have hl_mono : ∀ ω, Monotone (fun n ↦ lInd n ω) := fun ω m n hmn ↦ by
    by_cases hω : ω ∈ E
    · simpa [lInd, hω] using monotone_lowerWeakEnvelope f hbdd ω hmn
    · simp [lInd, hω]
  have hl_le_h : ∀ n ω, lInd n ω ≤ hLim ω := fun n ω ↦
    ge_of_tendsto (tendsto_indicator_lowerWeakEnvelope hbdd htend E ω)
      (eventually_atTop.mpr ⟨n, fun m hm ↦ hl_mono ω hm⟩)
  have hl_set_tend : ∀ t : ℝ,
      Tendsto (fun n ↦ ν {ω | t < lInd n ω}) atTop (𝓝 (choquetUpperProfile ν hLim t)) := by
    intro t
    have hU : (⋃ n, {ω | t < lInd n ω}) = {ω | t < hLim ω} := by
      ext ω
      simp only [mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨n, hn⟩ ↦ hn.trans_le (hl_le_h n ω), fun hlt ↦
        ((tendsto_indicator_lowerWeakEnvelope hbdd htend E ω).eventually (lt_mem_nhds hlt)).exists⟩
    rw [choquetUpperProfile_apply, ← hU]
    exact hcont_below.tendsto (fun n ↦ measurableSet_lt measurable_const (hl_meas n))
      fun _ _ hmn _ hω ↦ hω.trans_le (hl_mono _ hmn)
  have hl_tend_int : Tendsto (fun n ↦ choquetIntegral ν (lInd n)) atTop
      (𝓝 (dunfordChoquetIntegral ν f E xStar)) := by
    have h := tendsto_choquetIntegral_of_profile_tendsto hν hsub hl_meas hg_nonneg hg_int hl_abs
      hl_set_tend
    have hprof : (fun t ↦ choquetUpperProfile ν hLim t - ν Set.univ) =
        choquetLowerProfile ν hLim := by
      ext t
      rw [choquetUpperProfile_apply, choquetLowerProfile_apply]
    have hhLim_meas : Measurable hLim := (isWeaklyMeasurable_iff.mp hf xStar).indicator hE
    rwa [hprof, ← choquetIntegral_eq_add_profiles hν hhLim_meas,
      ← dunfordChoquetIntegral_apply] at h
  by_contra hlt
  push Not at hlt
  set ε := dunfordChoquetIntegral ν f E xStar -
    Filter.liminf (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) atTop
  have hε : 0 < ε := sub_pos.mpr hlt
  have hliminf_ge : dunfordChoquetIntegral ν f E xStar - ε / 2 ≤
      Filter.liminf (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) atTop := by
    refine le_liminf_of_le (IsBounded.isCobounded_ge hbu.1) ?_
    filter_upwards [hl_tend_int.eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε)))] with n hn
    have hseq_int : IsChoquetIntegrable ν (E.indicator fun ω ↦ xStarSeq n (f ω)) :=
      isChoquetIntegrableOn_iff.mp
        ((isWeaklyChoquetIntegrableOn_of_norm hν hsub hf hE hnorm).isChoquetIntegrableOn
          (xStarSeq n))
    have hle_l : lInd n ≤ E.indicator fun ω ↦ xStarSeq n (f ω) := fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [lInd, indicator_of_mem hω, lowerWeakEnvelope_apply]
        exact ciInf_le (bddBelow_tail_eval hM n ω) ⟨n, le_rfl⟩
      · simp [lInd, hω]
    exact hn.le.trans ((hl_int n).choquetIntegral_mono hν hseq_int hle_l)
  linarith

/-- Combining the upper `limsup` and lower `liminf` tail-envelope inequalities yields convergence
of `dunfordChoquetIntegral ν f E (xStarSeq n)` for every norm-bounded pointwise-convergent
sequence `xStarSeq`. -/
theorem tendsto_dunfordChoquetIntegral_of_forall_tendsto {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {E : Set Ω} (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E)
    {xStarSeq : ℕ → StrongDual ℝ X} {xStar : StrongDual ℝ X}
    (hbdd : Bornology.IsBounded (Set.range xStarSeq))
    (htend : ∀ x : X, Tendsto (fun k ↦ xStarSeq k x) atTop (𝓝 (xStar x))) :
    Tendsto (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) atTop
      (𝓝 (dunfordChoquetIntegral ν f E xStar)) := by
  have hbu := isBoundedUnder_dunfordChoquetIntegral hν hsub hf hE hnorm hbdd
  exact tendsto_of_le_liminf_of_limsup_le
    (dunfordChoquetIntegral_le_liminf hν hsub hcont hf hE hnorm hbdd htend)
    (limsup_dunfordChoquetIntegral_le hν hsub hcont hf hE hnorm hbdd htend)
    hbu.1 hbu.2

/-- Alternative derivation via the Choquet dominated convergence theorem: any norm-bounded
pointwise-convergent sequence `xStarSeq` satisfies
`dunfordChoquetIntegral ν f E (xStarSeq n) → dunfordChoquetIntegral ν f E xStar`. -/
theorem tendsto_dunfordChoquetIntegral_via_dominated {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {E : Set Ω} (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E)
    {xStarSeq : ℕ → StrongDual ℝ X} {xStar : StrongDual ℝ X}
    (hbdd : Bornology.IsBounded (Set.range xStarSeq))
    (htend : ∀ x : X, Tendsto (fun k ↦ xStarSeq k x) atTop (𝓝 (xStar x))) :
    Tendsto (fun n ↦ dunfordChoquetIntegral ν f E (xStarSeq n)) atTop
      (𝓝 (dunfordChoquetIntegral ν f E xStar)) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_bound_of_isBounded hbdd
  have hg : IsChoquetIntegrable ν (M • E.indicator fun ω ↦ ‖f ω‖) :=
    (isChoquetIntegrableOn_iff.mp hnorm).smul_of_nonneg hν.isCapacity hM0
  refine (tendsto_choquetIntegral_of_dominated hν hsub hcont
    (fun n ↦ (isWeaklyMeasurable_iff.mp hf (xStarSeq n)).indicator hE)
    (fun ω ↦ by
      by_cases hω : ω ∈ E
      · simpa [hω] using htend (f ω)
      · simp [hω])
    hg fun n ω ↦ ?_).2.2
  by_cases hω : ω ∈ E
  · simp only [indicator_of_mem hω, Pi.smul_apply, smul_eq_mul, ← Real.norm_eq_abs]
    exact ((xStarSeq n).le_opNorm (f ω)).trans
      (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
  · simp [hω]

/-- Sequential weak* continuity of the Dunford-Choquet integral on the entire dual of any real
Banach space `X`: if `ySeq` converges in `WeakDual ℝ X` to `y`, then
`dunfordChoquetIntegral ν f E (WeakDual.toStrongDual (ySeq n))` converges to
`dunfordChoquetIntegral ν f E (WeakDual.toStrongDual y)`. -/
theorem tendsto_dunfordChoquetIntegral_of_tendsto_weakDual [CompleteSpace X] {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {E : Set Ω} (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E)
    {ySeq : ℕ → WeakDual ℝ X} {y : WeakDual ℝ X} (hy : Tendsto ySeq atTop (𝓝 y)) :
    Tendsto (fun n ↦ dunfordChoquetIntegral ν f E (WeakDual.toStrongDual (ySeq n))) atTop
      (𝓝 (dunfordChoquetIntegral ν f E (WeakDual.toStrongDual y))) := by
  have hpt : ∀ x : X, Tendsto (fun n ↦ (WeakDual.toStrongDual (ySeq n)) x) atTop
      (𝓝 ((WeakDual.toStrongDual y) x)) := fun x ↦
    ((WeakDual.eval_continuous x).tendsto y).comp hy
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n ↦ WeakDual.toStrongDual (ySeq n)) fun x ↦ by
    obtain ⟨B, hB⟩ := (hpt x).norm.bddAbove_range
    exact ⟨B, fun n ↦ hB ⟨n, rfl⟩⟩
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ WeakDual.toStrongDual (ySeq n)) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
  exact tendsto_dunfordChoquetIntegral_of_forall_tendsto hν hsub hcont hf hE hnorm hbdd hpt

/-- Sequential continuity of `y ↦ dunfordChoquetIntegral ν f E (WeakDual.toStrongDual y)` on
`WeakDual ℝ X` for every real Banach space `X`. -/
theorem seqContinuous_dunfordChoquetIntegral_weakDual [CompleteSpace X] {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {E : Set Ω} (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) :
    SeqContinuous (fun y : WeakDual ℝ X ↦
      dunfordChoquetIntegral ν f E (WeakDual.toStrongDual y)) :=
  fun _ _ hy ↦ tendsto_dunfordChoquetIntegral_of_tendsto_weakDual hν hsub hcont hf hE hnorm hy

end TailEnvelopesAndSequential

section TopologicalContinuityRepairs

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Operator-norm continuity of `dunfordChoquetIntegral ν f E` on `StrongDual ℝ X` for every real
normed space `X`. -/
theorem continuous_dunfordChoquetIntegral_strongDual {ν : Set Ω → ℝ}
    (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {E : Set Ω} (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) :
    Continuous (dunfordChoquetIntegral ν f E) := by
  refine continuous_iff_seqContinuous.mpr fun xStarSeq xStar hx ↦ ?_
  have hbdd : Bornology.IsBounded (Set.range xStarSeq) := by
    obtain ⟨B, hB⟩ := hx.norm.bddAbove_range
    rw [isBounded_iff_forall_norm_le]
    exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB ⟨n, rfl⟩⟩
  have hpt : ∀ x : X, Tendsto (fun n ↦ xStarSeq n x) atTop (𝓝 (xStar x)) := fun x ↦
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto xStar).comp hx
  exact tendsto_dunfordChoquetIntegral_of_forall_tendsto hν hsub hcont hf hE hnorm hbdd hpt

/-- Topological weak* continuity of `dunfordChoquetIntegral ν f E` on every closed ball
`WeakDual.toStrongDual ⁻¹' Metric.closedBall xStar₀ r` when `X` is separable, via Banach-Alaoglu
compactness and metrizability of weak*-compact subsets. -/
theorem continuousOn_dunfordChoquetIntegral_weakDual_closedBall
    [TopologicalSpace.SeparableSpace X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E)
    (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) (xStar₀ : StrongDual ℝ X) (r : ℝ) :
    ContinuousOn
      (fun y : WeakDual ℝ X ↦ dunfordChoquetIntegral ν f E (WeakDual.toStrongDual y))
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall xStar₀ r) := by
  let K : Set (WeakDual ℝ X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall xStar₀ r
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall xStar₀ r
  let _ : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ X K hK_cpt
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun ySeq y hy ↦ ?_
  have hy_val : Tendsto (fun n ↦ (ySeq n : WeakDual ℝ X)) atTop (𝓝 (y : WeakDual ℝ X)) :=
    continuous_subtype_val.tendsto y |>.comp hy
  have hbdd : Bornology.IsBounded
      (Set.range fun n ↦ WeakDual.toStrongDual (ySeq n : WeakDual ℝ X)) :=
    Metric.isBounded_closedBall.subset (by rintro _ ⟨n, rfl⟩; exact (ySeq n).2)
  have hpt : ∀ x : X, Tendsto (fun n ↦ (WeakDual.toStrongDual (ySeq n : WeakDual ℝ X)) x) atTop
      (𝓝 ((WeakDual.toStrongDual (y : WeakDual ℝ X)) x)) := fun x ↦
    ((WeakDual.eval_continuous x).tendsto (y : WeakDual ℝ X)).comp hy_val
  exact tendsto_dunfordChoquetIntegral_of_forall_tendsto hν hsub hcont hf hE hnorm hbdd hpt

/-- Topological weak* continuity of `dunfordChoquetIntegral ν f E` on the closed dual unit ball
`WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1` when `X` is separable. -/
theorem continuousOn_dunfordChoquetIntegral_weakDual_unitClosedBall
    [TopologicalSpace.SeparableSpace X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E)
    (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) :
    ContinuousOn
      (fun y : WeakDual ℝ X ↦ dunfordChoquetIntegral ν f E (WeakDual.toStrongDual y))
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) :=
  continuousOn_dunfordChoquetIntegral_weakDual_closedBall hν hsub hcont hf hE hnorm 0 1

/-- Topological weak* continuity of `dunfordChoquetIntegral ν f E` on every operator-norm bounded
subset `S ⊆ WeakDual ℝ X` when `X` is separable. -/
theorem continuousOn_dunfordChoquetIntegral_weakDual_of_isBounded
    [TopologicalSpace.SeparableSpace X] {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν)
    (hsub : SetCapacity.IsSubadditive ν) (hcont : SetCapacity.IsContinuousFromAbove ν)
    {f : Ω → X} (hf : IsWeaklyMeasurable f) {E : Set Ω} (hE : MeasurableSet E)
    (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) {S : Set (WeakDual ℝ X)}
    (hS : Bornology.IsBounded S) :
    ContinuousOn
      (fun y : WeakDual ℝ X ↦ dunfordChoquetIntegral ν f E (WeakDual.toStrongDual y)) S := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ X)).mp hS
  exact (continuousOn_dunfordChoquetIntegral_weakDual_closedBall hν hsub hcont hf hE hnorm
    0 r).mono fun y hy ↦ hr hy

/-- Global topological weak* continuity of `dunfordChoquetIntegral ν f E` on `WeakDual ℝ X` when
`X` is finite-dimensional. -/
theorem continuous_dunfordChoquetIntegral_weakDual_of_finiteDimensional [FiniteDimensional ℝ X]
    {ν : Set Ω → ℝ} (hν : SetCapacity.IsMonotone ν) (hsub : SetCapacity.IsSubadditive ν)
    (hcont : SetCapacity.IsContinuousFromAbove ν) {f : Ω → X} (hf : IsWeaklyMeasurable f)
    {E : Set Ω} (hE : MeasurableSet E) (hnorm : IsChoquetIntegrableOn ν (fun ω ↦ ‖f ω‖) E) :
    Continuous
      (fun y : WeakDual ℝ X ↦ dunfordChoquetIntegral ν f E (WeakDual.toStrongDual y)) := by
  have : FiniteDimensional ℝ (WeakDual ℝ X) := StrongDual.toWeakDual.finiteDimensional
  let L : WeakDual ℝ X →ₗ[ℝ] StrongDual ℝ X :=
    { toFun := WeakDual.toStrongDual
      map_add' := map_add WeakDual.toStrongDual
      map_smul' := map_smul WeakDual.toStrongDual }
  have hto : Continuous (WeakDual.toStrongDual : WeakDual ℝ X → StrongDual ℝ X) :=
    L.continuous_of_finiteDimensional
  exact (continuous_dunfordChoquetIntegral_strongDual hν hsub hcont hf hE hnorm).comp hto

end TopologicalContinuityRepairs

section LpTwoCounterexample

/-- Decreasing positive weight sequence `w(n) = 1 / √(n + 1)` on `ℕ` used to build a submodular,
order-continuous sup-weight capacity whose scaled coordinate evaluations accumulate weakly* at `0`
on `ℓ²(ℕ, ℝ)`. -/
noncomputable def lpTwoCounterexampleWeight (n : ℕ) : ℝ :=
  1 / Real.sqrt ((n : ℝ) + 1)

theorem lpTwoCounterexampleWeight_def :
    lpTwoCounterexampleWeight = fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem lpTwoCounterexampleWeight_apply (n : ℕ) :
    lpTwoCounterexampleWeight n = 1 / Real.sqrt ((n : ℝ) + 1) := by
  rfl

/-- Sup-weight capacity `ν(A) = sup_{n ∈ A} (n + 1)^{-1/2}` (with `ν(∅) = 0`) on `ℕ`. -/
noncomputable def lpTwoCounterexampleCap : Set ℕ → ℝ :=
  SetCapacity.supWeightCapacity lpTwoCounterexampleWeight

theorem lpTwoCounterexampleCap_def :
    lpTwoCounterexampleCap = SetCapacity.supWeightCapacity lpTwoCounterexampleWeight := by
  rfl

@[simp, grind =]
theorem lpTwoCounterexampleCap_apply (A : Set ℕ) :
    lpTwoCounterexampleCap A = SetCapacity.supWeightCapacity lpTwoCounterexampleWeight A := by
  rfl

/-- Canonical unit-basis map `n ↦ e_n = lp.single 2 n 1` from `ℕ` into `ℓ²(ℕ, ℝ)`. -/
noncomputable def lpTwoBasisMap (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 n (1 : ℝ)

theorem lpTwoBasisMap_def :
    lpTwoBasisMap = fun n : ℕ ↦ lp.single 2 n (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem lpTwoBasisMap_apply (n : ℕ) :
    lpTwoBasisMap n = lp.single 2 n (1 : ℝ) := by
  rfl

/-- Scaled coordinate functional `y ↦ √(m + 1) * y_m` in `StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`. -/
noncomputable def lpTwoScaledCoord (m : ℕ) : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Real.sqrt ((m : ℝ) + 1) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 m

theorem lpTwoScaledCoord_def (m : ℕ) :
    lpTwoScaledCoord m = Real.sqrt ((m : ℝ) + 1) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 m := by
  rfl

@[simp, grind =]
theorem lpTwoScaledCoord_apply (m : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoScaledCoord m y = Real.sqrt ((m : ℝ) + 1) * y m := by
  simp [lpTwoScaledCoord_def]

private lemma lpTwoCounterexampleWeight_nonneg (n : ℕ) : 0 ≤ lpTwoCounterexampleWeight n := by
  rw [lpTwoCounterexampleWeight_apply]
  positivity

private lemma lpTwoCounterexampleWeight_le_one (n : ℕ) : lpTwoCounterexampleWeight n ≤ 1 := by
  rw [lpTwoCounterexampleWeight_apply, div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

private lemma bddAbove_range_lpTwoCounterexampleWeight :
    BddAbove (Set.range lpTwoCounterexampleWeight) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact lpTwoCounterexampleWeight_le_one n⟩

private lemma tendsto_lpTwoCounterexampleWeight_zero :
    Tendsto lpTwoCounterexampleWeight atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hcast
  rw [lpTwoCounterexampleWeight_def]
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt

/-- The Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is separable. -/
theorem separableSpace_lpTwo : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  lp.separableSpace (by norm_num)

/-- `lpTwoCounterexampleCap` is a monotone capacity on `ℕ`. -/
theorem isMonotone_lpTwoCounterexampleCap : SetCapacity.IsMonotone lpTwoCounterexampleCap :=
  SetCapacity.isMonotone_supWeightCapacity lpTwoCounterexampleWeight_nonneg
    bddAbove_range_lpTwoCounterexampleWeight

/-- `lpTwoCounterexampleCap` is submodular on `ℕ`. -/
theorem isSubmodular_lpTwoCounterexampleCap : SetCapacity.IsSubmodular lpTwoCounterexampleCap :=
  SetCapacity.isSubmodular_supWeightCapacity lpTwoCounterexampleWeight_nonneg
    bddAbove_range_lpTwoCounterexampleWeight

/-- `lpTwoCounterexampleCap` is subadditive on `ℕ`. -/
theorem isSubadditive_lpTwoCounterexampleCap : SetCapacity.IsSubadditive lpTwoCounterexampleCap :=
  isSubmodular_lpTwoCounterexampleCap.isSubadditive
    (SetCapacity.supWeightCapacity_empty lpTwoCounterexampleWeight)

/-- `lpTwoCounterexampleCap` is continuous from above on `ℕ`. -/
theorem isContinuousFromAbove_lpTwoCounterexampleCap :
    SetCapacity.IsContinuousFromAbove lpTwoCounterexampleCap :=
  SetCapacity.isContinuousFromAbove_supWeightCapacity lpTwoCounterexampleWeight_nonneg
    tendsto_lpTwoCounterexampleWeight_zero

/-- `lpTwoCounterexampleCap` is order-continuous on `ℕ`. -/
theorem isContinuous_lpTwoCounterexampleCap : SetCapacity.IsContinuous lpTwoCounterexampleCap :=
  SetCapacity.isContinuous_supWeightCapacity lpTwoCounterexampleWeight_nonneg
    tendsto_lpTwoCounterexampleWeight_zero

/-- `lpTwoCounterexampleCap` is genuinely non-additive on `ℕ` (`ν({0} ∪ {1}) = 1 < 1 + 1/√2`). -/
theorem not_isAdditive_lpTwoCounterexampleCap :
    ¬ SetCapacity.IsAdditive lpTwoCounterexampleCap := by
  intro hadd
  have heq := SetCapacity.isAdditive_iff.mp hadd (A := {0}) (B := {1}) trivial trivial (by simp)
  have hu : lpTwoCounterexampleCap ({0} ∪ {1}) =
      max (lpTwoCounterexampleCap {0}) (lpTwoCounterexampleCap {1}) :=
    SetCapacity.supWeightCapacity_union lpTwoCounterexampleWeight_nonneg
      bddAbove_range_lpTwoCounterexampleWeight {0} {1}
  rw [hu, lpTwoCounterexampleCap_apply, lpTwoCounterexampleCap_apply,
    SetCapacity.supWeightCapacity_singleton, SetCapacity.supWeightCapacity_singleton] at heq
  have h0 : lpTwoCounterexampleWeight 0 = 1 := by simp [lpTwoCounterexampleWeight_apply]
  have h1_pos : 0 < lpTwoCounterexampleWeight 1 := by
    rw [lpTwoCounterexampleWeight_apply]; positivity
  have h1_le : lpTwoCounterexampleWeight 1 ≤ 1 := lpTwoCounterexampleWeight_le_one 1
  rw [h0, max_eq_left h1_le] at heq
  linarith

/-- `lpTwoBasisMap` is weakly measurable with respect to the discrete `σ`-algebra on `ℕ`. -/
theorem isWeaklyMeasurable_lpTwoBasisMap : IsWeaklyMeasurable lpTwoBasisMap :=
  isWeaklyMeasurable_iff.mpr fun _ ↦ measurable_of_countable _

/-- The pointwise norm `n ↦ ‖lpTwoBasisMap n‖` is identically `1` and hence Choquet integrable on
`Set.univ` with respect to `lpTwoCounterexampleCap`. -/
theorem isChoquetIntegrableOn_norm_lpTwoBasisMap :
    IsChoquetIntegrableOn lpTwoCounterexampleCap (fun n ↦ ‖lpTwoBasisMap n‖) Set.univ := by
  have hnorm : (fun n : ℕ ↦ ‖lpTwoBasisMap n‖) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    simp [lpTwoBasisMap_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  rw [isChoquetIntegrableOn_iff, indicator_univ, hnorm]
  exact isChoquetIntegrable_const isMonotone_lpTwoCounterexampleCap 1

/-- At every scaled coordinate functional `lpTwoScaledCoord m`, the Dunford-Choquet integral of
`lpTwoBasisMap` on `Set.univ` equals `1`. -/
theorem dunfordChoquetIntegral_lpTwoScaledCoord (m : ℕ) :
    dunfordChoquetIntegral lpTwoCounterexampleCap lpTwoBasisMap Set.univ (lpTwoScaledCoord m) =
      1 := by
  rw [dunfordChoquetIntegral_univ]
  have hind : (fun n : ℕ ↦ lpTwoScaledCoord m (lpTwoBasisMap n)) =
      ({m} : Set ℕ).indicator (fun _ ↦ Real.sqrt ((m : ℝ) + 1)) := by
    ext n
    by_cases hnm : n = m
    · subst hnm
      simp [lpTwoScaledCoord_apply, lpTwoBasisMap_apply]
    · simp [lpTwoScaledCoord_apply, lpTwoBasisMap_apply, hnm]
  have hpos : 0 < Real.sqrt ((m : ℝ) + 1) := by positivity
  rw [hind, choquetIntegral_indicator_const_of_nonneg isMonotone_lpTwoCounterexampleCap hpos.le,
    lpTwoCounterexampleCap_apply, SetCapacity.supWeightCapacity_singleton,
    lpTwoCounterexampleWeight_apply]
  exact mul_one_div_cancel hpos.ne'

/-- In `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`, `0` belongs to the weak* closure of the sequence of
scaled coordinate functionals `WeakDual.toStrongDual.symm (lpTwoScaledCoord m)`, because every
finite family in `ℓ²(ℕ, ℝ)` is square-summable whereas `∑_{m=0}^∞ (m + 1)⁻¹` diverges. -/
theorem zero_mem_closure_range_lpTwoScaledCoord :
    (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∈
      closure (Set.range fun m : ℕ ↦ WeakDual.toStrongDual.symm (lpTwoScaledCoord m)) := by
  classical
  rw [mem_closure_iff_nhds]
  intro U hU
  have hemb : Topology.IsEmbedding
      (fun (φ : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (y : lp (fun _ : ℕ ↦ ℝ) 2) ↦ φ y) :=
    WeakBilin.isEmbedding ContinuousLinearMap.coe_injective
  rw [hemb.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  have h0 : (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) y) =
      (0 : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) := rfl
  rw [h0, nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, t, ht, htV⟩ := hV
  have hex_r : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2, ∃ r : ℝ, 0 < r ∧
      (y ∈ I → Metric.ball (0 : ℝ) r ⊆ t y) := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ht y)
      exact ⟨r, hr, fun _ ↦ hsub⟩
    · exact ⟨1, one_pos, fun h ↦ False.elim (hy h)⟩
  choose r hr_pos hr_sub using hex_r
  let ε : ℝ := (insert 0 I).inf' (Finset.insert_nonempty 0 I) r
  have hε_pos : 0 < ε :=
    (Finset.lt_inf'_iff (Finset.insert_nonempty 0 I)).mpr fun y _ ↦ hr_pos y
  have hε_le : ∀ y ∈ I, ε ≤ r y := fun y hy ↦
    Finset.inf'_le r (Finset.mem_insert_of_mem hy)
  have hex_m : ∃ m : ℕ, ∀ y ∈ I, |lpTwoScaledCoord m y| < ε := by
    by_contra hall
    push Not at hall
    choose y hyI hy_ge using hall
    have hsum_sq : Summable (fun m : ℕ ↦ ∑ z ∈ I, ‖z m‖ ^ (2 : ℝ)) :=
      summable_sum fun z _ ↦ z.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hle_term : ∀ m : ℕ, ε ^ 2 * ((m : ℝ) + 1)⁻¹ ≤ ∑ z ∈ I, ‖z m‖ ^ (2 : ℝ) := by
      intro m
      have hm_pos : 0 < (m : ℝ) + 1 := by positivity
      have h1 : ε ≤ Real.sqrt ((m : ℝ) + 1) * |y m m| := by
        have h2 := hy_ge m
        rwa [lpTwoScaledCoord_apply, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hm_pos)] at h2
      have hsq : ε ^ 2 ≤ ((m : ℝ) + 1) * |y m m| ^ 2 := by
        calc ε ^ 2 ≤ (Real.sqrt ((m : ℝ) + 1) * |y m m|) ^ 2 :=
              pow_le_pow_left₀ hε_pos.le h1 2
          _ = Real.sqrt ((m : ℝ) + 1) ^ 2 * |y m m| ^ 2 := mul_pow _ _ 2
          _ = ((m : ℝ) + 1) * |y m m| ^ 2 := by rw [Real.sq_sqrt hm_pos.le]
      have hdiv : ε ^ 2 * ((m : ℝ) + 1)⁻¹ ≤ ‖y m m‖ ^ (2 : ℝ) := by
        rw [Real.rpow_two, Real.norm_eq_abs]
        exact (div_le_iff₀ hm_pos).mpr (by linarith)
      refine hdiv.trans
        (Finset.single_le_sum (f := fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖z m‖ ^ (2 : ℝ))
          (fun z _ ↦ by positivity) (hyI m))
    have hsum_inv : Summable (fun m : ℕ ↦ ε ^ 2 * ((m : ℝ) + 1)⁻¹) :=
      Summable.of_nonneg_of_le (fun m ↦ by positivity) hle_term hsum_sq
    have hsum_one_div : Summable (fun m : ℕ ↦ (1 / (m + 1) : ℝ)) := by
      have hmul := hsum_inv.mul_left (ε ^ 2)⁻¹
      have heq : (fun m : ℕ ↦ (ε ^ 2)⁻¹ * (ε ^ 2 * ((m : ℝ) + 1)⁻¹)) =
          fun m : ℕ ↦ (1 / (m + 1) : ℝ) := by
        ext m
        have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε_pos.ne'
        field_simp
      rwa [heq] at hmul
    have hnot : ¬ Summable (fun m : ℕ ↦ (1 / (m + 1) : ℝ)) := by
      exact_mod_cast mt (_root_.summable_nat_add_iff 1).1 Real.not_summable_one_div_natCast
    exact hnot hsum_one_div
  obtain ⟨m, hm⟩ := hex_m
  refine ⟨WeakDual.toStrongDual.symm (lpTwoScaledCoord m), ?_, m, rfl⟩
  apply hVU
  apply htV
  intro y hy
  apply hr_sub y hy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  dsimp only
  rw [WeakDual.symm_toStrongDual, StrongDual.toWeakDual_apply]
  exact (hm y hy).trans_le (hε_le y hy)

/-- Although `lp (fun _ : ℕ ↦ ℝ) 2` is a separable Banach space and `lpTwoCounterexampleCap` and
`lpTwoBasisMap` satisfy all hypotheses of weak* sequential continuity, the Dunford-Choquet
integral `y ↦ dunfordChoquetIntegral lpTwoCounterexampleCap lpTwoBasisMap Set.univ y.toStrongDual`
is not weak* continuous at `0`. -/
theorem not_continuousAt_dunfordChoquetIntegral_weakDual_lpTwo_zero :
    ¬ ContinuousAt
      (fun y : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
        dunfordChoquetIntegral lpTwoCounterexampleCap lpTwoBasisMap Set.univ
          (WeakDual.toStrongDual y))
      0 := by
  intro hcont
  let F : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) → ℝ := fun y ↦
    dunfordChoquetIntegral lpTwoCounterexampleCap lpTwoBasisMap Set.univ (WeakDual.toStrongDual y)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [map_zero]
    exact dunfordChoquetIntegral_map_zero isMonotone_lpTwoCounterexampleCap.isCapacity
      lpTwoBasisMap Set.univ
  have hnhds : F ⁻¹' Metric.ball (0 : ℝ) (1 / 2) ∈
      𝓝 (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    apply hcont.preimage_mem_nhds
    change Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (F 0)
    rw [hF0]
    exact Metric.ball_mem_nhds 0 (by norm_num)
  obtain ⟨_, ⟨hy_ball, m, rfl⟩⟩ :=
    mem_closure_iff_nhds.mp zero_mem_closure_range_lpTwoScaledCoord _ hnhds
  have hFm : F (WeakDual.toStrongDual.symm (lpTwoScaledCoord m)) = 1 := by
    simpa [F] using dunfordChoquetIntegral_lpTwoScaledCoord m
  rw [Set.mem_preimage, hFm, Metric.mem_ball, Real.dist_eq] at hy_ball
  norm_num at hy_ball

/-- Global weak* continuity of `dunfordChoquetIntegral` on `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`
fails for `lpTwoCounterexampleCap` and `lpTwoBasisMap`. -/
theorem not_continuous_dunfordChoquetIntegral_weakDual_lpTwo :
    ¬ Continuous
      (fun y : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
        dunfordChoquetIntegral lpTwoCounterexampleCap lpTwoBasisMap Set.univ
          (WeakDual.toStrongDual y)) :=
  fun h ↦ not_continuousAt_dunfordChoquetIntegral_weakDual_lpTwo_zero h.continuousAt

/-- Joint summary on `X = lp (fun _ : ℕ ↦ ℝ) 2`: completeness, separability, measurability of
`Set.univ`, monotonicity, submodularity, subadditivity, continuity from above, non-additivity of
`lpTwoCounterexampleCap`, weak measurability and norm-Choquet integrability of `lpTwoBasisMap`,
sequential weak* continuity on all of `WeakDual ℝ X`, weak* continuity on the closed dual unit
ball, and failure of topological weak* continuity at `0`. -/
theorem lpTwoCounterexample_summary :
    CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      MeasurableSet (Set.univ : Set ℕ) ∧
      SetCapacity.IsMonotone lpTwoCounterexampleCap ∧
      SetCapacity.IsSubmodular lpTwoCounterexampleCap ∧
      SetCapacity.IsSubadditive lpTwoCounterexampleCap ∧
      SetCapacity.IsContinuousFromAbove lpTwoCounterexampleCap ∧
      ¬ SetCapacity.IsAdditive lpTwoCounterexampleCap ∧
      IsWeaklyMeasurable lpTwoBasisMap ∧
      IsChoquetIntegrableOn lpTwoCounterexampleCap (fun n ↦ ‖lpTwoBasisMap n‖) Set.univ ∧
      SeqContinuous (fun y : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
        dunfordChoquetIntegral lpTwoCounterexampleCap lpTwoBasisMap Set.univ
          (WeakDual.toStrongDual y)) ∧
      ContinuousOn (fun y : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
        dunfordChoquetIntegral lpTwoCounterexampleCap lpTwoBasisMap Set.univ
          (WeakDual.toStrongDual y))
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1) ∧
      ¬ ContinuousAt (fun y : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦
        dunfordChoquetIntegral lpTwoCounterexampleCap lpTwoBasisMap Set.univ
          (WeakDual.toStrongDual y)) 0 := by
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := separableSpace_lpTwo
  exact ⟨inferInstance, separableSpace_lpTwo, MeasurableSet.univ,
    isMonotone_lpTwoCounterexampleCap, isSubmodular_lpTwoCounterexampleCap,
    isSubadditive_lpTwoCounterexampleCap, isContinuousFromAbove_lpTwoCounterexampleCap,
    not_isAdditive_lpTwoCounterexampleCap, isWeaklyMeasurable_lpTwoBasisMap,
    isChoquetIntegrableOn_norm_lpTwoBasisMap,
    seqContinuous_dunfordChoquetIntegral_weakDual isMonotone_lpTwoCounterexampleCap
      isSubadditive_lpTwoCounterexampleCap isContinuousFromAbove_lpTwoCounterexampleCap
      isWeaklyMeasurable_lpTwoBasisMap MeasurableSet.univ isChoquetIntegrableOn_norm_lpTwoBasisMap,
    continuousOn_dunfordChoquetIntegral_weakDual_unitClosedBall isMonotone_lpTwoCounterexampleCap
      isSubadditive_lpTwoCounterexampleCap isContinuousFromAbove_lpTwoCounterexampleCap
      isWeaklyMeasurable_lpTwoBasisMap MeasurableSet.univ isChoquetIntegrableOn_norm_lpTwoBasisMap,
    not_continuousAt_dunfordChoquetIntegral_weakDual_lpTwo_zero⟩

end LpTwoCounterexample

end Papers.arxiv_2606_15170

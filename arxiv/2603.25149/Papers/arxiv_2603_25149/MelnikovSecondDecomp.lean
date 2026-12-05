/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25149.MelnikovSecondTrig

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ODE Smoothness Bridge and Second-Order Frequency Decomposition (`lem4`–`lem6`, `prop3`)

Formalization under standard Lean axioms inside `namespace Papers.arxiv_2603_25149` of:

1. `C^3` spatial smoothness and joint `(θ, y)` continuity of `iteratedDeriv j` (`j ≤ 3`) for the
   two-zone reduced Abel perturbation fields `reducedPert{1,2}{Plus,Minus}` on sign-definite rays
   `Iio 0` and `Ioi 0`.
2. Explicit secular and harmonic decompositions (`lem4`, `lem5`, `lem6`, repaired `equa18`, and
   `prop3`/`equa27`) of `m2Plus` and `m2Minus`, together with triangular downward-recursion solvers
   establishing exact algebraic independence of the secular parameters `(c₂, ..., cₘ)` and
   high-frequency coefficients `(a_{m+1}^±, ..., a_{2m-1}^±; b_{m+1}^±, ..., b_{2m-1}^±)`.

## Main declarations

* `contDiffOn_abs_rpow_of_ne_zero`, `continuousOn_iteratedDeriv_add_mul_abs_rpow`,
  `reducedPert_contDiffOn_and_iteratedDeriv_cont`: ODE regularity hypotheses for two-zone
  Melnikov bifurcation.
* `downwardCoeffSeq`, `downwardCoeffSeq_eq_step`: generic finite-horizon upper-triangular solver.
* `prop3QSum`, `prop3C`, `lem4_eq`, `prop3CRealize`, `prop3C_prop3CRealize`: Lemma `lem4` and
  secular coefficient surjectivity on `Icc 2 m`.
* `highCrossCoeff`, `rQuotLowA`, `rQuotLowB`, `m2Plus_eq_decomp`, `m2Minus_eq_decomp`,
  `highCrossRealize`, `highCrossCoeff_highCrossRealize`, `prop3_decomp`: Lemmas `lem5`–`lem6`
  and Proposition `prop3` (`equa27`).

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`), and `\label{prop3}`.

## Formalization Notes

* `\label{equa18}`, and `\label{prop3}` contain an extraneous index
  factor `i` in the cosine-cosine / cosine-sine cross sums (which gives coefficient `r / l` rather
  than `(l + i) / l * i` at `m ≥ 3` and alters the explicit `prop3` scaling of `a_k^±, b_k^±` for
  `m + 1 ≤ k ≤ 2m - 1`). We formalize the exact, sharp decomposition via `highCrossCoeff` and
  downward triangular realization, matching `equa27` whenever `Qtilde₁.aP m ≠ 0`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set

namespace Papers.arxiv_2603_25149

/-! ### 1. ODE Regularity Bridge for Two-Zone Perturbation Fields -/

section ODERegularityBridge

/-- On any set `Ω ⊆ ℝ \ {0}`, `y ↦ |y| ^ α` is `ContDiffOn ℝ K` for every `K : ℕ`. -/
theorem contDiffOn_abs_rpow_of_ne_zero {Ω : Set ℝ} (hΩ : ∀ y ∈ Ω, y ≠ 0) (α : ℝ) (K : ℕ) :
    ContDiffOn ℝ K (fun y : ℝ ↦ |y| ^ α) Ω := by
  have hcd := Real.contDiffOn_rpow_affine (K := K) (A := fun _ : ℝ ↦ (0 : ℝ))
    (B := fun _ : ℝ ↦ (1 : ℝ)) (E' := Set.univ) (U := Ω) contDiffOn_const contDiffOn_const
    (fun _ _ y hy ↦ by simp [hΩ y hy]) α
  have hcomp : ContDiffOn ℝ K (fun y : ℝ ↦ (Function.uncurry
      (fun (_ y' : ℝ) ↦ |(0 : ℝ) + y' * 1| ^ α)) (0, y)) Ω :=
    hcd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ ⟨trivial, hy⟩
  refine hcomp.congr fun y _ ↦ ?_
  simp

/-- Joint continuity of `iteratedDeriv j (fun y ↦ f q.1 + g q.1 * |y| ^ α) q.2` on `S ×ˢ Ω` when
`f, g` are continuous on `ℝ` and `0 ∉ Ω`. -/
theorem continuousOn_iteratedDeriv_add_mul_abs_rpow {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (α : ℝ) (j : ℕ) (S Ω : Set ℝ) (hΩ : ∀ y ∈ Ω, y ≠ 0) :
    ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv j (fun y ↦ f q.1 + g q.1 * |y| ^ α) q.2)
      (S ×ˢ Ω) := by
  have heq : ∀ q ∈ S ×ˢ Ω,
      iteratedDeriv j (fun y ↦ f q.1 + g q.1 * |y| ^ α) q.2 =
        if j = 0 then f q.1 + g q.1 * |q.2| ^ α
        else g q.1 * ((∏ m ∈ Finset.range j, (α - m)) * |q.2| ^ α * (1 / q.2) ^ j) := by
    intro q hq
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hne : (0 : ℝ) + q.2 * 1 ≠ 0 := by simp [hΩ q.2 hq.2]
      have hr := Real.iteratedDeriv_rpow_affine (A := fun _ : ℝ ↦ (0 : ℝ))
        (B := fun _ : ℝ ↦ (1 : ℝ)) (t := 0) (β := α) j hne
      have hfn : (fun y' : ℝ ↦ |(0 : ℝ) + y' * 1| ^ α) = fun y' : ℝ ↦ |y'| ^ α := by
        ext y'; simp
      rw [hfn, zero_add, mul_one] at hr
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj.ne'), iteratedDeriv_const_add hj,
        iteratedDeriv_const_mul_field, hr]
  refine ContinuousOn.congr ?_ heq
  split_ifs
  · have hf1 : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1) (S ×ˢ Ω) :=
      (hf.comp continuous_fst).continuousOn
    have hg1 : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1) (S ×ˢ Ω) :=
      (hg.comp continuous_fst).continuousOn
    have hy : ContinuousOn (fun q : ℝ × ℝ ↦ |q.2| ^ α) (S ×ˢ Ω) :=
      (continuousOn_snd.abs).rpow_const fun _ hq ↦ Or.inl (abs_pos.mpr (hΩ _ hq.2)).ne'
    exact hf1.add (hg1.mul hy)
  · have hq0 : ∀ q ∈ S ×ˢ Ω, q.2 ≠ 0 := fun _ hq ↦ hΩ _ hq.2
    have hg1 : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1) (S ×ˢ Ω) :=
      (hg.comp continuous_fst).continuousOn
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ |q.2| ^ α) (S ×ˢ Ω) :=
      (continuousOn_snd.abs).rpow_const fun _ hq ↦ Or.inl (abs_pos.mpr (hΩ _ hq.2)).ne'
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ (1 / q.2) ^ j) (S ×ˢ Ω) :=
      (continuousOn_const.div continuousOn_snd hq0).pow j
    exact hg1.mul ((continuousOn_const.mul h1).mul h2)

/-- Combined `ContDiffOn ℝ 3` and joint `iteratedDeriv` continuity (`j ≤ 3`) for any two-zone
perturbation `P.eval{Plus,Minus} m θ + Q.eval{Plus,Minus} m θ * |y| ^ α` on `Icc a b ×ˢ Ω`. -/
theorem reducedPert_contDiffOn_and_iteratedDeriv_cont (m : ℕ) (P Q : TwoZoneTrigCoeffs) (α : ℝ)
    (a b : ℝ) {Ω : Set ℝ} (hΩ : ∀ y ∈ Ω, y ≠ 0) :
    (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert1Plus m P Q α t) Ω) ∧
      (∀ j ≤ 3, ContinuousOn
        (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert1Plus m P Q α q.1) q.2) (Icc a b ×ˢ Ω)) ∧
      (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert1Minus m P Q α t) Ω) ∧
      (∀ j ≤ 3, ContinuousOn
        (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert1Minus m P Q α q.1) q.2) (Icc a b ×ˢ Ω)) ∧
      (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert2Plus m P Q α t) Ω) ∧
      (∀ j ≤ 3, ContinuousOn
        (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert2Plus m P Q α q.1) q.2) (Icc a b ×ˢ Ω)) ∧
      (∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert2Minus m P Q α t) Ω) ∧
      (∀ j ≤ 3, ContinuousOn
        (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert2Minus m P Q α q.1) q.2)
        (Icc a b ×ˢ Ω)) := by
  have hp1_sm : ∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert1Plus m P Q α t) Ω := by
    intro t _
    have hfun : reducedPert1Plus m P Q α t = fun y ↦ P.evalPlus m t + Q.evalPlus m t * |y| ^ α :=
      funext (reducedPert1Plus_apply m P Q α t)
    rw [hfun]
    exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_abs_rpow_of_ne_zero hΩ α 3))
  have hm1_sm : ∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert1Minus m P Q α t) Ω := by
    intro t _
    have hfun : reducedPert1Minus m P Q α t =
        fun y ↦ P.evalMinus m t + Q.evalMinus m t * |y| ^ α :=
      funext (reducedPert1Minus_apply m P Q α t)
    rw [hfun]
    exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_abs_rpow_of_ne_zero hΩ α 3))
  have hp1_fn : ∀ t : ℝ, reducedPert1Plus m P Q α t =
      fun y ↦ trigPoly m P.aP P.bP t + trigPoly m Q.aP Q.bP t * |y| ^ α := fun t ↦
    funext fun y ↦ by
      rw [reducedPert1Plus_apply, TwoZoneTrigCoeffs.evalPlus_apply,
        TwoZoneTrigCoeffs.evalPlus_apply]
  have hm1_fn : ∀ t : ℝ, reducedPert1Minus m P Q α t =
      fun y ↦ trigPoly m P.aM P.bM t + trigPoly m Q.aM Q.bM t * |y| ^ α := fun t ↦
    funext fun y ↦ by
      rw [reducedPert1Minus_apply, TwoZoneTrigCoeffs.evalMinus_apply,
        TwoZoneTrigCoeffs.evalMinus_apply]
  have hp2_fn : ∀ t : ℝ, reducedPert2Plus m P Q α t = reducedPert1Plus m P Q α t := fun t ↦
    funext fun y ↦ by rw [reducedPert2Plus_apply, reducedPert1Plus_apply]
  have hm2_fn : ∀ t : ℝ, reducedPert2Minus m P Q α t = reducedPert1Minus m P Q α t := fun t ↦
    funext fun y ↦ by rw [reducedPert2Minus_apply, reducedPert1Minus_apply]
  have hp1_c : ∀ j ≤ 3, ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert1Plus m P Q α q.1) q.2) (Icc a b ×ˢ Ω) := by
    intro j _
    simp_rw [hp1_fn]
    exact continuousOn_iteratedDeriv_add_mul_abs_rpow
      (contDiff_trigPoly m P.aP P.bP (n := 0)).continuous
      (contDiff_trigPoly m Q.aP Q.bP (n := 0)).continuous α j (Icc a b) Ω hΩ
  have hm1_c : ∀ j ≤ 3, ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert1Minus m P Q α q.1) q.2) (Icc a b ×ˢ Ω) := by
    intro j _
    simp_rw [hm1_fn]
    exact continuousOn_iteratedDeriv_add_mul_abs_rpow
      (contDiff_trigPoly m P.aM P.bM (n := 0)).continuous
      (contDiff_trigPoly m Q.aM Q.bM (n := 0)).continuous α j (Icc a b) Ω hΩ
  have hp2_sm : ∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert2Plus m P Q α t) Ω :=
    fun t ht ↦ by simp_rw [hp2_fn]; exact hp1_sm t ht
  have hp2_c : ∀ j ≤ 3, ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert2Plus m P Q α q.1) q.2) (Icc a b ×ˢ Ω) :=
    fun j hj ↦ by simp_rw [hp2_fn]; exact hp1_c j hj
  have hm2_sm : ∀ t ∈ Icc a b, ContDiffOn ℝ (3 : ℕ) (reducedPert2Minus m P Q α t) Ω :=
    fun t ht ↦ by simp_rw [hm2_fn]; exact hm1_sm t ht
  have hm2_c : ∀ j ≤ 3, ContinuousOn
      (fun q : ℝ × ℝ ↦ iteratedDeriv j (reducedPert2Minus m P Q α q.1) q.2) (Icc a b ×ˢ Ω) :=
    fun j hj ↦ by simp_rw [hm2_fn]; exact hm1_c j hj
  exact ⟨hp1_sm, hp1_c, hm1_sm, hm1_c, hp2_sm, hp2_c, hm2_sm, hm2_c⟩

end ODERegularityBridge

/-! ### 2. Generic Downward Upper-Triangular Solver -/

section DownwardSolver

/-- Upper-triangular downward-sweep sequence writing `k = m - d` at step `d + 1` for
`d = 0, ..., m - 2`. -/
def downwardCoeffSeq (m : ℕ) (step : (ℕ → ℝ) → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | d + 1 =>
    let prev := downwardCoeffSeq m step d
    let k := m - d
    fun j ↦ if j = k then step prev k else prev j

theorem downwardCoeffSeq_zero_step (m : ℕ) (step : (ℕ → ℝ) → ℕ → ℝ) :
    downwardCoeffSeq m step 0 = fun _ ↦ 0 := by rfl

theorem downwardCoeffSeq_succ (m : ℕ) (step : (ℕ → ℝ) → ℕ → ℝ) (d : ℕ) (j : ℕ) :
    downwardCoeffSeq m step (d + 1) j =
      if j = m - d then step (downwardCoeffSeq m step d) (m - d)
      else downwardCoeffSeq m step d j := by rfl

theorem downwardCoeffSeq_eq_zero_of_lt {m : ℕ} (step : (ℕ → ℝ) → ℕ → ℝ) :
    ∀ d j : ℕ, j < m + 1 - d → downwardCoeffSeq m step d j = 0
  | 0, _, _ => rfl
  | d + 1, j, hj => by
    have hne : j ≠ m - d := by omega
    rw [downwardCoeffSeq_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    exact downwardCoeffSeq_eq_zero_of_lt step d j (by omega)

theorem downwardCoeffSeq_stable {m : ℕ} (step : (ℕ → ℝ) → ℕ → ℝ) :
    ∀ {d d' j : ℕ}, d ≤ d' → d' < m → m + 1 - d ≤ j →
      downwardCoeffSeq m step d' j = downwardCoeffSeq m step d j
  | 0, 0, _, _, _, _ => rfl
  | _ + 1, 0, _, hd, _, _ => by omega
  | d, d' + 1, j, hd, hd', hj => by
    rcases eq_or_lt_of_le hd with rfl | hlt
    · rfl
    · have hne : j ≠ m - d' := by omega
      rw [downwardCoeffSeq_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact downwardCoeffSeq_stable step (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hd') hj

/-- Any strictly upper-triangular step function `step` (depending only on values at indices
`l ∈ [k + 1 .. m]`) has a fixed solution `downwardCoeffSeq m step (m - 1)` on `Finset.Icc 2 m`
whose entries outside `[2 .. m]` vanish. -/
theorem downwardCoeffSeq_spec {m : ℕ} (step : (ℕ → ℝ) → ℕ → ℝ)
    (hdep : ∀ (u v : ℕ → ℝ) (k : ℕ), 2 ≤ k → k ≤ m →
      (∀ l, k < l → l ≤ m → u l = v l) → step u k = step v k) :
    let w := downwardCoeffSeq m step (m - 1)
    (∀ j, j < 2 ∨ m < j → w j = 0) ∧
      (∀ k ∈ Finset.Icc 2 m, w k = step w k) := by
  intro w
  refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · rcases hj with hj2 | hjm
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · exact downwardCoeffSeq_eq_zero_of_lt step (m - 1) j (by omega)
    · have aux : ∀ d, m < j → downwardCoeffSeq m step d j = 0 := fun d hj' ↦ by
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [downwardCoeffSeq_succ, ite_eq_right_iff.mpr (by omega)]
          exact ih
      exact aux (m - 1) hjm
  · obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
    have hd_lt : m - k < m - 1 := by omega
    have hm_lt : m - 1 < m := by omega
    have hidx : m - (m - k) = k := by omega
    have hst := downwardCoeffSeq_stable step (Nat.succ_le_of_lt hd_lt) hm_lt
      (j := k) (by omega : m + 1 - (m - k + 1) ≤ k)
    dsimp only [w]
    rw [hst, downwardCoeffSeq_succ, hidx, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    refine hdep (downwardCoeffSeq m step (m - k)) w k hk2 hkm fun l hkl hlm ↦ ?_
    exact (downwardCoeffSeq_stable step (Nat.le_of_lt hd_lt) hm_lt
      (by omega : m + 1 - (m - k) ≤ l)).symm

end DownwardSolver

/-! ### 3. Secular Terms (`lem4`), Cross-Harmonics (`lem5`–`lem6`), and `prop3` -/

section SecondOrderDecomp

/-- Cumulative Chebyshev coefficient sum `∑_{k ∈ [i + 1 .. m], Even (k - (i + 1))} q k`. -/
def prop3QSum (m : ℕ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc (i + 1) m).filter (fun k ↦ Even (k - (i + 1))), q k

theorem prop3QSum_def (m : ℕ) (q : ℕ → ℝ) (i : ℕ) :
    prop3QSum m q i = ∑ k ∈ (Finset.Icc (i + 1) m).filter (fun k ↦ Even (k - (i + 1))), q k :=
  by rfl

@[simp, grind =]
theorem prop3QSum_apply (m : ℕ) (q : ℕ → ℝ) (i : ℕ) :
    prop3QSum m q i = ∑ k ∈ (Finset.Icc (i + 1) m).filter (fun k ↦ Even (k - (i + 1))), q k :=
  by rfl

theorem prop3QSum_top {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) :
    prop3QSum m q (m - 1) = q m := by
  have hsub : (Finset.Icc (m - 1 + 1) m).filter (fun k ↦ Even (k - (m - 1 + 1))) = {m} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; omega
    · intro hkm; subst hkm
      have h0 : k - (k - 1 + 1) = 0 := by omega
      exact ⟨⟨by omega, le_rfl⟩, by rw [h0]; simp⟩
  rw [prop3QSum_apply, hsub, Finset.sum_singleton]

theorem prop3QSum_split {m : ℕ} (q : ℕ → ℝ) {i : ℕ} (hi : i + 1 ≤ m) :
    prop3QSum m q i = q (i + 1) +
      ∑ k ∈ (Finset.Icc (i + 2) m).filter (fun k ↦ Even (k - (i + 1))), q k := by
  have hsub : (Finset.Icc (i + 1) m).filter (fun k ↦ Even (k - (i + 1))) =
      insert (i + 1) ((Finset.Icc (i + 2) m).filter (fun k ↦ Even (k - (i + 1)))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hev⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, h2⟩, hev⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hev⟩)
      · exact ⟨⟨le_rfl, hi⟩, by simp⟩
      · exact ⟨⟨by omega, h2⟩, hev⟩
  have hnot : i + 1 ∉ (Finset.Icc (i + 2) m).filter (fun k ↦ Even (k - (i + 1))) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [prop3QSum_apply, hsub, Finset.sum_insert hnot]

/-- Secular `lem4` / `prop3` parameter `c_j = (j - 1) ∑_{k ∈ [j .. m], Even (k - j)} q k`. -/
def prop3C (m : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j - 1 : ℕ) : ℝ) * ∑ k ∈ (Finset.Icc j m).filter (fun k ↦ Even (k - j)), q k

theorem prop3C_def (m : ℕ) (q : ℕ → ℝ) (j : ℕ) :
    prop3C m q j =
      ((j - 1 : ℕ) : ℝ) * ∑ k ∈ (Finset.Icc j m).filter (fun k ↦ Even (k - j)), q k := by rfl

@[simp, grind =]
theorem prop3C_apply (m : ℕ) (q : ℕ → ℝ) (j : ℕ) :
    prop3C m q j =
      ((j - 1 : ℕ) : ℝ) * ∑ k ∈ (Finset.Icc j m).filter (fun k ↦ Even (k - j)), q k := by rfl

theorem prop3C_succ_eq (m : ℕ) (q : ℕ → ℝ) (i : ℕ) :
    prop3C m q (i + 1) = (i : ℝ) * prop3QSum m q i := by
  simp [prop3C_apply, prop3QSum_apply]

theorem prop3C_top {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) :
    prop3C m q m = ((m - 1 : ℕ) : ℝ) * q m := by
  have hm_eq : prop3C m q ((m - 1) + 1) = prop3C m q m := by rw [Nat.sub_add_cancel hm]
  rw [← hm_eq, prop3C_succ_eq, prop3QSum_top hm]

private lemma sum_Icc2_filter_chebU (m : ℕ) (q f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 2 m,
      q k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), f i) =
      ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m q i * f i := by
  have heq : ∀ k ∈ Finset.Icc 2 m,
      (q k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), f i) =
        ∑ i ∈ Finset.Icc 1 (m - 1),
          if i ≤ k - 1 ∧ Even (k - 1 - i) then q k * f i else 0 := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hev⟩; exact ⟨⟨h1, by omega⟩, h2, hev⟩
    · rintro ⟨⟨h1, _⟩, h2, hev⟩; exact ⟨⟨h1, h2⟩, hev⟩
  rw [Finset.sum_congr rfl heq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_mem := Finset.mem_Icc.mp hi
  rw [prop3QSum_apply, Finset.sum_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun k _ ↦ rfl
  have hevq : ∀ k, k - 1 - i = k - (i + 1) := fun k ↦ by rw [Nat.sub_sub, add_comm 1 i]
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, hevq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, he⟩ ↦ ⟨⟨by omega, h2⟩, he⟩,
    fun ⟨⟨h1, h2⟩, he⟩ ↦ ⟨⟨by omega, h2⟩, by omega, he⟩⟩

/-- Exact identity of Lemma `lem4` (`equa20`, `equa23`). -/
theorem lem4_eq (m : ℕ) (q : ℕ → ℝ) (θ : ℝ) :
    (∑ k ∈ Finset.Icc 2 m,
      q k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
        (i : ℝ) * θ * sin ((i : ℝ) * θ)) =
      ∑ i ∈ Finset.Icc 1 (m - 1), prop3C m q (i + 1) * (θ * sin ((i : ℝ) * θ)) := by
  have hs := sum_Icc2_filter_chebU m q (fun i ↦ (i : ℝ) * θ * sin ((i : ℝ) * θ))
  rw [hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prop3C_succ_eq]; ring

/-- Realization of arbitrary secular coefficients `c 2, ..., c m` via upper-triangular downward
recursion, leaving `q 1 = 0`. -/
def prop3CRealize (m : ℕ) (c : ℕ → ℝ) : ℕ → ℝ :=
  downwardCoeffSeq m
    (fun prev j ↦ c j / ((j - 1 : ℕ) : ℝ) -
      ∑ k ∈ (Finset.Icc (j + 1) m).filter (fun k ↦ Even (k - j)), prev k) (m - 1)

theorem prop3CRealize_eq (m : ℕ) (c : ℕ → ℝ) :
    (∀ k, k < 2 ∨ m < k → prop3CRealize m c k = 0) ∧
      (∀ j ∈ Finset.Icc 2 m, prop3C m (prop3CRealize m c) j = c j) := by
  let step : (ℕ → ℝ) → ℕ → ℝ := fun prev j ↦ c j / ((j - 1 : ℕ) : ℝ) -
    ∑ k ∈ (Finset.Icc (j + 1) m).filter (fun k ↦ Even (k - j)), prev k
  have hspec := downwardCoeffSeq_spec step (m := m) fun u v k hk2 hkm huv ↦ by
    dsimp only [step]; congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
    exact huv l (by omega) hl'.2
  refine ⟨hspec.1, fun j hj ↦ ?_⟩
  have hj_mem := Finset.mem_Icc.mp hj
  have hj1 : ((j - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : (Finset.Icc j m).filter (fun k ↦ Even (k - j)) =
      insert j ((Finset.Icc (j + 1) m).filter (fun k ↦ Even (k - j))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hev⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, h2⟩, hev⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hev⟩)
      · exact ⟨⟨le_rfl, hj_mem.2⟩, by simp⟩
      · exact ⟨⟨by omega, h2⟩, hev⟩
  have hnot : j ∉ (Finset.Icc (j + 1) m).filter (fun k ↦ Even (k - j)) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [prop3C_apply, hsplit, Finset.sum_insert hnot]
  change ((j - 1 : ℕ) : ℝ) * (prop3CRealize m c j + _) = c j
  rw [show prop3CRealize m c j = step (prop3CRealize m c) j from hspec.2 j hj]
  dsimp only [step]
  field_simp [hj1]
  ring

private lemma two_sin_mul_sin (i l : ℕ) (θ : ℝ) :
    -2 * sin ((i : ℝ) * θ) * sin ((l : ℝ) * θ) =
      cos (((l + i : ℕ) : ℝ) * θ) - cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) := by
  have hcos : cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) = cos (((l : ℝ) - i) * θ) := by
    rcases le_total i l with hil | hli
    · have hn : Int.natAbs ((l : ℤ) - i) = l - i := by omega
      rw [hn, Nat.cast_sub hil]
    · have hn : Int.natAbs ((l : ℤ) - i) = i - l := by omega
      rw [hn, Nat.cast_sub hli, show ((i : ℝ) - l) * θ = -(((l : ℝ) - i) * θ) by ring,
        Real.cos_neg]
  rw [hcos]
  push_cast
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

private lemma two_sin_mul_cos (i l : ℕ) (θ : ℝ) :
    2 * sin ((i : ℝ) * θ) * cos ((l : ℝ) * θ) =
      sin (((l + i : ℕ) : ℝ) * θ) -
        (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) := by
  have hsin : (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) =
      sin (((l : ℝ) - i) * θ) := by
    split_ifs with hil
    · have hn : Int.natAbs ((l : ℤ) - i) = l - i := by omega
      rw [hn, Nat.cast_sub hil, one_mul]
    · have hn : Int.natAbs ((l : ℤ) - i) = i - l := by omega
      rw [hn, Nat.cast_sub (by omega : l ≤ i),
        show ((i : ℝ) - l) * θ = -(((l : ℝ) - i) * θ) by ring, Real.sin_neg]
      ring
  rw [hsin]
  push_cast
  rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]
  ring

private lemma two_cos_mul_sin (i l : ℕ) (θ : ℝ) :
    2 * cos ((i : ℝ) * θ) * sin ((l : ℝ) * θ) =
      sin (((l + i : ℕ) : ℝ) * θ) +
        (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) := by
  have hsin : (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) =
      sin (((l : ℝ) - i) * θ) := by
    split_ifs with hil
    · have hn : Int.natAbs ((l : ℤ) - i) = l - i := by omega
      rw [hn, Nat.cast_sub hil, one_mul]
    · have hn : Int.natAbs ((l : ℤ) - i) = i - l := by omega
      rw [hn, Nat.cast_sub (by omega : l ≤ i),
        show ((i : ℝ) - l) * θ = -(((l : ℝ) - i) * θ) by ring, Real.sin_neg]
      ring
  rw [hsin]
  push_cast
  rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]
  ring

private lemma two_cos_mul_cos (i l : ℕ) (θ : ℝ) :
    2 * cos ((i : ℝ) * θ) * cos ((l : ℝ) * θ) =
      cos (((l + i : ℕ) : ℝ) * θ) + cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) := by
  have hcos : cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) = cos (((l : ℝ) - i) * θ) := by
    rcases le_total i l with hil | hli
    · have hn : Int.natAbs ((l : ℤ) - i) = l - i := by omega
      rw [hn, Nat.cast_sub hil]
    · have hn : Int.natAbs ((l : ℤ) - i) = i - l := by omega
      rw [hn, Nat.cast_sub hli, show ((i : ℝ) - l) * θ = -(((l : ℝ) - i) * θ) by ring,
        Real.cos_neg]
  rw [hcos]
  push_cast
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

/-- Constant (`0`-frequency) part `ĉ₁₁ = ∑_{k=1}^m q k * (1 + (-1)^{k-1}) / 2` from `chebUTrig`. -/
def qHat11 (m : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, q k * if Even (k - 1) then 1 else 0

theorem qHat11_def (m : ℕ) (q : ℕ → ℝ) :
    qHat11 m q = ∑ k ∈ Finset.Icc 1 m, q k * if Even (k - 1) then 1 else 0 := by rfl

@[simp, grind =]
theorem qHat11_apply (m : ℕ) (q : ℕ → ℝ) :
    qHat11 m q = ∑ k ∈ Finset.Icc 1 m, q k * if Even (k - 1) then 1 else 0 := by rfl

/-- Exact repaired high-frequency cross-term coefficient `rQuotDerivZone` at frequency
`r ∈ [m + 1 .. 2m - 1]` (equal to `∑_{l} prop3QSum m q (r - l) * (r / l) * w l`). Note the true
factor `r / l = (l + i) / l`, correcting the extraneous `i` factor in `(equa18)`/`lem5`/`lem6`. -/
def highCrossCoeff (m : ℕ) (q w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 m,
    if l < r ∧ r - l ≤ m - 1 then prop3QSum m q (r - l) * ((r : ℝ) / (l : ℝ)) * w l else 0

theorem highCrossCoeff_def (m : ℕ) (q w : ℕ → ℝ) (r : ℕ) :
    highCrossCoeff m q w r = ∑ l ∈ Finset.Icc 1 m,
      if l < r ∧ r - l ≤ m - 1 then prop3QSum m q (r - l) * ((r : ℝ) / (l : ℝ)) * w l
      else 0 := by rfl

@[simp, grind =]
theorem highCrossCoeff_apply (m : ℕ) (q w : ℕ → ℝ) (r : ℕ) :
    highCrossCoeff m q w r = ∑ l ∈ Finset.Icc 1 m,
      if l < r ∧ r - l ≤ m - 1 then prop3QSum m q (r - l) * ((r : ℝ) / (l : ℝ)) * w l
      else 0 := by rfl

/-- Low-frequency (`≤ m`) sine remainder of `rQuotDerivZone m q F₀ a b` at index `k ≤ m`. -/
def rQuotLowA (m : ℕ) (q : ℕ → ℝ) (F₀ : ℝ) (a _b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k ∈ Finset.Icc 1 m then qHat11 m q * a k else 0) +
    (if k ∈ Finset.Icc 1 (m - 1) then -2 * F₀ * (k : ℝ) * prop3QSum m q k else 0) +
    ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
      ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l else 0) +
        (if Int.natAbs ((l : ℤ) - i) = k then
          prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) *
            (if i ≤ l then (1 : ℝ) else -1) * a l else 0))

/-- Low-frequency (`≤ m`) cosine remainder of `rQuotDerivZone m q F₀ a b` at index `k ≤ m`. -/
def rQuotLowB (m : ℕ) (q : ℕ → ℝ) (_a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k ∈ Finset.Icc 0 m then qHat11 m q * b k else 0) +
    (if k ∈ Finset.Icc 1 (m - 1) then 2 * b 0 * prop3QSum m q k else 0) +
    ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
      ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l else 0) +
        (if Int.natAbs ((l : ℤ) - i) = k then
          prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * b l else 0))

theorem rQuotLowA_def (m : ℕ) (q : ℕ → ℝ) (F₀ : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    rQuotLowA m q F₀ a b k =
      (if k ∈ Finset.Icc 1 m then qHat11 m q * a k else 0) +
      (if k ∈ Finset.Icc 1 (m - 1) then -2 * F₀ * (k : ℝ) * prop3QSum m q k else 0) +
      ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
        ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l else 0) +
          (if Int.natAbs ((l : ℤ) - i) = k then
            prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) *
              (if i ≤ l then (1 : ℝ) else -1) * a l else 0)) := by rfl

theorem rQuotLowB_def (m : ℕ) (q : ℕ → ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    rQuotLowB m q a b k =
      (if k ∈ Finset.Icc 0 m then qHat11 m q * b k else 0) +
      (if k ∈ Finset.Icc 1 (m - 1) then 2 * b 0 * prop3QSum m q k else 0) +
      ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
        ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l else 0) +
          (if Int.natAbs ((l : ℤ) - i) = k then
            prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * b l else 0)) := by rfl

/-- Zone-generic derivative `(R(θ) / sin θ)'` matching both `rQuotDerivPlus` and
`rQuotDerivMinus`. -/
def rQuotDerivZone (m : ℕ) (q : ℕ → ℝ) (F₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  (-2 * ∑ k ∈ Finset.Icc 2 m, q k *
      ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), (i : ℝ) * sin ((i : ℝ) * θ)) *
    (F₀ + b 0 * θ + ∑ l ∈ Finset.Icc 1 m,
      ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ))) +
    (∑ k ∈ Finset.Icc 1 m, q k * chebUTrig (k - 1) θ) * trigPoly m a b θ

theorem rQuotDerivZone_def (m : ℕ) (q : ℕ → ℝ) (F₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    rQuotDerivZone m q F₀ a b θ =
      (-2 * ∑ k ∈ Finset.Icc 2 m, q k *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
            (i : ℝ) * sin ((i : ℝ) * θ)) *
        (F₀ + b 0 * θ + ∑ l ∈ Finset.Icc 1 m,
          ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ))) +
      (∑ k ∈ Finset.Icc 1 m, q k * chebUTrig (k - 1) θ) * trigPoly m a b θ := by rfl

@[simp, grind =]
theorem rQuotDerivZone_apply (m : ℕ) (q : ℕ → ℝ) (F₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    rQuotDerivZone m q F₀ a b θ =
      (-2 * ∑ k ∈ Finset.Icc 2 m, q k *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
            (i : ℝ) * sin ((i : ℝ) * θ)) *
        (F₀ + b 0 * θ + ∑ l ∈ Finset.Icc 1 m,
          ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ))) +
      (∑ k ∈ Finset.Icc 1 m, q k * chebUTrig (k - 1) θ) * trigPoly m a b θ := by rfl

private lemma sum_chebUTrig_eq_qHat_add (m : ℕ) (q : ℕ → ℝ) (θ : ℝ) :
    (∑ k ∈ Finset.Icc 1 m, q k * chebUTrig (k - 1) θ) =
      qHat11 m q + 2 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m q i * cos ((i : ℝ) * θ) := by
  have heq : (∑ k ∈ Finset.Icc 1 m, q k * chebUTrig (k - 1) θ) =
      qHat11 m q + 2 * ∑ k ∈ Finset.Icc 1 m,
        q k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
          cos ((i : ℝ) * θ) := by
    rw [Finset.mul_sum, qHat11_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [chebUTrig_apply]; ring
  have h12 : (∑ k ∈ Finset.Icc 1 m,
        q k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), cos ((i : ℝ) * θ)) =
      ∑ k ∈ Finset.Icc 2 m,
        q k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
          cos ((i : ℝ) * θ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hsp : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      simp
  rw [heq, h12, sum_Icc2_filter_chebU]

private lemma sum_double_group_add (m : ℕ) (c : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), c l i * f (l + i)) =
      (∑ k ∈ Finset.range (m + 1),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          if l + i = k then c l i else 0) * f k) +
      (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          if l + i = r then c l i else 0) * f r) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hsplit : Finset.range (2 * m) = Finset.range (m + 1) ∪ Finset.Icc (m + 1) (2 * m - 1) := by
    ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) (2 * m - 1)) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
  have h0 : (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), c l i * f (l + i)) =
      ∑ r ∈ Finset.range (2 * m),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          if l + i = r then c l i else 0) * f r := by
    have hsw : (∑ r ∈ Finset.range (2 * m),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            if l + i = r then c l i else 0) * f r) =
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          ∑ r ∈ Finset.range (2 * m), (if l + i = r then c l i else 0) * f r := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : l + i < 2 * m := by
      have hl' := Finset.mem_Icc.mp hl; have hi' := Finset.mem_Icc.mp hi; omega
    simp [hlt]
  rw [h0, hsplit, Finset.sum_union hdisj]

private lemma sum_double_group_abs (m : ℕ) (c : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
        c l i * f (Int.natAbs ((l : ℤ) - i))) =
      ∑ k ∈ Finset.range (m + 1),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          if Int.natAbs ((l : ℤ) - i) = k then c l i else 0) * f k := by
  have hsw : (∑ k ∈ Finset.range (m + 1),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          if Int.natAbs ((l : ℤ) - i) = k then c l i else 0) * f k) =
      ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
        ∑ k ∈ Finset.range (m + 1),
          (if Int.natAbs ((l : ℤ) - i) = k then c l i else 0) * f k := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  rw [hsw]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hl' := Finset.mem_Icc.mp hl; have hi' := Finset.mem_Icc.mp hi
  have hlt : Int.natAbs ((l : ℤ) - i) < m + 1 := by omega
  simp [hlt]

/-- Exact algebraic decomposition of `rQuotDerivZone m q F₀ a b θ` into secular terms (`lem4`),
low-frequency `trigPoly m (rQuotLowA ...) (rQuotLowB ...)`, and high-frequency cross-harmonics
(`highCrossCoeff` on `m + 1 .. 2m - 1`). -/
theorem rQuotDerivZone_decomp (m : ℕ) (q : ℕ → ℝ) (F₀ : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    rQuotDerivZone m q F₀ a b θ =
      (-2 * b 0 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3C m q (i + 1) * (θ * sin ((i : ℝ) * θ))) +
      trigPoly m (rQuotLowA m q F₀ a b) (rQuotLowB m q a b) θ +
      ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
        (highCrossCoeff m q a r * sin ((r : ℝ) * θ) +
          highCrossCoeff m q b r * cos ((r : ℝ) * θ)) := by
  let S := ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m q i * ((i : ℝ) * sin ((i : ℝ) * θ))
  let C := ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m q i * cos ((i : ℝ) * θ)
  have hS : (-2 * ∑ k ∈ Finset.Icc 2 m, q k *
      ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), (i : ℝ) * sin ((i : ℝ) * θ)) =
      -2 * S := by
    congr 1; exact sum_Icc2_filter_chebU m q (fun i ↦ (i : ℝ) * sin ((i : ℝ) * θ))
  have hC : (∑ k ∈ Finset.Icc 1 m, q k * chebUTrig (k - 1) θ) = qHat11 m q + 2 * C :=
    sum_chebUTrig_eq_qHat_add m q θ
  rw [rQuotDerivZone_apply, hS, hC, trigPoly_eq_const_add_Icc m a b θ]
  have hsec : (-2 * b 0 * ∑ i ∈ Finset.Icc 1 (m - 1),
      prop3C m q (i + 1) * (θ * sin ((i : ℝ) * θ))) = (-2 * S) * (b 0 * θ) := by
    rw [show -2 * b 0 * ∑ i ∈ Finset.Icc 1 (m - 1),
          prop3C m q (i + 1) * (θ * sin ((i : ℝ) * θ)) =
        (-2 * (b 0 * θ)) * ∑ i ∈ Finset.Icc 1 (m - 1),
          prop3QSum m q i * ((i : ℝ) * sin ((i : ℝ) * θ)) by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prop3C_succ_eq]; ring]
    ring
  have hF0 : (-2 * S) * F₀ =
      ∑ k ∈ Finset.range (m + 1),
        (if k ∈ Finset.Icc 1 (m - 1) then -2 * F₀ * (k : ℝ) * prop3QSum m q k else 0) *
          sin ((k : ℝ) * θ) := by
    rw [show (-2 * S) * F₀ = ∑ k ∈ Finset.Icc 1 (m - 1),
        (-2 * F₀ * (k : ℝ) * prop3QSum m q k) * sin ((k : ℝ) * θ) by
      dsimp only [S]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring]
    have hsub : Finset.Icc 1 (m - 1) ⊆ Finset.range (m + 1) := fun k hk ↦
      Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hb0C : (2 * C) * b 0 =
      ∑ k ∈ Finset.range (m + 1),
        (if k ∈ Finset.Icc 1 (m - 1) then 2 * b 0 * prop3QSum m q k else 0) *
          cos ((k : ℝ) * θ) := by
    rw [show (2 * C) * b 0 = ∑ k ∈ Finset.Icc 1 (m - 1),
        (2 * b 0 * prop3QSum m q k) * cos ((k : ℝ) * θ) by
      dsimp only [C]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring]
    have hsub : Finset.Icc 1 (m - 1) ⊆ Finset.range (m + 1) := fun k hk ↦
      Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hqhat : qHat11 m q * (b 0 + ∑ l ∈ Finset.Icc 1 m,
      (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) =
      (∑ k ∈ Finset.range (m + 1),
        (if k ∈ Finset.Icc 1 m then qHat11 m q * a k else 0) * sin ((k : ℝ) * θ)) +
      (∑ k ∈ Finset.range (m + 1),
        (if k ∈ Finset.Icc 0 m then qHat11 m q * b k else 0) * cos ((k : ℝ) * θ)) := by
    have ha_s : (∑ k ∈ Finset.range (m + 1),
          (if k ∈ Finset.Icc 1 m then qHat11 m q * a k else 0) * sin ((k : ℝ) * θ)) =
        ∑ l ∈ Finset.Icc 1 m, qHat11 m q * a l * sin ((l : ℝ) * θ) := by
      have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := fun k hk ↦
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    have hb_s : (∑ k ∈ Finset.range (m + 1),
          (if k ∈ Finset.Icc 0 m then qHat11 m q * b k else 0) * cos ((k : ℝ) * θ)) =
        qHat11 m q * b 0 + ∑ l ∈ Finset.Icc 1 m, qHat11 m q * b l * cos ((l : ℝ) * θ) := by
      have hcon : (∑ k ∈ Finset.range (m + 1),
            (if k ∈ Finset.Icc 0 m then qHat11 m q * b k else 0) * cos ((k : ℝ) * θ)) =
          ∑ k ∈ Finset.range (m + 1), (qHat11 m q * b k) * cos ((k : ℝ) * θ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ∈ Finset.Icc 0 m := Finset.mem_Icc.mpr
          ⟨Nat.zero_le k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
      rw [hcon, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
        show Finset.Ico 1 m.succ = Finset.Icc 1 m from Finset.Ico_succ_right_eq_Icc 1 m]
      simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one]
    rw [ha_s, hb_s, mul_add, Finset.mul_sum]
    simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    have hmul_a : (∑ x ∈ Finset.Icc 1 m, qHat11 m q * (a x * sin ((x : ℝ) * θ))) =
        ∑ l ∈ Finset.Icc 1 m, qHat11 m q * a l * sin ((l : ℝ) * θ) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmul_b : (∑ x ∈ Finset.Icc 1 m, qHat11 m q * (b x * cos ((x : ℝ) * θ))) =
        ∑ l ∈ Finset.Icc 1 m, qHat11 m q * b l * cos ((l : ℝ) * θ) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul_a, hmul_b]; ring
  have hcross :
      (-2 * S) * (∑ l ∈ Finset.Icc 1 m,
          ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ))) +
        (2 * C) * (∑ l ∈ Finset.Icc 1 m,
          (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) =
      ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
        (prop3QSum m q i * (((l + i : ℝ) / (l : ℝ)) * (a l * sin (((l + i : ℕ) : ℝ) * θ) +
            b l * cos (((l + i : ℕ) : ℝ) * θ)) +
          (1 - (i : ℝ) / (l : ℝ)) *
            ((if i ≤ l then (1 : ℝ) else -1) * a l * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) +
              b l * cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)))) := by
    have h1 : (-2 * S) * (∑ l ∈ Finset.Icc 1 m,
          ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ))) =
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m q i *
          ((b l * ((i : ℝ) / (l : ℝ))) * (-2 * sin ((i : ℝ) * θ) * sin ((l : ℝ) * θ)) +
            (a l * ((i : ℝ) / (l : ℝ))) * (2 * sin ((i : ℝ) * θ) * cos ((l : ℝ) * θ))) := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (2 * C) * (∑ l ∈ Finset.Icc 1 m,
          (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) =
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m q i *
          (a l * (2 * cos ((i : ℝ) * θ) * sin ((l : ℝ) * θ)) +
            b l * (2 * cos ((i : ℝ) * θ) * cos ((l : ℝ) * θ))) := by
      dsimp only [C]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [two_sin_mul_sin, two_sin_mul_cos, two_cos_mul_sin, two_cos_mul_cos]
    field_simp [hl1]
    ring
  have hcross_grp :
      (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
        (prop3QSum m q i * (((l + i : ℝ) / (l : ℝ)) * (a l * sin (((l + i : ℕ) : ℝ) * θ) +
            b l * cos (((l + i : ℕ) : ℝ) * θ)) +
          (1 - (i : ℝ) / (l : ℝ)) *
            ((if i ≤ l then (1 : ℝ) else -1) * a l * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) +
              b l * cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ))))) =
      (∑ k ∈ Finset.range (m + 1),
        ((∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l else 0) +
            (if Int.natAbs ((l : ℤ) - i) = k then
              prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) *
                (if i ≤ l then (1 : ℝ) else -1) * a l else 0))) * sin ((k : ℝ) * θ) +
         (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l else 0) +
            (if Int.natAbs ((l : ℤ) - i) = k then
              prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * b l else 0))) * cos ((k : ℝ) * θ))) +
      ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
        (highCrossCoeff m q a r * sin ((r : ℝ) * θ) +
          highCrossCoeff m q b r * cos ((r : ℝ) * θ)) := by
    have hsplit_inner :
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          (prop3QSum m q i * (((l + i : ℝ) / (l : ℝ)) * (a l * sin (((l + i : ℕ) : ℝ) * θ) +
              b l * cos (((l + i : ℕ) : ℝ) * θ)) +
            (1 - (i : ℝ) / (l : ℝ)) *
              ((if i ≤ l then (1 : ℝ) else -1) * a l * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) +
                b l * cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ))))) =
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          (prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l) * sin (((l + i : ℕ) : ℝ) * θ)) +
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          (prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) *
            (if i ≤ l then (1 : ℝ) else -1) * a l) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)) +
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          (prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l) * cos (((l + i : ℕ) : ℝ) * θ)) +
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          (prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * b l) *
            cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hg1 := sum_double_group_add m
      (fun l i ↦ prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l) (fun r ↦ sin ((r : ℝ) * θ))
    have hg2 := sum_double_group_abs m
      (fun l i ↦ prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * (if i ≤ l then (1 : ℝ) else -1) * a l)
      (fun k ↦ sin ((k : ℝ) * θ))
    have hg3 := sum_double_group_add m
      (fun l i ↦ prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l) (fun r ↦ cos ((r : ℝ) * θ))
    have hg4 := sum_double_group_abs m
      (fun l i ↦ prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * b l) (fun k ↦ cos ((k : ℝ) * θ))
    have hhi (w : ℕ → ℝ) {r : ℕ} (hr : r ∈ Finset.Icc (m + 1) (2 * m - 1)) :
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          if l + i = r then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * w l else 0) =
          highCrossCoeff m q w r := by
      have hr' := Finset.mem_Icc.mp hr
      rw [highCrossCoeff_apply]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_Icc.mp hl
      have hlr : l < r := by omega
      by_cases hbd : r - l ≤ m - 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlr, hbd⟩ h),
          Finset.sum_eq_single (r - l)]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
            show (l : ℝ) + ((r - l : ℕ) : ℝ) = (r : ℝ) by
              rw [← Nat.cast_add, Nat.add_sub_cancel' hlr.le]]
        · intro i _ hi_ne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hi_ne)]
        · intro hnot; exfalso; apply hnot; exact Finset.mem_Icc.mpr ⟨by omega, hbd⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hbd)]
        exact Finset.sum_eq_zero fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (by have := (Finset.mem_Icc.mp hi).2; omega) hbd
    rw [hsplit_inner, hg1, hg2, hg3, hg4]
    have hhi_eq :
        (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            if l + i = r then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l else 0) *
            sin ((r : ℝ) * θ)) +
        (∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            if l + i = r then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l else 0) *
            cos ((r : ℝ) * θ)) =
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (highCrossCoeff m q a r * sin ((r : ℝ) * θ) +
            highCrossCoeff m q b r * cos ((r : ℝ) * θ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hhi a hr, hhi b hr]
    have hlo_eq :
        (∑ k ∈ Finset.range (m + 1),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l else 0) *
            sin ((k : ℝ) * θ)) +
        (∑ k ∈ Finset.range (m + 1),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            if Int.natAbs ((l : ℤ) - i) = k then
              prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) *
                (if i ≤ l then (1 : ℝ) else -1) * a l else 0) * sin ((k : ℝ) * θ)) +
        ((∑ k ∈ Finset.range (m + 1),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l else 0) *
            cos ((k : ℝ) * θ)) +
         (∑ k ∈ Finset.range (m + 1),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            if Int.natAbs ((l : ℤ) - i) = k then
              prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * b l else 0) * cos ((k : ℝ) * θ))) =
        ∑ k ∈ Finset.range (m + 1),
          ((∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l else 0) +
              (if Int.natAbs ((l : ℤ) - i) = k then
                prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) *
                  (if i ≤ l then (1 : ℝ) else -1) * a l else 0))) * sin ((k : ℝ) * θ) +
           (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l else 0) +
              (if Int.natAbs ((l : ℤ) - i) = k then
                prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * b l else 0))) * cos ((k : ℝ) * θ)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [Finset.sum_add_distrib]; ring
    linarith
  have hlow_sum :
      trigPoly m (rQuotLowA m q F₀ a b) (rQuotLowB m q a b) θ =
        (∑ k ∈ Finset.range (m + 1),
          (if k ∈ Finset.Icc 1 (m - 1) then -2 * F₀ * (k : ℝ) * prop3QSum m q k else 0) *
            sin ((k : ℝ) * θ)) +
        (∑ k ∈ Finset.range (m + 1),
          (if k ∈ Finset.Icc 1 (m - 1) then 2 * b 0 * prop3QSum m q k else 0) *
            cos ((k : ℝ) * θ)) +
        (∑ k ∈ Finset.range (m + 1),
          (if k ∈ Finset.Icc 1 m then qHat11 m q * a k else 0) * sin ((k : ℝ) * θ)) +
        (∑ k ∈ Finset.range (m + 1),
          (if k ∈ Finset.Icc 0 m then qHat11 m q * b k else 0) * cos ((k : ℝ) * θ)) +
        ∑ k ∈ Finset.range (m + 1),
          ((∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * a l else 0) +
              (if Int.natAbs ((l : ℤ) - i) = k then
                prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) *
                  (if i ≤ l then (1 : ℝ) else -1) * a l else 0))) * sin ((k : ℝ) * θ) +
           (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
            ((if l + i = k then prop3QSum m q i * ((l + i : ℝ) / (l : ℝ)) * b l else 0) +
              (if Int.natAbs ((l : ℤ) - i) = k then
                prop3QSum m q i * (1 - (i : ℝ) / (l : ℝ)) * b l else 0))) *
              cos ((k : ℝ) * θ)) := by
    rw [trigPoly_apply]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rQuotLowA_def, rQuotLowB_def]; ring
  calc (-2 * S) * (F₀ + b 0 * θ + ∑ l ∈ Finset.Icc 1 m,
          ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ))) +
        (qHat11 m q + 2 * C) * (b 0 + ∑ l ∈ Finset.Icc 1 m,
          (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ)))
      = (-2 * S) * (b 0 * θ) + (-2 * S) * F₀ + (2 * C) * b 0 +
          qHat11 m q * (b 0 + ∑ l ∈ Finset.Icc 1 m,
            (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) +
          ((-2 * S) * (∑ l ∈ Finset.Icc 1 m,
            ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ))) +
          (2 * C) * (∑ l ∈ Finset.Icc 1 m,
            (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ)))) := by ring
    _ = _ := by rw [← hsec, hF0, hb0C, hqhat, hcross, hcross_grp, hlow_sum]; ring

/-- Zone-wise constant `F₁^+` from `(equa13)`. -/
def f1PlusConst (m : ℕ) (P₁ : TwoZoneTrigCoeffs) : ℝ :=
  ∑ l ∈ Finset.Icc 1 m, P₁.aP l / (l : ℝ)

/-- Zone-wise constant `F₁^-(θ₁)` from `(equa14)`. -/
def f1MinusConst (θ₁ : ℝ) (m : ℕ) (P₁ : TwoZoneTrigCoeffs) : ℝ :=
  (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) - P₁.bM 0 * θ₁ +
    ∑ l ∈ Finset.Icc 1 m,
      ((P₁.aM l / (l : ℝ)) * cos ((l : ℝ) * θ₁) - (P₁.bM l / (l : ℝ)) * sin ((l : ℝ) * θ₁))

theorem f1PlusConst_def (m : ℕ) (P₁ : TwoZoneTrigCoeffs) :
    f1PlusConst m P₁ = ∑ l ∈ Finset.Icc 1 m, P₁.aP l / (l : ℝ) := by rfl

theorem f1MinusConst_def (θ₁ : ℝ) (m : ℕ) (P₁ : TwoZoneTrigCoeffs) :
    f1MinusConst θ₁ m P₁ = (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) - P₁.bM 0 * θ₁ +
      ∑ l ∈ Finset.Icc 1 m,
        ((P₁.aM l / (l : ℝ)) * cos ((l : ℝ) * θ₁) -
          (P₁.bM l / (l : ℝ)) * sin ((l : ℝ) * θ₁)) := by rfl

private lemma integral_trigPoly_zero_eq (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    (∫ s in (0 : ℝ)..θ, trigPoly m a b s) =
      (∑ l ∈ Finset.Icc 1 m, a l / (l : ℝ)) + b 0 * θ +
        ∑ l ∈ Finset.Icc 1 m, ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) -
          (a l / (l : ℝ)) * cos ((l : ℝ) * θ)) := by
  let G : ℝ → ℝ := fun t ↦ b 0 * t +
    ∑ l ∈ Finset.Icc 1 m, ((b l / (l : ℝ)) * sin ((l : ℝ) * t) -
      (a l / (l : ℝ)) * cos ((l : ℝ) * t))
  have hd : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt G (trigPoly m a b t) t := fun t _ ↦ by
    have hsum : HasDerivAt (fun x ↦ ∑ l ∈ Finset.Icc 1 m,
        ((b l / (l : ℝ)) * sin ((l : ℝ) * x) - (a l / (l : ℝ)) * cos ((l : ℝ) * x)))
        (∑ l ∈ Finset.Icc 1 m, (a l * sin ((l : ℝ) * t) + b l * cos ((l : ℝ) * t))) t :=
      HasDerivAt.fun_sum fun l hl ↦ by
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
        have h1 := ((hasDerivAt_sin ((l : ℝ) * t)).comp t
          ((hasDerivAt_id t).const_mul (l : ℝ))).const_mul (b l / (l : ℝ))
        have h2 := ((hasDerivAt_cos ((l : ℝ) * t)).comp t
          ((hasDerivAt_id t).const_mul (l : ℝ))).const_mul (a l / (l : ℝ))
        refine (h1.sub h2).congr_deriv ?_
        simp only [mul_one]; field_simp [hl0]; ring
    refine ((by simpa using (hasDerivAt_id t).const_mul (b 0) :
      HasDerivAt (fun x ↦ b 0 * x) (b 0) t).add hsum).congr_deriv ?_
    rw [trigPoly_eq_const_add_Icc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((contDiff_trigPoly m a b (n := 0)).continuous.intervalIntegrable 0 θ)]
  dsimp only [G]; simp only [mul_zero, sin_zero, cos_zero, mul_one, zero_sub, zero_add]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [neg_neg]
  ring

private lemma integral_trigPoly_sub_eq (m : ℕ) (a b : ℕ → ℝ) (θ₁ θ : ℝ) :
    (∫ s in θ₁..θ, trigPoly m a b s) =
      (-b 0 * θ₁ + ∑ l ∈ Finset.Icc 1 m,
          ((a l / (l : ℝ)) * cos ((l : ℝ) * θ₁) - (b l / (l : ℝ)) * sin ((l : ℝ) * θ₁))) +
        b 0 * θ + ∑ l ∈ Finset.Icc 1 m,
          ((b l / (l : ℝ)) * sin ((l : ℝ) * θ) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ)) := by
  have hc : Continuous (trigPoly m a b) := (contDiff_trigPoly m a b (n := 0)).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 θ₁) (hc.intervalIntegrable (μ := volume) θ₁ θ)
  have hsub : (∫ s in θ₁..θ, trigPoly m a b s) =
      (∫ s in (0 : ℝ)..θ, trigPoly m a b s) - ∫ s in (0 : ℝ)..θ₁, trigPoly m a b s := by
    linarith
  have hneg : -(∑ l ∈ Finset.Icc 1 m,
      ((b l / (l : ℝ)) * sin ((l : ℝ) * θ₁) - (a l / (l : ℝ)) * cos ((l : ℝ) * θ₁))) =
      ∑ l ∈ Finset.Icc 1 m,
        ((a l / (l : ℝ)) * cos ((l : ℝ) * θ₁) - (b l / (l : ℝ)) * sin ((l : ℝ) * θ₁)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linarith [hsub, integral_trigPoly_zero_eq m a b θ, integral_trigPoly_zero_eq m a b θ₁, hneg]

theorem rQuotDerivPlus_eq_rQuotDerivZone (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs) (θ : ℝ) :
    rQuotDerivPlus m P₁ Qtilde₁ θ =
      rQuotDerivZone m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP θ := by
  rw [rQuotDerivPlus_apply, rQuotDerivZone_apply, f1PlusConst_def]
  simp_rw [TwoZoneTrigCoeffs.evalPlus_apply]
  rw [integral_trigPoly_zero_eq]

theorem rQuotDerivMinus_eq_rQuotDerivZone (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs)
    (θ : ℝ) :
    rQuotDerivMinus θ₁ m P₁ Qtilde₁ θ =
      rQuotDerivZone m Qtilde₁.aP (f1MinusConst θ₁ m P₁) P₁.aM P₁.bM θ := by
  rw [rQuotDerivMinus_apply, rQuotDerivZone_apply, f1MinusConst_def]
  simp_rw [TwoZoneTrigCoeffs.evalMinus_apply]
  rw [integral_trigPoly_sub_eq]
  have h1 : (∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) +
      (-P₁.bM 0 * θ₁ + ∑ l ∈ Finset.Icc 1 m,
        ((P₁.aM l / (l : ℝ)) * cos ((l : ℝ) * θ₁) -
          (P₁.bM l / (l : ℝ)) * sin ((l : ℝ) * θ₁)) +
        P₁.bM 0 * θ + ∑ l ∈ Finset.Icc 1 m,
        ((P₁.bM l / (l : ℝ)) * sin ((l : ℝ) * θ) -
          (P₁.aM l / (l : ℝ)) * cos ((l : ℝ) * θ))) =
      ((∫ s in (0 : ℝ)..θ₁, P₁.evalPlus m s) - P₁.bM 0 * θ₁ +
        ∑ l ∈ Finset.Icc 1 m,
          ((P₁.aM l / (l : ℝ)) * cos ((l : ℝ) * θ₁) -
            (P₁.bM l / (l : ℝ)) * sin ((l : ℝ) * θ₁))) + P₁.bM 0 * θ +
        ∑ l ∈ Finset.Icc 1 m,
          ((P₁.bM l / (l : ℝ)) * sin ((l : ℝ) * θ) -
            (P₁.aM l / (l : ℝ)) * cos ((l : ℝ) * θ)) := by
    ring
  rw [h1]

/-- Repaired Proposition `prop3` / `(equa27)` expansion for `m2Plus` and `m2Minus`, exposing exact
secular parameters `2 * P₁.b{P,M} 0 * prop3C m Qtilde₁.aP (k + 1)` (`1 ≤ k ≤ m - 1`), low
harmonics `≤ m`, and repaired high-frequency cross terms `-highCrossCoeff m Qtilde₁.aP P₁.{a,b}^±`
for `m + 1 ≤ r ≤ 2m - 1`. -/
theorem prop3_decomp (θ₁ : ℝ) (m : ℕ) (P₁ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs) (θ : ℝ) :
    m2Plus m P₁ Qtilde₁ Qtilde₂ θ =
      2 * P₁.bP 0 *
          (∑ k ∈ Finset.Icc 1 (m - 1), prop3C m Qtilde₁.aP (k + 1) * (θ * sin ((k : ℝ) * θ))) +
        trigPoly m (fun k ↦ Qtilde₂.aP k - rQuotLowA m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP k)
          (fun k ↦ Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k) θ +
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (-highCrossCoeff m Qtilde₁.aP P₁.aP r * sin ((r : ℝ) * θ) +
            -highCrossCoeff m Qtilde₁.aP P₁.bP r * cos ((r : ℝ) * θ)) ∧
    m2Minus θ₁ m P₁ Qtilde₁ Qtilde₂ θ =
      2 * P₁.bM 0 *
          (∑ k ∈ Finset.Icc 1 (m - 1), prop3C m Qtilde₁.aP (k + 1) * (θ * sin ((k : ℝ) * θ))) +
        trigPoly m (fun k ↦ Qtilde₂.aM k -
            rQuotLowA m Qtilde₁.aP (f1MinusConst θ₁ m P₁) P₁.aM P₁.bM k)
          (fun k ↦ Qtilde₂.bM k - rQuotLowB m Qtilde₁.aP P₁.aM P₁.bM k) θ +
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (-highCrossCoeff m Qtilde₁.aP P₁.aM r * sin ((r : ℝ) * θ) +
            -highCrossCoeff m Qtilde₁.aP P₁.bM r * cos ((r : ℝ) * θ)) := by
  have hsub_tp (a₁ a₂ b₁ b₂ : ℕ → ℝ) :
      trigPoly m a₁ b₁ θ - trigPoly m a₂ b₂ θ =
        trigPoly m (fun k ↦ a₁ k - a₂ k) (fun k ↦ b₁ k - b₂ k) θ := by
    simp only [trigPoly_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  constructor
  · rw [m2Plus_apply, rQuotDerivPlus_eq_rQuotDerivZone, rQuotDerivZone_decomp,
      TwoZoneTrigCoeffs.evalPlus_apply]
    have htp := hsub_tp Qtilde₂.aP (rQuotLowA m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP)
      Qtilde₂.bP (rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP)
    have hneg : -(∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (highCrossCoeff m Qtilde₁.aP P₁.aP r * sin ((r : ℝ) * θ) +
            highCrossCoeff m Qtilde₁.aP P₁.bP r * cos ((r : ℝ) * θ))) =
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (-highCrossCoeff m Qtilde₁.aP P₁.aP r * sin ((r : ℝ) * θ) +
            -highCrossCoeff m Qtilde₁.aP P₁.bP r * cos ((r : ℝ) * θ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    linarith [htp, hneg]
  · rw [m2Minus_apply, rQuotDerivMinus_eq_rQuotDerivZone, rQuotDerivZone_decomp,
      TwoZoneTrigCoeffs.evalMinus_apply]
    have htp := hsub_tp Qtilde₂.aM (rQuotLowA m Qtilde₁.aP (f1MinusConst θ₁ m P₁) P₁.aM P₁.bM)
      Qtilde₂.bM (rQuotLowB m Qtilde₁.aP P₁.aM P₁.bM)
    have hneg : -(∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (highCrossCoeff m Qtilde₁.aP P₁.aM r * sin ((r : ℝ) * θ) +
            highCrossCoeff m Qtilde₁.aP P₁.bM r * cos ((r : ℝ) * θ))) =
        ∑ r ∈ Finset.Icc (m + 1) (2 * m - 1),
          (-highCrossCoeff m Qtilde₁.aP P₁.aM r * sin ((r : ℝ) * θ) +
            -highCrossCoeff m Qtilde₁.aP P₁.bM r * cos ((r : ℝ) * θ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    linarith [htp, hneg]

/-- Upper-triangular downward solver realizing arbitrary high-frequency coefficients
`-highCrossCoeff m q w r = target r` for `r ∈ [m + 1 .. 2m - 1]` using only `w 2, ..., w m`
(with `w k = 0` outside `[2 .. m]`) whenever `2 ≤ m` and `q m ≠ 0`. -/
def highCrossRealize (m : ℕ) (q target : ℕ → ℝ) : ℕ → ℝ :=
  downwardCoeffSeq m
    (fun prev k ↦ ((k : ℝ) / (q m * ((k + m - 1 : ℕ) : ℝ))) *
      (-target (k + m - 1) - ∑ l ∈ Finset.Icc (k + 1) m,
        if l < k + m - 1 ∧ k + m - 1 - l ≤ m - 1 then
          prop3QSum m q (k + m - 1 - l) * (((k + m - 1 : ℕ) : ℝ) / (l : ℝ)) * prev l
        else 0)) (m - 1)

theorem highCrossRealize_eq {m : ℕ} (hm : 2 ≤ m) {q : ℕ → ℝ} (hqm : q m ≠ 0)
    (target : ℕ → ℝ) :
    (∀ k, k < 2 ∨ m < k → highCrossRealize m q target k = 0) ∧
      (∀ r ∈ Finset.Icc (m + 1) (2 * m - 1),
        -highCrossCoeff m q (highCrossRealize m q target) r = target r) := by
  let step : (ℕ → ℝ) → ℕ → ℝ := fun prev k ↦
    ((k : ℝ) / (q m * ((k + m - 1 : ℕ) : ℝ))) *
      (-target (k + m - 1) - ∑ l ∈ Finset.Icc (k + 1) m,
        if l < k + m - 1 ∧ k + m - 1 - l ≤ m - 1 then
          prop3QSum m q (k + m - 1 - l) * (((k + m - 1 : ℕ) : ℝ) / (l : ℝ)) * prev l
        else 0)
  have hspec := downwardCoeffSeq_spec step (m := m) fun u v k _ _ huv ↦ by
    dsimp only [step]; congr 2
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_Icc.mp hl
    split_ifs <;> simp [huv l hl'.1 hl'.2]
  refine ⟨hspec.1, fun r hr ↦ ?_⟩
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  let k := r + 1 - m
  have hk_mem : k ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hr_eq : k + m - 1 = r := by dsimp [k]; omega
  have hsum_split : highCrossCoeff m q (highCrossRealize m q target) r =
      prop3QSum m q (r - k) * ((r : ℝ) / (k : ℝ)) * highCrossRealize m q target k +
        ∑ l ∈ Finset.Icc (k + 1) m,
          if l < r ∧ r - l ≤ m - 1 then
            prop3QSum m q (r - l) * ((r : ℝ) / (l : ℝ)) * highCrossRealize m q target l
          else 0 := by
    rw [highCrossCoeff_apply, show Finset.Icc 1 m =
      Finset.Icc 1 (k - 1) ∪ insert k (Finset.Icc (k + 1) m) by
        ext l; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert]; omega]
    have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (insert k (Finset.Icc (k + 1) m)) :=
      Finset.disjoint_left.mpr fun l h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_insert, Finset.mem_Icc] at h2; omega
    have hnot : k ∉ Finset.Icc (k + 1) m := by simp [Finset.mem_Icc]
    have hzero : (∑ l ∈ Finset.Icc 1 (k - 1),
        if l < r ∧ r - l ≤ m - 1 then
          prop3QSum m q (r - l) * ((r : ℝ) / (l : ℝ)) * highCrossRealize m q target l
        else 0) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hl' := Finset.mem_Icc.mp hl
        rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; have := h.2; omega)]
    rw [Finset.sum_union hdisj, hzero, zero_add, Finset.sum_insert hnot]
    congr 1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  have hk_top : r - k = m - 1 := by dsimp [k]; omega
  have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [k]; omega)
  have hr_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : highCrossRealize m q target k = step (highCrossRealize m q target) k :=
    hspec.2 k hk_mem
  rw [hsum_split, hk_top, prop3QSum_top (by omega), hval]
  dsimp only [step]
  simp_rw [hr_eq]
  field_simp [hqm, hk_pos, hr_pos]
  ring

end SecondOrderDecomp

end Papers.arxiv_2603_25149

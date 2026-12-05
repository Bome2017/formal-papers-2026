/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alekos Cecchin, Luca Di Persio, Nicola
   Fraccarolo, "A uniqueness result for finite-state mean field games with non-separable
   Hamiltonian", arXiv:2607.22537, https://arxiv.org/abs/2607.22537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2607_22537.ControlledCTMC

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carathéodory HJB Existence and Dynkin Verification Theorem

Formalization of the truncated backward Carathéodory Hamilton–Jacobi–Bellman equation,
existence and regularity of its solution `hjbSol`, construction of the optimal feedback control
`optFeedback`, and the Dynkin verification theorem (`valueFun_eq_hjbSol`) for Alekos Cecchin,
Luca Di Persio, and Nicola Fraccarolo, *A uniqueness result for finite-state mean field games
with non-separable Hamiltonian* (`arXiv:2607.22537`, `Submission_arXiv.tex`).

## Main declarations

* **Truncated Hamiltonian and Carathéodory HJB field**:
  `Papers.arxiv_2607_22537.truncHamiltonian`, `Papers.arxiv_2607_22537.hjbTruncField`,
  `Papers.arxiv_2607_22537.isCaratheodoryLipschitzOn_hjbTruncField`.
* **Backward HJB solution and optimal feedback**:
  `Papers.arxiv_2607_22537.hjbSol`, `Papers.arxiv_2607_22537.hjbSol_terminal`,
  `Papers.arxiv_2607_22537.continuous_hjbSol`,
  `Papers.arxiv_2607_22537.absolutelyContinuousOnInterval_hjbSol`,
  `Papers.arxiv_2607_22537.hjbSol_abs_le`, `Papers.arxiv_2607_22537.hjbSol_ae_hasDerivAt`,
  `Papers.arxiv_2607_22537.optFeedback`,
  `Papers.arxiv_2607_22537.isAdmissibleFeedback_optFeedback`.
* **Dynkin verification theorem**:
  `Papers.arxiv_2607_22537.hjbSol_le_expectedCostEReal`,
  `Papers.arxiv_2607_22537.expectedCostEReal_optFeedback_eq_hjbSol`,
  `Papers.arxiv_2607_22537.expectedCost_optFeedback_eq_hjbSol`,
  `Papers.arxiv_2607_22537.valueFun_eq_hjbSol`.
* **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2607_22537.exists_valueFun_eq_hjbSol_fin_two`,
  `Papers.arxiv_2607_22537.not_isAdmissibleFeedback_neg_fin_two`.

## Source correspondence

Read against `Submission_arXiv.tex` (`arXiv:2607.22537`):

* `\label{sec:model}` (lines 218–260): `hjbSol`, `optFeedback`, `valueFun_eq_hjbSol`.
* `\label{sec:gradient estimate}` (lines 622–656, 754–756): `hjbSol_abs_le`, `valueFun_eq_hjbSol`,
  `isAdmissibleFeedback_optFeedback`, `expectedCost_optFeedback_eq_hjbSol`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2607_22537

/-! ### Carathéodory HJB existence and Dynkin verification -/

section HJBAndVerification

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Truncated Hamiltonian with control cutoff `C`: maximizes the variational Hamiltonian over
controls `a y ∈ [0, C]` (`y ≠ x`). -/
def truncHamiltonian (C : ℝ) (x : S) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : EuclideanSpace ℝ S) (p : S → ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.erase x,
    (-(min (negPart (p y)) C) * p y - (1 / 2 : ℝ) * (min (negPart (p y)) C) ^ 2 - b x μ * p y)

/-- Definitional unfolding of `truncHamiltonian`. -/
theorem truncHamiltonian_def (C : ℝ) (x : S) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : EuclideanSpace ℝ S) (p : S → ℝ) :
    truncHamiltonian C x b μ p = ∑ y ∈ Finset.univ.erase x,
      (-(min (negPart (p y)) C) * p y - (1 / 2 : ℝ) * (min (negPart (p y)) C) ^ 2 -
        b x μ * p y) := rfl

private lemma truncQuad_le_of_mem_Icc {C p a : ℝ} (hC : 0 ≤ C) (ha : a ∈ Set.Icc 0 C) :
    -(a * p) - (1 / 2 : ℝ) * a ^ 2 ≤
      -(min (negPart p) C) * p - (1 / 2 : ℝ) * (min (negPart p) C) ^ 2 := by
  set q : ℝ := min (negPart p) C
  have hid : (-q * p - (1 / 2 : ℝ) * q ^ 2) - (-(a * p) - (1 / 2 : ℝ) * a ^ 2) =
      (1 / 2 : ℝ) * (a - q) ^ 2 + (a - q) * (q + p) := by ring
  have hprod : 0 ≤ (a - q) * (q + p) := by
    rcases le_total p 0 with hp | hp
    · by_cases hle : -p ≤ C
      · rw [show q = -p by simp [q, negPart_of_nonpos hp, hle]]; simp
      · rw [show q = C by simp [q, negPart_of_nonpos hp, le_of_not_ge hle]]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ha.2) (by linarith [le_of_not_ge hle])
    · rw [show q = 0 by simp [q, negPart_of_nonneg hp, hC], sub_zero]
      exact mul_nonneg ha.1 (by linarith)
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (a - q))]

private lemma abs_truncQuad_sub_le {C : ℝ} (hC : 0 ≤ C) (p₁ p₂ : ℝ) :
    |(-(min (negPart p₁) C) * p₁ - (1 / 2 : ℝ) * (min (negPart p₁) C) ^ 2) -
        (-(min (negPart p₂) C) * p₂ - (1 / 2 : ℝ) * (min (negPart p₂) C) ^ 2)| ≤
      C * |p₁ - p₂| := by
  have hmem (p : ℝ) : min (negPart p) C ∈ Set.Icc 0 C :=
    ⟨le_min (negPart_nonneg p) hC, min_le_right _ _⟩
  have hle (r₁ r₂ : ℝ) :
      (-(min (negPart r₁) C) * r₁ - (1 / 2 : ℝ) * (min (negPart r₁) C) ^ 2) -
        (-(min (negPart r₂) C) * r₂ - (1 / 2 : ℝ) * (min (negPart r₂) C) ^ 2) ≤
        C * |r₁ - r₂| := by
    have h1 := truncQuad_le_of_mem_Icc hC (hmem r₁) (p := r₂)
    exact (by linarith : _ ≤ min (negPart r₁) C * (r₂ - r₁)).trans
      ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_sub_comm r₂ r₁))
        (hmem r₁).1).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)))
  exact abs_sub_le_iff.2 ⟨hle p₁ p₂, (hle p₂ p₁).trans_eq (by rw [abs_sub_comm])⟩

/-- Comparison of `truncHamiltonian` with the zero control. -/
theorem truncHamiltonian_ge_zero_control {C : ℝ} (hC : 0 ≤ C) (x : S)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : EuclideanSpace ℝ S) (p : S → ℝ) :
    -(∑ y ∈ Finset.univ.erase x, b x μ * p y) ≤ truncHamiltonian C x b μ p := by
  rw [truncHamiltonian_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun y _ ↦ by linarith [truncQuad_le_of_mem_Icc hC ⟨le_rfl, hC⟩ (p := p y)]

/-- Variational identity for `truncHamiltonian` evaluated at `y ↦ min (negPart (p y)) C`. -/
theorem truncHamiltonian_eq_hamiltonianVariational (C : ℝ) (x : S)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : EuclideanSpace ℝ S) (p : S → ℝ) :
    truncHamiltonian C x b μ p =
      hamiltonianVariational x (b x μ) p (fun y ↦ min (negPart (p y)) C) := by
  rw [truncHamiltonian_def, hamiltonianVariational_def, ← Finset.sum_neg_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `∀ y ∈ Finset.univ.erase x, negPart (p y) ≤ C`, `truncHamiltonian` coincides with the
untruncated `hamiltonian`. -/
theorem truncHamiltonian_eq_hamiltonian {C : ℝ} (x : S) (b : S → EuclideanSpace ℝ S → ℝ)
    (μ : EuclideanSpace ℝ S) (p : S → ℝ)
    (hle : ∀ y ∈ Finset.univ.erase x, negPart (p y) ≤ C) :
    truncHamiltonian C x b μ p = hamiltonian x b μ p := by
  rw [truncHamiltonian_def, hamiltonian_def]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [min_eq_left (hle y hy)]
  have hp : p y = posPart (p y) - negPart (p y) := (posPart_sub_negPart (p y)).symm
  rw [show -(negPart (p y)) * p y - (1 / 2 : ℝ) * (negPart (p y)) ^ 2 =
    (1 / 2 : ℝ) * (negPart (p y)) ^ 2 - negPart (p y) * posPart (p y) by
      linear_combination -(negPart (p y)) * hp, negPart_mul_posPart, sub_zero]

/-- Truncated backward HJB vector field on `S → ℝ`. -/
def hjbTruncField (C : ℝ) (f b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (v : S → ℝ) (x : S) : ℝ :=
  truncHamiltonian C x b (μ s) (finDiffVec v x) - f x (μ s)

/-- Definitional unfolding of `hjbTruncField`. -/
theorem hjbTruncField_def (C : ℝ) (f b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (v : S → ℝ) (x : S) :
    hjbTruncField C f b μ s v x =
      truncHamiltonian C x b (μ s) (finDiffVec v x) - f x (μ s) := rfl

private lemma fun_pi_eq_sum_single (g : ℝ → S → ℝ) :
    g = fun s ↦ ∑ x : S, g s x • Pi.single x (1 : ℝ) := by
  ext s z; rw [Finset.sum_apply, Finset.sum_eq_single z]
  · simp
  · intro x _ hxz; rw [Pi.smul_apply, Pi.single_eq_of_ne hxz.symm, smul_zero]
  · simp

private lemma abs_hjbTruncField_sub_le {C : ℝ} (hC : 0 ≤ C) (f b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (v w : S → ℝ) (x : S) :
    |hjbTruncField C f b μ s v x - hjbTruncField C f b μ s w x| ≤
      2 * (Fintype.card S : ℝ) * (C + ∑ z : S, |b z (μ s)|) * ‖v - w‖ := by
  rw [hjbTruncField_def, hjbTruncField_def, sub_sub_sub_cancel_right, truncHamiltonian_def,
    truncHamiltonian_def, ← Finset.sum_sub_distrib]
  let q (u : S → ℝ) (y : S) : ℝ :=
    -(min (negPart (finDiffVec u x y)) C) * finDiffVec u x y -
      (1 / 2 : ℝ) * (min (negPart (finDiffVec u x y)) C) ^ 2
  have hK : 0 ≤ C + ∑ z : S, |b z (μ s)| :=
    add_nonneg hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hterm : ∀ y ∈ Finset.univ.erase x,
      |(q v y - b x (μ s) * finDiffVec v x y) - (q w y - b x (μ s) * finDiffVec w x y)| ≤
        2 * (C + ∑ z : S, |b z (μ s)|) * ‖v - w‖ := fun y _ ↦ by
    have hdiff_le : |finDiffVec v x y - finDiffVec w x y| ≤ 2 * ‖v - w‖ := by
      have hy : |(v - w) y| ≤ ‖v - w‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v - w) y
      have hx : |(v - w) x| ≤ ‖v - w‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v - w) x
      rw [show finDiffVec v x y - finDiffVec w x y = (v - w) y - (v - w) x by
        simp only [finDiffVec_apply, finDiff_def, Pi.sub_apply]; ring]
      exact (abs_sub _ _).trans (by linarith)
    have hb_le : |b x (μ s)| ≤ ∑ z : S, |b z (μ s)| :=
      Finset.single_le_sum (fun z _ ↦ abs_nonneg (b z (μ s))) (Finset.mem_univ x)
    calc |(q v y - b x (μ s) * finDiffVec v x y) - (q w y - b x (μ s) * finDiffVec w x y)|
        = |(q v y - q w y) - b x (μ s) * (finDiffVec v x y - finDiffVec w x y)| := by ring_nf
      _ ≤ |q v y - q w y| + |b x (μ s)| * |finDiffVec v x y - finDiffVec w x y| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ (C + ∑ z : S, |b z (μ s)|) * |finDiffVec v x y - finDiffVec w x y| := by
          rw [add_mul]; gcongr; exact abs_truncQuad_sub_le hC _ _
      _ ≤ 2 * (C + ∑ z : S, |b z (μ s)|) * ‖v - w‖ := by
          linarith [mul_le_mul_of_nonneg_left hdiff_le hK]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.univ.erase x).card : ℝ) * (2 * (C + ∑ z : S, |b z (μ s)|) * ‖v - w‖)
      ≤ (Fintype.card S : ℝ) * (2 * (C + ∑ z : S, |b z (μ s)|) * ‖v - w‖) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 Finset.card_erase_le)
          (mul_nonneg (mul_nonneg zero_le_two hK) (norm_nonneg _))
    _ = 2 * (Fintype.card S : ℝ) * (C + ∑ z : S, |b z (μ s)|) * ‖v - w‖ := by ring

/-- The truncated backward HJB vector field `hjbTruncField C f b μ` is $L^1$-Carathéodory-Lipschitz
on `[0, T]` whenever `0 ≤ T`, `0 ≤ C`, and `f · (μ ·)` and `b · (μ ·)` are integrable on `[0, T]`.
-/
theorem isCaratheodoryLipschitzOn_hjbTruncField (T C : ℝ) {f b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hf_int : ∀ x : S, IntegrableOn (fun s ↦ f x (μ s)) (Set.Icc 0 T))
    (hb_int : ∀ x : S, IntegrableOn (fun s ↦ b x (μ s)) (Set.Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (hjbTruncField C f b μ) 0 T
      (fun s ↦ 2 * (Fintype.card S : ℝ) * (C + ∑ z : S, |b z (μ s)|)) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hT, ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (integrable_finsetSum _ fun z _ ↦ (hb_int z).norm)).const_mul _,
    Eventually.of_forall fun s ↦ mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      (add_nonneg hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)), ?_, ?_, ?_⟩
  · intro v
    rw [fun_pi_eq_sum_single (fun s ↦ hjbTruncField C f b μ s v)]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset S) fun x _ ↦ ?_
    simp_rw [hjbTruncField_def, truncHamiltonian_def, finDiffVec_apply]
    exact ((Finset.aestronglyMeasurable_fun_sum (Finset.univ.erase x) fun _ _ ↦
      aestronglyMeasurable_const.sub ((hb_int x).aestronglyMeasurable.mul
        aestronglyMeasurable_const)).sub (hf_int x).aestronglyMeasurable).smul_const _
  · rw [show (fun s ↦ hjbTruncField C f b μ s 0) =
        fun s ↦ ∑ x : S, (-f x (μ s)) • (Pi.single x (1 : ℝ) : S → ℝ) by
      rw [fun_pi_eq_sum_single (fun s ↦ hjbTruncField C f b μ s 0)]
      funext s; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hjbTruncField_def, truncHamiltonian_def, Finset.sum_eq_zero fun y _ ↦ by
        simp [finDiffVec_apply, finDiff_def, min_eq_left hC], zero_sub]]
    exact integrable_finsetSum (Finset.univ : Finset S) fun x _ ↦
      ((hf_int x).neg.smul_const (Pi.single x (1 : ℝ) : S → ℝ) : _)
  · refine Eventually.of_forall fun s v w ↦ ?_
    have hk_nn : 0 ≤ 2 * (Fintype.card S : ℝ) * (C + ∑ z : S, |b z (μ s)|) :=
      mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        (add_nonneg hC (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hk_nn (norm_nonneg _))]
    intro x; rw [Pi.sub_apply, Real.norm_eq_abs]; exact abs_hjbTruncField_sub_le hC f b μ s v w x

/-- Backward Carathéodory solution to the truncated HJB equation on `[0, T]` with terminal
condition `g · (μ T)` and control cutoff `2 * (T * simplexSupNorm f + simplexSupNorm g) + 1`,
clamped to `[0, T]` via `max 0 (min t T)`. -/
def hjbSol (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (t : ℝ) (x : S) : ℝ := by
  classical
  exact if h : 0 ≤ T ∧ (∀ z : S, IntegrableOn (fun s ↦ f z (μ s)) (Set.Icc 0 T)) ∧
      (∀ z : S, IntegrableOn (fun s ↦ b z (μ s)) (Set.Icc 0 T)) then
    (isCaratheodoryLipschitzOn_hjbTruncField T
      (2 * (T * simplexSupNorm f + simplexSupNorm g) + 1) h.1
      (by have h1 := mul_nonneg h.1 (simplexSupNorm_nonneg f); linarith [simplexSupNorm_nonneg g])
      h.2.1 h.2.2).backwardSol (fun z ↦ g z (μ T)) (max 0 (min t T)) x
  else g x (μ T)

@[simp, grind =] theorem hjbSol_terminal (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (x : S) : hjbSol T f g b μ T x = g x (μ T) := by
  dsimp only [hjbSol]; split_ifs with h
  · rw [min_self, max_eq_right h.1, ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal]
  · rfl

/-- Global continuity of `t ↦ hjbSol T f g b μ t x` on `ℝ`. -/
theorem continuous_hjbSol (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (x : S) : Continuous (fun t ↦ hjbSol T f g b μ t x) := by
  dsimp only [hjbSol]; split_ifs with h
  · have hC : 0 ≤ 2 * (T * simplexSupNorm f + simplexSupNorm g) + 1 := by
      have h1 := mul_nonneg h.1 (simplexSupNorm_nonneg f); linarith [simplexSupNorm_nonneg g]
    exact (continuous_apply x).comp (((isCaratheodoryLipschitzOn_hjbTruncField T
      (2 * (T * simplexSupNorm f + simplexSupNorm g) + 1) h.1 hC h.2.1
      h.2.2).continuousOn_backwardSol (fun z ↦ g z (μ T))).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun t ↦ ⟨le_max_left _ _, max_le h.1 (min_le_right _ _)⟩)
  · exact continuous_const

/-- Absolute continuity of `t ↦ hjbSol T f g b μ t x` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_hjbSol {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} (hT : 0 ≤ T)
    (hf_int : ∀ z : S, IntegrableOn (fun s ↦ f z (μ s)) (Set.Icc 0 T))
    (hb_int : ∀ z : S, IntegrableOn (fun s ↦ b z (μ s)) (Set.Icc 0 T)) (x : S) :
    AbsolutelyContinuousOnInterval (fun t ↦ hjbSol T f g b μ t x) 0 T := by
  have hC : 0 ≤ 2 * (T * simplexSupNorm f + simplexSupNorm g) + 1 := by
    have h1 := mul_nonneg hT (simplexSupNorm_nonneg f); linarith [simplexSupNorm_nonneg g]
  refine ((ContinuousLinearMap.proj (R := ℝ) x).lipschitzWith.comp_absolutelyContinuousOnInterval
    ((isCaratheodoryLipschitzOn_hjbTruncField T
      (2 * (T * simplexSupNorm f + simplexSupNorm g) + 1) hT hC hf_int
      hb_int).absolutelyContinuousOnInterval_backwardSol (fun z ↦ g z (μ T)))).congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht; dsimp only [hjbSol, Function.comp_apply, ContinuousLinearMap.proj_apply]
  rw [dite_eq_left ⟨hT, hf_int, hb_int⟩, min_eq_left ht.2, max_eq_right ht.1]

private lemma hjbSol_ae_hasDerivAt_trunc {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} (hT : 0 ≤ T)
    (hf_int : ∀ z : S, IntegrableOn (fun s ↦ f z (μ s)) (Set.Icc 0 T))
    (hb_int : ∀ z : S, IntegrableOn (fun s ↦ b z (μ s)) (Set.Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ x : S,
      HasDerivAt (fun s ↦ hjbSol T f g b μ s x)
        (hjbTruncField (2 * (T * simplexSupNorm f + simplexSupNorm g) + 1) f b μ t
          (hjbSol T f g b μ t) x) t := by
  have hC : 0 ≤ 2 * (T * simplexSupNorm f + simplexSupNorm g) + 1 := by
    have h1 := mul_nonneg hT (simplexSupNorm_nonneg f); linarith [simplexSupNorm_nonneg g]
  have hcar := isCaratheodoryLipschitzOn_hjbTruncField T
    (2 * (T * simplexSupNorm f + simplexSupNorm g) + 1) hT hC hf_int hb_int
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1
      (hcar.ae_hasDerivAt_backwardSol (fun z ↦ g z (μ T))),
    (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ 0),
    (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ T)] with t hdt ht0 htT htIcc x
  have heq : (fun s ↦ hjbSol T f g b μ s x) =ᶠ[𝓝 t]
      (fun s ↦ hcar.backwardSol (fun z ↦ g z (μ T)) s x) := by
    filter_upwards [Ioo_mem_nhds (htIcc.1.lt_of_ne' ht0) (htIcc.2.lt_of_ne htT)] with s hs
    dsimp only [hjbSol]
    rw [dite_eq_left ⟨hT, hf_int, hb_int⟩, min_eq_left hs.2.le, max_eq_right hs.1.le]
  rw [show hjbSol T f g b μ t = hcar.backwardSol (fun z ↦ g z (μ T)) t from funext fun z ↦ by
    dsimp only [hjbSol]
    rw [dite_eq_left ⟨hT, hf_int, hb_int⟩, min_eq_left htIcc.2, max_eq_right htIcc.1]]
  exact ((ContinuousLinearMap.proj (R := ℝ) x).hasFDerivAt.comp_hasDerivAt t
    (hdt htIcc)).congr_of_eventuallyEq heq

private lemma ac_finset_sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (φ i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, φ i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i s' hi ih =>
    exact ((hφ i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj))).congr
      fun t _ ↦ by dsimp only [Pi.add_apply]; rw [Finset.sum_insert hi]

section DynkinHelper

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private lemma dynkin_integral_eq_sub {a : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator a) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {u u' : ℝ → S → ℝ} (hu_ac : ∀ z : S, AbsolutelyContinuousOnInterval (fun s ↦ u s z) t T)
    (hu_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc t T),
      ∀ z : S, HasDerivAt (fun r ↦ u r z) (u' s z) s) (x : S) :
    IntervalIntegrable (fun s ↦ ∑ w : S, Matrix.markovEvolution a t s x w *
      (u' s w + ∑ z ∈ Finset.univ.erase w, a s w z * finDiff (u s) z w)) volume t T ∧
      (∑ z : S, Matrix.markovEvolution a t T x z * u T z) - u t x =
        ∫ s in t..T, ∑ w : S, Matrix.markovEvolution a t s x w *
          (u' s w + ∑ z ∈ Finset.univ.erase w, a s w z * finDiff (u s) z w) := by
  let ψ : ℝ → ℝ := fun s ↦ ∑ z : S, Matrix.markovEvolution a t s x z * u s z
  let g : ℝ → ℝ := fun s ↦ ∑ w : S, Matrix.markovEvolution a t s x w *
    (u' s w + ∑ z ∈ Finset.univ.erase w, a s w z * finDiff (u s) z w)
  let evalXZ (z : S) : Matrix S S ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M x z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_apply_apply x z }
  have hψ_ac : AbsolutelyContinuousOnInterval ψ t T := ac_finset_sum Finset.univ fun z _ ↦
    ((evalXZ z).lipschitzWith.comp_absolutelyContinuousOnInterval
      (Matrix.absolutelyContinuousOnInterval_markovEvolution ha ht0 htT)).mul (hu_ac z)
  have hψ_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc t T), HasDerivAt ψ (g s) s := by
    filter_upwards [Matrix.ae_hasDerivAt_markovEvolution ha ht0 htT, hu_deriv,
      ae_restrict_mem measurableSet_Icc] with s hdsP hdsu hs
    have hsum_deriv : HasDerivAt ψ (∑ z : S, ((Matrix.markovEvolution a t s * a s) x z * u s z +
        Matrix.markovEvolution a t s x z * u' s z)) s :=
      HasDerivAt.fun_sum fun z _ ↦ ((evalXZ z).hasFDerivAt.comp_hasDerivAt s hdsP).mul (hdsu z)
    have hfirst : (∑ z : S, (Matrix.markovEvolution a t s * a s) x z * u s z) =
        ∑ w : S, Matrix.markovEvolution a t s x w *
          ∑ z ∈ Finset.univ.erase w, a s w z * finDiff (u s) z w := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
      have hrow : ∑ z : S, a s w z * u s w = 0 := by
        rw [← Finset.sum_mul, (ha.isMarkovGenerator (ht0.trans hs.1)).row_sum w, zero_mul]
      calc ∑ z : S, a s w z * u s z
          = (∑ z : S, a s w z * u s z) - ∑ z : S, a s w z * u s w := by rw [hrow, sub_zero]
        _ = ∑ z : S, a s w z * finDiff (u s) z w := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun z _ ↦ by rw [finDiff_def, mul_sub]
        _ = ∑ z ∈ Finset.univ.erase w, a s w z * finDiff (u s) z w := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), finDiff_self, mul_zero, zero_add]
    have hid : (∑ z : S, ((Matrix.markovEvolution a t s * a s) x z * u s z +
        Matrix.markovEvolution a t s x z * u' s z)) = g s := by
      rw [Finset.sum_add_distrib, hfirst, add_comm]; simp_rw [g, mul_add, Finset.sum_add_distrib]
    exact hid ▸ hsum_deriv
  have hg_Ioc_ae : (deriv ψ) =ᵐ[volume.restrict (Set.Ioc t T)] g :=
    (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hψ_deriv).mono fun _ hs ↦ hs.deriv
  refine ⟨⟨hψ_ac.intervalIntegrable_deriv.1.congr_fun_ae hg_Ioc_ae,
    by rw [Set.Ioc_eq_empty (not_lt.2 htT)]; exact integrableOn_empty⟩, ?_⟩
  have hψt : ψ t = u t x := by
    dsimp only [ψ]; rw [Matrix.markovEvolution_self, Finset.sum_eq_single x]
    · simp
    · intro z _ hzx; simp [Matrix.one_apply_ne (Ne.symm hzx)]
    · simp
  rw [← hψt, ← hψ_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le htT,
    intervalIntegral.integral_of_le htT]
  exact integral_congr_ae hg_Ioc_ae

end DynkinHelper

private lemma dynkin_hjbSol_aux {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ)
    {a : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator a) {u' : ℝ → S → ℝ}
    (hu_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      ∀ z : S, HasDerivAt (fun r ↦ hjbSol T f g b μ r z) (u' s z) s) :
    IntervalIntegrable (fun s ↦ ∑ w : S, Matrix.markovEvolution a t s x w *
      (u' s w + ∑ z ∈ Finset.univ.erase w, a s w z * finDiff (hjbSol T f g b μ s) z w))
      volume t T ∧
      (∑ z : S, Matrix.markovEvolution a t T x z * g z (μ T)) - hjbSol T f g b μ t x =
        ∫ s in t..T, ∑ w : S, Matrix.markovEvolution a t s x w *
          (u' s w + ∑ z ∈ Finset.univ.erase w, a s w z * finDiff (hjbSol T f g b μ s) z w) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨hii, heq⟩ := dynkin_integral_eq_sub ha ht.1 ht.2
    (fun z ↦ (absolutelyContinuousOnInterval_hjbSol hT hD.f_integrableOn hD.b_integrableOn z).mono
      (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht.1))
    (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ht.1) hu_deriv) x
  exact ⟨hii, by simpa only [hjbSol_terminal] using heq⟩

private lemma sum_erase_controlledGenerator_mul {T : ℝ} (α : ℝ → S → S → ℝ)
    (b : S → EuclideanSpace ℝ S → ℝ) (μ : ℝ → EuclideanSpace ℝ S) {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    (u : S → ℝ) (w : S) :
    ∑ z ∈ Finset.univ.erase w, controlledGenerator T α b μ s w z * finDiff u z w =
      ∑ z ∈ Finset.univ.erase w, (α s w z + b w (μ s)) * finDiff u z w :=
  Finset.sum_congr rfl fun z hz ↦ by
    rw [controlledGenerator_of_mem _ _ _ hs,
      controlledMatrix_of_ne _ _ _ _ (Finset.ne_of_mem_erase hz)]

/-- Uniform bound `|hjbSol T f g b μ t x| ≤ T * ‖f‖_∞ + ‖g‖_∞` on `[0, T]`. -/
theorem hjbSol_abs_le {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    |hjbSol T f g b μ t x| ≤ T * simplexSupNorm f + simplexSupNorm g := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let C : ℝ := 2 * (T * simplexSupNorm f + simplexSupNorm g) + 1
  have hC : 0 ≤ C := by
    have h1 := mul_nonneg hT (simplexSupNorm_nonneg f); linarith [simplexSupNorm_nonneg g]
  let u : ℝ → S → ℝ := hjbSol T f g b μ
  let u' : ℝ → S → ℝ := fun s z ↦ hjbTruncField C f b μ s (u s) z
  have hu_deriv := hjbSol_ae_hasDerivAt_trunc (g := g) hT hD.f_integrableOn hD.b_integrableOn
  have hu_upper : u t x ≤ T * simplexSupNorm f + simplexSupNorm g := by
    have ha0 := isLocallyIntegrableGenerator_controlledGenerator
      (zero_isAdmissibleFeedback hD.b_integrableOn) hD.mem_probSimplex hD.b_nonneg hD.b_measurable
    obtain ⟨hdyn_ii, hdyn_eq⟩ := dynkin_hjbSol_aux x ht hD ha0 hu_deriv
    have hmono : ∫ s in t..T, (-simplexSupNorm f) ≤ ∫ s in t..T, ∑ w : S,
        Matrix.markovEvolution (controlledGenerator T 0 b μ) t s x w *
          (u' s w + ∑ z ∈ Finset.univ.erase w,
            controlledGenerator T 0 b μ s w z * finDiff (u s) z w) := by
      refine intervalIntegral.integral_mono_ae_restrict ht.2 intervalIntegrable_const hdyn_ii ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs0T : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
      refine le_sum_markovEvolution_mul ha0 ht.1 hs.1 x fun w ↦ ?_
      have hge_tr := truncHamiltonian_ge_zero_control hC w b (μ s) (finDiffVec (u s) w)
      have hf_ge := neg_le_neg
        ((le_abs_self _).trans (abs_le_simplexSupNorm hD.f_bdd w (hD.mem_probSimplex s hs0T)))
      dsimp only [u', hjbTruncField]; rw [sum_erase_controlledGenerator_mul 0 b μ hs0T (u s) w]
      simp_rw [Pi.zero_apply, zero_add, finDiffVec_apply] at hge_tr ⊢; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hdyn_eq] at hmono
    have hterm_le := sum_markovEvolution_mul_le ha0 ht.1 ht.2 x fun z ↦
      (le_abs_self _).trans
        (abs_le_simplexSupNorm hD.g_bdd z (hD.mem_probSimplex T ⟨ht.1.trans ht.2, le_rfl⟩))
    nlinarith [ht.1, simplexSupNorm_nonneg f]
  have hu_lower : -(T * simplexSupNorm f + simplexSupNorm g) ≤ u t x := by
    let α_tr : ℝ → S → S → ℝ := fun s w z ↦ min (negPart (finDiff (u s) z w)) C
    have hα_cont (w z : S) : Continuous (fun s ↦ α_tr s w z) :=
      (((continuous_hjbSol T f g b μ z).sub (continuous_hjbSol T f g b μ w)).neg.max
        continuous_const).min continuous_const
    have hα_tr : IsAdmissibleFeedback T b μ α_tr := by
      refine isAdmissibleFeedback_iff.2
        ⟨fun w z _ ↦ (hα_cont w z).measurable, fun _ _ _ _ _ ↦ le_min (negPart_nonneg _) hC, ?_⟩
      simp_rw [totalOffDiagRate_controlledMatrix]
      exact integrable_finsetSum _ fun w _ ↦ integrable_finsetSum _ fun z _ ↦
        ((integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono'
          (hα_cont w z).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (negPart_nonneg _) hC)]
            exact min_le_right _ _)).add (hD.b_integrableOn w)
    have ha_tr := isLocallyIntegrableGenerator_controlledGenerator hα_tr hD.mem_probSimplex
      hD.b_nonneg hD.b_measurable
    obtain ⟨hdyn_ii, hdyn_eq⟩ := dynkin_hjbSol_aux x ht hD ha_tr hu_deriv
    have hmono : (∫ s in t..T, ∑ w : S,
          Matrix.markovEvolution (controlledGenerator T α_tr b μ) t s x w *
            (u' s w + ∑ z ∈ Finset.univ.erase w,
              controlledGenerator T α_tr b μ s w z * finDiff (u s) z w)) ≤
        ∫ s in t..T, simplexSupNorm f := by
      refine intervalIntegral.integral_mono_ae_restrict ht.2 hdyn_ii intervalIntegrable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs0T : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
      refine sum_markovEvolution_mul_le ha_tr ht.1 hs.1 x fun w ↦ ?_
      have htr := truncHamiltonian_eq_hamiltonianVariational C w b (μ s) (finDiffVec (u s) w)
      rw [hamiltonianVariational_def, ← controlCost_def,
        show (fun z ↦ min (negPart (finDiffVec (u s) w z)) C) = α_tr s w from rfl] at htr
      have hf_le := (neg_le_abs _).trans
        (abs_le_simplexSupNorm hD.f_bdd w (hD.mem_probSimplex s hs0T))
      dsimp only [u', hjbTruncField]
      rw [sum_erase_controlledGenerator_mul α_tr b μ hs0T (u s) w, htr]
      simp_rw [finDiffVec_apply]; linarith [controlCost_nonneg w (α_tr s w)]
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hdyn_eq] at hmono
    have hterm_ge := le_sum_markovEvolution_mul ha_tr ht.1 ht.2 x fun z ↦
      neg_le_of_abs_le
        (abs_le_simplexSupNorm hD.g_bdd z (hD.mem_probSimplex T ⟨ht.1.trans ht.2, le_rfl⟩))
    nlinarith [ht.1, simplexSupNorm_nonneg f]
  exact abs_le.2 ⟨hu_lower, hu_upper⟩

/-- Strict gradient bound `|finDiff (hjbSol T f g b μ s) y z| < 2 * (T * ‖f‖_∞ + ‖g‖_∞) + 1`
everywhere on `[0, T]`. -/
theorem abs_finDiff_hjbSol_lt {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {s : ℝ} (y z : S) (hs : s ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    |finDiff (hjbSol T f g b μ s) y z| < 2 * (T * simplexSupNorm f + simplexSupNorm g) + 1 := by
  rw [finDiff_def]
  exact (abs_sub _ _).trans_lt (by linarith [hjbSol_abs_le y hs hD, hjbSol_abs_le z hs hD])

private lemma negPart_finDiff_hjbSol_le {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {s : ℝ} (y z : S) (hs : s ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    negPart (finDiff (hjbSol T f g b μ s) y z) ≤
      2 * (T * simplexSupNorm f + simplexSupNorm g) + 1 :=
  (show negPart (finDiff (hjbSol T f g b μ s) y z) ≤ |finDiff (hjbSol T f g b μ s) y z| by
    rw [negPart_def]; exact max_le (neg_le_abs _) (abs_nonneg _)).trans
    (abs_finDiff_hjbSol_lt y z hs hD).le

/-- `hjbSol` solves the untruncated backward Carathéodory HJB equation a.e. on `[0, T]`. -/
theorem hjbSol_ae_hasDerivAt {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} (hT : 0 ≤ T) (hD : IsBoundedControlFlow T f g b μ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∀ x : S,
      HasDerivAt (fun s ↦ hjbSol T f g b μ s x)
        (hamiltonian x b (μ t) (finDiffVec (hjbSol T f g b μ t) x) - f x (μ t)) t := by
  filter_upwards [hjbSol_ae_hasDerivAt_trunc hT hD.f_integrableOn hD.b_integrableOn,
    ae_restrict_mem measurableSet_Icc] with t hdt ht x
  exact (show hjbTruncField (2 * (T * simplexSupNorm f + simplexSupNorm g) + 1) f b μ t
      (hjbSol T f g b μ t) x =
      hamiltonian x b (μ t) (finDiffVec (hjbSol T f g b μ t) x) - f x (μ t) by
    rw [hjbTruncField_def]; congr 1
    refine truncHamiltonian_eq_hamiltonian x b (μ t) (finDiffVec (hjbSol T f g b μ t) x) ?_
    intro y _; rw [finDiffVec_apply]; exact negPart_finDiff_hjbSol_le y x ht hD) ▸ hdt x

/-- Optimal feedback control `α^*(s, z, y) = [Δ^y u(s, z)]_-` associated with `hjbSol`. -/
def optFeedback (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (z y : S) : ℝ :=
  negPart (finDiff (hjbSol T f g b μ s) y z)

/-- Definitional unfolding of `optFeedback`. -/
theorem optFeedback_def (T : ℝ) (f g b : S → EuclideanSpace ℝ S → ℝ)
    (μ : ℝ → EuclideanSpace ℝ S) (s : ℝ) (z y : S) :
    optFeedback T f g b μ s z y = negPart (finDiff (hjbSol T f g b μ s) y z) := rfl

/-- The optimal feedback `optFeedback T f g b μ` is admissible whenever `s ↦ b x (μ s)` is
integrable on `[0, T]`. -/
theorem isAdmissibleFeedback_optFeedback {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S}
    (hb_int : ∀ x : S, IntegrableOn (fun s ↦ b x (μ s)) (Set.Icc 0 T)) :
    IsAdmissibleFeedback T b μ (optFeedback T f g b μ) := by
  have hcont (x y : S) : Continuous (fun s ↦ optFeedback T f g b μ s x y) := by
    simp_rw [optFeedback_def, finDiff_def, negPart_def]
    exact ((continuous_hjbSol T f g b μ y).sub (continuous_hjbSol T f g b μ x)).neg.max
      continuous_const
  refine isAdmissibleFeedback_iff.2 ⟨fun x y _ ↦ (hcont x y).measurable,
    fun _ _ _ _ _ ↦ negPart_nonneg _, ?_⟩
  simp_rw [totalOffDiagRate_controlledMatrix]
  exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
    (hcont x y).continuousOn.integrableOn_Icc.add (hb_int x)

private lemma dynkin_opt_diff_eval {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ)
    {a : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator a) :
    let u' : ℝ → S → ℝ :=
      fun s z ↦ hamiltonian z b (μ s) (finDiffVec (hjbSol T f g b μ s) z) - f z (μ s)
    let g_dyn : ℝ → ℝ := fun s ↦ ∑ w : S, Matrix.markovEvolution a t s x w *
      (u' s w + ∑ z ∈ Finset.univ.erase w, a s w z * finDiff (hjbSol T f g b μ s) z w)
    let g_run : ℝ → ℝ := fun s ↦ ∑ w : S, Matrix.markovEvolution a t s x w * f w (μ s)
    IntervalIntegrable (fun s ↦ -g_dyn s - g_run s) volume t T ∧
      ∫ s in Set.Ioc t T, (-g_dyn s - g_run s) =
        hjbSol T f g b μ t x -
          (∑ z : S, Matrix.markovEvolution a t T x z * g z (μ T)) - ∫ s in t..T, g_run s := by
  intro u' g_dyn g_run
  obtain ⟨hdyn_ii, hdyn_eq⟩ :=
    dynkin_hjbSol_aux x ht hD ha (hjbSol_ae_hasDerivAt (ht.1.trans ht.2) hD)
  have hrun_ii : IntervalIntegrable g_run volume t T :=
    intervalIntegrable_runningCost ha x ht hD
  refine ⟨hdyn_ii.neg.sub hrun_ii, ?_⟩
  have hsub := intervalIntegral.integral_sub hdyn_ii.neg hrun_ii
  rw [← intervalIntegral.integral_of_le ht.2]
  calc ∫ s in t..T, (-g_dyn s - g_run s)
      = (∫ s in t..T, -g_dyn s) - ∫ s in t..T, g_run s := hsub
    _ = -(∫ s in t..T, g_dyn s) - ∫ s in t..T, g_run s := by rw [intervalIntegral.integral_neg]
    _ = _ := by rw [← hdyn_eq]; ring

/-- Dynkin verification lower bound: `hjbSol T f g b μ t x ≤ expectedCostEReal T f g b μ t x α`
for every admissible feedback `α`. -/
theorem hjbSol_le_expectedCostEReal {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) {α : ℝ → S → S → ℝ} (ht : t ∈ Set.Icc 0 T)
    (hα : IsAdmissibleFeedback T b μ α) (hD : IsBoundedControlFlow T f g b μ) :
    ((hjbSol T f g b μ t x : ℝ) : EReal) ≤ expectedCostEReal T f g b μ t x α := by
  have ha := isLocallyIntegrableGenerator_controlledGenerator hα hD.mem_probSimplex hD.b_nonneg
    hD.b_measurable
  obtain ⟨hh_ii, hh_eval⟩ := dynkin_opt_diff_eval x ht hD ha
  let u : ℝ → S → ℝ := hjbSol T f g b μ
  let u' : ℝ → S → ℝ := fun s z ↦ hamiltonian z b (μ s) (finDiffVec (u s) z) - f z (μ s)
  let g_dyn : ℝ → ℝ := fun s ↦ ∑ w : S,
    Matrix.markovEvolution (controlledGenerator T α b μ) t s x w *
      (u' s w + ∑ z ∈ Finset.univ.erase w, controlledGenerator T α b μ s w z * finDiff (u s) z w)
  let g_run : ℝ → ℝ := fun s ↦ ∑ w : S,
    Matrix.markovEvolution (controlledGenerator T α b μ) t s x w * f w (μ s)
  let g_ctrl : ℝ → ℝ := fun s ↦ ∑ w : S,
    Matrix.markovEvolution (controlledGenerator T α b μ) t s x w * controlCost w (α s w)
  let h : ℝ → ℝ := fun s ↦ -g_dyn s - g_run s
  have hh_pos_int : IntegrableOn (fun s ↦ max (h s) 0) (Set.Ioc t T) := by
    rw [show (fun s ↦ max (h s) 0) = fun s ↦ (h s + |h s|) / 2 from funext fun s ↦ by
      rcases le_total (h s) 0 with hs | hs
      · rw [max_eq_right hs, abs_of_nonpos hs]; ring
      · rw [max_eq_left hs, abs_of_nonneg hs]; ring]
    exact (hh_ii.1.add hh_ii.1.norm).div_const 2
  have hh_pos_le_ctrl : ∀ᵐ s ∂volume.restrict (Set.Ioc t T),
      ENNReal.ofReal (max (h s) 0) ≤ ENNReal.ofReal (g_ctrl s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0T : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht.1 hs.1.le
    refine ENNReal.ofReal_le_ofReal (max_le ?_ (Finset.sum_nonneg fun w _ ↦ mul_nonneg
      (hstoc.nonneg x w) (controlCost_nonneg w (α s w))))
    calc -g_dyn s - g_run s
        = ∑ w : S, (-(Matrix.markovEvolution (controlledGenerator T α b μ) t s x w *
            (u' s w + ∑ z ∈ Finset.univ.erase w,
              controlledGenerator T α b μ s w z * finDiff (u s) z w)) -
            Matrix.markovEvolution (controlledGenerator T α b μ) t s x w * f w (μ s)) := by
            simp only [g_dyn, g_run, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      _ ≤ g_ctrl s := Finset.sum_le_sum fun w _ ↦ by
            have hgreat := (isGreatest_hamiltonian w b (μ s) (finDiffVec (u s) w)).2
              ⟨α s w, fun z hz ↦ hα.nonneg hs0T hz, rfl⟩
            rw [hamiltonianVariational_def, ← controlCost_def] at hgreat
            have hdiff_le : -(u' s w + ∑ z ∈ Finset.univ.erase w,
                controlledGenerator T α b μ s w z * finDiff (u s) z w) - f w (μ s) ≤
                controlCost w (α s w) := by
              dsimp only [u']; rw [sum_erase_controlledGenerator_mul α b μ hs0T (u s) w]
              simp_rw [finDiffVec_apply] at hgreat; linarith
            linarith [mul_le_mul_of_nonneg_left hdiff_le (hstoc.nonneg x w)]
  have hmax_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc t T)] (fun s ↦ max (h s) 0) :=
    Eventually.of_forall fun _ ↦ le_max_right _ _
  have hreal_to_ereal : ((∫ s in Set.Ioc t T, h s : ℝ) : EReal) ≤
      ((∫⁻ s in Set.Ioc t T, ENNReal.ofReal (g_ctrl s)) : EReal) :=
    calc ((∫ s in Set.Ioc t T, h s : ℝ) : EReal)
        ≤ ((∫ s in Set.Ioc t T, max (h s) 0 : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.2 (integral_mono hh_ii.1 hh_pos_int fun s ↦ le_max_left _ _)
      _ = ((ENNReal.ofReal (∫ s in Set.Ioc t T, max (h s) 0) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hmax_nn)]
      _ = ((∫⁻ s in Set.Ioc t T, ENNReal.ofReal (max (h s) 0)) : EReal) := by
            rw [ofReal_integral_eq_lintegral_ofReal hh_pos_int hmax_nn]
      _ ≤ ((∫⁻ s in Set.Ioc t T, ENNReal.ofReal (g_ctrl s)) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae hh_pos_le_ctrl)
  rw [hh_eval] at hreal_to_ereal; rw [expectedCostEReal_def]
  calc ((u t x : ℝ) : EReal)
      = ((u t x - (∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t T x z *
            g z (μ T)) - ∫ s in t..T, g_run s : ℝ) : EReal) +
          ((∫ s in t..T, g_run s : ℝ) : EReal) +
          ((∑ z : S, Matrix.markovEvolution (controlledGenerator T α b μ) t T x z *
            g z (μ T) : ℝ) : EReal) := by rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    _ ≤ _ := add_le_add (add_le_add hreal_to_ereal le_rfl) le_rfl

/-- Exact attainment in `EReal`: `expectedCostEReal` at `optFeedback` equals `hjbSol`. -/
theorem expectedCostEReal_optFeedback_eq_hjbSol {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    expectedCostEReal T f g b μ t x (optFeedback T f g b μ) =
      ((hjbSol T f g b μ t x : ℝ) : EReal) := by
  have hopt := isAdmissibleFeedback_optFeedback (f := f) (g := g) hD.b_integrableOn
  have ha := isLocallyIntegrableGenerator_controlledGenerator hopt hD.mem_probSimplex hD.b_nonneg
    hD.b_measurable
  have hc_int : IntegrableOn
      (fun s ↦ ∑ z : S, Matrix.markovEvolution (controlledGenerator T (optFeedback T f g b μ) b μ)
        t s x z * controlCost z (optFeedback T f g b μ s z)) (Set.Ioc t T) :=
    integrableOn_controlCost_of_bdd x ht hopt hD.mem_probSimplex hD.b_nonneg hD.b_measurable
      (M := 2 * (T * simplexSupNorm f + simplexSupNorm g) + 1) fun s hs w z _ ↦ by
        rw [optFeedback_def, abs_of_nonneg (negPart_nonneg _)]
        exact negPart_finDiff_hjbSol_le z w hs hD
  rw [expectedCostEReal_eq_real ht hopt hD.mem_probSimplex hD.b_nonneg hD.b_measurable hc_int]
  congr 1
  obtain ⟨_, hh_eval⟩ := dynkin_opt_diff_eval x ht hD ha
  let u : ℝ → S → ℝ := hjbSol T f g b μ
  let u' : ℝ → S → ℝ := fun s z ↦ hamiltonian z b (μ s) (finDiffVec (u s) z) - f z (μ s)
  have h_ae : ∀ᵐ s ∂volume.restrict (Set.Ioc t T),
      -(∑ w : S,
          Matrix.markovEvolution (controlledGenerator T (optFeedback T f g b μ) b μ) t s x w *
            (u' s w + ∑ z ∈ Finset.univ.erase w,
              controlledGenerator T (optFeedback T f g b μ) b μ s w z * finDiff (u s) z w)) -
        (∑ w : S, Matrix.markovEvolution (controlledGenerator T (optFeedback T f g b μ) b μ)
          t s x w * f w (μ s)) =
        ∑ w : S, Matrix.markovEvolution (controlledGenerator T (optFeedback T f g b μ) b μ)
          t s x w * controlCost w (optFeedback T f g b μ s w) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0T : s ∈ Set.Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
    have hterm (w : S) :
        u' s w + ∑ z ∈ Finset.univ.erase w,
            controlledGenerator T (optFeedback T f g b μ) b μ s w z * finDiff (u s) z w =
          -(controlCost w (optFeedback T f g b μ s w) + f w (μ s)) := by
      have hopt_eq := (hamiltonianVariational_eq_hamiltonian_iff w b (μ s) (finDiffVec (u s) w)
        (optFeedback T f g b μ s w) fun z _ ↦ negPart_nonneg _).2 fun z _ ↦ by
          rw [optFeedback_def, finDiffVec_apply]
      rw [hamiltonianVariational_def, ← controlCost_def] at hopt_eq
      dsimp only [u']
      rw [sum_erase_controlledGenerator_mul (optFeedback T f g b μ) b μ hs0T (u s) w, ← hopt_eq]
      simp_rw [finDiffVec_apply]; ring
    simp_rw [hterm, mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]; ring
  have hint_eq : ∫ s in t..T, ∑ w : S,
        Matrix.markovEvolution (controlledGenerator T (optFeedback T f g b μ) b μ)
          t s x w * controlCost w (optFeedback T f g b μ s w) =
      u t x - (∑ z : S, Matrix.markovEvolution (controlledGenerator T (optFeedback T f g b μ) b μ)
        t T x z * g z (μ T)) -
        ∫ s in t..T, ∑ w : S,
          Matrix.markovEvolution (controlledGenerator T (optFeedback T f g b μ) b μ)
            t s x w * f w (μ s) := by
    rw [intervalIntegral.integral_of_le ht.2, ← integral_congr_ae h_ae]
    exact hh_eval
  linarith

/-- Exact real-valued attainment:
`expectedCost T f g b μ t x (optFeedback T f g b μ) = hjbSol T f g b μ t x`. -/
theorem expectedCost_optFeedback_eq_hjbSol {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} {t : ℝ} (x : S) (ht : t ∈ Set.Icc 0 T)
    (hD : IsBoundedControlFlow T f g b μ) :
    expectedCost T f g b μ t x (optFeedback T f g b μ) = hjbSol T f g b μ t x := by
  rw [expectedCost_def, expectedCostEReal_optFeedback_eq_hjbSol x ht hD, EReal.toReal_coe]

/-- **Dynkin verification theorem**: the stochastic value function `valueFun T f g b μ` coincides
with the backward Carathéodory HJB solution `hjbSol T f g b μ` everywhere on `[0, T]`. -/
theorem valueFun_eq_hjbSol {T : ℝ} {f g b : S → EuclideanSpace ℝ S → ℝ}
    {μ : ℝ → EuclideanSpace ℝ S} (hD : IsBoundedControlFlow T f g b μ) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : S, valueFun T f g b μ t x = hjbSol T f g b μ t x := by
  intro t ht x
  have hopt := isAdmissibleFeedback_optFeedback (f := f) (g := g) hD.b_integrableOn
  have hfin : expectedCostEReal T f g b μ t x (optFeedback T f g b μ) ≠ ⊤ :=
    expectedCostEReal_optFeedback_eq_hjbSol x ht hD ▸ EReal.coe_ne_top _
  have hle := (valueFun_le_expectedCost ht hopt hD hfin).trans_eq
    (expectedCost_optFeedback_eq_hjbSol x ht hD)
  have hge : ((hjbSol T f g b μ t x : ℝ) : EReal) ≤
      sInf {c : EReal | ∃ α, IsAdmissibleFeedback T b μ α ∧
        c = expectedCostEReal T f g b μ t x α} :=
    le_sInf fun _ ⟨_, hα, h⟩ ↦ h ▸ hjbSol_le_expectedCostEReal x ht hα hD
  rw [← coe_valueFun_eq_sInf ht hD, EReal.coe_le_coe_iff] at hge
  exact le_antisymm hle hge

end HJBAndVerification

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: a two-state optimal control problem with nonlinear interaction
`b = prodSqInteraction`, nonzero running and terminal costs `f, g`, and barycenter flow `μ`,
jointly satisfying `valueFun = hjbSol`, path-law probability normalization, and Lemma 1's discrete
gradient estimate. -/
theorem exists_valueFun_eq_hjbSol_fin_two :
    ∃ (T : ℝ) (f g b : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (μ : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < T ∧ f ≠ 0 ∧ g ≠ 0 ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : Fin 2, valueFun T f g b μ t x = hjbSol T f g b μ t x) ∧
        IsProbabilityMeasure (controlledProcessLaw T (optFeedback T f g b μ) b μ 0 0) ∧
        gradSupNorm T (valueFun T f g b μ) ≤ 2 * (T * simplexSupNorm f + simplexSupNorm g) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun x ν ↦ ν x
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun x ν ↦ (x.1 : ℝ) * ν x
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ Convex.simplexBarycenter (Fin 2)
  have hD : IsBoundedControlFlow 1 f g prodSqInteraction μ :=
    { mem_probSimplex := fun _ _ ↦ Convex.simplexBarycenter_mem_probSimplex
      b_nonneg := fun z _ hm ↦ prodSqInteraction_isInteractionLip.nonneg z hm
      b_measurable := fun _ ↦ by dsimp only [μ]; exact measurable_const
      b_integrableOn := fun _ ↦ by
        dsimp only [μ]; exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      f_measurable := fun _ ↦ by dsimp only [μ]; exact measurable_const
      f_bdd := ⟨1, fun z m hm ↦ by
        rw [abs_of_nonneg ((Convex.mem_probSimplex_iff.1 hm).1 z)]
        exact Convex.coord_le_one_of_mem_probSimplex hm z⟩
      g_bdd := ⟨1, fun z m hm ↦ by
        dsimp only [g]
        have hz1 : (z.1 : ℝ) ≤ 1 := by
          exact_mod_cast Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.le_of_lt_succ z.2))
        have hm0 := (Convex.mem_probSimplex_iff.1 hm).1 z
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hm0]
        linarith [mul_le_mul_of_nonneg_right hz1 hm0,
          Convex.coord_le_one_of_mem_probSimplex hm z]⟩ }
  refine ⟨1, f, g, prodSqInteraction, μ, one_pos, ?_, ?_, valueFun_eq_hjbSol hD,
    isProbabilityMeasure_controlledProcessLaw (isAdmissibleFeedback_optFeedback hD.b_integrableOn)
      hD.mem_probSimplex hD.b_nonneg hD.b_measurable le_rfl 0,
    gradSupNorm_valueFun_le zero_le_one hD⟩
  · intro hf; have hv := congrFun (congrFun hf 0) (Convex.simplexBarycenter (Fin 2))
    dsimp [f] at hv; rw [Convex.simplexBarycenter_apply] at hv; norm_num at hv
  · intro hg; have hv := congrFun (congrFun hg 1) (Convex.simplexBarycenter (Fin 2))
    dsimp [g] at hv; rw [Convex.simplexBarycenter_apply] at hv; norm_num at hv

/-- Sharpness witness on `Fin 2`: a feedback control taking negative off-diagonal rates fails
`IsAdmissibleFeedback`. -/
theorem not_isAdmissibleFeedback_neg_fin_two :
    ¬ IsAdmissibleFeedback (1 : ℝ) (prodSqInteraction (S := Fin 2))
      (fun _ ↦ Convex.simplexBarycenter (Fin 2)) (fun _ _ _ ↦ (-1 : ℝ)) := fun hadm ↦ by
  have h01 := hadm.nonneg ⟨le_rfl, zero_le_one⟩ (x := (0 : Fin 2)) (y := (1 : Fin 2)) (by decide)
  norm_num at h01

end Witnesses

end Papers.arxiv_2607_22537

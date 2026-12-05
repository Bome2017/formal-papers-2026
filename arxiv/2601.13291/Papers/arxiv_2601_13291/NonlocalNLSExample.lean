/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.NonlinearExistence
public import Papers.arxiv_2601_13291.SignRegion

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Nonlocal Nonlinear Schrödinger Example (`\ref{prorixi}`)

Formalizes Example `\ref{prorixi}` (`L1746–1795`) of Cabada–Cambeses-Franco (`arXiv:2601.13291v1`)
under standard Lean axioms:

* Equivalence between the stationary nonlocal nonlinear Schrödinger equation `(prorixi)` and the
  nonlinear reflection-piecewise periodic problem `(nolinear2)` for `ħ ≠ 0`, `m_p ≠ 0`, together
  with the Carathéodory property of `f_NLS`.
* General positive and negative periodic solution theorems (`L1751–1771`, `L1793`) under Condition
  `(1)` and the tightened Condition `(2)` (swapping `L / (2 T l²)` and `1 / (2 T L)` in
  `L1766–1767`).
* Explicit counterexample to the literal Condition `(2)` (`L1766–1767`) at `T = 1`, `ħ = 1`,
  `m_p = 1/2`, `β = -1`, `M = 0`, `α = 0`, `μ = -1 / (2 L)`.
* Particular case `M = 0` (`L1773–1792`): impossibility of the literal sublinear algebraic box
  (`L1784`) for `0 < r < R` and `μ > 0`, strict regime `0 < m < (π / (2 T))²` excluding the
  boundary endpoints `m = 0` and `m = (π / (2 T))²` (`L1774`), tightened superlinear existence
  theorem (`L1788`), unconditional joint witness inhabiting all hypotheses, and explicit constant
  positive solution `φ(x) = √((μ - β) / α)` for `M = 0, α > 0, μ > 0, β ≤ 0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Equivalence between `(nolinear2)` and `(prorixi)` -/

/-- Nonlinear forcing function `f(t, x, y, z) = (α |z|² x - μ x + β y) / (ħ² / (2 m_p))`
associated with the stationary nonlocal nonlinear Schrödinger equation `(prorixi)` (`L1749`). -/
def nonlocalNLSFun (hbar mp alpha beta mu : ℝ) (_t x y z : ℝ) : ℝ :=
  (alpha * z ^ 2 * x - mu * x + beta * y) / (hbar ^ 2 / (2 * mp))

/-- Definitional formula for `nonlocalNLSFun`. -/
lemma nonlocalNLSFun_def (hbar mp alpha beta mu t x y z : ℝ) :
    nonlocalNLSFun hbar mp alpha beta mu t x y z =
      (alpha * z ^ 2 * x - mu * x + beta * y) / (hbar ^ 2 / (2 * mp)) := by
  rw [nonlocalNLSFun]

/-- Evaluation formula for `nonlocalNLSFun`. -/
@[simp]
lemma nonlocalNLSFun_apply (hbar mp alpha beta mu t x y z : ℝ) :
    nonlocalNLSFun hbar mp alpha beta mu t x y z =
      (alpha * z ^ 2 * x - mu * x + beta * y) / (hbar ^ 2 / (2 * mp)) := by
  rw [nonlocalNLSFun]

/-- `nonlocalNLSFun hbar mp alpha beta mu` satisfies the Carathéodory conditions on `[-T, T]`
unconditionally for all real parameters (`L1749`). -/
theorem isCaratheodoryFun_nonlocalNLS (T hbar mp alpha beta mu : ℝ) :
    IsCaratheodoryFun T (nonlocalNLSFun hbar mp alpha beta mu) := by
  rw [isCaratheodoryFun_def]
  refine ⟨fun _ _ _ _ ↦ rfl, Eventually.of_forall fun _ ↦ ?_,
    fun _ _ _ ↦ aestronglyMeasurable_const, fun R _ ↦ ?_⟩
  · have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
        (alpha * p.2.2 ^ 2 * p.1 - mu * p.1 + beta * p.2.1) / (hbar ^ 2 / (2 * mp))) := by
      fun_prop
    simpa [nonlocalNLSFun_apply] using hcont
  · let c : ℝ := |hbar ^ 2 / (2 * mp)|⁻¹
    let C : ℝ := (|alpha| * R ^ 2 * R + |mu| * R + |beta| * R) * c
    refine ⟨fun _ ↦ C, integrableOn_const
      (by rw [symInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_ne_top),
      Eventually.of_forall fun _ x y z hx hy hz ↦ ?_⟩
    rw [nonlocalNLSFun_apply, div_eq_mul_inv, abs_mul]
    have hnum : |alpha * z ^ 2 * x - mu * x + beta * y| ≤
        |alpha| * R ^ 2 * R + |mu| * R + |beta| * R := by
      have h1 : |alpha * z ^ 2 * x - mu * x| ≤ |alpha| * R ^ 2 * R + |mu| * R := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_sq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_lt.mp hz])
            (by linarith [abs_lt.mp hz])) (abs_nonneg alpha)) hx.le (abs_nonneg x)
            (by positivity)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg mu)
      have h2 : |beta * y| ≤ |beta| * R := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hy.le (abs_nonneg beta)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [abs_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (abs_nonneg _))

/-- Equivalence between solutions of `(nolinear2)` for `f = nonlocalNLSFun hbar mp alpha beta mu`
and solutions of `(prorixi)` (`IsNonlocalNLSSol`, `L1747–1750`). -/
theorem isNonlinearBVPSol_nonlocalNLS_iff (T hbar mp alpha beta mu : ℝ) (phi : ℝ → ℝ) :
    IsNonlinearBVPSol T (nonlocalNLSFun hbar mp alpha beta mu) phi ↔
      IsNonlocalNLSSol T hbar mp alpha beta mu phi := by
  rw [isNonlinearBVPSol_iff, isNonlocalNLSSol_def]
  simp only [nonlocalNLSFun_apply]

/-! ### Section 2: General positive and negative periodic solutions (`L1751–1771`, `L1793`) -/

/-- General positive periodic solution existence theorem for `(prorixi)` (`L1751–1771`), with
Condition `(2)` (`L1766–1767`) tightened by swapping `L / (2 T l²)` and `1 / (2 T L)`. -/
theorem exists_pos_nonlocalNLSSol {T hbar mp alpha beta mu : ℝ} (hT : 0 < T)
    (hhbar : hbar ≠ 0) (_hmp : mp ≠ 0) {M : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : IsGreensKernelTot1 T (-2 * beta * mp / hbar ^ 2) M H)
    (hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (h_nonneg : ∀ x ∈ Icc ((greensMin T H / greensMax T H) * r)
        ((greensMax T H / greensMin T H) * R),
      ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r)
        ((greensMax T H / greensMin T H) * R),
      0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp))) * x + M * z)
    (h_cond :
      ((∀ x ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            greensMax T H / (2 * T * greensMin T H ^ 2)) * x + M * z) ∧
        (∀ x ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ z ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            1 / (2 * T * greensMax T H)) * x + M * z ≤ 0)) ∨
      ((∀ x ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            1 / (2 * T * greensMax T H)) * x + M * z ≤ 0) ∧
        (∀ x ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ z ∈ Icc R ((greensMax T H / greensMin T H) * R),
          0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            greensMax T H / (2 * T * greensMin T H ^ 2)) * x + M * z))) :
    ∃ phi : ℝ → ℝ, IsNonlocalNLSSol T hbar mp alpha beta mu phi ∧
      ∀ t ∈ symInterval T,
        (greensMin T H / greensMax T H) * r ≤ phi t ∧
          phi t ≤ (greensMax T H / greensMin T H) * R := by
  let m : ℝ := -2 * beta * mp / hbar ^ 2
  have hshift : ∀ x y z : ℝ,
      nonlocalNLSFun hbar mp alpha beta mu 0 x y z + m * y + M * z =
        ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp))) * x + M * z := by
    intro x y z
    rw [nonlocalNLSFun_apply]
    dsimp only [m]
    field_simp [hhbar, _hmp]
    ring
  have h_nn_exact : ∀ x ∈ Icc ((greensMin T H / greensMax T H) * r)
      ((greensMax T H / greensMin T H) * R),
      ∀ y ∈ Icc ((greensMin T H / greensMax T H) * r)
        ((greensMax T H / greensMin T H) * R),
      ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r)
        ((greensMax T H / greensMin T H) * R),
      ∀ᵐ t ∂volume.restrict (symInterval T),
        0 ≤ nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z := by
    intro x hx y _ z hz
    refine Eventually.of_forall fun _ ↦ ?_
    have h1 := h_nonneg x hx z hz
    have hs := hshift x y z
    rw [nonlocalNLSFun_apply] at hs ⊢
    linarith
  have h_cond' :
      ((∀ x ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ y ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ᵐ t ∂volume.restrict (symInterval T),
            (greensMax T H / (2 * T * greensMin T H ^ 2)) * x ≤
              nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z) ∧
        (∀ x ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ y ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ z ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z ≤
              (1 / (2 * T * greensMax T H)) * x)) ∨
      ((∀ x ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ y ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ᵐ t ∂volume.restrict (symInterval T),
            nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z ≤
              (1 / (2 * T * greensMax T H)) * x) ∧
        (∀ x ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ y ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ z ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            (greensMax T H / (2 * T * greensMin T H ^ 2)) * x ≤
              nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z)) := by
    rcases h_cond with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
    · refine Or.inl ⟨fun x hx y _ z hz ↦ Eventually.of_forall fun _ ↦ ?_,
        fun x hx y _ z hz ↦ Eventually.of_forall fun _ ↦ ?_⟩
      · have h1 := h1a x hx z hz
        have hs := hshift x y z
        rw [nonlocalNLSFun_apply] at hs ⊢
        linarith
      · have h1 := h1b x hx z hz
        have hs := hshift x y z
        rw [nonlocalNLSFun_apply] at hs ⊢
        linarith
    · refine Or.inr ⟨fun x hx y _ z hz ↦ Eventually.of_forall fun _ ↦ ?_,
        fun x hx y _ z hz ↦ Eventually.of_forall fun _ ↦ ?_⟩
      · have h1 := h2a x hx z hz
        have hs := hshift x y z
        rw [nonlocalNLSFun_apply] at hs ⊢
        linarith
      · have h1 := h2b x hx z hz
        have hs := hshift x y z
        rw [nonlocalNLSFun_apply] at hs ⊢
        linarith
  obtain ⟨phi, hphi_sol, hphi_bd⟩ := exists_pos_nonlinearBVPSol hT
    (isCaratheodoryFun_nonlocalNLS T hbar mp alpha beta mu) hH hH_pos hr hrR h_nn_exact h_cond'
  exact ⟨phi, (isNonlinearBVPSol_nonlocalNLS_iff T hbar mp alpha beta mu phi).mp hphi_sol, hphi_bd⟩

/-- Negative periodic solution counterpart for `(prorixi)` (`L1793`), applying Corollary
`\ref{coaburrida}` (`exists_neg_nonlinearBVPSol`). -/
theorem exists_neg_nonlocalNLSSol {T hbar mp alpha beta mu : ℝ} (hT : 0 < T)
    (hhbar : hbar ≠ 0) (_hmp : mp ≠ 0) {M : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : IsGreensKernelTot1 T (-2 * beta * mp / hbar ^ 2) M H)
    (hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (h_nonpos : ∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R)
        (-(greensMin T H / greensMax T H) * r),
      ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R)
        (-(greensMin T H / greensMax T H) * r),
      ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp))) * x + M * z ≤ 0)
    (h_cond :
      ((∀ x ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ z ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            greensMax T H / (2 * T * greensMin T H ^ 2)) * x + M * z ≤ 0) ∧
        (∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            1 / (2 * T * greensMax T H)) * x + M * z)) ∨
      ((∀ x ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ z ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            1 / (2 * T * greensMax T H)) * x + M * z) ∧
        (∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            greensMax T H / (2 * T * greensMin T H ^ 2)) * x + M * z ≤ 0))) :
    ∃ phi : ℝ → ℝ, IsNonlocalNLSSol T hbar mp alpha beta mu phi ∧
      ∀ t ∈ symInterval T,
        -(greensMax T H / greensMin T H) * R ≤ phi t ∧
          phi t ≤ -(greensMin T H / greensMax T H) * r := by
  let m : ℝ := -2 * beta * mp / hbar ^ 2
  have hshift : ∀ x y z : ℝ,
      nonlocalNLSFun hbar mp alpha beta mu 0 x y z + m * y + M * z =
        ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp))) * x + M * z := by
    intro x y z
    rw [nonlocalNLSFun_apply]
    dsimp only [m]
    field_simp [hhbar, _hmp]
    ring
  have h_np_exact : ∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R)
      (-(greensMin T H / greensMax T H) * r),
      ∀ y ∈ Icc (-(greensMax T H / greensMin T H) * R)
        (-(greensMin T H / greensMax T H) * r),
      ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R)
        (-(greensMin T H / greensMax T H) * r),
      ∀ᵐ t ∂volume.restrict (symInterval T),
        nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z ≤ 0 := by
    intro x hx y _ z hz
    refine Eventually.of_forall fun _ ↦ ?_
    have h1 := h_nonpos x hx z hz
    have hs := hshift x y z
    rw [nonlocalNLSFun_apply] at hs ⊢
    linarith
  have h_cond' :
      ((∀ x ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ y ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ z ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z ≤
              (greensMax T H / (2 * T * greensMin T H ^ 2)) * x) ∧
        (∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ y ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            (1 / (2 * T * greensMax T H)) * x ≤
              nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z)) ∨
      ((∀ x ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ y ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ z ∈ Icc (-r) (-(greensMin T H / greensMax T H) * r),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            (1 / (2 * T * greensMax T H)) * x ≤
              nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z) ∧
        (∀ x ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ y ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ z ∈ Icc (-(greensMax T H / greensMin T H) * R) (-R),
          ∀ᵐ t ∂volume.restrict (symInterval T),
            nonlocalNLSFun hbar mp alpha beta mu t x y z + m * y + M * z ≤
              (greensMax T H / (2 * T * greensMin T H ^ 2)) * x)) := by
    rcases h_cond with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
    · refine Or.inl ⟨fun x hx y _ z hz ↦ Eventually.of_forall fun _ ↦ ?_,
        fun x hx y _ z hz ↦ Eventually.of_forall fun _ ↦ ?_⟩
      · have h1 := h1a x hx z hz
        have hs := hshift x y z
        rw [nonlocalNLSFun_apply] at hs ⊢
        linarith
      · have h1 := h1b x hx z hz
        have hs := hshift x y z
        rw [nonlocalNLSFun_apply] at hs ⊢
        linarith
    · refine Or.inr ⟨fun x hx y _ z hz ↦ Eventually.of_forall fun _ ↦ ?_,
        fun x hx y _ z hz ↦ Eventually.of_forall fun _ ↦ ?_⟩
      · have h1 := h2a x hx z hz
        have hs := hshift x y z
        rw [nonlocalNLSFun_apply] at hs ⊢
        linarith
      · have h1 := h2b x hx z hz
        have hs := hshift x y z
        rw [nonlocalNLSFun_apply] at hs ⊢
        linarith
  obtain ⟨phi, hphi_sol, hphi_bd⟩ := exists_neg_nonlinearBVPSol hT
    (isCaratheodoryFun_nonlocalNLS T hbar mp alpha beta mu) hH hH_pos hr hrR h_np_exact h_cond'
  exact ⟨phi, (isNonlinearBVPSol_nonlocalNLS_iff T hbar mp alpha beta mu phi).mp hphi_sol, hphi_bd⟩

/-! ### Section 3: Counterexample to literal Condition `(2)` (`L1766–1767`) -/

private lemma one_lt_pi_div_two : (1 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_gt_three]

private lemma one_lt_pi_div_two_sq : (1 : ℝ) < (Real.pi / (2 * 1)) ^ 2 := by
  have h1 : (1 : ℝ) < Real.pi / (2 * 1) := by simpa using one_lt_pi_div_two
  nlinarith

private lemma sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])

private lemma greensMax_gm_one_gt_half : (1 / 2 : ℝ) < greensMax 1 (greensGm 1 1) := by
  have h1_mem : (1 : ℝ) ∈ symInterval 1 := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ symInterval 1 := mem_symInterval_iff.mpr ⟨by linarith, zero_le_one⟩
  have h_le : greensGm 1 1 1 0 ≤ greensMax 1 (greensGm 1 1) :=
    le_greensMax zero_le_one (greensGm_continuousOn 1 1) h1_mem h0_mem
  have hval : greensGm 1 1 1 0 = 1 / (2 * Real.sin 1) := by
    rw [greensGm_eq_triPos zero_lt_one (by linarith) zero_le_one, greensGmTriPos_def]
    simp only [Real.sqrt_one, mul_zero, Real.cos_zero, sub_self, mul_one, Real.sinh_zero]
    ring
  have hsin_lt : Real.sin 1 < 1 := Real.sin_lt zero_lt_one
  have hhalf_lt : (1 / 2 : ℝ) < 1 / (2 * Real.sin 1) := by
    rw [div_lt_div_iff₀ two_pos (mul_pos two_pos sin_one_pos)]
    linarith
  linarith

/-- Source note (`L1766–1767`): the literal Condition `(2)` in `L1766–1767` (which writes
`-L / (2 T l²)` on `[(l/L) r, r]` and `-1 / (2 T L)` on `[R, (L/l) R]`) admits a parameter
tuple `(T = 1, ħ = 1, m_p = 1/2, β = -1, M = 0, α = 0, μ = -1 / (2 L))` whose Green's kernel
`H = G_1` is strictly positive on `[-1, 1]²` and which satisfies all three literal inequalities
`L1755`, `L1766`, and `L1767` for every `0 < r < R`, yet `(prorixi)` has NO positive periodic
solution on `[-1, 1]` (every periodic solution satisfies `∫_{-1}^1 φ(t) dt = 0`). -/
theorem nonlocalNLS_literal_cond2_counterexample :
    ∃ T hbar mp alpha beta mu M : ℝ, ∃ H : ℝ → ℝ → ℝ,
      0 < T ∧ hbar ≠ 0 ∧ mp ≠ 0 ∧
      IsGreensKernelTot1 T (-2 * beta * mp / hbar ^ 2) M H ∧
      (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) ∧
      (∀ r R : ℝ, 0 < r → r < R →
        (∀ x ∈ Icc ((greensMin T H / greensMax T H) * r)
            ((greensMax T H / greensMin T H) * R),
          ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r)
            ((greensMax T H / greensMin T H) * R),
          0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp))) * x + M * z) ∧
        (∀ x ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ∀ z ∈ Icc ((greensMin T H / greensMax T H) * r) r,
          ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            greensMax T H / (2 * T * greensMin T H ^ 2)) * x + M * z ≤ 0) ∧
        (∀ x ∈ Icc R ((greensMax T H / greensMin T H) * R),
          ∀ z ∈ Icc R ((greensMax T H / greensMin T H) * R),
          0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) -
            1 / (2 * T * greensMax T H)) * x + M * z)) ∧
      (∀ phi : ℝ → ℝ, IsNonlocalNLSSol T hbar mp alpha beta mu phi →
        ¬ ∀ t ∈ symInterval T, 0 < phi t) := by
  let H : ℝ → ℝ → ℝ := greensGm 1 1
  let l : ℝ := greensMin 1 H
  let L : ℝ := greensMax 1 H
  refine ⟨1, 1, 1 / 2, 0, -1, -(1 / (2 * L)), 0, H,
    zero_lt_one, one_ne_zero, by norm_num, ?_, ?_, ?_, ?_⟩
  · convert isGreensKernelTot1_greensGm_of_pos_lt_pi_div_two_sq zero_lt_one zero_lt_one
      one_lt_pi_div_two_sq using 2
    norm_num
  · exact greensGm_pos_of_pos_lt_pi_div_two_sq zero_lt_one zero_lt_one one_lt_pi_div_two_sq
  · intro r R hr hrR
    have hH_cont : ContinuousOn (Function.uncurry H) (symInterval 1 ×ˢ symInterval 1) :=
      greensGm_continuousOn 1 1
    have hH_pos : ∀ t ∈ symInterval 1, ∀ s ∈ symInterval 1, 0 < H t s :=
      greensGm_pos_of_pos_lt_pi_div_two_sq zero_lt_one zero_lt_one one_lt_pi_div_two_sq
    have hl : 0 < l := greensMin_pos zero_le_one hH_cont hH_pos
    have hlL : l ≤ L := greensMin_le_greensMax zero_le_one hH_cont
    have hL : 0 < L := hl.trans_le hlL
    refine ⟨?_, ?_, ?_⟩
    · intro x hx z _
      have hx_nn : 0 ≤ x := le_trans (mul_nonneg (div_nonneg hl.le hL.le) hr.le) hx.1
      have hcoef : 0 ≤ (0 * z ^ 2 - -(1 / (2 * L))) / ((1 : ℝ) ^ 2 / (2 * (1 / 2))) := by
        norm_num; positivity
      have hprod := mul_nonneg hcoef hx_nn
      linarith
    · intro x hx z _
      have hx_nn : 0 ≤ x := le_trans (mul_nonneg (div_nonneg hl.le hL.le) hr.le) hx.1
      have hsub : (0 * z ^ 2 - -(1 / (2 * L))) / ((1 : ℝ) ^ 2 / (2 * (1 / 2))) -
          L / (2 * 1 * l ^ 2) = (l ^ 2 - L ^ 2) / (2 * L * l ^ 2) := by
        field_simp [hl.ne', hL.ne']
        ring
      have hnp : (l ^ 2 - L ^ 2) / (2 * L * l ^ 2) ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by positivity)
        exact sq_le_sq' (by linarith) hlL
      have hprod := mul_nonpos_of_nonpos_of_nonneg hnp hx_nn
      rw [hsub]
      linarith
    · intro x hx z _
      have h0 : (0 * z ^ 2 - -(1 / (2 * L))) / ((1 : ℝ) ^ 2 / (2 * (1 / 2))) -
          1 / (2 * 1 * L) = 0 := by
        norm_num
      have hL_eq : greensMax 1 H = L := rfl
      rw [hL_eq, h0]
      ring_nf
      exact le_rfl
  · intro phi hphi hpos
    obtain ⟨hw21, hae, _, hbc2⟩ := (isNonlocalNLSSol_def 1 1 (1 / 2) 0 (-1)
      (-(1 / (2 * L))) phi).mp hphi
    obtain ⟨_, hac⟩ := isW21On_iff.mp hw21
    have hL_gt : (1 / 2 : ℝ) < L := greensMax_gm_one_gt_half
    have hL_pos : 0 < L := by linarith
    have hae_eq : ∀ᵐ x ∂volume, x ∈ Ι (-1 : ℝ) 1 →
        deriv (deriv phi) x = (1 / (2 * L)) * phi x - phi (-x) := by
      have hae' := (ae_restrict_iff' (by rw [symInterval_def]; exact measurableSet_Icc)).mp hae
      filter_upwards [hae'] with x hx hmem
      rw [uIoc_of_le (by linarith)] at hmem
      have hd := hx (mem_symInterval_iff.mpr ⟨hmem.1.le, hmem.2⟩)
      have hsim : (0 * phi (piecewiseArg x) ^ 2 * phi x - -(1 / (2 * L)) * phi x +
          -1 * phi (-x)) / ((1 : ℝ) ^ 2 / (2 * (1 / 2))) =
          (1 / (2 * L)) * phi x - phi (-x) := by
        ring
      rw [hsim] at hd
      exact hd.deriv
    have hphi_cont : ContinuousOn phi (Icc (-1 : ℝ) 1) := by
      rw [← symInterval_def]
      exact (isW21On_iff.mp hw21).1.continuousOn
    have hint_phi : IntervalIntegrable phi volume (-1) 1 :=
      hphi_cont.intervalIntegrable_of_Icc (by linarith)
    have hint_neg : IntervalIntegrable (fun x ↦ phi (-x)) volume (-1) 1 := by
      refine (hphi_cont.comp continuous_neg.continuousOn ?_).intervalIntegrable_of_Icc
        (by linarith)
      intro x hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hftc : ∫ x in (-1 : ℝ)..1, deriv (deriv phi) x = deriv phi 1 - deriv phi (-1) :=
      hac.integral_deriv_eq_sub
    have hint_lhs : ∫ x in (-1 : ℝ)..1, deriv (deriv phi) x = 0 := by
      rw [hftc, hbc2, sub_self]
    have hint_rhs : ∫ x in (-1 : ℝ)..1, ((1 / (2 * L)) * phi x - phi (-x)) =
        (1 / (2 * L) - 1) * ∫ x in (-1 : ℝ)..1, phi x := by
      rw [intervalIntegral.integral_sub (hint_phi.const_mul _) hint_neg,
        intervalIntegral.integral_const_mul]
      have hcomp : (∫ x in (-1 : ℝ)..1, phi (-x)) = ∫ x in (-1 : ℝ)..1, phi x := by
        simp [intervalIntegral.integral_comp_neg]
      rw [hcomp]
      ring
    have hint_zero : (1 / (2 * L) - 1) * ∫ x in (-1 : ℝ)..1, phi x = 0 := by
      rw [← hint_rhs, ← intervalIntegral.integral_congr_ae hae_eq, hint_lhs]
    have hne : 1 / (2 * L) - 1 ≠ 0 := by
      have hlt : 1 / (2 * L) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hint_phi_zero : ∫ x in (-1 : ℝ)..1, phi x = 0 :=
      (mul_eq_zero.mp hint_zero).resolve_left hne
    have hint_phi_pos : 0 < ∫ x in (-1 : ℝ)..1, phi x := by
      have h0_mem : (0 : ℝ) ∈ symInterval 1 := mem_symInterval_iff.mpr ⟨by linarith, zero_le_one⟩
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith : (-1 : ℝ) < 1) continuousOn_const hphi_cont
        (fun x hx ↦ (hpos x (mem_symInterval_iff.mpr ⟨hx.1.le, hx.2⟩)).le)
        ⟨0, ⟨by linarith, zero_le_one⟩, hpos 0 h0_mem⟩
    linarith

/-! ### Section 4: Particular case `M = 0` (`L1773–1792`) -/

/-- Source note (`L1784`): the literal algebraic Condition `(1)` for `M = 0` in `L1784`,
`(L² / (l² r²)) (ħ² L / (4 m_p T l²) + μ) ≤ α ≤ (l² / (L² R²)) (ħ² / (4 m_p T L) + μ)`,
is empty whenever `0 < l ≤ L`, `0 < r < R`, `0 < T`, `ħ ≠ 0`, `0 < m_p`, and `0 < μ`. -/
theorem nonlocalNLS_M0_literal_cond1_impossible {T hbar mp mu l L r R : ℝ}
    (hT : 0 < T) (hhbar : hbar ≠ 0) (hmp : 0 < mp) (hmu : 0 < mu)
    (hl : 0 < l) (hlL : l ≤ L) (hr : 0 < r) (hrR : r < R) :
    ¬ ∃ alpha : ℝ,
      (L ^ 2 / (l ^ 2 * r ^ 2)) * (hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu) ≤ alpha ∧
      alpha ≤ (l ^ 2 / (L ^ 2 * R ^ 2)) * (hbar ^ 2 / (4 * mp * T * L) + mu) := by
  rintro ⟨alpha, hlo, hhi⟩
  have hL : 0 < L := hl.trans_le hlL
  have hR : 0 < R := hr.trans hrR
  have hhbar_sq : 0 < hbar ^ 2 := sq_pos_of_ne_zero hhbar
  have h_coeff : l ^ 2 / (L ^ 2 * R ^ 2) < L ^ 2 / (l ^ 2 * r ^ 2) := by
    have hl2 : l ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hlL
    have hr2 : r ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hrR
    have h1 : l ^ 2 / (L ^ 2 * R ^ 2) ≤ L ^ 2 / (L ^ 2 * R ^ 2) :=
      div_le_div_of_nonneg_right hl2 (by positivity)
    have h2 : L ^ 2 / (L ^ 2 * R ^ 2) < L ^ 2 / (l ^ 2 * r ^ 2) := by
      refine div_lt_div_of_pos_left (sq_pos_of_pos hL) (by positivity) ?_
      exact mul_lt_mul' hl2 hr2 (sq_nonneg r) (sq_pos_of_pos hL)
    exact lt_of_le_of_lt h1 h2
  have h_inner : hbar ^ 2 / (4 * mp * T * L) + mu ≤ hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu := by
    have h_quot : hbar ^ 2 / (4 * mp * T * L) ≤ hbar ^ 2 * L / (4 * mp * T * l ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hl2 : l ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hlL
      have hmul : hbar ^ 2 * l ^ 2 ≤ hbar ^ 2 * L ^ 2 :=
        mul_le_mul_of_nonneg_left hl2 hhbar_sq.le
      calc
        hbar ^ 2 * (4 * mp * T * l ^ 2) = 4 * mp * T * (hbar ^ 2 * l ^ 2) := by ring
        _ ≤ 4 * mp * T * (hbar ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = hbar ^ 2 * L * (4 * mp * T * L) := by ring
    linarith
  have h_pos1 : 0 < l ^ 2 / (L ^ 2 * R ^ 2) := by positivity
  have h_pos2 : 0 < hbar ^ 2 / (4 * mp * T * L) + mu := by positivity
  have h_strict :
      (l ^ 2 / (L ^ 2 * R ^ 2)) * (hbar ^ 2 / (4 * mp * T * L) + mu) <
        (L ^ 2 / (l ^ 2 * r ^ 2)) * (hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu) :=
    mul_lt_mul_of_nonneg_of_pos h_coeff h_inner h_pos1.le
      (lt_of_lt_of_le h_pos2 h_inner)
  linarith

/-- Source note (`L1774`): the boundary values `m = 0` (`β = 0`) and `m = (π / (2 T))²`
(`β = -(π / (2 T))² ħ² / (2 m_p)`) in `L1774` do not yield a strictly positive Green's kernel
`G_m` (`G_0` is undefined since `0` is resonant, and `G_{(π/(2T))²}` vanishes at `(0, 0)` and
`(±T, ±T)`). -/
theorem greensGm_boundary_not_pos {T : ℝ} (hT : 0 < T) :
    ¬ IsNonResonantSimp T 0 ∧
      greensGm T ((Real.pi / (2 * T)) ^ 2) 0 0 = 0 := by
  refine ⟨fun h ↦ (isNonResonantSimp_iff.mp h) 0 (by simp), ?_⟩
  have h0_mem : (0 : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩
  exact (greensGm_eq_zero_iff_of_pi_div_two_sq hT rfl 0 h0_mem 0 h0_mem).mpr (by simp)

/-- Particular case `M = 0` (`L1773–1792`, tightened Condition `(2)` on the strict regime
`0 < m < (π / (2 T))²`): if `-(π / (2 T))² (ħ² / (2 m_p)) < β < 0`, `μ > 0`, `0 < r < R`,
`α ≥ (L² / (l² r²)) μ`, and
`(1 / R²) (ħ² L / (4 m_p T l²) + μ) ≤ α ≤ (1 / r²) (ħ² / (4 m_p T L) + μ)`,
where `l = min G_m` and `L = max G_m` for `m = -2 β m_p / ħ²`, then Problem `(prorixi)` admits a
positive periodic solution `(l / L) r ≤ φ(x) ≤ (L / l) R` on `[-T, T]`. -/
theorem exists_pos_nonlocalNLSSol_M0 {T hbar mp alpha beta mu r R : ℝ}
    (hT : 0 < T) (hhbar : hbar ≠ 0) (hmp : 0 < mp) (hmu : 0 < mu)
    (hbeta_lo : -(Real.pi / (2 * T)) ^ 2 * (hbar ^ 2 / (2 * mp)) < beta)
    (hbeta_hi : beta < 0) (hr : 0 < r) (hrR : r < R)
    (halpha_nn :
      (greensMax T (greensGm T (-2 * beta * mp / hbar ^ 2)) ^ 2 /
          (greensMin T (greensGm T (-2 * beta * mp / hbar ^ 2)) ^ 2 * r ^ 2)) * mu ≤ alpha)
    (halpha_lo :
      (1 / R ^ 2) *
        (hbar ^ 2 * greensMax T (greensGm T (-2 * beta * mp / hbar ^ 2)) /
          (4 * mp * T * greensMin T (greensGm T (-2 * beta * mp / hbar ^ 2)) ^ 2) + mu) ≤ alpha)
    (halpha_hi :
      alpha ≤ (1 / r ^ 2) *
        (hbar ^ 2 /
          (4 * mp * T * greensMax T (greensGm T (-2 * beta * mp / hbar ^ 2))) + mu)) :
    ∃ phi : ℝ → ℝ, IsNonlocalNLSSol T hbar mp alpha beta mu phi ∧
      ∀ t ∈ symInterval T,
        (greensMin T (greensGm T (-2 * beta * mp / hbar ^ 2)) /
            greensMax T (greensGm T (-2 * beta * mp / hbar ^ 2))) * r ≤ phi t ∧
          phi t ≤ (greensMax T (greensGm T (-2 * beta * mp / hbar ^ 2)) /
            greensMin T (greensGm T (-2 * beta * mp / hbar ^ 2))) * R := by
  let m : ℝ := -2 * beta * mp / hbar ^ 2
  let H : ℝ → ℝ → ℝ := greensGm T m
  let l : ℝ := greensMin T H
  let L : ℝ := greensMax T H
  have hhbar_sq : 0 < hbar ^ 2 := sq_pos_of_ne_zero hhbar
  have hm_pos : 0 < m := by
    dsimp only [m]
    exact div_pos (mul_pos (by linarith) hmp) hhbar_sq
  have hm_lt : m < (Real.pi / (2 * T)) ^ 2 := by
    dsimp only [m]
    rw [div_lt_iff₀ hhbar_sq]
    have h1 : -(Real.pi / (2 * T)) ^ 2 * (hbar ^ 2 / (2 * mp)) * (2 * mp) < beta * (2 * mp) :=
      mul_lt_mul_of_pos_right hbeta_lo (by positivity)
    have h2 : -(Real.pi / (2 * T)) ^ 2 * (hbar ^ 2 / (2 * mp)) * (2 * mp) =
        -((Real.pi / (2 * T)) ^ 2 * hbar ^ 2) := by
      field_simp [hmp.ne']
    linarith
  have hH : IsGreensKernelTot1 T m 0 H :=
    isGreensKernelTot1_greensGm_of_pos_lt_pi_div_two_sq hT hm_pos hm_lt
  have hH_pos : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s :=
    greensGm_pos_of_pos_lt_pi_div_two_sq hT hm_pos hm_lt
  have hH_cont : ContinuousOn (Function.uncurry H) (symInterval T ×ˢ symInterval T) :=
    greensGm_continuousOn T m
  have hl : 0 < l := greensMin_pos hT.le hH_cont hH_pos
  have hlL : l ≤ L := greensMin_le_greensMax hT.le hH_cont
  have hL : 0 < L := hl.trans_le hlL
  have hR : 0 < R := hr.trans hrR
  have halpha_pos : 0 < alpha :=
    lt_of_lt_of_le (by positivity) halpha_nn
  have h_nonneg : ∀ x ∈ Icc ((l / L) * r) ((L / l) * R),
      ∀ z ∈ Icc ((l / L) * r) ((L / l) * R),
      0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp))) * x + 0 * z := by
    intro x hx z hz
    rw [zero_mul, add_zero]
    have hx_nn : 0 ≤ x := le_trans (mul_nonneg (div_nonneg hl.le hL.le) hr.le) hx.1
    have hz_ge : (l / L) * r ≤ z := hz.1
    have hlr_nn : 0 ≤ (l / L) * r := mul_nonneg (div_nonneg hl.le hL.le) hr.le
    have hz2 : ((l / L) * r) ^ 2 ≤ z ^ 2 := sq_le_sq' (by linarith) hz_ge
    have haz : mu ≤ alpha * z ^ 2 := by
      have h1 : (L ^ 2 / (l ^ 2 * r ^ 2)) * mu * ((l / L) * r) ^ 2 = mu := by
        field_simp [hl.ne', hL.ne', hr.ne']
      calc
        mu = (L ^ 2 / (l ^ 2 * r ^ 2)) * mu * ((l / L) * r) ^ 2 := h1.symm
        _ ≤ alpha * ((l / L) * r) ^ 2 :=
            mul_le_mul_of_nonneg_right halpha_nn (sq_nonneg _)
        _ ≤ alpha * z ^ 2 := mul_le_mul_of_nonneg_left hz2 halpha_pos.le
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr haz) (by positivity)) hx_nn
  have h_cond2_ub : ∀ x ∈ Icc ((l / L) * r) r, ∀ z ∈ Icc ((l / L) * r) r,
      ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) - 1 / (2 * T * L)) * x + 0 * z ≤ 0 := by
    intro x hx z hz
    rw [zero_mul, add_zero]
    have hx_nn : 0 ≤ x := le_trans (mul_nonneg (div_nonneg hl.le hL.le) hr.le) hx.1
    have hz_nn : 0 ≤ z := le_trans (mul_nonneg (div_nonneg hl.le hL.le) hr.le) hz.1
    have hz2 : z ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hz.2
    have h_sub : (alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) - 1 / (2 * T * L) ≤ 0 := by
      have haz : alpha * z ^ 2 ≤ hbar ^ 2 / (4 * mp * T * L) + mu := by
        have h1 : (1 / r ^ 2) * (hbar ^ 2 / (4 * mp * T * L) + mu) * r ^ 2 =
            hbar ^ 2 / (4 * mp * T * L) + mu := by
          field_simp [hr.ne']
        calc
          alpha * z ^ 2 ≤ alpha * r ^ 2 := mul_le_mul_of_nonneg_left hz2 halpha_pos.le
          _ ≤ (1 / r ^ 2) * (hbar ^ 2 / (4 * mp * T * L) + mu) * r ^ 2 :=
              mul_le_mul_of_nonneg_right halpha_hi (sq_nonneg r)
          _ = hbar ^ 2 / (4 * mp * T * L) + mu := h1
      have hdiv : (alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) ≤ 1 / (2 * T * L) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (alpha * z ^ 2 - mu) * (2 * T * L) ≤
            (hbar ^ 2 / (4 * mp * T * L)) * (2 * T * L) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h_id : (hbar ^ 2 / (4 * mp * T * L)) * (2 * T * L) =
            1 * (hbar ^ 2 / (2 * mp)) := by
          field_simp [hmp.ne', hT.ne', hL.ne']
          ring
        linarith
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg h_sub hx_nn
  have h_cond2_lb : ∀ x ∈ Icc R ((L / l) * R), ∀ z ∈ Icc R ((L / l) * R),
      0 ≤ ((alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) - L / (2 * T * l ^ 2)) * x + 0 * z := by
    intro x hx z hz
    rw [zero_mul, add_zero]
    have hx_nn : 0 ≤ x := le_trans hR.le hx.1
    have hz_nn : 0 ≤ z := le_trans hR.le hz.1
    have hz2 : R ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hR.le hz.1 2
    have h_sub : 0 ≤ (alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) - L / (2 * T * l ^ 2) := by
      have haz : hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu ≤ alpha * z ^ 2 := by
        have h1 : (1 / R ^ 2) * (hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu) * R ^ 2 =
            hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu := by
          field_simp [hR.ne']
        calc
          hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu
              = (1 / R ^ 2) * (hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu) * R ^ 2 := h1.symm
          _ ≤ alpha * R ^ 2 := mul_le_mul_of_nonneg_right halpha_lo (sq_nonneg R)
          _ ≤ alpha * z ^ 2 := mul_le_mul_of_nonneg_left hz2 halpha_pos.le
      have hdiv : L / (2 * T * l ^ 2) ≤ (alpha * z ^ 2 - mu) / (hbar ^ 2 / (2 * mp)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (hbar ^ 2 * L / (4 * mp * T * l ^ 2)) * (2 * T * l ^ 2) ≤
            (alpha * z ^ 2 - mu) * (2 * T * l ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h_id : (hbar ^ 2 * L / (4 * mp * T * l ^ 2)) * (2 * T * l ^ 2) =
            L * (hbar ^ 2 / (2 * mp)) := by
          field_simp [hmp.ne', hT.ne', hl.ne']
          ring
        linarith
      linarith
    exact mul_nonneg h_sub hx_nn
  exact exists_pos_nonlocalNLSSol hT hhbar hmp.ne' hH hH_pos hr hrR h_nonneg
    (Or.inr ⟨h_cond2_ub, h_cond2_lb⟩)

/-! ### Section 5: Non-degenerate joint witness and explicit constant solution -/

private lemma exp_one_le_eleven_div_four : Real.exp 1 ≤ 11 / 4 := by
  have h := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, (1 : ℝ) ^ m / (m.factorial : ℝ)) +
      1 ^ 2 * ((2 : ℕ) + 1) / ((Nat.factorial 2 : ℝ) * 2) = 11 / 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
    norm_num
  linarith

private lemma cos_one_gt_half : (1 / 2 : ℝ) < Real.cos 1 := by
  have hpi3 : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos ⟨zero_le_one, by linarith⟩ ⟨by positivity, hpi⟩ hpi3

private lemma abs_cos_le_one (x : ℝ) : |Real.cos x| ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩

private lemma cos_ge_cos_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : Real.cos 1 ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, hx.trans (by linarith [Real.pi_gt_three])⟩
    ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ hx

private lemma abs_sinh_le_sinh_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) :
    |Real.sinh x| ≤ Real.sinh y := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
    exact Real.sinh_le_sinh.mpr ((le_abs_self x).trans hxy)
  · have hx' : -x ≤ y := (neg_le_abs x).trans hxy
    rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx), ← Real.sinh_neg]
    exact Real.sinh_le_sinh.mpr hx'

private lemma sinh_prod_div_sinh_one_le {u w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hw1 : -u ≤ w) (hw2 : w ≤ u) :
    |Real.sinh w * Real.sinh (u - 1)| / Real.sinh 1 ≤ 7 / 30 := by
  have hsinh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have habs_w : |w| ≤ u := abs_le.mpr ⟨hw1, hw2⟩
  have h1u : 0 ≤ 1 - u := by linarith
  have hprod_le : |Real.sinh w * Real.sinh (u - 1)| ≤ Real.sinh u * Real.sinh (1 - u) := by
    rw [abs_mul, show u - 1 = -(1 - u) by ring, Real.sinh_neg, abs_neg,
      abs_of_nonneg (Real.sinh_nonneg_iff.mpr h1u)]
    exact mul_le_mul (abs_sinh_le_sinh_of_abs_le habs_w) le_rfl
      (Real.sinh_nonneg_iff.mpr h1u) (Real.sinh_nonneg_iff.mpr hu0)
  have h2sinh : 2 * (Real.sinh u * Real.sinh (1 - u)) = Real.cosh 1 - Real.cosh (2 * u - 1) := by
    have hadd : Real.cosh 1 =
      Real.cosh u * Real.cosh (1 - u) + Real.sinh u * Real.sinh (1 - u) := by
      simpa [show u + (1 - u) = 1 by ring] using Real.cosh_add u (1 - u)
    have hsub : Real.cosh (2 * u - 1) =
        Real.cosh u * Real.cosh (1 - u) - Real.sinh u * Real.sinh (1 - u) := by
      simpa [show u - (1 - u) = 2 * u - 1 by ring] using Real.cosh_sub u (1 - u)
    linarith
  have hcosh_le : Real.sinh u * Real.sinh (1 - u) ≤ (Real.cosh 1 - 1) / 2 := by
    linarith [Real.one_le_cosh (2 * u - 1)]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hexp_le : Real.exp 1 ≤ 11 / 4 := exp_one_le_eleven_div_four
  have hid : (Real.cosh 1 - 1) / (2 * Real.sinh 1) = (Real.exp 1 - 1) / (2 * (Real.exp 1 + 1)) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    set e := Real.exp 1
    have he1 : e ≠ 0 := hexp_pos.ne'
    have he2 : e + 1 ≠ 0 := by linarith
    have he3 : e - e⁻¹ ≠ 0 := by
      intro h
      have h1 : e * (e - e⁻¹) = 0 := by rw [h, mul_zero]
      rw [mul_sub, mul_inv_cancel₀ he1] at h1
      nlinarith
    have hnum : (e + e⁻¹) / 2 - 1 = (e - 1) ^ 2 / (2 * e) := by
      field_simp [he1]; ring
    have hden : 2 * ((e - e⁻¹) / 2) = (e - 1) * (e + 1) / e := by
      field_simp [he1]; ring
    rw [hnum, hden]
    have he_sub : e - 1 ≠ 0 := by linarith
    field_simp [he1, he2, he_sub]
  have h_rat : (Real.exp 1 - 1) / (2 * (Real.exp 1 + 1)) ≤ 7 / 30 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    |Real.sinh w * Real.sinh (u - 1)| / Real.sinh 1
        ≤ ((Real.cosh 1 - 1) / 2) / Real.sinh 1 :=
          div_le_div_of_nonneg_right (hprod_le.trans hcosh_le) hsinh1.le
    _ = (Real.cosh 1 - 1) / (2 * Real.sinh 1) := by ring
    _ = (Real.exp 1 - 1) / (2 * (Real.exp 1 + 1)) := hid
    _ ≤ 7 / 30 := h_rat

private lemma greensGm_one_one_bounds {t s : ℝ} (ht : t ∈ symInterval 1) (hs : s ∈ symInterval 1) :
    (1 / 120 : ℝ) ≤ greensGm 1 1 t s ∧ greensGm 1 1 t s ≤ 29 / 40 := by
  have hfd : 0 ≤ (foldTriangle t s).1 ∧ (foldTriangle t s).1 ≤ 1 ∧
      -(foldTriangle t s).1 ≤ (foldTriangle t s).2 ∧
      (foldTriangle t s).2 ≤ (foldTriangle t s).1 := by
    have hbd := foldTriangle_fst_ge_abs_snd t s
    rw [mem_symInterval_iff] at ht hs
    have hu1 : (foldTriangle t s).1 ≤ 1 := by
      rw [foldTriangle_def]
      split_ifs <;> dsimp only <;> linarith [ht.1, ht.2, hs.1, hs.2]
    exact ⟨by linarith [hbd.1, hbd.2], hu1, hbd.1, hbd.2⟩
  set u := (foldTriangle t s).1
  set w := (foldTriangle t s).2
  rcases hfd with ⟨hu0, hu1, hw1, hw2⟩
  have hg_eq : greensGm 1 1 t s =
      (Real.cos w * Real.cos (u - 1) / Real.sin 1 +
        Real.sinh w * Real.sinh (u - 1) / Real.sinh 1) / 2 := by
    rw [greensGm_def, ite_eq_left_iff.mpr (fun h ↦ absurd zero_lt_one h), greensGmTriPos_def]
    simp only [Real.sqrt_one, one_mul, mul_one]
    rfl
  have hsin_pos : 0 < Real.sin 1 := sin_one_pos
  have hsin_lt : Real.sin 1 < 1 := Real.sin_lt zero_lt_one
  have hsin_gt : (5 / 6 : ℝ) < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube zero_lt_one
    norm_num at h
    exact h
  have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_abs : |u - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcos_w : (1 / 2 : ℝ) < Real.cos w := lt_of_lt_of_le cos_one_gt_half
    (cos_ge_cos_one_of_abs_le_one hw_abs)
  have hcos_u : (1 / 2 : ℝ) < Real.cos (u - 1) := lt_of_lt_of_le cos_one_gt_half
    (cos_ge_cos_one_of_abs_le_one hu_abs)
  have hcos_prod_lo : (1 / 4 : ℝ) ≤ Real.cos w * Real.cos (u - 1) / Real.sin 1 := by
    have hmul : (1 / 4 : ℝ) ≤ Real.cos w * Real.cos (u - 1) := by nlinarith
    have hdiv : Real.cos w * Real.cos (u - 1) / 1 ≤ Real.cos w * Real.cos (u - 1) / Real.sin 1 :=
      div_le_div_of_nonneg_left (by positivity) hsin_pos hsin_lt.le
    linarith
  have hcos_prod_hi : Real.cos w * Real.cos (u - 1) / Real.sin 1 ≤ 6 / 5 := by
    have h1 : Real.cos w * Real.cos (u - 1) ≤ 1 := by
      have hcw := abs_le.mp (abs_cos_le_one w)
      have hcu := abs_le.mp (abs_cos_le_one (u - 1))
      nlinarith
    have h2 : (1 : ℝ) / Real.sin 1 ≤ 6 / 5 := by
      rw [div_le_div_iff₀ hsin_pos (by norm_num)]
      linarith
    calc
      Real.cos w * Real.cos (u - 1) / Real.sin 1
          ≤ 1 / Real.sin 1 := div_le_div_of_nonneg_right h1 hsin_pos.le
      _ ≤ 6 / 5 := h2
  have hsinh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hsinh_abs : |Real.sinh w * Real.sinh (u - 1) / Real.sinh 1| ≤ 7 / 30 := by
    rw [abs_div, abs_of_pos hsinh1]
    exact sinh_prod_div_sinh_one_le hu0 hu1 hw1 hw2
  have hsinh_bd := abs_le.mp hsinh_abs
  rw [hg_eq]
  constructor <;> linarith

/-- Unconditional non-degenerate joint witness inhabiting every hypothesis of
`exists_pos_nonlocalNLSSol_M0`: at `T = 1`, `ħ = 1`, `m_p = 1/2`, `β = -1`, `μ = 1/100000`,
`r = 1`, `R = 1000`, `α = 1/2`, all algebraic and spectral conditions hold simultaneously and a
positive periodic solution of `(prorixi)` exists on `[-1, 1]`. -/
theorem nonlocalNLS_M0_joint_witness :
    let T : ℝ := 1
    let hbar : ℝ := 1
    let mp : ℝ := 1 / 2
    let alpha : ℝ := 1 / 2
    let beta : ℝ := -1
    let mu : ℝ := 1 / 100000
    let r : ℝ := 1
    let R : ℝ := 1000
    let l := greensMin T (greensGm T (-2 * beta * mp / hbar ^ 2))
    let L := greensMax T (greensGm T (-2 * beta * mp / hbar ^ 2))
    0 < T ∧ hbar ≠ 0 ∧ 0 < mp ∧ 0 < mu ∧
      -(Real.pi / (2 * T)) ^ 2 * (hbar ^ 2 / (2 * mp)) < beta ∧ beta < 0 ∧
      0 < r ∧ r < R ∧
      (L ^ 2 / (l ^ 2 * r ^ 2)) * mu ≤ alpha ∧
      (1 / R ^ 2) * (hbar ^ 2 * L / (4 * mp * T * l ^ 2) + mu) ≤ alpha ∧
      alpha ≤ (1 / r ^ 2) * (hbar ^ 2 / (4 * mp * T * L) + mu) ∧
      ∃ phi : ℝ → ℝ, IsNonlocalNLSSol T hbar mp alpha beta mu phi ∧
        ∀ t ∈ symInterval T, (l / L) * r ≤ phi t ∧ phi t ≤ (L / l) * R := by
  dsimp only
  have hm_eq : (-2 * (-1 : ℝ) * (1 / 2) / (1 : ℝ) ^ 2) = 1 := by norm_num
  rw [hm_eq]
  set l := greensMin 1 (greensGm 1 1)
  set L := greensMax 1 (greensGm 1 1)
  have hH_cont : ContinuousOn (Function.uncurry (greensGm 1 1))
      (symInterval 1 ×ˢ symInterval 1) := greensGm_continuousOn 1 1
  have hl_ge : (1 / 120 : ℝ) ≤ l := by
    obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩ := (isLeast_greensMin zero_le_one hH_cont).1
    have hts' : greensGm 1 1 t s = l := hts
    linarith [(greensGm_one_one_bounds ht hs).1]
  have hL_le : L ≤ 29 / 40 := by
    obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, hts⟩ := (isGreatest_greensMax zero_le_one hH_cont).1
    have hts' : greensGm 1 1 t s = L := hts
    linarith [(greensGm_one_one_bounds ht hs).2]
  have hl_pos : 0 < l := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le hl_pos (greensMin_le_greensMax zero_le_one hH_cont)
  have hbeta_lo : -(Real.pi / (2 * 1)) ^ 2 * ((1 : ℝ) ^ 2 / (2 * (1 / 2))) < -1 := by
    have hpi : (1 : ℝ) < Real.pi / (2 * 1) := by linarith [Real.pi_gt_three]
    have hsq : (1 : ℝ) < (Real.pi / (2 * 1)) ^ 2 := by nlinarith
    nlinarith
  have halpha_nn : (L ^ 2 / (l ^ 2 * (1 : ℝ) ^ 2)) * (1 / 100000) ≤ 1 / 2 := by
    have hdiv : L / l ≤ (29 / 40) / (1 / 120) :=
      div_le_div₀ (by positivity) hL_le (by norm_num) hl_ge
    have hsq : (L / l) ^ 2 ≤ ((29 / 40 : ℝ) / (1 / 120)) ^ 2 :=
      sq_le_sq' (by linarith [div_nonneg hL_pos.le hl_pos.le]) hdiv
    have heq : L ^ 2 / (l ^ 2 * (1 : ℝ) ^ 2) = (L / l) ^ 2 := by ring
    rw [heq]
    nlinarith
  have halpha_lo : (1 / (1000 : ℝ) ^ 2) *
      ((1 : ℝ) ^ 2 * L / (4 * (1 / 2) * 1 * l ^ 2) + 1 / 100000) ≤ 1 / 2 := by
    have hinv : (1 : ℝ) / l ^ 2 ≤ 1 / (1 / 120) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (sq_le_sq' (by linarith) hl_ge)
    have hquot : (1 : ℝ) ^ 2 * L / (4 * (1 / 2) * 1 * l ^ 2) ≤
        (29 / 40 : ℝ) / (2 * (1 / 120) ^ 2) := by
      have heq1 : (1 : ℝ) ^ 2 * L / (4 * (1 / 2) * 1 * l ^ 2) = (L / 2) * (1 / l ^ 2) := by ring
      have heq2 : (29 / 40 : ℝ) / (2 * (1 / 120) ^ 2) =
          ((29 / 40 : ℝ) / 2) * (1 / (1 / 120) ^ 2) := by ring
      rw [heq1, heq2]
      exact mul_le_mul (by linarith) hinv (by positivity) (by positivity)
    nlinarith
  have halpha_hi : (1 / 2 : ℝ) ≤
      (1 / (1 : ℝ) ^ 2) * ((1 : ℝ) ^ 2 / (4 * (1 / 2) * 1 * L) + 1 / 100000) := by
    have hinv : (1 : ℝ) / (2 * L) ≥ 1 / (2 * (29 / 40)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have heq : (1 / (1 : ℝ) ^ 2) * ((1 : ℝ) ^ 2 / (4 * (1 / 2) * 1 * L) + 1 / 100000) =
        1 / (2 * L) + 1 / 100000 := by ring
    rw [heq]
    linarith
  refine ⟨zero_lt_one, one_ne_zero, one_half_pos, by norm_num, hbeta_lo, by norm_num,
    zero_lt_one, by norm_num, halpha_nn, halpha_lo, halpha_hi, ?_⟩
  have hex := exists_pos_nonlocalNLSSol_M0 (T := 1) (hbar := 1) (mp := 1 / 2)
    (alpha := 1 / 2) (beta := -1) (mu := 1 / 100000) (r := 1) (R := 1000)
    zero_lt_one one_ne_zero one_half_pos (by norm_num) hbeta_lo (by norm_num)
    zero_lt_one (by norm_num)
    (by simpa only [hm_eq] using halpha_nn)
    (by simpa only [hm_eq] using halpha_lo)
    (by simpa only [hm_eq] using halpha_hi)
  simpa only [hm_eq] using hex

/-- Explicit constant positive periodic solution for `M = 0`, `α > 0`, `μ > 0`, `β ≤ 0` (`ħ ≠ 0`,
`m_p > 0`), including the boundary case `β = 0` (`m = 0`): `φ(x) = √((μ - β) / α)` solves
`(prorixi)` on `[-T, T]`. -/
theorem nonlocalNLS_const_pos_sol {T hbar mp alpha beta mu : ℝ} (_hT : 0 < T)
    (_hhbar : hbar ≠ 0) (_hmp : 0 < mp) (halpha : 0 < alpha) (hmu : 0 < mu) (hbeta : beta ≤ 0) :
    let c : ℝ := Real.sqrt ((mu - beta) / alpha)
    IsNonlocalNLSSol T hbar mp alpha beta mu (fun _ ↦ c) ∧ 0 < c := by
  dsimp only
  set c : ℝ := Real.sqrt ((mu - beta) / alpha)
  have hpos_rad : 0 < (mu - beta) / alpha := div_pos (by linarith) halpha
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos_rad
  have hc_sq : c ^ 2 = (mu - beta) / alpha := Real.sq_sqrt hpos_rad.le
  have hderiv : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) := deriv_const' c
  have hac : AbsolutelyContinuousOnInterval (deriv (fun _ : ℝ ↦ c)) (-T) T := by
    rw [hderiv]
    exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  have hae : ∀ᵐ x ∂volume.restrict (symInterval T),
      HasDerivAt (deriv (fun _ : ℝ ↦ c))
        ((alpha * c ^ 2 * c - mu * c + beta * c) / (hbar ^ 2 / (2 * mp))) x := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [hderiv]
    have h0 : (alpha * c ^ 2 * c - mu * c + beta * c) / (hbar ^ 2 / (2 * mp)) = 0 := by
      rw [hc_sq]
      have hnum : alpha * ((mu - beta) / alpha) * c - mu * c + beta * c = 0 := by
        field_simp [halpha.ne']; ring
      rw [hnum, zero_div]
    rw [h0]
    exact hasDerivAt_const x (0 : ℝ)
  exact ⟨(isNonlocalNLSSol_def T hbar mp alpha beta mu (fun _ ↦ c)).mpr
    ⟨(isW21On_iff).mpr ⟨contDiffOn_const, hac⟩, hae, rfl, by rw [hderiv]⟩, hc_pos⟩

end Papers.arxiv_2601_13291

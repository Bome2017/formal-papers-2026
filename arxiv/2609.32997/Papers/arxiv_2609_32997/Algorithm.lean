/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lateef O. Jolaoso, Professer V. Ndlovu, Maggie Aphane, "A Riemannian Inertial Adaptive Gradient
Method with Momentum Restart", arXiv:2609.32997, https://arxiv.org/abs/2609.32997. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_32997/README.md. -/

public import PaperLib.Optimization.RiemannianGradient.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness

/-!
# RIAG-R Algorithm, Elementary Inequalities, and Safeguard Invariants

Formalization of Section 2 (Young's inequalities, Lemma 2.7), Section 3.1 (Algorithm 1, RIAG-R,
Remark 3.1), and the Lyapunov constants of Remark 3.3 from Lateef O. Jolaoso, Professer V. Ndlovu,
and Maggie Aphane, *A Riemannian Inertial Adaptive Gradient Method with Momentum Restart*
(`arXiv:2609.32997`).

## Main declarations

* `Papers.arxiv_2609_32997.young_scalar_le`, `Papers.arxiv_2609_32997.young_half_add_sq`,
  `Papers.arxiv_2609_32997.young_add_sq_le`: Lemma 2.7 (`\label{lem:young}`).
* `Papers.arxiv_2609_32997.riagRMuBar`, `Papers.arxiv_2609_32997.riagRMuTilde`,
  `Papers.arxiv_2609_32997.riagRStep`, `Papers.arxiv_2609_32997.riagRRun`,
  `Papers.arxiv_2609_32997.riagRSeq`, `Papers.arxiv_2609_32997.riagRSeq_def`,
  `Papers.arxiv_2609_32997.riagRSeqW`, `Papers.arxiv_2609_32997.riagRSeqW_def`,
  `Papers.arxiv_2609_32997.riagRSeqD`, `Papers.arxiv_2609_32997.riagRSeqD_def`,
  `Papers.arxiv_2609_32997.riagRSeqMuBar`, `Papers.arxiv_2609_32997.riagRSeqMuBar_def`,
  `Papers.arxiv_2609_32997.riagRSeqMuTilde`, `Papers.arxiv_2609_32997.riagRSeqMuTilde_def`,
  `Papers.arxiv_2609_32997.riagRSeqG`, `Papers.arxiv_2609_32997.riagRSeqG_def`,
  `Papers.arxiv_2609_32997.riagRSeqAlpha`, `Papers.arxiv_2609_32997.riagRSeqAlpha_def`,
  `Papers.arxiv_2609_32997.riagRStopsAt`, `Papers.arxiv_2609_32997.IsRIAGRSeq`,
  `Papers.arxiv_2609_32997.riagRSeq_isRIAGRSeq`: Algorithm 1 (`\label{alg:RIAG-R}`).
* `Papers.arxiv_2609_32997.IsRIAGRSeq.muBar_nonneg`, `Papers.arxiv_2609_32997.IsRIAGRSeq.muBar_le`,
  `Papers.arxiv_2609_32997.IsRIAGRSeq.muTilde_nonneg`,
  `IsRIAGRSeq.muTilde_le_muBar`, `IsRIAGRSeq.muTilde_le`,
  `Papers.arxiv_2609_32997.IsRIAGRSeq.muTilde_mul_dist_le`,
  `Papers.arxiv_2609_32997.IsRIAGRSeq.dist_w_self_le`,
  `Papers.arxiv_2609_32997.IsRIAGRSeq.dist_succ_w_le`,
  `Papers.arxiv_2609_32997.IsRIAGRSeq.muTilde_mul_inner_nonpos`,
  `Papers.arxiv_2609_32997.IsRIAGRSeq.w_eq_self_of_inner_pos`,
  `Papers.arxiv_2609_32997.IsRIAGRSeq.G_eq_sum`, `Papers.arxiv_2609_32997.IsRIAGRSeq.G_nonneg`,
  `Papers.arxiv_2609_32997.IsRIAGRSeq.G_mono`, `Papers.arxiv_2609_32997.IsRIAGRSeq.alpha_pos`,
  `IsRIAGRSeq.alpha_le`, `IsRIAGRSeq.alpha_antitone`:
  Remark 3.1 invariants and safeguards.
* `Papers.arxiv_2609_32997.betaConst`, `Papers.arxiv_2609_32997.kappaMu`,
  `Papers.arxiv_2609_32997.lyapSmoothConst`: Remark 3.3 Lyapunov constants.

## Source correspondence

Anchored to `RIAG-R_Main_paper.tex` (`arXiv:2609.32997`):
* `\label{lem:young}`: `young_scalar_le`, `young_half_add_sq`, `young_add_sq_le`.
* `\label{alg:RIAG-R}`: `riagRRun`, `riagRSeq`, `IsRIAGRSeq`, `riagRSeq_isRIAGRSeq`,
  `riagRStopsAt`.
* Remark 3.1 (`\label{eq:lyap-constants}` in Remark 3.3): safeguard invariants and Lyapunov
  constants `betaConst`, `kappaMu`, `lyapSmoothConst`.
-/

@[expose] public section

open Bundle Finset Manifold Metric Optimization TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2609_32997

/-! ### 1. Young's Inequalities (Lemma 2.7) -/

section Young

/-- Scaled Young inequality: for all `a, b : ℝ` and `τ > 0`,
`a * b ≤ (τ / 2) * a ^ 2 + 1 / (2 * τ) * b ^ 2`. -/
theorem young_scalar_le (a b : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    a * b ≤ (τ / 2) * a ^ 2 + 1 / (2 * τ) * b ^ 2 := by
  have hsq : 0 ≤ (τ * a - b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (τ * a - b) ^ 2 / (2 * τ) := div_nonneg hsq (by positivity)
  have hid : (τ / 2) * a ^ 2 + 1 / (2 * τ) * b ^ 2 - a * b = (τ * a - b) ^ 2 / (2 * τ) := by
    field_simp
    ring
  linarith

/-- Symmetric Young inequality (`τ = 1`): `a * b ≤ (1 / 2) * (a ^ 2 + b ^ 2)`. -/
theorem young_half_add_sq (a b : ℝ) :
    a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
  have h := young_scalar_le a b one_pos
  linarith

/-- Squared Young inequality: for all `a, b : ℝ` and `θ > 0`,
`(a + b) ^ 2 ≤ (1 + θ) * a ^ 2 + (1 + 1 / θ) * b ^ 2`. -/
theorem young_add_sq_le (a b : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (a + b) ^ 2 ≤ (1 + θ) * a ^ 2 + (1 + 1 / θ) * b ^ 2 := by
  have h := young_scalar_le a b hθ
  have h2 : 2 * (a * b) ≤ θ * a ^ 2 + (1 / θ) * b ^ 2 := by
    calc 2 * (a * b) ≤ 2 * ((θ / 2) * a ^ 2 + 1 / (2 * θ) * b ^ 2) := by linarith
      _ = θ * a ^ 2 + (1 / θ) * b ^ 2 := by field_simp
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    _ ≤ a ^ 2 + b ^ 2 + (θ * a ^ 2 + (1 / θ) * b ^ 2) := by linarith
    _ = (1 + θ) * a ^ 2 + (1 + 1 / θ) * b ^ 2 := by ring

end Young

/-! ### 2. Algorithm 1 (RIAG-R) Step Definitions and Trajectory -/

section MuBar

/-- Adaptive inertial damping coefficient `μ̄_n` of the RIAG-R iteration:
`min {μ, μ * dist xCurr xPrev}` when `xCurr ≠ xPrev`, and `μ` when `xCurr = xPrev`. -/
def riagRMuBar {M : Type*} [Dist M] (μ : ℝ) (xCurr xPrev : M) : ℝ :=
  @ite _ (xCurr ≠ xPrev) (Classical.propDecidable _) (min μ (μ * dist xCurr xPrev)) μ

/-- Definitional unfolding of `Optimization.RIAGR.riagRMuBar`. -/
theorem riagRMuBar_def {M : Type*} [Dist M] (μ : ℝ) (xCurr xPrev : M) :
    riagRMuBar μ xCurr xPrev =
      @ite _ (xCurr ≠ xPrev) (Classical.propDecidable _) (min μ (μ * dist xCurr xPrev)) μ := rfl

@[simp, grind =]
theorem riagRMuBar_self {M : Type*} [Dist M] (μ : ℝ) (x : M) :
    riagRMuBar μ x x = μ := by
  rw [riagRMuBar_def]
  split_ifs with h
  · exact absurd rfl h
  · rfl

/-- Evaluation of `riagRMuBar` at distinct points: `min μ (μ * dist xCurr xPrev)`. -/
theorem riagRMuBar_of_ne {M : Type*} [Dist M] {μ : ℝ} {xCurr xPrev : M}
    (h : xCurr ≠ xPrev) :
    riagRMuBar μ xCurr xPrev = min μ (μ * dist xCurr xPrev) := by
  rw [riagRMuBar_def]
  split_ifs
  rfl

/-- Nonnegativity `0 ≤ riagRMuBar μ xCurr xPrev` whenever `0 ≤ μ`. -/
theorem riagRMuBar_nonneg {M : Type*} [PseudoMetricSpace M] {μ : ℝ} (hμ : 0 ≤ μ)
    (xCurr xPrev : M) :
    0 ≤ riagRMuBar μ xCurr xPrev := by
  rw [riagRMuBar_def]
  split_ifs
  · exact le_min hμ (mul_nonneg hμ dist_nonneg)
  · exact hμ

/-- Upper bound `riagRMuBar μ xCurr xPrev ≤ μ`. -/
theorem riagRMuBar_le {M : Type*} [Dist M] {μ : ℝ} (xCurr xPrev : M) :
    riagRMuBar μ xCurr xPrev ≤ μ := by
  rw [riagRMuBar_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- Quadratic distance product bound:
`riagRMuBar μ xCurr xPrev * dist xCurr xPrev ≤ μ * dist xCurr xPrev ^ 2`. -/
theorem riagRMuBar_mul_dist_le {M : Type*} [PseudoMetricSpace M] {μ : ℝ}
    (xCurr xPrev : M) :
    riagRMuBar μ xCurr xPrev * dist xCurr xPrev ≤ μ * dist xCurr xPrev ^ 2 := by
  rw [riagRMuBar_def]
  split_ifs with hne
  · calc min μ (μ * dist xCurr xPrev) * dist xCurr xPrev
        ≤ (μ * dist xCurr xPrev) * dist xCurr xPrev :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      _ = μ * dist xCurr xPrev ^ 2 := by ring
  · have heq : xCurr = xPrev := Classical.not_not.mp hne
    subst heq
    simp [dist_self]

end MuBar

section MuTilde

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Gradient-triggered momentum restart coefficient `μ̃_n` of the RIAG-R iteration:
returns `0` when `⟪g, d⟫ > 0` and `μBar` otherwise. -/
def riagRMuTilde {p : M} (μBar : ℝ) (g d : TangentSpace I p) : ℝ :=
  @ite _ (0 < inner ℝ g d) (Classical.propDecidable _) 0 μBar

/-- Definitional unfolding of `Optimization.RIAGR.riagRMuTilde`. -/
theorem riagRMuTilde_def {p : M} (μBar : ℝ) (g d : TangentSpace I p) :
    riagRMuTilde I μBar g d =
      @ite _ (0 < inner ℝ g d) (Classical.propDecidable _) 0 μBar := rfl

variable {I}

@[simp, grind =]
theorem riagRMuTilde_eq_zero {p : M} (μBar : ℝ) {g d : TangentSpace I p}
    (hpos : 0 < inner ℝ g d) :
    riagRMuTilde I μBar g d = 0 := by
  rw [riagRMuTilde_def]
  split_ifs
  rfl

@[simp, grind =]
theorem riagRMuTilde_eq_self {p : M} (μBar : ℝ) {g d : TangentSpace I p}
    (hle : inner ℝ g d ≤ 0) :
    riagRMuTilde I μBar g d = μBar := by
  rw [riagRMuTilde_def]
  split_ifs with hpos
  · exact absurd hpos (not_lt_of_ge hle)
  · rfl

/-- Nonnegativity `0 ≤ riagRMuTilde I μBar g d` whenever `0 ≤ μBar`. -/
theorem riagRMuTilde_nonneg {p : M} {μBar : ℝ} (hμ : 0 ≤ μBar) (g d : TangentSpace I p) :
    0 ≤ riagRMuTilde I μBar g d := by
  rw [riagRMuTilde_def]
  split_ifs <;> [exact le_rfl; exact hμ]

/-- Upper bound `riagRMuTilde I μBar g d ≤ μBar` whenever `0 ≤ μBar`. -/
theorem riagRMuTilde_le {p : M} {μBar : ℝ} (hμ : 0 ≤ μBar) (g d : TangentSpace I p) :
    riagRMuTilde I μBar g d ≤ μBar := by
  rw [riagRMuTilde_def]
  split_ifs <;> [exact hμ; exact le_rfl]

/-- Restart inner-product safeguard: `riagRMuTilde I μBar g d * ⟪g, d⟫ ≤ 0` when `0 ≤ μBar`. -/
theorem riagRMuTilde_mul_inner_nonpos {p : M} {μBar : ℝ} (hμ : 0 ≤ μBar)
    (g d : TangentSpace I p) :
    riagRMuTilde I μBar g d * inner ℝ g d ≤ 0 := by
  rw [riagRMuTilde_def]
  split_ifs with hpos
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos hμ (le_of_not_gt hpos)

end MuTilde

section StopsAt

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]

/-- RIAG-R stopping condition at iteration `n` with tolerance `δ`:
`‖grad f(w_n)‖ < δ` or `dist (x_{n+1}) (x_n) < δ`. -/
def riagRStopsAt (f : M → ℝ) (δ : ℝ) (x w : ℕ → M) (n : ℕ) : Prop :=
  ‖mgradient I f (w n)‖ < δ ∨ dist (x (n + 1)) (x n) < δ

/-- Definitional unfolding of `Optimization.RIAGR.riagRStopsAt`. -/
theorem riagRStopsAt_def (f : M → ℝ) (δ : ℝ) (x w : ℕ → M) (n : ℕ) :
    riagRStopsAt I f δ x w n =
      (‖mgradient I f (w n)‖ < δ ∨ dist (x (n + 1)) (x n) < δ) := rfl

@[simp, grind =]
theorem riagRStopsAt_iff {f : M → ℝ} {δ : ℝ} {x w : ℕ → M} {n : ℕ} :
    riagRStopsAt I f δ x w n ↔ ‖mgradient I f (w n)‖ < δ ∨ dist (x (n + 1)) (x n) < δ :=
  Iff.rfl

end StopsAt

section Spec

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Relational specification of a RIAG-R trajectory with minimizing logarithms `-d n`
(`IsMinimizingLog I M (x n) (x (n - 1)) (-d n)` for every `n ≥ 1`). -/
def IsRIAGRSeq (f : M → ℝ) (η μ ε : ℝ)
    (x w : ℕ → M) (d : ∀ n : ℕ, TangentSpace I (x n))
    (muBar muTilde G alpha : ℕ → ℝ) : Prop :=
  G 0 = 0 ∧
    ∀ n : ℕ, 1 ≤ n →
      muBar n = riagRMuBar μ (x n) (x (n - 1)) ∧
      IsMinimizingLog I M (x n) (x (n - 1)) (-d n) ∧
      muTilde n = riagRMuTilde I (muBar n) (mgradient I f (x n)) (d n) ∧
      w n = riemannianExp I M (x n) (muTilde n • d n) ∧
      G n = G (n - 1) + ‖mgradient I f (w n)‖ ^ 2 ∧
      alpha n = η / (Real.sqrt (G n) + ε) ∧
      x (n + 1) = riemannianExp I M (w n) (-alpha n • mgradient I f (w n))

/-- Definitional unfolding of `Optimization.RIAGR.IsRIAGRSeq`. -/
theorem isRIAGRSeq_def (f : M → ℝ) (η μ ε : ℝ)
    (x w : ℕ → M) (d : ∀ n : ℕ, TangentSpace I (x n))
    (muBar muTilde G alpha : ℕ → ℝ) :
    IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha =
      (G 0 = 0 ∧
        ∀ n : ℕ, 1 ≤ n →
          muBar n = riagRMuBar μ (x n) (x (n - 1)) ∧
          IsMinimizingLog I M (x n) (x (n - 1)) (-d n) ∧
          muTilde n = riagRMuTilde I (muBar n) (mgradient I f (x n)) (d n) ∧
          w n = riemannianExp I M (x n) (muTilde n • d n) ∧
          G n = G (n - 1) + ‖mgradient I f (w n)‖ ^ 2 ∧
          alpha n = η / (Real.sqrt (G n) + ε) ∧
          x (n + 1) = riemannianExp I M (w n) (-alpha n • mgradient I f (w n))) := rfl

@[simp, grind =]
theorem isRIAGRSeq_iff {f : M → ℝ} {η μ ε : ℝ}
    {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
    {muBar muTilde G alpha : ℕ → ℝ} :
    IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha ↔
      G 0 = 0 ∧
        ∀ n : ℕ, 1 ≤ n →
          muBar n = riagRMuBar μ (x n) (x (n - 1)) ∧
          IsMinimizingLog I M (x n) (x (n - 1)) (-d n) ∧
          muTilde n = riagRMuTilde I (muBar n) (mgradient I f (x n)) (d n) ∧
          w n = riemannianExp I M (x n) (muTilde n • d n) ∧
          G n = G (n - 1) + ‖mgradient I f (w n)‖ ^ 2 ∧
          alpha n = η / (Real.sqrt (G n) + ε) ∧
          x (n + 1) = riemannianExp I M (w n) (-alpha n • mgradient I f (w n)) := Iff.rfl

end Spec

section Rollout

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Single transition of the RIAG-R iteration mapping state `(x_{n-1}, x_n, G_{n-1})` to
`(x_n, x_{n+1}, G_n)` using the canonical minimizing logarithm `Optimization.riemannianMinLog`. -/
def riagRStep (f : M → ℝ) (η μ ε : ℝ) (st : M × M × ℝ) : M × M × ℝ :=
  let xPrev := st.1
  let xCurr := st.2.1
  let gPrev := st.2.2
  let muBar := riagRMuBar μ xCurr xPrev
  let d := -riemannianMinLog I M xCurr xPrev
  let muTilde := riagRMuTilde I muBar (mgradient I f xCurr) d
  let w := riemannianExp I M xCurr (muTilde • d)
  let gCurr := gPrev + ‖mgradient I f w‖ ^ 2
  let alpha := η / (Real.sqrt gCurr + ε)
  let xNext := riemannianExp I M w (-alpha • mgradient I f w)
  (xCurr, xNext, gCurr)

/-- Definitional unfolding of `Optimization.RIAGR.riagRStep`. -/
theorem riagRStep_def (f : M → ℝ) (η μ ε : ℝ) (st : M × M × ℝ) :
    riagRStep I f η μ ε st =
      (st.2.1,
        riemannianExp I M
          (riemannianExp I M st.2.1
            (riagRMuTilde I (riagRMuBar μ st.2.1 st.1) (mgradient I f st.2.1)
              (-riemannianMinLog I M st.2.1 st.1) • (-riemannianMinLog I M st.2.1 st.1)))
          (-(η / (Real.sqrt (st.2.2 + ‖mgradient I f
            (riemannianExp I M st.2.1
              (riagRMuTilde I (riagRMuBar μ st.2.1 st.1) (mgradient I f st.2.1)
                (-riemannianMinLog I M st.2.1 st.1) •
                (-riemannianMinLog I M st.2.1 st.1)))‖ ^ 2) + ε)) •
            mgradient I f
              (riemannianExp I M st.2.1
                (riagRMuTilde I (riagRMuBar μ st.2.1 st.1) (mgradient I f st.2.1)
                  (-riemannianMinLog I M st.2.1 st.1) •
                  (-riemannianMinLog I M st.2.1 st.1)))),
        st.2.2 + ‖mgradient I f
          (riemannianExp I M st.2.1
            (riagRMuTilde I (riagRMuBar μ st.2.1 st.1) (mgradient I f st.2.1)
              (-riemannianMinLog I M st.2.1 st.1) •
              (-riemannianMinLog I M st.2.1 st.1)))‖ ^ 2) := rfl

/-- Deterministic rollout of the RIAG-R iteration from `(x₀, x₁, 0)` after `k` updates:
at `k`, the triple stores `(x_k, x_{k+1}, G_k)`. -/
def riagRRun (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) : ℕ → M × M × ℝ
  | 0 => (x₀, x₁, 0)
  | k + 1 => riagRStep I f η μ ε (riagRRun f η μ ε x₀ x₁ k)

@[simp]
theorem riagRRun_zero (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) :
    riagRRun I f η μ ε x₀ x₁ 0 = (x₀, x₁, 0) := rfl

@[simp]
theorem riagRRun_succ (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (k : ℕ) :
    riagRRun I f η μ ε x₀ x₁ (k + 1) = riagRStep I f η μ ε (riagRRun I f η μ ε x₀ x₁ k) := rfl

/-- Primary iterate sequence `x_n` generated by the deterministic RIAG-R rollout. -/
def riagRSeq (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) : M :=
  (riagRRun I f η μ ε x₀ x₁ n).1

/-- Definitional unfolding of `Optimization.RIAGR.riagRSeq`. -/
theorem riagRSeq_def (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    riagRSeq I f η μ ε x₀ x₁ n = (riagRRun I f η μ ε x₀ x₁ n).1 := rfl

@[simp]
theorem riagRSeq_zero (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) :
    riagRSeq I f η μ ε x₀ x₁ 0 = x₀ := rfl

@[simp]
theorem riagRSeq_one (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) :
    riagRSeq I f η μ ε x₀ x₁ 1 = x₁ := rfl

/-- Successor iterate `(riagRRun I f η μ ε x₀ x₁ n).2.1` equals
`riagRSeq I f η μ ε x₀ x₁ (n + 1)`. -/
theorem riagRSeq_succ (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    riagRSeq I f η μ ε x₀ x₁ (n + 1) = (riagRRun I f η μ ε x₀ x₁ n).2.1 := by
  simp [riagRSeq, riagRRun_succ, riagRStep]

/-- Accumulated gradient-squared sum `G_n` of the deterministic RIAG-R rollout (`G_0 = 0`). -/
def riagRSeqG (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) : ℝ :=
  (riagRRun I f η μ ε x₀ x₁ n).2.2

/-- Definitional unfolding of `Optimization.RIAGR.riagRSeqG`. -/
theorem riagRSeqG_def (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    riagRSeqG I f η μ ε x₀ x₁ n = (riagRRun I f η μ ε x₀ x₁ n).2.2 := rfl

@[simp]
theorem riagRSeqG_zero (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) :
    riagRSeqG I f η μ ε x₀ x₁ 0 = 0 := rfl

/-- Auxiliary inertial coefficient `μ̄_n` of the deterministic RIAG-R rollout. -/
def riagRSeqMuBar (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) : ℝ :=
  riagRMuBar μ (riagRSeq I f η μ ε x₀ x₁ n) (riagRSeq I f η μ ε x₀ x₁ (n - 1))

/-- Definitional unfolding of `Optimization.RIAGR.riagRSeqMuBar`. -/
theorem riagRSeqMuBar_def (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    riagRSeqMuBar I f η μ ε x₀ x₁ n =
      riagRMuBar μ (riagRSeq I f η μ ε x₀ x₁ n) (riagRSeq I f η μ ε x₀ x₁ (n - 1)) := rfl

/-- Momentum direction `d_n = -log_{x_n}(x_{n-1})` of the deterministic RIAG-R rollout. -/
def riagRSeqD (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    TangentSpace I (riagRSeq I f η μ ε x₀ x₁ n) :=
  -riemannianMinLog I M (riagRSeq I f η μ ε x₀ x₁ n) (riagRSeq I f η μ ε x₀ x₁ (n - 1))

/-- Definitional unfolding of `Optimization.RIAGR.riagRSeqD`. -/
theorem riagRSeqD_def (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    riagRSeqD I f η μ ε x₀ x₁ n =
      -riemannianMinLog I M (riagRSeq I f η μ ε x₀ x₁ n)
        (riagRSeq I f η μ ε x₀ x₁ (n - 1)) := rfl

/-- Restart-filtered momentum coefficient `μ̃_n` of the deterministic RIAG-R rollout. -/
def riagRSeqMuTilde (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) : ℝ :=
  riagRMuTilde I (riagRSeqMuBar I f η μ ε x₀ x₁ n)
    (mgradient I f (riagRSeq I f η μ ε x₀ x₁ n)) (riagRSeqD I f η μ ε x₀ x₁ n)

/-- Definitional unfolding of `Optimization.RIAGR.riagRSeqMuTilde`. -/
theorem riagRSeqMuTilde_def (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    riagRSeqMuTilde I f η μ ε x₀ x₁ n =
      riagRMuTilde I (riagRSeqMuBar I f η μ ε x₀ x₁ n)
        (mgradient I f (riagRSeq I f η μ ε x₀ x₁ n)) (riagRSeqD I f η μ ε x₀ x₁ n) := rfl

/-- Extrapolated point `w_n = exp_{x_n}(μ̃_n d_n)` of the deterministic RIAG-R rollout. -/
def riagRSeqW (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) : M :=
  riemannianExp I M (riagRSeq I f η μ ε x₀ x₁ n)
    (riagRSeqMuTilde I f η μ ε x₀ x₁ n • riagRSeqD I f η μ ε x₀ x₁ n)

/-- Definitional unfolding of `Optimization.RIAGR.riagRSeqW`. -/
theorem riagRSeqW_def (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    riagRSeqW I f η μ ε x₀ x₁ n =
      riemannianExp I M (riagRSeq I f η μ ε x₀ x₁ n)
        (riagRSeqMuTilde I f η μ ε x₀ x₁ n • riagRSeqD I f η μ ε x₀ x₁ n) := rfl

/-- Adaptive AdaGrad step size `α_n = η / (√G_n + ε)` of the deterministic RIAG-R rollout. -/
def riagRSeqAlpha (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) : ℝ :=
  η / (Real.sqrt (riagRSeqG I f η μ ε x₀ x₁ n) + ε)

/-- Definitional unfolding of `Optimization.RIAGR.riagRSeqAlpha`. -/
theorem riagRSeqAlpha_def (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) (n : ℕ) :
    riagRSeqAlpha I f η μ ε x₀ x₁ n =
      η / (Real.sqrt (riagRSeqG I f η μ ε x₀ x₁ n) + ε) := rfl

/-- The deterministic RIAG-R rollout `riagRSeq` satisfies `IsRIAGRSeq`. -/
theorem riagRSeq_isRIAGRSeq (f : M → ℝ) (η μ ε : ℝ) (x₀ x₁ : M) :
    IsRIAGRSeq I f η μ ε
      (riagRSeq I f η μ ε x₀ x₁)
      (riagRSeqW I f η μ ε x₀ x₁)
      (riagRSeqD I f η μ ε x₀ x₁)
      (riagRSeqMuBar I f η μ ε x₀ x₁)
      (riagRSeqMuTilde I f η μ ε x₀ x₁)
      (riagRSeqG I f η μ ε x₀ x₁)
      (riagRSeqAlpha I f η μ ε x₀ x₁) := by
  refine ⟨rfl, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hprev : (riagRRun I f η μ ε x₀ x₁ k).1 = riagRSeq I f η μ ε x₀ x₁ k := rfl
  have hcurr : (riagRRun I f η μ ε x₀ x₁ k).2.1 = riagRSeq I f η μ ε x₀ x₁ (k + 1) :=
    (riagRSeq_succ I f η μ ε x₀ x₁ k).symm
  have hgprev : (riagRRun I f η μ ε x₀ x₁ k).2.2 = riagRSeqG I f η μ ε x₀ x₁ k := rfl
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, ?_⟩
  · simp [riagRSeqD]
  · simp only [riagRSeqG, riagRRun_succ, riagRStep]
    rw [hprev, hcurr, hgprev]
    rfl
  · simp only [riagRSeq_succ, riagRRun_succ, riagRStep]
    rw [hprev, hcurr, hgprev]
    rfl

end Rollout

/-! ### 3. Safeguard Invariants (Remark 3.1) -/

section Safeguards

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {η μ ε : ℝ}
  {x w : ℕ → M} {d : ∀ n : ℕ, TangentSpace I (x n)}
  {muBar muTilde G alpha : ℕ → ℝ}

/-- `G 0 = 0` for any RIAG-R trajectory. -/
theorem IsRIAGRSeq.G_zero (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha) :
    G 0 = 0 := h.1

/-- Nonnegativity `0 ≤ muBar n` for `n ≥ 1` (`0 ≤ μ`). -/
theorem IsRIAGRSeq.muBar_nonneg (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hμ : 0 ≤ μ) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ muBar n := by
  rw [(h.2 n hn).1]
  exact riagRMuBar_nonneg hμ _ _

/-- Upper bound `muBar n ≤ μ` for `n ≥ 1`. -/
theorem IsRIAGRSeq.muBar_le (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    {n : ℕ} (hn : 1 ≤ n) : muBar n ≤ μ := by
  rw [(h.2 n hn).1]
  exact riagRMuBar_le _ _

/-- Nonnegativity `0 ≤ muTilde n` for `n ≥ 1` (`0 ≤ μ`). -/
theorem IsRIAGRSeq.muTilde_nonneg (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hμ : 0 ≤ μ) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ muTilde n := by
  rw [(h.2 n hn).2.2.1]
  exact riagRMuTilde_nonneg (h.muBar_nonneg hμ hn) _ _

/-- Bound `muTilde n ≤ muBar n` for `n ≥ 1` (`0 ≤ μ`). -/
theorem IsRIAGRSeq.muTilde_le_muBar (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hμ : 0 ≤ μ) {n : ℕ} (hn : 1 ≤ n) : muTilde n ≤ muBar n := by
  rw [(h.2 n hn).2.2.1]
  exact riagRMuTilde_le (h.muBar_nonneg hμ hn) _ _

/-- Upper bound `muTilde n ≤ μ` for `n ≥ 1` (`0 ≤ μ`). -/
theorem IsRIAGRSeq.muTilde_le (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hμ : 0 ≤ μ) {n : ℕ} (hn : 1 ≤ n) : muTilde n ≤ μ :=
  (h.muTilde_le_muBar hμ hn).trans (h.muBar_le hn)

/-- Norm identity `‖d n‖ = dist (x n) (x (n - 1))` for `n ≥ 1`. -/
theorem IsRIAGRSeq.norm_d_eq_dist (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    {n : ℕ} (hn : 1 ≤ n) : ‖d n‖ = dist (x n) (x (n - 1)) := by
  have hlog := (h.2 n hn).2.1
  simpa only [norm_neg] using hlog.norm_eq_dist

/-- Adaptive inertial scaling bound:
`muTilde n * dist (x n) (x (n - 1)) ≤ μ * dist (x n) (x (n - 1)) ^ 2`. -/
theorem IsRIAGRSeq.muTilde_mul_dist_le (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hμ : 0 ≤ μ) {n : ℕ} (hn : 1 ≤ n) :
    muTilde n * dist (x n) (x (n - 1)) ≤ μ * dist (x n) (x (n - 1)) ^ 2 := by
  calc muTilde n * dist (x n) (x (n - 1))
      ≤ muBar n * dist (x n) (x (n - 1)) :=
        mul_le_mul_of_nonneg_right (h.muTilde_le_muBar hμ hn) dist_nonneg
    _ = riagRMuBar μ (x n) (x (n - 1)) * dist (x n) (x (n - 1)) := by rw [(h.2 n hn).1]
    _ ≤ μ * dist (x n) (x (n - 1)) ^ 2 := riagRMuBar_mul_dist_le _ _

/-- Second-order inertial displacement estimate:
`dist (w n) (x n) ≤ muTilde n * dist (x n) (x (n - 1))`. -/
theorem IsRIAGRSeq.dist_w_self_le_muTilde [I.Boundaryless] [IsRiemannianManifold I M]
    (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hμ : 0 ≤ μ) {n : ℕ} (hn : 1 ≤ n) :
    dist (w n) (x n) ≤ muTilde n * dist (x n) (x (n - 1)) := by
  rw [(h.2 n hn).2.2.2.1, dist_comm]
  exact (dist_riemannianExp_le (x n) (muTilde n • d n)).trans_eq (by
    rw [norm_smul, Real.norm_of_nonneg (h.muTilde_nonneg hμ hn), h.norm_d_eq_dist hn])

/-- Second-order inertial displacement estimate:
`dist (w n) (x n) ≤ μ * dist (x n) (x (n - 1)) ^ 2`. -/
theorem IsRIAGRSeq.dist_w_self_le [I.Boundaryless] [IsRiemannianManifold I M]
    (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hμ : 0 ≤ μ) {n : ℕ} (hn : 1 ≤ n) :
    dist (w n) (x n) ≤ μ * dist (x n) (x (n - 1)) ^ 2 :=
  (h.dist_w_self_le_muTilde hμ hn).trans (h.muTilde_mul_dist_le hμ hn)

/-- Gradient step displacement bound: `dist (x (n + 1)) (w n) ≤ alpha n * ‖grad f (w n)‖`. -/
theorem IsRIAGRSeq.dist_succ_w_le [I.Boundaryless] [IsRiemannianManifold I M]
    (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    {n : ℕ} (hn : 1 ≤ n) (hα : 0 ≤ alpha n) :
    dist (x (n + 1)) (w n) ≤ alpha n * ‖mgradient I f (w n)‖ := by
  rw [(h.2 n hn).2.2.2.2.2.2, dist_comm]
  exact (dist_riemannianExp_le (w n) (-alpha n • mgradient I f (w n))).trans_eq (by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hα])

/-- Restart safeguard: `muTilde n * ⟪grad f (x n), d n⟫ ≤ 0` for all `n ≥ 1`. -/
theorem IsRIAGRSeq.muTilde_mul_inner_nonpos (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hμ : 0 ≤ μ) {n : ℕ} (hn : 1 ≤ n) :
    muTilde n * inner ℝ (mgradient I f (x n)) (d n) ≤ 0 := by
  rw [(h.2 n hn).2.2.1]
  exact riagRMuTilde_mul_inner_nonpos (h.muBar_nonneg hμ hn) _ _

/-- When restart triggers (`0 < ⟪grad f (x n), d n⟫`), `muTilde n = 0` and `w n = x n`. -/
theorem IsRIAGRSeq.w_eq_self_of_inner_pos [I.Boundaryless]
    (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < inner ℝ (mgradient I f (x n)) (d n)) :
    w n = x n := by
  have hmt : muTilde n = 0 := by
    rw [(h.2 n hn).2.2.1]
    exact riagRMuTilde_eq_zero _ hpos
  rw [(h.2 n hn).2.2.2.1, hmt, zero_smul, riemannianExp_zero]

/-- Exact sum formula `G n = ∑ k ∈ Icc 1 n, ‖grad f (w k)‖ ^ 2`. -/
theorem IsRIAGRSeq.G_eq_sum (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha) (n : ℕ) :
    G n = ∑ k ∈ Finset.Icc 1 n, ‖mgradient I f (w k)‖ ^ 2 := by
  induction n with
  | zero => simp [h.1]
  | succ k ih =>
    have hrec := (h.2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2.2.2.2.1
    rw [hrec, Nat.add_sub_cancel, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]

/-- Nonnegativity `0 ≤ G n` for all `n : ℕ`. -/
theorem IsRIAGRSeq.G_nonneg (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha) (n : ℕ) :
    0 ≤ G n := by
  rw [h.G_eq_sum]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Monotonicity `G m ≤ G n` for `m ≤ n`. -/
theorem IsRIAGRSeq.G_mono (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    {m n : ℕ} (hmn : m ≤ n) : G m ≤ G n := by
  rw [h.G_eq_sum m, h.G_eq_sum n]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    (fun k _ _ ↦ sq_nonneg _)

/-- Positivity `0 < alpha n` for `n ≥ 1` (`0 < η`, `0 < ε`). -/
theorem IsRIAGRSeq.alpha_pos (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hη : 0 < η) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) : 0 < alpha n := by
  rw [(h.2 n hn).2.2.2.2.2.1]
  exact div_pos hη (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε)

/-- Upper bound `alpha n ≤ η / ε` for `n ≥ 1` (`0 < η`, `0 < ε`). -/
theorem IsRIAGRSeq.alpha_le (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hη : 0 < η) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) : alpha n ≤ η / ε := by
  rw [(h.2 n hn).2.2.2.2.2.1]
  exact div_le_div_of_nonneg_left hη.le hε (le_add_of_nonneg_left (Real.sqrt_nonneg _))

/-- Monotonic decreasing step-size `alpha n ≤ alpha m` for `1 ≤ m ≤ n`. -/
theorem IsRIAGRSeq.alpha_antitone (h : IsRIAGRSeq I f η μ ε x w d muBar muTilde G alpha)
    (hη : 0 < η) (hε : 0 < ε) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    alpha n ≤ alpha m := by
  rw [(h.2 n (hm.trans hmn)).2.2.2.2.2.1, (h.2 m hm).2.2.2.2.2.1]
  refine div_le_div_of_nonneg_left hη.le
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε) ?_
  gcongr
  exact h.G_mono hmn

end Safeguards

/-! ### 4. Lyapunov Constants (Remark 3.3) -/

section Constants

/-- Lyapunov displacement weight `β = 2 L μ² / (1 - μ²)`. -/
def betaConst (L μ : ℝ) : ℝ :=
  2 * L * μ ^ 2 / (1 - μ ^ 2)

/-- Definitional unfolding of `Optimization.RIAGR.betaConst`. -/
theorem betaConst_def (L μ : ℝ) :
    betaConst L μ = 2 * L * μ ^ 2 / (1 - μ ^ 2) := rfl

/-- Auxiliary coupling constant `κ_μ = β * (1 + μ²) / (1 - μ²)`. -/
def kappaMu (L μ : ℝ) : ℝ :=
  betaConst L μ * ((1 + μ ^ 2) / (1 - μ ^ 2))

/-- Definitional unfolding of `Optimization.RIAGR.kappaMu`. -/
theorem kappaMu_def (L μ : ℝ) :
    kappaMu L μ = betaConst L μ * ((1 + μ ^ 2) / (1 - μ ^ 2)) := rfl

/-- Explicit rational form `κ_μ = 2 L μ² (1 + μ²) / (1 - μ²)²`. -/
theorem kappaMu_eq (L μ : ℝ) :
    kappaMu L μ = 2 * L * μ ^ 2 * (1 + μ ^ 2) / (1 - μ ^ 2) ^ 2 := by
  rw [kappaMu_def, betaConst_def]
  field_simp

/-- Effective Lyapunov smoothness constant `L' = L / 2 + κ_μ`. -/
def lyapSmoothConst (L μ : ℝ) : ℝ :=
  L / 2 + kappaMu L μ

/-- Definitional unfolding of `Optimization.RIAGR.lyapSmoothConst`. -/
theorem lyapSmoothConst_def (L μ : ℝ) :
    lyapSmoothConst L μ = L / 2 + kappaMu L μ := rfl

@[simp]
theorem betaConst_zero (L : ℝ) : betaConst L 0 = 0 := by
  simp [betaConst_def]

@[simp]
theorem kappaMu_zero (L : ℝ) : kappaMu L 0 = 0 := by
  simp [kappaMu_def]

@[simp]
theorem lyapSmoothConst_zero (L : ℝ) : lyapSmoothConst L 0 = L / 2 := by
  simp [lyapSmoothConst_def]

/-- Nonnegativity `0 ≤ betaConst L μ` for `0 ≤ L` and `0 ≤ μ < 1`. -/
theorem betaConst_nonneg {L μ : ℝ} (hL : 0 ≤ L) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    0 ≤ betaConst L μ := by
  have hden : 0 < 1 - μ ^ 2 := by nlinarith
  rw [betaConst_def]
  positivity

/-- Nonnegativity `0 ≤ kappaMu L μ` for `0 ≤ L` and `0 ≤ μ < 1`. -/
theorem kappaMu_nonneg {L μ : ℝ} (hL : 0 ≤ L) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    0 ≤ kappaMu L μ := by
  have hden : 0 < 1 - μ ^ 2 := by nlinarith
  rw [kappaMu_def]
  exact mul_nonneg (betaConst_nonneg hL hμ0 hμ1) (by positivity)

/-- Positivity `0 < lyapSmoothConst L μ` for `0 < L` and `0 ≤ μ < 1`. -/
theorem lyapSmoothConst_pos {L μ : ℝ} (hL : 0 < L) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    0 < lyapSmoothConst L μ := by
  rw [lyapSmoothConst_def]
  exact add_pos_of_pos_of_nonneg (half_pos hL) (kappaMu_nonneg hL.le hμ0 hμ1)

end Constants

end Papers.arxiv_2609_32997

end

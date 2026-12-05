module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28785.CurveMultiplicity
public import Papers.arxiv_2607_28785.Defs
public import Papers.arxiv_2607_28785.SaddleSeparation

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Analytic.Inverse

/-!
# The Contact Curve Oval and Global Hamiltonian Flow

This module formalizes the first part of Section 4 of
Gabrielov--Novikov--Novikov--Shapiro (`arXiv:2607.28785`):

1. Compactness and quadrant containment of the contact locus
   `Γ ∩ Q_σ = {z ∈ Q_σ | Q(z) = 0}` and the saddle component
   `O = connectedComponentIn (contactCurveQuad θ s₁ s₂) (saddleF θ s₁, saddleG θ s₂)` inside each
   open quadrant `Q_σ = I × J` (`Lemma \label{lem:oval}`).
2. Global real-analytic Hamiltonian flow `γ : ℝ → ℝ × ℝ` along `(-∂_g Q, ∂_f Q)` on
   `contactCurveQuad θ s₁ s₂`.

## Main declarations

* `contactCurveQuad`, `saddleOval`: the contact locus `{z ∈ quadrant s₁ s₂ | QEval θ z = 0}` and
  its connected component containing `(saddleF θ s₁, saddleG θ s₂)`.
* `isCompact_contactCurveQuad`, `isCompact_saddleOval`, `saddleOval_subset_quadrant`:
  compactness of `contactCurveQuad θ s₁ s₂` and `saddleOval θ s₁ s₂` and quadrant containment for
  every admissible `θ`.
* `hamVecField`, `contDiff_hamVecField`, `hasDerivAt_QEval_hamVecField`,
  `exists_global_ham_flow`: the Hamiltonian vector field `(-∂_g Q, ∂_f Q)` and global existence
  of integral curves inside `contactCurveQuad θ s₁ s₂`.

## Source correspondence

* Section `\label{sec:oval}` (`\eqref{eq:GNS-identity}`, `Lemma \label{lem:oval}`):
  `contactCurveQuad`, `saddleOval`, `QEval_eq_GNS`, `QEval_neg_on_axes`,
  `exists_nhds_origin_QEval_neg`, `isCompact_contactCurveQuad`, `isCompact_saddleOval`,
  `saddleOval_subset_quadrant`, and `exists_global_ham_flow`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MvPolynomial Set
open scoped NNReal Topology

namespace Papers.arxiv_2607_28785

/-! ### 1. Contact locus in each open quadrant and compactness -/

/-- The contact curve locus `Γ ∩ Q_σ = {z ∈ quadrant s₁ s₂ | QEval θ z = 0}` in an open
quadrant. -/
def contactCurveQuad (θ : ChargeParams ℝ) (s₁ s₂ : Bool) : Set (ℝ × ℝ) :=
  {z ∈ quadrant s₁ s₂ | QEval θ z = 0}

@[simp, grind =]
theorem mem_contactCurveQuad_iff {θ : ChargeParams ℝ} {s₁ s₂ : Bool} {z : ℝ × ℝ} :
    z ∈ contactCurveQuad θ s₁ s₂ ↔ z ∈ quadrant s₁ s₂ ∧ QEval θ z = 0 := Iff.rfl

/-- The connected component `O` of `contactCurveQuad θ s₁ s₂` containing the quadrant saddle point
`(saddleF θ s₁, saddleG θ s₂)`. -/
noncomputable def saddleOval (θ : ChargeParams ℝ) (s₁ s₂ : Bool) : Set (ℝ × ℝ) :=
  connectedComponentIn (contactCurveQuad θ s₁ s₂) (saddleF θ s₁, saddleG θ s₂)

/-- Defining formula for `saddleOval`. -/
theorem saddleOval_def (θ : ChargeParams ℝ) (s₁ s₂ : Bool) :
    saddleOval θ s₁ s₂ =
      connectedComponentIn (contactCurveQuad θ s₁ s₂) (saddleF θ s₁, saddleG θ s₂) := rfl

/-- `saddleOval θ s₁ s₂` is contained in `contactCurveQuad θ s₁ s₂`. -/
theorem saddleOval_subset_contactCurveQuad (θ : ChargeParams ℝ) (s₁ s₂ : Bool) :
    saddleOval θ s₁ s₂ ⊆ contactCurveQuad θ s₁ s₂ :=
  connectedComponentIn_subset _ _

/-- `saddleOval θ s₁ s₂` is contained in the open quadrant `quadrant s₁ s₂`. -/
theorem saddleOval_subset_quadrant (θ : ChargeParams ℝ) (s₁ s₂ : Bool) :
    saddleOval θ s₁ s₂ ⊆ quadrant s₁ s₂ :=
  (saddleOval_subset_contactCurveQuad θ s₁ s₂).trans fun _ hz ↦ hz.1

/-- Evaluation of `Q1Poly` on `ℝ × ℝ`. -/
noncomputable def Q1Eval (θ : ChargeParams ℝ) (z : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] (Q1Poly θ)

theorem Q1Eval_def (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    Q1Eval θ z = MvPolynomial.eval ![z.1, z.2] (Q1Poly θ) := by
  unfold Q1Eval; rfl

/-- Real evaluation of the GNS identity `Q + (1 + 2α) ξ₁ ξ₂ ξ₃ = (α + 1)² f g Q₁`. -/
theorem QEval_eq_GNS (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    QEval θ z =
      -(1 + 2 * θ.alpha) * xi1Eval θ z.1 z.2 * xi2Eval θ z.2 * xi3Eval θ z.1 +
        (θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z := by
  have h := congr_arg (MvPolynomial.eval ![z.1, z.2]) (GNS_identity θ)
  simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_xi1Poly, eval_xi2Poly, eval_xi3Poly] at h
  rw [QEval_def, Q1Eval_def]
  linarith

/-- The unique saddle point `p = (f₀, g₀)` lies on `contactCurveQuad θ s₁ s₂`. -/
theorem saddlePt_mem_contactCurveQuad {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    (saddleF θ s₁, saddleG θ s₂) ∈ contactCurveQuad θ s₁ s₂ := by
  refine ⟨⟨saddleF_mem_quadrantInterval hθ s₁, saddleG_mem_quadrantInterval hθ s₂⟩, ?_⟩
  rw [QEval_def, QPoly_def]
  simp only [map_sub, map_mul, map_neg, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_piPoly, eval_sigmaPoly, piEval_saddleF hθ s₁, sigmaEval_saddleG hθ s₂]
  ring

/-- The unique saddle point `(saddleF θ s₁, saddleG θ s₂)` lies in `saddleOval θ s₁ s₂`. -/
theorem saddlePt_mem_saddleOval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    (saddleF θ s₁, saddleG θ s₂) ∈ saddleOval θ s₁ s₂ :=
  mem_connectedComponentIn (saddlePt_mem_contactCurveQuad hθ s₁ s₂)

/-- Along the coordinate axes away from `(0, 0)`, `QEval θ` is strictly negative. -/
theorem QEval_neg_on_axes {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {z : ℝ × ℝ}
    (haxis : z.1 = 0 ∨ z.2 = 0) (hne : z ≠ (0, 0)) :
    QEval θ z < 0 := by
  rw [QEval_eq_GNS]
  have h1 : 0 < 1 + 2 * θ.alpha := by linarith [hθ.2.2.2]
  have hfg : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (Prod.ext h0.1 h0.2)
  have hxi1 : 0 < xi1Eval θ z.1 z.2 := xi1Eval_pos hθ hfg
  have hxi2 : 0 < xi2Eval θ z.2 := xi2Eval_pos hθ z.2
  have hxi3 : 0 < xi3Eval θ z.1 := xi3Eval_pos hθ z.1
  have hprod : 0 < (1 + 2 * θ.alpha) * xi1Eval θ z.1 z.2 * xi2Eval θ z.2 * xi3Eval θ z.1 := by
    positivity
  rcases haxis with h0 | h0
  · simp only [h0, zero_mul, mul_zero, add_zero]
    rw [h0] at hprod
    linarith
  · simp only [h0, zero_mul, mul_zero, add_zero]
    rw [h0] at hprod
    linarith

private lemma abs_monom_le_coercive {f g : ℝ} {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) (hij : i + j ≤ 5)
    (hmax : 1 ≤ max |f| |g|) :
    max |f| |g| * (|f| ^ i * |g| ^ j) ≤ (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) := by
  have hf2 : |f| ^ 2 = f ^ 2 := sq_abs f
  have hg2 : |g| ^ 2 = g ^ 2 := sq_abs g
  have hf4 : |f| ^ 4 = f ^ 4 := by
    calc |f| ^ 4 = (|f| ^ 2) ^ 2 := by ring
      _ = f ^ 4 := by rw [hf2]; ring
  have hg4 : |g| ^ 4 = g ^ 4 := by
    calc |g| ^ 4 = (|g| ^ 2) ^ 2 := by ring
      _ = g ^ 4 := by rw [hg2]; ring
  have hW_ge_f4 : f ^ 4 ≤ (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) := by
    have hdiff : (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) - f ^ 4 =
        g ^ 2 * (1 + f ^ 2) * (1 + g ^ 2) + f ^ 2 * (1 + g ^ 2 + f ^ 2 * g ^ 2) := by ring
    have hpos : 0 ≤ g ^ 2 * (1 + f ^ 2) * (1 + g ^ 2) + f ^ 2 * (1 + g ^ 2 + f ^ 2 * g ^ 2) := by
      positivity
    linarith
  have hW_ge_g4 : g ^ 4 ≤ (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) := by
    have hdiff : (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) - g ^ 4 =
        f ^ 2 * (1 + f ^ 2) * (1 + g ^ 2) + g ^ 2 * (1 + f ^ 2 + f ^ 2 * g ^ 2) := by ring
    have hpos : 0 ≤ f ^ 2 * (1 + f ^ 2) * (1 + g ^ 2) + g ^ 2 * (1 + f ^ 2 + f ^ 2 * g ^ 2) := by
      positivity
    linarith
  have hW_ge_f2g4 : f ^ 2 * g ^ 4 ≤ (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) := by
    have hdiff : (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) - f ^ 2 * g ^ 4 =
        f ^ 2 * (1 + f ^ 2) + f ^ 2 * g ^ 2 * (2 + f ^ 2) + g ^ 2 * (1 + g ^ 2) := by ring
    have hpos : 0 ≤ f ^ 2 * (1 + f ^ 2) + f ^ 2 * g ^ 2 * (2 + f ^ 2) + g ^ 2 * (1 + g ^ 2) := by
      positivity
    linarith
  have hW_ge_f4g2 : f ^ 4 * g ^ 2 ≤ (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) := by
    have hdiff : (f ^ 2 + g ^ 2) * (1 + f ^ 2) * (1 + g ^ 2) - f ^ 4 * g ^ 2 =
        g ^ 2 * (1 + g ^ 2) + f ^ 2 * g ^ 2 * (2 + g ^ 2) + f ^ 2 * (1 + f ^ 2) := by ring
    have hpos : 0 ≤ g ^ 2 * (1 + g ^ 2) + f ^ 2 * g ^ 2 * (2 + g ^ 2) + f ^ 2 * (1 + f ^ 2) := by
      positivity
    linarith
  rcases le_total |f| |g| with hle | hle
  · rw [max_eq_right hle]
    have hg1 : 1 ≤ |g| := by rwa [max_eq_right hle] at hmax
    rcases le_or_gt |f| 1 with hf1 | hf1
    · have hfi : |f| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg f) hf1
      have hgj : |g| ^ j ≤ |g| ^ 3 := pow_le_pow_right₀ hg1 hj
      have hprod : |g| * (|f| ^ i * |g| ^ j) ≤ |g| * (1 * |g| ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfi hgj (pow_nonneg (abs_nonneg g) j) zero_le_one)
          (abs_nonneg g)
      have hg_eq : |g| * (1 * |g| ^ 3) = g ^ 4 := by
        calc |g| * (1 * |g| ^ 3) = |g| ^ 4 := by ring
          _ = g ^ 4 := hg4
      linarith
    · have hf1' : 1 ≤ |f| := hf1.le
      have hprod_le_f2g4 : |g| * (|f| ^ i * |g| ^ j) ≤ f ^ 2 * g ^ 4 := by
        have hij_cases : (i ≤ 2 ∧ j ≤ 3) ∨ (i = 3 ∧ j ≤ 2) := by omega
        rcases hij_cases with ⟨hi2, hj3⟩ | ⟨rfl, hj2⟩
        · have hfi : |f| ^ i ≤ |f| ^ 2 := pow_le_pow_right₀ hf1' hi2
          have hgj : |g| ^ j ≤ |g| ^ 3 := pow_le_pow_right₀ hg1 hj3
          calc |g| * (|f| ^ i * |g| ^ j) ≤ |g| * (|f| ^ 2 * |g| ^ 3) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hfi hgj (pow_nonneg (abs_nonneg g) j) (by positivity)) (abs_nonneg g)
            _ = |f| ^ 2 * |g| ^ 4 := by ring
            _ = f ^ 2 * g ^ 4 := by rw [hf2, hg4]
        · have hgj : |g| ^ j ≤ |g| ^ 2 := pow_le_pow_right₀ hg1 hj2
          calc |g| * (|f| ^ 3 * |g| ^ j) ≤ |g| * (|f| ^ 3 * |g| ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hgj (by positivity)) (abs_nonneg g)
            _ = (|f| ^ 2 * |f|) * |g| ^ 3 := by ring
            _ ≤ (|f| ^ 2 * |g|) * |g| ^ 3 := by gcongr
            _ = |f| ^ 2 * |g| ^ 4 := by ring
            _ = f ^ 2 * g ^ 4 := by rw [hf2, hg4]
      exact hprod_le_f2g4.trans hW_ge_f2g4
  · rw [max_eq_left hle]
    have hf1 : 1 ≤ |f| := by rwa [max_eq_left hle] at hmax
    rcases le_or_gt |g| 1 with hg1 | hg1
    · have hgj : |g| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg g) hg1
      have hfi : |f| ^ i ≤ |f| ^ 3 := pow_le_pow_right₀ hf1 hi
      have hprod : |f| * (|f| ^ i * |g| ^ j) ≤ |f| * (|f| ^ 3 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfi hgj (pow_nonneg (abs_nonneg g) j) (by positivity))
          (abs_nonneg f)
      have hf_eq : |f| * (|f| ^ 3 * 1) = f ^ 4 := by
        calc |f| * (|f| ^ 3 * 1) = |f| ^ 4 := by ring
          _ = f ^ 4 := hf4
      linarith
    · have hg1' : 1 ≤ |g| := hg1.le
      have hprod_le_f4g2 : |f| * (|f| ^ i * |g| ^ j) ≤ f ^ 4 * g ^ 2 := by
        have hij_cases : (j ≤ 2 ∧ i ≤ 3) ∨ (j = 3 ∧ i ≤ 2) := by omega
        rcases hij_cases with ⟨hj2, hi3⟩ | ⟨rfl, hi2⟩
        · have hfi : |f| ^ i ≤ |f| ^ 3 := pow_le_pow_right₀ hf1 hi3
          have hgj : |g| ^ j ≤ |g| ^ 2 := pow_le_pow_right₀ hg1' hj2
          calc |f| * (|f| ^ i * |g| ^ j) ≤ |f| * (|f| ^ 3 * |g| ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hfi hgj (pow_nonneg (abs_nonneg g) j) (by positivity)) (abs_nonneg f)
            _ = |f| ^ 4 * |g| ^ 2 := by ring
            _ = f ^ 4 * g ^ 2 := by rw [hf4, hg2]
        · have hfi : |f| ^ i ≤ |f| ^ 2 := pow_le_pow_right₀ hf1 hi2
          calc |f| * (|f| ^ i * |g| ^ 3) ≤ |f| * (|f| ^ 2 * |g| ^ 3) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hfi (by positivity)) (abs_nonneg f)
            _ = |f| ^ 3 * (|g| ^ 2 * |g|) := by ring
            _ ≤ |f| ^ 3 * (|g| ^ 2 * |f|) := by gcongr
            _ = |f| ^ 4 * |g| ^ 2 := by ring
            _ = f ^ 4 * g ^ 2 := by rw [hf4, hg2]
      exact hprod_le_f4g2.trans hW_ge_f4g2

private lemma abs_fgQ1Eval_le (θ : ChargeParams ℝ) :
    ∃ C > 0, ∀ z : ℝ × ℝ, 1 ≤ max |z.1| |z.2| →
      max |z.1| |z.2| * |(θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z| ≤
        C * ((z.1 ^ 2 + z.2 ^ 2) * (1 + z.1 ^ 2) * (1 + z.2 ^ 2)) := by
  let r0 := θ.a ^ 2 + θ.b ^ 2
  let r1 := (θ.a - 1) ^ 2 + θ.b ^ 2
  let K := (θ.alpha + 1) ^ 2 * (4 * θ.b ^ 2 * θ.zeta1 * θ.zeta2)
  let S := |r0 * θ.zeta1 ^ 2| + |r0 * θ.zeta1| + |θ.zeta1 ^ 2 * θ.zeta2| +
    |(r0 + r1 + 1) * θ.zeta1 * θ.zeta2| + |r1 * θ.zeta2| + |θ.zeta1 * θ.zeta2 ^ 2| +
    |r1 * θ.zeta2 ^ 2|
  refine ⟨1 + |K| * S, by positivity, fun z hmax ↦ ?_⟩
  have hQ1 : Q1Eval θ z =
      (4 * θ.b ^ 2 * θ.zeta1 * θ.zeta2) *
        (r0 * θ.zeta1 ^ 2 * z.2 + r0 * θ.zeta1 * z.2 ^ 2 + θ.zeta1 ^ 2 * θ.zeta2 * z.1 +
         (r0 + r1 + 1) * θ.zeta1 * θ.zeta2 * z.1 * z.2 + r1 * θ.zeta2 * z.1 * z.2 ^ 2 +
         θ.zeta1 * θ.zeta2 ^ 2 * z.1 ^ 2 + r1 * θ.zeta2 ^ 2 * z.1 ^ 2 * z.2) := by
    rw [Q1Eval_def, Q1Poly_def]
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [r0, r1]
  have hprod : (θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z =
      K * (r0 * θ.zeta1 ^ 2 * (z.1 * z.2 ^ 2) + r0 * θ.zeta1 * (z.1 * z.2 ^ 3) +
        θ.zeta1 ^ 2 * θ.zeta2 * (z.1 ^ 2 * z.2) +
        (r0 + r1 + 1) * θ.zeta1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 2) +
        r1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 3) +
        θ.zeta1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2) +
        r1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2 ^ 2)) := by
    rw [hQ1]; dsimp [K]; ring
  rw [hprod, abs_mul]
  let m := max |z.1| |z.2|
  have hm : 0 ≤ m := (zero_le_one).trans hmax
  let W := (z.1 ^ 2 + z.2 ^ 2) * (1 + z.1 ^ 2) * (1 + z.2 ^ 2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have b12 : m * |z.1 * z.2 ^ 2| ≤ W := by
    rw [abs_mul, abs_pow, ← pow_one |z.1|]
    exact abs_monom_le_coercive (by decide) (by decide) (by decide) hmax
  have b13 : m * |z.1 * z.2 ^ 3| ≤ W := by
    rw [abs_mul, abs_pow, ← pow_one |z.1|]
    exact abs_monom_le_coercive (by decide) (by decide) (by decide) hmax
  have b21 : m * |z.1 ^ 2 * z.2| ≤ W := by
    rw [abs_mul, abs_pow, ← pow_one |z.2|]
    exact abs_monom_le_coercive (by decide) (by decide) (by decide) hmax
  have b22 : m * |z.1 ^ 2 * z.2 ^ 2| ≤ W := by
    rw [abs_mul, abs_pow, abs_pow]
    exact abs_monom_le_coercive (by decide) (by decide) (by decide) hmax
  have b23 : m * |z.1 ^ 2 * z.2 ^ 3| ≤ W := by
    rw [abs_mul, abs_pow, abs_pow]
    exact abs_monom_le_coercive (by decide) (by decide) (by decide) hmax
  have b31 : m * |z.1 ^ 3 * z.2| ≤ W := by
    rw [abs_mul, abs_pow, ← pow_one |z.2|]
    exact abs_monom_le_coercive (by decide) (by decide) (by decide) hmax
  have b32 : m * |z.1 ^ 3 * z.2 ^ 2| ≤ W := by
    rw [abs_mul, abs_pow, abs_pow]
    exact abs_monom_le_coercive (by decide) (by decide) (by decide) hmax
  have htri :
      m * |r0 * θ.zeta1 ^ 2 * (z.1 * z.2 ^ 2) + r0 * θ.zeta1 * (z.1 * z.2 ^ 3) +
        θ.zeta1 ^ 2 * θ.zeta2 * (z.1 ^ 2 * z.2) +
        (r0 + r1 + 1) * θ.zeta1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 2) +
        r1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 3) +
        θ.zeta1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2) +
        r1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2 ^ 2)| ≤
      S * W := by
    calc m * _ ≤ m * (|r0 * θ.zeta1 ^ 2 * (z.1 * z.2 ^ 2)| + |r0 * θ.zeta1 * (z.1 * z.2 ^ 3)| +
          |θ.zeta1 ^ 2 * θ.zeta2 * (z.1 ^ 2 * z.2)| +
          |(r0 + r1 + 1) * θ.zeta1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 2)| +
          |r1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 3)| +
          |θ.zeta1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2)| +
          |r1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2 ^ 2)|) := by
            gcongr; repeat' apply (abs_add_le _ _).trans; gcongr
      _ = |r0 * θ.zeta1 ^ 2| * (m * |z.1 * z.2 ^ 2|) + |r0 * θ.zeta1| * (m * |z.1 * z.2 ^ 3|) +
          |θ.zeta1 ^ 2 * θ.zeta2| * (m * |z.1 ^ 2 * z.2|) +
          |(r0 + r1 + 1) * θ.zeta1 * θ.zeta2| * (m * |z.1 ^ 2 * z.2 ^ 2|) +
          |r1 * θ.zeta2| * (m * |z.1 ^ 2 * z.2 ^ 3|) +
          |θ.zeta1 * θ.zeta2 ^ 2| * (m * |z.1 ^ 3 * z.2|) +
          |r1 * θ.zeta2 ^ 2| * (m * |z.1 ^ 3 * z.2 ^ 2|) := by
            simp only [abs_mul]; ring
      _ ≤ |r0 * θ.zeta1 ^ 2| * W + |r0 * θ.zeta1| * W + |θ.zeta1 ^ 2 * θ.zeta2| * W +
          |(r0 + r1 + 1) * θ.zeta1 * θ.zeta2| * W + |r1 * θ.zeta2| * W +
          |θ.zeta1 * θ.zeta2 ^ 2| * W + |r1 * θ.zeta2 ^ 2| * W := by
            gcongr
      _ = S * W := by dsimp [S]; ring
  calc m * (|K| * _) = |K| * (m * _) := by ring
    _ ≤ |K| * (S * W) := mul_le_mul_of_nonneg_left htri (abs_nonneg K)
    _ ≤ (1 + |K| * S) * W := by
        have : |K| * S ≤ 1 + |K| * S := by linarith
        calc |K| * (S * W) = (|K| * S) * W := by ring
          _ ≤ (1 + |K| * S) * W := mul_le_mul_of_nonneg_right this hW

/-- `{z : ℝ × ℝ | QEval θ z = 0}` is bounded for any admissible `θ`. -/
theorem exists_bound_of_QEval_eq_zero {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    ∃ M > 0, ∀ z : ℝ × ℝ, QEval θ z = 0 → max |z.1| |z.2| ≤ M := by
  obtain ⟨c1, hc1, hle1⟩ := exists_pos_mul_le_xi1Eval hθ
  obtain ⟨c2, hc2, hle2⟩ := exists_pos_mul_le_xi2Eval hθ
  obtain ⟨c3, hc3, hle3⟩ := exists_pos_mul_le_xi3Eval hθ
  obtain ⟨C, hC, hQ1⟩ := abs_fgQ1Eval_le θ
  have ha : 0 < 1 + 2 * θ.alpha := by linarith [hθ.2.2.2]
  set c0 : ℝ := (1 + 2 * θ.alpha) * c1 * c2 * c3
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  set M : ℝ := max 1 (C / c0 + 1)
  refine ⟨M, by positivity, fun z hz ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hmax1 : 1 ≤ max |z.1| |z.2| := (le_max_left 1 (C / c0 + 1)).trans hgt.le
  have hM2 : C / c0 + 1 < max |z.1| |z.2| := (le_max_right 1 (C / c0 + 1)).trans_lt hgt
  let W := (z.1 ^ 2 + z.2 ^ 2) * (1 + z.1 ^ 2) * (1 + z.2 ^ 2)
  have hW_pos : 0 < W := by
    dsimp [W]
    have hsq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      rcases le_max_iff.mp hmax1 with hf | hg
      · have hz1 : z.1 ≠ 0 := abs_pos.mp (by linarith)
        positivity
      · have hz2 : z.2 ≠ 0 := abs_pos.mp (by linarith)
        positivity
    positivity
  have hlow : c0 * W ≤ (1 + 2 * θ.alpha) * xi1Eval θ z.1 z.2 * xi2Eval θ z.2 * xi3Eval θ z.1 := by
    have h1 := hle1 z.1 z.2
    have h2 := hle2 z.2
    have h3 := hle3 z.1
    have h1_nonneg : 0 ≤ c1 * (z.1 ^ 2 + z.2 ^ 2) := by positivity
    have h2_nonneg : 0 ≤ c2 * (1 + z.2 ^ 2) := by positivity
    have h3_nonneg : 0 ≤ c3 * (1 + z.1 ^ 2) := by positivity
    have hxi1_nonneg : 0 ≤ xi1Eval θ z.1 z.2 := h1_nonneg.trans h1
    have hxi2_nonneg : 0 ≤ xi2Eval θ z.2 := h2_nonneg.trans h2
    calc c0 * W = ((1 + 2 * θ.alpha) * (c1 * (z.1 ^ 2 + z.2 ^ 2))) *
          (c2 * (1 + z.2 ^ 2)) * (c3 * (1 + z.1 ^ 2)) := by dsimp [c0, W]; ring
      _ ≤ ((1 + 2 * θ.alpha) * xi1Eval θ z.1 z.2) * xi2Eval θ z.2 * xi3Eval θ z.1 := by
          gcongr
  have hC_lt : C < c0 * max |z.1| |z.2| := by
    have : C / c0 < max |z.1| |z.2| := by linarith
    linarith [(div_lt_iff₀ hc0).mp this]
  have hup : (θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z < c0 * W := by
    have hm_pos : 0 < max |z.1| |z.2| := by linarith
    have hmul : max |z.1| |z.2| * ((θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z) <
        max |z.1| |z.2| * (c0 * W) := by
      calc max |z.1| |z.2| * ((θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z) ≤
            max |z.1| |z.2| * |(θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hm_pos.le
        _ ≤ C * W := hQ1 z hmax1
        _ < (c0 * max |z.1| |z.2|) * W := mul_lt_mul_of_pos_right hC_lt hW_pos
        _ = max |z.1| |z.2| * (c0 * W) := by ring
    exact lt_of_mul_lt_mul_left hmul hm_pos.le
  rw [QEval_eq_GNS] at hz
  linarith

private theorem abs_fgQ1Eval_le_near_zero (θ : ChargeParams ℝ) :
    ∃ C > 0, ∀ z : ℝ × ℝ, max |z.1| |z.2| < 1 →
      |(θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z| ≤
        C * (max |z.1| |z.2| * (z.1 ^ 2 + z.2 ^ 2)) := by
  let r0 := θ.a ^ 2 + θ.b ^ 2
  let r1 := (θ.a - 1) ^ 2 + θ.b ^ 2
  let K := (θ.alpha + 1) ^ 2 * (4 * θ.b ^ 2 * θ.zeta1 * θ.zeta2)
  let S := |r0 * θ.zeta1 ^ 2| + |r0 * θ.zeta1| + |θ.zeta1 ^ 2 * θ.zeta2| +
    |(r0 + r1 + 1) * θ.zeta1 * θ.zeta2| + |r1 * θ.zeta2| + |θ.zeta1 * θ.zeta2 ^ 2| +
    |r1 * θ.zeta2 ^ 2|
  refine ⟨1 + |K| * S, by positivity, fun z hlt1 ↦ ?_⟩
  have hQ1 : Q1Eval θ z =
      (4 * θ.b ^ 2 * θ.zeta1 * θ.zeta2) *
        (r0 * θ.zeta1 ^ 2 * z.2 + r0 * θ.zeta1 * z.2 ^ 2 + θ.zeta1 ^ 2 * θ.zeta2 * z.1 +
         (r0 + r1 + 1) * θ.zeta1 * θ.zeta2 * z.1 * z.2 + r1 * θ.zeta2 * z.1 * z.2 ^ 2 +
         θ.zeta1 * θ.zeta2 ^ 2 * z.1 ^ 2 + r1 * θ.zeta2 ^ 2 * z.1 ^ 2 * z.2) := by
    rw [Q1Eval_def, Q1Poly_def]
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [r0, r1]
  have hprod : (θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z =
      K * (r0 * θ.zeta1 ^ 2 * (z.1 * z.2 ^ 2) + r0 * θ.zeta1 * (z.1 * z.2 ^ 3) +
        θ.zeta1 ^ 2 * θ.zeta2 * (z.1 ^ 2 * z.2) +
        (r0 + r1 + 1) * θ.zeta1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 2) +
        r1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 3) +
        θ.zeta1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2) +
        r1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2 ^ 2)) := by
    rw [hQ1]; dsimp [K]; ring
  let m := max |z.1| |z.2|
  have hm_nonneg : 0 ≤ m := le_max_of_le_left (abs_nonneg z.1)
  have hf_le : |z.1| ≤ m := le_max_left _ _
  have hg_le : |z.2| ≤ m := le_max_right _ _
  have hdeg3 : ∀ {i j : ℕ}, i + j ≥ 3 → |z.1| ^ i * |z.2| ^ j ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
    intro i j hij
    have hpow : |z.1| ^ i * |z.2| ^ j ≤ m ^ (i + j) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hf_le i)
        (pow_le_pow_left₀ (abs_nonneg _) hg_le j) (pow_nonneg (abs_nonneg _) j)
        (pow_nonneg hm_nonneg i)
    have hpow3 : m ^ (i + j) ≤ m ^ 3 := pow_le_pow_of_le_one hm_nonneg hlt1.le hij
    have hm2 : m ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
      have hf2 : |z.1| ^ 2 = z.1 ^ 2 := sq_abs z.1
      have hg2 : |z.2| ^ 2 = z.2 ^ 2 := sq_abs z.2
      rcases le_total |z.1| |z.2| with hle | hle
      · dsimp [m]; rw [max_eq_right hle, hg2]; linarith [sq_nonneg z.1]
      · dsimp [m]; rw [max_eq_left hle, hf2]; linarith [sq_nonneg z.2]
    have hm3 : m ^ 3 ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
      calc m ^ 3 = m * m ^ 2 := by ring
        _ ≤ m * (z.1 ^ 2 + z.2 ^ 2) := mul_le_mul_of_nonneg_left hm2 hm_nonneg
    exact hpow.trans (hpow3.trans hm3)
  have b12 : |z.1 * z.2 ^ 2| ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
    rw [abs_mul, abs_pow, ← pow_one |z.1|]; exact hdeg3 (by decide)
  have b13 : |z.1 * z.2 ^ 3| ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
    rw [abs_mul, abs_pow, ← pow_one |z.1|]; exact hdeg3 (by decide)
  have b21 : |z.1 ^ 2 * z.2| ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
    rw [abs_mul, abs_pow, ← pow_one |z.2|]; exact hdeg3 (by decide)
  have b22 : |z.1 ^ 2 * z.2 ^ 2| ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
    rw [abs_mul, abs_pow, abs_pow]; exact hdeg3 (by decide)
  have b23 : |z.1 ^ 2 * z.2 ^ 3| ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
    rw [abs_mul, abs_pow, abs_pow]; exact hdeg3 (by decide)
  have b31 : |z.1 ^ 3 * z.2| ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
    rw [abs_mul, abs_pow, ← pow_one |z.2|]; exact hdeg3 (by decide)
  have b32 : |z.1 ^ 3 * z.2 ^ 2| ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by
    rw [abs_mul, abs_pow, abs_pow]; exact hdeg3 (by decide)
  have htri :
      |r0 * θ.zeta1 ^ 2 * (z.1 * z.2 ^ 2) + r0 * θ.zeta1 * (z.1 * z.2 ^ 3) +
        θ.zeta1 ^ 2 * θ.zeta2 * (z.1 ^ 2 * z.2) +
        (r0 + r1 + 1) * θ.zeta1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 2) +
        r1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 3) +
        θ.zeta1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2) +
        r1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2 ^ 2)| ≤
      S * (m * (z.1 ^ 2 + z.2 ^ 2)) := by
    calc _ ≤ |r0 * θ.zeta1 ^ 2 * (z.1 * z.2 ^ 2)| + |r0 * θ.zeta1 * (z.1 * z.2 ^ 3)| +
          |θ.zeta1 ^ 2 * θ.zeta2 * (z.1 ^ 2 * z.2)| +
          |(r0 + r1 + 1) * θ.zeta1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 2)| +
          |r1 * θ.zeta2 * (z.1 ^ 2 * z.2 ^ 3)| +
          |θ.zeta1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2)| +
          |r1 * θ.zeta2 ^ 2 * (z.1 ^ 3 * z.2 ^ 2)| := by
            repeat' apply (abs_add_le _ _).trans; gcongr
      _ = |r0 * θ.zeta1 ^ 2| * |z.1 * z.2 ^ 2| + |r0 * θ.zeta1| * |z.1 * z.2 ^ 3| +
          |θ.zeta1 ^ 2 * θ.zeta2| * |z.1 ^ 2 * z.2| +
          |(r0 + r1 + 1) * θ.zeta1 * θ.zeta2| * |z.1 ^ 2 * z.2 ^ 2| +
          |r1 * θ.zeta2| * |z.1 ^ 2 * z.2 ^ 3| +
          |θ.zeta1 * θ.zeta2 ^ 2| * |z.1 ^ 3 * z.2| +
          |r1 * θ.zeta2 ^ 2| * |z.1 ^ 3 * z.2 ^ 2| := by
            simp only [abs_mul]
      _ ≤ |r0 * θ.zeta1 ^ 2| * (m * (z.1 ^ 2 + z.2 ^ 2)) +
          |r0 * θ.zeta1| * (m * (z.1 ^ 2 + z.2 ^ 2)) +
          |θ.zeta1 ^ 2 * θ.zeta2| * (m * (z.1 ^ 2 + z.2 ^ 2)) +
          |(r0 + r1 + 1) * θ.zeta1 * θ.zeta2| * (m * (z.1 ^ 2 + z.2 ^ 2)) +
          |r1 * θ.zeta2| * (m * (z.1 ^ 2 + z.2 ^ 2)) +
          |θ.zeta1 * θ.zeta2 ^ 2| * (m * (z.1 ^ 2 + z.2 ^ 2)) +
          |r1 * θ.zeta2 ^ 2| * (m * (z.1 ^ 2 + z.2 ^ 2)) := by
            gcongr
      _ = S * (m * (z.1 ^ 2 + z.2 ^ 2)) := by dsimp [S]; ring
  rw [hprod, abs_mul]
  have hW_nonneg : 0 ≤ m * (z.1 ^ 2 + z.2 ^ 2) := by positivity
  calc |K| * _ ≤ |K| * (S * (m * (z.1 ^ 2 + z.2 ^ 2))) :=
        mul_le_mul_of_nonneg_left htri (abs_nonneg K)
    _ ≤ (1 + |K| * S) * (m * (z.1 ^ 2 + z.2 ^ 2)) := by
        have : |K| * S ≤ 1 + |K| * S := by linarith
        calc |K| * (S * (m * (z.1 ^ 2 + z.2 ^ 2))) =
              (|K| * S) * (m * (z.1 ^ 2 + z.2 ^ 2)) := by ring
          _ ≤ (1 + |K| * S) * (m * (z.1 ^ 2 + z.2 ^ 2)) :=
              mul_le_mul_of_nonneg_right this hW_nonneg

/-- `(0, 0)` is an isolated zero of `QEval θ`: there exists `δ > 0` such that `QEval θ z < 0`
for all `0 < max |z.1| |z.2| < δ`. -/
theorem exists_nhds_origin_QEval_neg {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    ∃ δ > 0, ∀ z : ℝ × ℝ, 0 < max |z.1| |z.2| → max |z.1| |z.2| < δ → QEval θ z < 0 := by
  obtain ⟨c1, hc1, hle1⟩ := exists_pos_mul_le_xi1Eval hθ
  obtain ⟨c2, hc2, hle2⟩ := exists_pos_mul_le_xi2Eval hθ
  obtain ⟨c3, hc3, hle3⟩ := exists_pos_mul_le_xi3Eval hθ
  obtain ⟨C, hC, hQ1⟩ := abs_fgQ1Eval_le_near_zero θ
  have ha : 0 < 1 + 2 * θ.alpha := by linarith [hθ.2.2.2]
  set c0 : ℝ := (1 + 2 * θ.alpha) * c1 * c2 * c3
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  set δ : ℝ := min 1 (c0 / (2 * C))
  refine ⟨δ, by positivity, fun z hpos hlt ↦ ?_⟩
  have hlt1 : max |z.1| |z.2| < 1 := hlt.trans_le (min_le_left _ _)
  have hlt2 : max |z.1| |z.2| < c0 / (2 * C) := hlt.trans_le (min_le_right _ _)
  have hsq_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    rcases lt_max_iff.mp hpos with hf | hg
    · have hz1 : z.1 ≠ 0 := abs_pos.mp hf
      positivity
    · have hz2 : z.2 ≠ 0 := abs_pos.mp hg
      positivity
  have hlow : c0 * (z.1 ^ 2 + z.2 ^ 2) ≤
      (1 + 2 * θ.alpha) * xi1Eval θ z.1 z.2 * xi2Eval θ z.2 * xi3Eval θ z.1 := by
    have h1 := hle1 z.1 z.2
    have h2 : c2 ≤ xi2Eval θ z.2 := by nlinarith [hle2 z.2, sq_nonneg z.2]
    have h3 : c3 ≤ xi3Eval θ z.1 := by nlinarith [hle3 z.1, sq_nonneg z.1]
    have hxi1_nonneg : 0 ≤ xi1Eval θ z.1 z.2 := (mul_nonneg hc1.le hsq_pos.le).trans h1
    have hxi2_nonneg : 0 ≤ xi2Eval θ z.2 := hc2.le.trans h2
    calc c0 * (z.1 ^ 2 + z.2 ^ 2) =
          ((1 + 2 * θ.alpha) * (c1 * (z.1 ^ 2 + z.2 ^ 2))) * c2 * c3 := by dsimp [c0]; ring
      _ ≤ ((1 + 2 * θ.alpha) * xi1Eval θ z.1 z.2) * xi2Eval θ z.2 * xi3Eval θ z.1 := by
          gcongr
  have hup_abs := hQ1 z hlt1
  have hCm : C * max |z.1| |z.2| < c0 := by
    have : 2 * C * max |z.1| |z.2| < c0 := (lt_div_iff₀' (by positivity)).mp hlt2
    linarith [hpos]
  have hup : (θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z < c0 * (z.1 ^ 2 + z.2 ^ 2) := by
    calc (θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z ≤
          |(θ.alpha + 1) ^ 2 * z.1 * z.2 * Q1Eval θ z| := le_abs_self _
      _ ≤ C * (max |z.1| |z.2| * (z.1 ^ 2 + z.2 ^ 2)) := hup_abs
      _ = (C * max |z.1| |z.2|) * (z.1 ^ 2 + z.2 ^ 2) := by ring
      _ < c0 * (z.1 ^ 2 + z.2 ^ 2) := mul_lt_mul_of_pos_right hCm hsq_pos
  rw [QEval_eq_GNS]
  linarith

/-- The contact locus `contactCurveQuad θ s₁ s₂` is compact for every admissible `θ` and every
open quadrant `(s₁, s₂)`. -/
theorem isCompact_contactCurveQuad {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsCompact (contactCurveQuad θ s₁ s₂) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_QEval_eq_zero hθ
  obtain ⟨δ, hδ, hδ_neg⟩ := exists_nhds_origin_QEval_neg hθ
  have hclosed : IsClosed (contactCurveQuad θ s₁ s₂) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu htend
    have hQ_cont : Continuous (QEval θ) := by
      rw [funext (QEval_def θ)]
      induction QPoly θ using MvPolynomial.induction_on with
      | C c => simp only [eval_C]; exact continuous_const
      | add p q hp hq => simp only [map_add]; exact hp.add hq
      | mul_X p i hp =>
        simp only [map_mul, eval_X]
        fin_cases i
        · exact hp.mul continuous_fst
        · exact hp.mul continuous_snd
    have hQz : QEval θ z = 0 :=
      isClosed_singleton.mem_of_tendsto (hQ_cont.continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun n ↦ (hu n).2)
    have hcl1 : z.1 ∈ closure (quadrantInterval s₁) :=
      mem_closure_of_tendsto (continuous_fst.continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun n ↦ (hu n).1.1)
    have hcl2 : z.2 ∈ closure (quadrantInterval s₂) :=
      mem_closure_of_tendsto (continuous_snd.continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun n ↦ (hu n).1.2)
    have hsign1 : (s₁ = true → 0 ≤ z.1) ∧ (s₁ = false → z.1 ≤ 0) := by
      cases s₁
      · change z.1 ∈ closure (Set.Iio 0) at hcl1; rw [closure_Iio, Set.mem_Iic] at hcl1
        exact ⟨by simp, fun _ ↦ hcl1⟩
      · change z.1 ∈ closure (Set.Ioi 0) at hcl1; rw [closure_Ioi, Set.mem_Ici] at hcl1
        exact ⟨fun _ ↦ hcl1, by simp⟩
    have hsign2 : (s₂ = true → 0 ≤ z.2) ∧ (s₂ = false → z.2 ≤ 0) := by
      cases s₂
      · change z.2 ∈ closure (Set.Iio 0) at hcl2; rw [closure_Iio, Set.mem_Iic] at hcl2
        exact ⟨by simp, fun _ ↦ hcl2⟩
      · change z.2 ∈ closure (Set.Ioi 0) at hcl2; rw [closure_Ioi, Set.mem_Ici] at hcl2
        exact ⟨fun _ ↦ hcl2, by simp⟩
    have hne0 : z ≠ (0, 0) := by
      rintro rfl
      have hball : Metric.ball ((0 : ℝ), (0 : ℝ)) δ ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
        Metric.ball_mem_nhds _ hδ
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually hball)
      have hmem := hN N le_rfl
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
        at hmem
      have hpos : 0 < max |(u N).1| |(u N).2| := by
        have hf0 := fst_ne_zero_of_mem_quadrant (hu N).1
        exact lt_max_of_lt_left (abs_pos.mpr hf0)
      linarith [hδ_neg (u N) hpos hmem, (hu N).2]
    have hne_axis : z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · linarith [QEval_neg_on_axes hθ (Or.inl h1) hne0]
      · linarith [QEval_neg_on_axes hθ (Or.inr h2) hne0]
    refine ⟨⟨?_, ?_⟩, hQz⟩
    · cases s₁
      · simp only [mem_quadrantInterval_false]; exact lt_of_le_of_ne (hsign1.2 rfl) hne_axis.1
      · simp only [mem_quadrantInterval_true]; exact lt_of_le_of_ne (hsign1.1 rfl) hne_axis.1.symm
    · cases s₂
      · simp only [mem_quadrantInterval_false]; exact lt_of_le_of_ne (hsign2.2 rfl) hne_axis.2
      · simp only [mem_quadrantInterval_true]; exact lt_of_le_of_ne (hsign2.1 rfl) hne_axis.2.symm
  refine IsCompact.of_isClosed_subset (isCompact_closedBall ((0 : ℝ), (0 : ℝ)) M) hclosed ?_
  intro z hz
  rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact hM z hz.2

/-- The saddle oval `saddleOval θ s₁ s₂` is compact for every admissible `θ` and every open
quadrant `(s₁, s₂)`. -/
theorem isCompact_saddleOval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsCompact (saddleOval θ s₁ s₂) := by
  let K := contactCurveQuad θ s₁ s₂
  have hpK : (saddleF θ s₁, saddleG θ s₂) ∈ K := saddlePt_mem_contactCurveQuad hθ s₁ s₂
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_contactCurveQuad hθ s₁ s₂)
  rw [saddleOval_def, connectedComponentIn_eq_image hpK]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-! ### 2. Hamiltonian vector field, global trajectories, and periodicity -/

/-- The polynomial Hamiltonian vector field `V(f, g) = (-∂_g Q(f, g), ∂_f Q(f, g))` tangent to
`{Q = 0}`. -/
noncomputable def hamVecField (θ : ChargeParams ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-MvPolynomial.eval ![z.1, z.2] (pderiv 1 (QPoly θ)),
   MvPolynomial.eval ![z.1, z.2] (pderiv 0 (QPoly θ)))

theorem hamVecField_def (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    hamVecField θ z =
      (-MvPolynomial.eval ![z.1, z.2] (pderiv 1 (QPoly θ)),
       MvPolynomial.eval ![z.1, z.2] (pderiv 0 (QPoly θ))) := by
  unfold hamVecField; rfl

private theorem contDiff_eval_mvPoly2 (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    fin_cases i
    · exact hp.mul contDiff_fst
    · exact hp.mul contDiff_snd

private theorem analyticAt_eval_mvPoly2 (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ ↦ MvPolynomial.eval ![w.1, w.2] P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    fin_cases i
    · exact hp.mul analyticAt_fst
    · exact hp.mul analyticAt_snd

/-- `hamVecField θ` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_hamVecField (θ : ChargeParams ℝ) :
    ContDiff ℝ ⊤ (hamVecField θ) :=
  (contDiff_eval_mvPoly2 (pderiv 1 (QPoly θ))).neg.prodMk
    (contDiff_eval_mvPoly2 (pderiv 0 (QPoly θ)))

/-- Derivative of a bivariate polynomial along a differentiable curve `γ : ℝ → ℝ × ℝ`. -/
theorem hasDerivAt_eval_mvPoly2 (P : MvPolynomial (Fin 2) ℝ) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    {v : ℝ × ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![(γ s).1, (γ s).2] P)
      (MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 0 P) * v.1 +
       MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 1 P) * v.2) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C, pderiv_C]
    convert hasDerivAt_const t c using 1
    simp
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    ring
  | mul_X p i hp =>
    fin_cases i
    · have hp0 : pderiv (0 : Fin 2) (X ⟨0, by decide⟩ : MvPolynomial (Fin 2) ℝ) = 1 := by
        rw [pderiv_X]; simp
      have hp1 : pderiv (1 : Fin 2) (X ⟨0, by decide⟩ : MvPolynomial (Fin 2) ℝ) = 0 := by
        rw [pderiv_X]; simp
      have hp' : HasDerivAt (fun s ↦ MvPolynomial.eval ![(γ s).1, (γ s).2] p * (γ s).1)
          ((MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 0 p) * v.1 +
            MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 1 p) * v.2) * (γ t).1 +
           MvPolynomial.eval ![(γ t).1, (γ t).2] p * v.1) t :=
        hp.mul ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ)
      have hv0 : ∀ w : ℝ × ℝ, ![(w.1), (w.2)] ⟨0, by decide⟩ = w.1 := fun _ ↦ rfl
      simp only [map_mul, eval_X, pderiv_mul, hp0, hp1, eval_add, map_one, map_zero, hv0]
      convert hp' using 1
      ring
    · have hp0 : pderiv (0 : Fin 2) (X ⟨1, by decide⟩ : MvPolynomial (Fin 2) ℝ) = 0 := by
        rw [pderiv_X]; simp
      have hp1 : pderiv (1 : Fin 2) (X ⟨1, by decide⟩ : MvPolynomial (Fin 2) ℝ) = 1 := by
        rw [pderiv_X]; simp
      have hp' : HasDerivAt (fun s ↦ MvPolynomial.eval ![(γ s).1, (γ s).2] p * (γ s).2)
          ((MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 0 p) * v.1 +
            MvPolynomial.eval ![(γ t).1, (γ t).2] (pderiv 1 p) * v.2) * (γ t).2 +
           MvPolynomial.eval ![(γ t).1, (γ t).2] p * v.2) t :=
        hp.mul ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ)
      have hv1 : ∀ w : ℝ × ℝ, ![(w.1), (w.2)] ⟨1, by decide⟩ = w.2 := fun _ ↦ rfl
      simp only [map_mul, eval_X, pderiv_mul, hp0, hp1, eval_add, map_one, map_zero, hv1]
      convert hp' using 1
      ring

/-- Along any integral curve `γ` of `hamVecField θ`, `QEval θ (γ t)` has zero derivative and is
therefore constant. -/
theorem hasDerivAt_QEval_hamVecField (θ : ChargeParams ℝ) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (hamVecField θ (γ t)) t) :
    HasDerivAt (fun s ↦ QEval θ (γ s)) 0 t := by
  have hd := hasDerivAt_eval_mvPoly2 (QPoly θ) hγ
  simp only [hamVecField_def] at hd
  convert hd using 1
  · ext s; exact QEval_def θ (γ s)
  · ring

private theorem hamVecField_zero (θ : ChargeParams ℝ) :
    hamVecField θ (0, 0) = (0, 0) := by
  rw [hamVecField_def, pderiv_zero_QPoly, pderiv_one_QPoly]
  simp [xi1Poly_def, xi2Poly_def, xi3Poly_def, Q1Poly_def]

private theorem exists_ball_lipschitz_hamVecField {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    ∃ M > 0, ∃ L K_lip : ℝ≥0,
      (∀ s₁ s₂ : Bool, contactCurveQuad θ s₁ s₂ ⊆ Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 1)) ∧
      (∀ x ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 2), ‖hamVecField θ x‖ ≤ L) ∧
      LipschitzOnWith K_lip (hamVecField θ) (Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 2)) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_of_QEval_eq_zero hθ
  let B := Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 2)
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hB_cvx : Convex ℝ B := convex_closedBall _ _
  obtain ⟨C_norm, hC_norm⟩ :=
    hB_comp.exists_bound_of_continuousOn (contDiff_hamVecField θ).continuous.continuousOn
  obtain ⟨C_der, hC_der⟩ :=
    hB_comp.exists_bound_of_continuousOn
      ((contDiff_hamVecField θ).continuous_fderiv (by simp)).continuousOn
  let L : ℝ≥0 := ⟨max C_norm 0, le_max_right _ _⟩
  let K_lip : ℝ≥0 := ⟨max C_der 0, le_max_right _ _⟩
  have hlip_B : LipschitzOnWith K_lip (hamVecField θ) B := by
    refine hB_cvx.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (contDiff_hamVecField θ).differentiable (by simp) x) (fun x hx ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC_der x hx).trans (le_max_left _ _)
  have hsub : ∀ s₁ s₂ : Bool, contactCurveQuad θ s₁ s₂ ⊆
      Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 1) := by
    intro s₁ s₂ z hz
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hM z hz.2]
  exact ⟨M, hM_pos, L, K_lip, hsub, fun x hx ↦ (hC_norm x hx).trans (le_max_left _ _), hlip_B⟩

private theorem stay_in_closedBall_of_ode {θ : ChargeParams ℝ} {B : Set (ℝ × ℝ)} {L : ℝ≥0}
    (hnorm : ∀ x ∈ B, ‖hamVecField θ x‖ ≤ L) {z : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (hLε : (L : ℝ) * ε ≤ 1 / 2) (hball_sub : Metric.closedBall z 1 ⊆ B)
    {α : ℝ → ℝ × ℝ} (hα0 : α 0 = z)
    (hαd : ∀ t ∈ Set.Icc (-ε) ε, HasDerivWithinAt α (hamVecField θ (α t)) (Set.Icc (-ε) ε) t) :
    ∀ t ∈ Set.Icc (-ε) ε, α t ∈ Metric.closedBall z 1 := by
  by_contra hex
  push Not at hex
  let S := {t ∈ Set.Icc (-ε) ε | 1 ≤ dist (α t) z}
  have hcont : ContinuousOn α (Set.Icc (-ε) ε) := HasDerivWithinAt.continuousOn hαd
  have hS_closed : IsClosed S :=
    ContinuousOn.preimage_isClosed_of_isClosed
      ((continuous_id.dist continuous_const).comp_continuousOn hcont) isClosed_Icc isClosed_Ici
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht, hnot⟩ := hex
    rw [Metric.mem_closedBall, not_le] at hnot
    exact ⟨t, ht, hnot.le⟩
  obtain ⟨tstar, htstar_mem, htstar_min⟩ :=
    hS_comp.exists_isMinOn hS_ne continuous_abs.continuousOn
  have htstar_ne0 : tstar ≠ 0 := by
    rintro rfl
    have h1 := htstar_mem.2
    rw [hα0, dist_self] at h1
    linarith
  have hseg : ∀ u ∈ Set.uIcc 0 tstar, α u ∈ Metric.closedBall z 1 := by
    intro u hu
    by_cases hne : u = tstar
    · subst hne
      by_contra hnot
      rw [Metric.mem_closedBall, not_le] at hnot
      have hmid : ∃ v ∈ Set.uIoo 0 u, dist (α v) z = 1 := by
        have h0lt : dist (α 0) z < 1 := by rw [hα0, dist_self]; exact zero_lt_one
        have huIcc_sub : Set.uIcc 0 u ⊆ Set.Icc (-ε) ε :=
          uIcc_subset_Icc ⟨by linarith, by linarith⟩ htstar_mem.1
        have hdist_cont : ContinuousOn (fun v ↦ dist (α v) z) (Set.uIcc 0 u) :=
          (continuous_id.dist continuous_const).comp_continuousOn (hcont.mono huIcc_sub)
        have hivt := intermediate_value_uIcc hdist_cont
        have h1mem : (1 : ℝ) ∈ Set.uIcc (dist (α 0) z) (dist (α u) z) := by
          rw [uIcc_of_le (by linarith)]
          exact ⟨by linarith, hnot.le⟩
        obtain ⟨v, hv_mem, hv_eq⟩ := hivt h1mem
        have hv_ne0 : v ≠ 0 := by rintro rfl; dsimp at hv_eq; rw [hα0, dist_self] at hv_eq; linarith
        have hv_neu : v ≠ u := by rintro rfl; dsimp at hv_eq; linarith
        rw [Set.mem_uIcc] at hv_mem
        have hv_uIoo : v ∈ Set.uIoo 0 u := by
          rcases lt_or_gt_of_ne htstar_ne0 with hlt0 | hgt0
          · rw [Set.uIoo, min_eq_right hlt0.le, max_eq_left hlt0.le]
            rcases hv_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · linarith
            · exact ⟨lt_of_le_of_ne h1 hv_neu.symm, lt_of_le_of_ne h2 hv_ne0⟩
          · rw [Set.uIoo, min_eq_left hgt0.le, max_eq_right hgt0.le]
            rcases hv_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_le_of_ne h1 hv_ne0.symm, lt_of_le_of_ne h2 hv_neu⟩
            · linarith
        exact ⟨v, hv_uIoo, hv_eq⟩
      obtain ⟨v, hv_uIoo, hv_eq⟩ := hmid
      have hv_Icc : v ∈ Set.Icc (-ε) ε :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ htstar_mem.1 (Ioo_subset_Icc_self hv_uIoo)
      have hvS : v ∈ S := ⟨hv_Icc, hv_eq.ge⟩
      have habs_lt : |v| < |u| := by
        rcases lt_or_gt_of_ne htstar_ne0 with hlt0 | hgt0
        · rw [Set.uIoo, min_eq_right hlt0.le, max_eq_left hlt0.le] at hv_uIoo
          rw [abs_of_neg hv_uIoo.2, abs_of_neg hlt0]; linarith [hv_uIoo.1]
        · rw [Set.uIoo, min_eq_left hgt0.le, max_eq_right hgt0.le] at hv_uIoo
          rw [abs_of_pos hv_uIoo.1, abs_of_pos hgt0]; exact hv_uIoo.2
      exact absurd (htstar_min hvS) (not_le.mpr habs_lt)
    · by_contra hnot
      rw [Metric.mem_closedBall, not_le] at hnot
      have hu_Icc : u ∈ Set.Icc (-ε) ε :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ htstar_mem.1 hu
      have huS : u ∈ S := ⟨hu_Icc, hnot.le⟩
      have habs_lt : |u| < |tstar| := by
        rw [Set.mem_uIcc] at hu
        rcases lt_or_gt_of_ne htstar_ne0 with hlt0 | hgt0
        · rcases hu with ⟨h1, _⟩ | ⟨h1, h2⟩
          · linarith
          · have hgt_t : tstar < u := lt_of_le_of_ne h1 (Ne.symm hne)
            rw [abs_of_nonpos h2, abs_of_neg hlt0]; linarith
        · rcases hu with ⟨h1, h2⟩ | ⟨_, h2⟩
          · have hlt_t : u < tstar := lt_of_le_of_ne h2 hne
            rw [abs_of_nonneg h1, abs_of_pos hgt0]; exact hlt_t
          · linarith
      exact absurd (htstar_min huS) (not_le.mpr habs_lt)
  have huIcc_sub : Set.uIcc 0 tstar ⊆ Set.Icc (-ε) ε :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ htstar_mem.1
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hαd u (huIcc_sub hu)).mono huIcc_sub)
    (fun u hu ↦ hnorm (α u) (hball_sub (hseg u hu)))
    (convex_uIcc 0 tstar) (left_mem_uIcc) (right_mem_uIcc)
  rw [hα0, sub_zero, Real.norm_eq_abs] at hmv
  have htstar_abs : |tstar| ≤ ε := abs_le.mpr htstar_mem.1
  have hdist_le : dist (α tstar) z ≤ 1 / 2 := by
    rw [dist_eq_norm]
    exact hmv.trans ((mul_le_mul_of_nonneg_left htstar_abs L.2).trans hLε)
  linarith [htstar_mem.2]

private theorem local_ham_flow_step {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    ∃ ε > 0, ∃ M > 0, ∃ L K_lip : ℝ≥0,
      (∀ z ∈ contactCurveQuad θ s₁ s₂, z ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 2)) ∧
      (∀ x ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 2), ‖hamVecField θ x‖ ≤ L) ∧
      LipschitzOnWith K_lip (hamVecField θ) (Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 2)) ∧
      ∀ z ∈ contactCurveQuad θ s₁ s₂, ∃ α : ℝ → ℝ × ℝ, α 0 = z ∧
        (∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt α (hamVecField θ (α t)) t) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, α t ∈ contactCurveQuad θ s₁ s₂) := by
  obtain ⟨M, hM_pos, L, K_lip, hsub, hnorm, hlip⟩ := exists_ball_lipschitz_hamVecField hθ
  let B := Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 2)
  let ε : ℝ := 1 / (2 * ((L : ℝ) + 1))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hLε : (L : ℝ) * ε ≤ 1 / 2 := by
    dsimp [ε]
    have h1 : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
    have hpos1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) = (L : ℝ) / ((L : ℝ) + 1) * (1 / 2) := by
          field_simp
      _ ≤ 1 * (1 / 2) := by
          gcongr
          exact (div_le_one hpos1).mpr h1
      _ = 1 / 2 := one_mul _
  have hsubB : ∀ z ∈ contactCurveQuad θ s₁ s₂, z ∈ B := by
    intro z hz
    have hz1 := hsub s₁ s₂ hz
    rw [Metric.mem_closedBall] at hz1 ⊢
    linarith
  refine ⟨ε, hε_pos, M, hM_pos, L, K_lip, hsubB, hnorm, hlip, fun z hz ↦ ?_⟩
  have hball_sub : Metric.closedBall z 1 ⊆ B := by
    intro w hw
    have hz1 := hsub s₁ s₂ hz
    rw [Metric.mem_closedBall] at hz1 hw ⊢
    exact (dist_triangle w z (0, 0)).trans (by linarith)
  have hpl : IsPicardLindelof (fun _ ↦ hamVecField θ) (tmin := -ε) (tmax := ε)
      ⟨0, by linarith, by linarith⟩ z 1 0 L K_lip :=
    { lipschitzOnWith := fun _ _ ↦ hlip.mono hball_sub
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ x hx ↦ hnorm x (hball_sub hx)
      mul_max_le := by
        simp only [sub_zero, sub_neg_eq_add, NNReal.coe_one, NNReal.coe_zero, zero_add, max_self]
        linarith }
  obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα_Ioo : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt α (hamVecField θ (α t)) t :=
    fun t ht ↦ (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hα_B : ∀ t ∈ Set.Icc (-ε) ε, α t ∈ B := fun t ht ↦
    hball_sub (stay_in_closedBall_of_ode hnorm hε_pos hLε hball_sub hα0 hαd t ht)
  have hQ_const : ∀ t ∈ Set.Ioo (-ε) ε, QEval θ (α t) = 0 := by
    intro t ht
    have hQ_cont : Continuous (QEval θ) := by
      rw [funext (QEval_def θ)]
      exact (contDiff_eval_mvPoly2 (QPoly θ)).continuous
    have hcontQ : ContinuousOn (fun v ↦ QEval θ (α v)) (Set.Icc (-ε) ε) :=
      hQ_cont.comp_continuousOn (HasDerivWithinAt.continuousOn hαd)
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun v ↦ QEval θ (α v))
        (fun _ ↦ 0) hlt (hcontQ.mono (Set.Icc_subset_Icc ht.1.le (by linarith)))
        (fun u hu ↦ hasDerivAt_QEval_hamVecField θ
          (hα_Ioo u ⟨ht.1.trans hu.1, hu.2.trans hε_pos⟩))
      have hdiff : QEval θ (α 0) - QEval θ (α t) = 0 := by
        have := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hslope.symm
        linarith
      rw [hα0, hz.2] at hdiff
      linarith
    · rw [hα0, hz.2]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun v ↦ QEval θ (α v))
        (fun _ ↦ 0) hgt (hcontQ.mono (Set.Icc_subset_Icc (by linarith) ht.2.le))
        (fun u hu ↦ hasDerivAt_QEval_hamVecField θ
          (hα_Ioo u ⟨(by linarith : -ε < 0).trans hu.1, hu.2.trans ht.2⟩))
      have hdiff : QEval θ (α t) - QEval θ (α 0) = 0 := by
        have := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hgt))).mp hslope.symm
        linarith
      rw [hα0, hz.2] at hdiff
      linarith
  have h0_mem_B : ((0 : ℝ), (0 : ℝ)) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; linarith
  have hno_axis : ∀ t ∈ Set.Ioo (-ε) ε, (α t).1 ≠ 0 ∧ (α t).2 ≠ 0 := by
    intro t ht
    have hQt := hQ_const t ht
    have hzero_sol : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ)))
        (hamVecField θ (0, 0)) s := fun s ↦ by
      rw [hamVecField_zero]; exact hasDerivAt_const s (0, 0)
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · by_cases h0 : α t = (0, 0)
      · have hun := ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ hamVecField θ)
          (s := fun _ ↦ B) (K := K_lip) (fun _ _ ↦ hlip) ht
          (fun u hu ↦ ⟨hα_Ioo u hu, hα_B u (Ioo_subset_Icc_self hu)⟩)
          (fun u _ ↦ ⟨hzero_sol u, h0_mem_B⟩) h0
        have h0eq : α 0 = (0, 0) := hun ⟨by linarith, hε_pos⟩
        rw [hα0] at h0eq
        exact fst_ne_zero_of_mem_quadrant hz.1 (by simp [h0eq])
      · linarith [QEval_neg_on_axes hθ (Or.inl h1) h0]
    · by_cases h0 : α t = (0, 0)
      · have hun := ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ hamVecField θ)
          (s := fun _ ↦ B) (K := K_lip) (fun _ _ ↦ hlip) ht
          (fun u hu ↦ ⟨hα_Ioo u hu, hα_B u (Ioo_subset_Icc_self hu)⟩)
          (fun u _ ↦ ⟨hzero_sol u, h0_mem_B⟩) h0
        have h0eq : α 0 = (0, 0) := hun ⟨by linarith, hε_pos⟩
        rw [hα0] at h0eq
        exact fst_ne_zero_of_mem_quadrant hz.1 (by simp [h0eq])
      · linarith [QEval_neg_on_axes hθ (Or.inr h2) h0]
  have hcont_Ioo : ContinuousOn α (Set.Ioo (-ε) ε) :=
    fun t ht ↦ (hα_Ioo t ht).continuousAt.continuousWithinAt
  have hquad : ∀ t ∈ Set.Ioo (-ε) ε, α t ∈ quadrant s₁ s₂ := by
    intro t ht
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
    have huIcc : Set.uIcc 0 t ⊆ Set.Ioo (-ε) ε :=
      (convex_Ioo (-ε) ε).ordConnected.uIcc_subset h0mem ht
    refine ⟨?_, ?_⟩
    · cases s₁
      · simp only [mem_quadrantInterval_false]
        by_contra hge
        push Not at hge
        have h0lt : (α 0).1 < 0 := by rw [hα0]; exact mem_quadrantInterval_false.mp hz.1.1
        have hivt := intermediate_value_uIcc
          (continuous_fst.comp_continuousOn (hcont_Ioo.mono huIcc))
        have h0in : (0 : ℝ) ∈ Set.uIcc (α 0).1 (α t).1 := by
          rw [uIcc_of_le (by linarith)]; exact ⟨h0lt.le, hge⟩
        obtain ⟨u, hu_mem, hu_eq⟩ := hivt h0in
        exact (hno_axis u (huIcc hu_mem)).1 hu_eq
      · simp only [mem_quadrantInterval_true]
        by_contra hle
        push Not at hle
        have h0gt : 0 < (α 0).1 := by rw [hα0]; exact mem_quadrantInterval_true.mp hz.1.1
        have hivt := intermediate_value_uIcc
          (continuous_fst.comp_continuousOn (hcont_Ioo.mono huIcc))
        have h0in : (0 : ℝ) ∈ Set.uIcc (α 0).1 (α t).1 := by
          rw [uIcc_of_ge (by linarith)]; exact ⟨hle, h0gt.le⟩
        obtain ⟨u, hu_mem, hu_eq⟩ := hivt h0in
        exact (hno_axis u (huIcc hu_mem)).1 hu_eq
    · cases s₂
      · simp only [mem_quadrantInterval_false]
        by_contra hge
        push Not at hge
        have h0lt : (α 0).2 < 0 := by rw [hα0]; exact mem_quadrantInterval_false.mp hz.1.2
        have hivt := intermediate_value_uIcc
          (continuous_snd.comp_continuousOn (hcont_Ioo.mono huIcc))
        have h0in : (0 : ℝ) ∈ Set.uIcc (α 0).2 (α t).2 := by
          rw [uIcc_of_le (by linarith)]; exact ⟨h0lt.le, hge⟩
        obtain ⟨u, hu_mem, hu_eq⟩ := hivt h0in
        exact (hno_axis u (huIcc hu_mem)).2 hu_eq
      · simp only [mem_quadrantInterval_true]
        by_contra hle
        push Not at hle
        have h0gt : 0 < (α 0).2 := by rw [hα0]; exact mem_quadrantInterval_true.mp hz.1.2
        have hivt := intermediate_value_uIcc
          (continuous_snd.comp_continuousOn (hcont_Ioo.mono huIcc))
        have h0in : (0 : ℝ) ∈ Set.uIcc (α 0).2 (α t).2 := by
          rw [uIcc_of_ge (by linarith)]; exact ⟨hle, h0gt.le⟩
        obtain ⟨u, hu_mem, hu_eq⟩ := hivt h0in
        exact (hno_axis u (huIcc hu_mem)).2 hu_eq
  exact ⟨α, hα0, hα_Ioo, fun t ht ↦ ⟨hquad t ht, hQ_const t ht⟩⟩

/-- Global existence of Hamiltonian trajectories starting on `contactCurveQuad θ s₁ s₂`:
because `contactCurveQuad θ s₁ s₂` is compact and invariant under `hamVecField θ`, every
trajectory starting in `contactCurveQuad θ s₁ s₂` extends to all of `ℝ` and remains in
`contactCurveQuad θ s₁ s₂`. -/
theorem exists_global_ham_flow {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {s₁ s₂ : Bool}
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ contactCurveQuad θ s₁ s₂) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = z₀ ∧
      (∀ t : ℝ, HasDerivAt γ (hamVecField θ (γ t)) t) ∧
      (∀ t : ℝ, γ t ∈ contactCurveQuad θ s₁ s₂) ∧
      ∃ L : ℝ≥0, ∀ t : ℝ, ‖hamVecField θ (γ t)‖ ≤ L := by
  obtain ⟨ε, hε, M, _, L, K_lip, hsubB, hnormB, hlipB, hstep⟩ := local_ham_flow_step hθ s₁ s₂
  let B := Metric.closedBall ((0 : ℝ), (0 : ℝ)) (M + 2)
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hex_n : ∀ n : ℕ, ∃ γ_n : ℝ → ℝ × ℝ, γ_n 0 = z₀ ∧
      (∀ t ∈ Set.Ioo (-(n + 1 : ℝ) * δ) ((n + 1 : ℝ) * δ),
        HasDerivAt γ_n (hamVecField θ (γ_n t)) t) ∧
      (∀ t ∈ Set.Ioo (-(n + 1 : ℝ) * δ) ((n + 1 : ℝ) * δ),
        γ_n t ∈ contactCurveQuad θ s₁ s₂) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨α, hα0, hαd, hαK⟩ := hstep z₀ hz₀
      have hsub : Set.Ioo (-(0 + 1 : ℝ) * δ) ((0 + 1 : ℝ) * δ) ⊆ Set.Ioo (-ε) ε := by
        intro t ht; dsimp [δ] at ht; simp only [zero_add, one_mul] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨α, hα0, fun t ht ↦ hαd t (hsub ?_), fun t ht ↦ hαK t (hsub ?_)⟩ <;>
        simpa [Nat.cast_zero] using ht
    | succ n ih =>
      obtain ⟨γ_n, hγ0, hγd, hγK⟩ := ih
      let tR : ℝ := (n + 1 / 2 : ℝ) * δ
      let tL : ℝ := -(n + 1 / 2 : ℝ) * δ
      have htR_old : tR ∈ Set.Ioo (-(n + 1 : ℝ) * δ) ((n + 1 : ℝ) * δ) := by
        dsimp [tR]; constructor <;> nlinarith
      have htL_old : tL ∈ Set.Ioo (-(n + 1 : ℝ) * δ) ((n + 1 : ℝ) * δ) := by
        dsimp [tL]; constructor <;> nlinarith
      obtain ⟨αR, hαR0, hαRd, hαRK⟩ := hstep (γ_n tR) (hγK tR htR_old)
      obtain ⟨αL, hαL0, hαLd, hαLK⟩ := hstep (γ_n tL) (hγK tL htL_old)
      let γ' : ℝ → ℝ × ℝ := fun t ↦
        if t < tL then αL (t - tL) else if t ≤ tR then γ_n t else αR (t - tR)
      refine ⟨γ', ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have h0L : ¬ (0 : ℝ) < tL := by dsimp [tL]; nlinarith
        have h0R : (0 : ℝ) ≤ tR := by dsimp [tR]; nlinarith
        simp [γ', h0L, h0R, hγ0]
      · rcases lt_trichotomy t tL with hlt | rfl | hgtL
        · have hev : γ' =ᶠ[𝓝 t] fun s ↦ αL (s - tL) := by
            filter_upwards [eventually_lt_nhds hlt] with s hs
            simp [γ', hs]
          have hsub_t : t - tL ∈ Set.Ioo (-ε) ε := by
            have ht1 := ht.1; have ht2 := ht.2
            dsimp [tL, δ] at ht1 ht2 hlt ⊢; push_cast at ht1 ht2; constructor <;> nlinarith
          have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
          have hcomp := (hαLd (t - tL) hsub_t).scomp t (hid.sub_const tL)
          have hd : HasDerivAt (fun s ↦ αL (s - tL)) (hamVecField θ (αL (t - tL))) t := by
            simpa [Function.comp_def] using hcomp
          have hval : γ' t = αL (t - tL) := by simp [γ', hlt]
          rw [hval]; exact hd.congr_of_eventuallyEq hev
        · have hle_LR : tL ≤ tR := by dsimp [tL, tR]; nlinarith
          have hval : γ' tL = γ_n tL := by simp [γ', hle_LR]
          rw [hval, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := tL)]
          refine HasDerivWithinAt.union ?_ ?_
          · have heq_left : Set.EqOn γ' (fun s ↦ αL (s - tL)) (Set.Iic tL) := by
              intro s hs
              rcases lt_or_eq_of_le hs with hlt_s | rfl
              · simp [γ', hlt_s]
              · simp [γ', hle_LR, hαL0]
            have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
            have hid : HasDerivAt (fun s : ℝ ↦ s) 1 tL := hasDerivAt_id tL
            have hαLd0 : HasDerivAt αL (hamVecField θ (αL (tL - tL))) (tL - tL) := by
              rw [sub_self]; exact hαLd 0 h0_mem
            have hcomp :=
              HasDerivAt.scomp (g₁ := αL) (h := fun s ↦ s - tL) tL hαLd0 (hid.sub_const tL)
            have hdL : HasDerivAt (fun s ↦ αL (s - tL)) (hamVecField θ (γ_n tL)) tL := by
              simpa [Function.comp_def, hαL0] using hcomp
            exact hdL.hasDerivWithinAt.congr heq_left (heq_left le_rfl)
          · have hlt_LR : tL < tR := by dsimp [tL, tR]; nlinarith
            have hev_right : γ' =ᶠ[𝓝[Set.Ici tL] tL] γ_n := by
              filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hlt_LR), self_mem_nhdsWithin]
                with s hs_lt hs_ge
              simp [γ', not_lt.mpr hs_ge, hs_lt.le]
            exact (hγd tL htL_old).hasDerivWithinAt.congr_of_eventuallyEq hev_right hval
        · rcases lt_trichotomy t tR with hltR | rfl | hgtR
          · have hev : γ' =ᶠ[𝓝 t] γ_n := by
              filter_upwards [Ioo_mem_nhds hgtL hltR] with s hs
              simp [γ', not_lt.mpr hs.1.le, hs.2.le]
            have hval : γ' t = γ_n t := by simp [γ', not_lt.mpr hgtL.le, hltR.le]
            have ht_old : t ∈ Set.Ioo (-(n + 1 : ℝ) * δ) ((n + 1 : ℝ) * δ) := by
              dsimp [tL, tR] at hgtL hltR ⊢; constructor <;> nlinarith
            rw [hval]; exact (hγd t ht_old).congr_of_eventuallyEq hev
          · have hnotL : ¬ tR < tL := by dsimp [tL, tR]; nlinarith
            have hval : γ' tR = γ_n tR := by simp [γ', hnotL]
            rw [hval, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := tR)]
            refine HasDerivWithinAt.union ?_ ?_
            · have hlt_LR : tL < tR := by dsimp [tL, tR]; nlinarith
              have hev_left : γ' =ᶠ[𝓝[Set.Iic tR] tR] γ_n := by
                filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hlt_LR), self_mem_nhdsWithin]
                  with s hs_gt hs_le
                have hs_le' : s ≤ tR := Set.mem_Iic.mp hs_le
                simp [γ', not_lt.mpr hs_gt.le, hs_le']
              exact (hγd tR htR_old).hasDerivWithinAt.congr_of_eventuallyEq hev_left hval
            · have heq_right : Set.EqOn γ' (fun s ↦ αR (s - tR)) (Set.Ici tR) := by
                intro s hs
                have hs_ge : tR ≤ s := Set.mem_Ici.mp hs
                have hs_notL : ¬ s < tL := by dsimp [tL, tR] at hs_ge ⊢; nlinarith
                rcases lt_or_eq_of_le hs_ge with hgt_s | rfl
                · simp [γ', hs_notL, not_le.mpr hgt_s]
                · simp [γ', hnotL, hαR0]
              have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
              have hid : HasDerivAt (fun s : ℝ ↦ s) 1 tR := hasDerivAt_id tR
              have hαRd0 : HasDerivAt αR (hamVecField θ (αR (tR - tR))) (tR - tR) := by
                rw [sub_self]; exact hαRd 0 h0_mem
              have hcomp :=
                HasDerivAt.scomp (g₁ := αR) (h := fun s ↦ s - tR) tR hαRd0 (hid.sub_const tR)
              have hdR : HasDerivAt (fun s ↦ αR (s - tR)) (hamVecField θ (γ_n tR)) tR := by
                simpa [Function.comp_def, hαR0] using hcomp
              exact hdR.hasDerivWithinAt.congr heq_right (heq_right le_rfl)
          · have hev : γ' =ᶠ[𝓝 t] fun s ↦ αR (s - tR) := by
              filter_upwards [eventually_gt_nhds hgtR] with s hs
              have hnotL : ¬ s < tL := by dsimp [tL, tR] at hs ⊢; nlinarith
              simp [γ', hnotL, not_le.mpr hs]
            have hsub_t : t - tR ∈ Set.Ioo (-ε) ε := by
              have ht1 := ht.1; have ht2 := ht.2
              dsimp [tR, δ] at ht1 ht2 hgtR ⊢; push_cast at ht1 ht2; constructor <;> nlinarith
            have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
            have hcomp := (hαRd (t - tR) hsub_t).scomp t (hid.sub_const tR)
            have hd : HasDerivAt (fun s ↦ αR (s - tR)) (hamVecField θ (αR (t - tR))) t := by
              simpa [Function.comp_def] using hcomp
            have hnotL : ¬ t < tL := by dsimp [tL, tR] at hgtR ⊢; nlinarith
            have hval : γ' t = αR (t - tR) := by simp [γ', hnotL, not_le.mpr hgtR]
            rw [hval]; exact hd.congr_of_eventuallyEq hev
      · dsimp [γ']
        split_ifs with h1 h2
        · apply hαLK
          have ht1 := ht.1; have ht2 := ht.2
          dsimp [tL, δ] at ht1 ht2 h1 ⊢; push_cast at ht1 ht2; constructor <;> nlinarith
        · push Not at h1
          rcases eq_or_lt_of_le h1 with rfl | hgt1
          · exact hγK tL htL_old
          · rcases eq_or_lt_of_le h2 with rfl | hlt2
            · exact hγK tR htR_old
            · have ht_old : t ∈ Set.Ioo (-(n + 1 : ℝ) * δ) ((n + 1 : ℝ) * δ) := by
                dsimp [tL, tR] at hgt1 hlt2 ⊢; constructor <;> nlinarith
              exact hγK t ht_old
        · apply hαRK
          have ht1 := ht.1; have ht2 := ht.2
          dsimp [tR, δ] at ht1 ht2 h2 ⊢; push_cast at ht1 ht2; constructor <;> nlinarith
  choose γ_seq hγ0_seq hγd_seq hγK_seq using hex_n
  have hcompat : ∀ (m n : ℕ), m ≤ n → ∀ t ∈ Set.Ioo (-(m + 1 : ℝ) * δ) ((m + 1 : ℝ) * δ),
      γ_seq m t = γ_seq n t := by
    intro m n hmn
    have hun := ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ hamVecField θ)
      (s := fun _ ↦ B) (K := K_lip) (fun _ _ ↦ hlipB)
      (t₀ := 0) ⟨by nlinarith, by nlinarith⟩
      (fun u hu ↦ ⟨hγd_seq m u hu, hsubB _ (hγK_seq m u hu)⟩)
      (fun u hu ↦ ⟨hγd_seq n u ⟨by
          have : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
          nlinarith [hu.1],
        by
          have : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
          nlinarith [hu.2]⟩,
        hsubB _ (hγK_seq n u ⟨by
          have : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
          nlinarith [hu.1],
        by
          have : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
          nlinarith [hu.2]⟩)⟩)
      (by rw [hγ0_seq m, hγ0_seq n])
    exact fun t ht ↦ hun ht
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil (|t| / δ) + 1
  have hidx_mem : ∀ t : ℝ, t ∈ Set.Ioo (-(idx t + 1 : ℝ) * δ) ((idx t + 1 : ℝ) * δ) := by
    intro t
    have hceil : |t| / δ ≤ Nat.ceil (|t| / δ) := Nat.le_ceil _
    have habs : |t| ≤ (Nat.ceil (|t| / δ) : ℝ) * δ := (div_le_iff₀ hδ).mp hceil
    have hlt : |t| < ((idx t + 1 : ℝ)) * δ := by
      dsimp [idx]; push_cast; nlinarith
    exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2⟩
  let γ : ℝ → ℝ × ℝ := fun t ↦ γ_seq (idx t) t
  refine ⟨γ, ?_, fun t ↦ ?_, fun t ↦ hγK_seq (idx t) t (hidx_mem t), L,
    fun t ↦ hnormB _ (hsubB _ (hγK_seq (idx t) t (hidx_mem t)))⟩
  · dsimp [γ]; exact hγ0_seq (idx 0)
  · let N := idx t + 1
    have hN_nhds : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo (-(N + 1 : ℝ) * δ) ((N + 1 : ℝ) * δ) := by
      refine Ioo_mem_nhds ?_ ?_
      · have h1 := (hidx_mem t).1; dsimp [N]; push_cast; nlinarith
      · have h2 := (hidx_mem t).2; dsimp [N]; push_cast; nlinarith
    have hev : γ =ᶠ[𝓝 t] γ_seq N := by
      filter_upwards [hN_nhds] with s hs
      dsimp [γ]
      rcases le_total (idx s) N with hle | hge
      · exact hcompat (idx s) N hle s (hidx_mem s)
      · exact (hcompat N (idx s) hge s hs).symm
    have ht_N : t ∈ Set.Ioo (-(N + 1 : ℝ) * δ) ((N + 1 : ℝ) * δ) := by
      have h1 := (hidx_mem t).1; have h2 := (hidx_mem t).2
      dsimp [N]; push_cast; constructor <;> nlinarith
    rw [show γ t = γ_seq N t from hcompat (idx t) N (Nat.le_succ _) t (hidx_mem t)]
    exact (hγd_seq N t ht_N).congr_of_eventuallyEq hev

end Papers.arxiv_2607_28785

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2609_21438.TwoSiteFunctional

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt

/-!
# Two-Site Critical-Point Classification, Analytic Hessians, and Anisotropic Boundary Behavior

This module completes the formalization of Appendix Subsection 7.3 of J. Fransson and A. P. Sowa
(re-exporting `CoprimeVeronese` and `TwoSiteFunctional` via `public import`): uniqueness of the
Case-$+$ interior critical point, exact Case-$-$ saddle points via the sum-and-difference system,
analytic $2 \times 2$ Hessians of $F_\pm$ with strict definiteness/indefiniteness proofs, the
complete seven-row critical-point classification table on $S^5$, and anisotropic boundary behavior
at $(e^{i\theta_0}/\sqrt{2}, 0, e^{i\theta_2}/\sqrt{2})$.

## Main declarations

- `isFPlusCP_unique`, `isFMinusCP_sum_diff`, `isFMinusCP_solutions`: exact interior critical points
  of $F_+$ and $F_-$.
- `isFPlusCP_iff_deriv_eq_zero`, `isFMinusCP_iff_deriv_eq_zero`, `hessian2D`,
  `hessian2D_FPlus_at_max`, `hessian2D_FPlus_at_max_properties`, `hessian2D_FMinus_at_saddle`,
  `hessian2D_FMinus_at_saddle_properties`: first-order partial derivative characterizations and
  analytic $2 \times 2$ Hessians confirming strict local maximum for $F_+$ and strict saddles for
  $F_-$.
- `isTwoSiteCP_classification_iff`: exact seven-row classification of all critical points on $S^5$.
- `strictAntiOn_FPlus_diag`, `strictMonoOn_FMinus_diag`, `twoSiteF_on_threeSphere_le_and_eq_iff`:
  anisotropic monotonicity along the diagonal $r_0 = r_2 = r$ and the coprime 3-sphere maximum.

## Source correspondence

Formalizes Appendix Subsection 7.3 (second part) of J. Fransson and A. P. Sowa,
*Entanglement-Inducing Quantum Markov Processes*, `arXiv:2609.21438v1` (`\label{array_4}`,
Figure `\label{Fig_FpFm}`).

## Formalization Notes

See `Papers/arxiv_2609_21438/TwoSiteFunctional.lean` for Erratum 8. None in the critical-point
classification, Hessians, or anisotropic boundary analysis.
-/

public section

namespace Papers.arxiv_2609_21438

private lemma prime_val_coe' (p : Nat.Primes) : ((p : ℕ+) : ℕ) = (p : ℕ) := rfl

private lemma mul_star_self_eq_norm_sq' (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]
  · rw [Complex.ofReal_im]; simp [Complex.mul_im]; ring

private lemma hasDerivAt_poly4 (a b c d e x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e)
      (4 * a * x ^ 3 + 3 * b * x ^ 2 + 2 * c * x + d) x := by
  have h4 : HasDerivAt (fun t : ℝ ↦ a * t ^ 4) (4 * a * x ^ 3) x := by
    have h := (hasDerivAt_pow 4 x).const_mul a
    convert h using 1; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ b * t ^ 3) (3 * b * x ^ 2) x := by
    have h := (hasDerivAt_pow 3 x).const_mul b
    convert h using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul c
    convert h using 1; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ d * t) d x := by
    have h := (hasDerivAt_id' x).const_mul d
    convert h using 1; ring
  have htot := (((h4.add h3).add h2).add h1).add (hasDerivAt_const x e)
  convert htot using 1; ring

private lemma deriv_poly4 (a b c d e x : ℝ) :
    deriv (fun t : ℝ ↦ a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e) x =
      4 * a * x ^ 3 + 3 * b * x ^ 2 + 2 * c * x + d :=
  (hasDerivAt_poly4 a b c d e x).deriv

private lemma deriv_poly3 (b c d e x : ℝ) :
    deriv (fun t : ℝ ↦ b * t ^ 3 + c * t ^ 2 + d * t + e) x =
      3 * b * x ^ 2 + 2 * c * x + d := by
  have heq : (fun t : ℝ ↦ b * t ^ 3 + c * t ^ 2 + d * t + e) =
      fun t : ℝ ↦ 0 * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e := funext fun _ ↦ by ring
  rw [heq, deriv_poly4]; ring

/-! ### Section 1: Interior Solutions and Analytic Hessians of `FPlus` and `FMinus` -/

/-- Uniqueness of the Case-$+$ interior critical point: the unique solution of `IsFPlusCP` with
$r_0 > 0, r_2 > 0$ is $r_0 = r_2 = \sqrt{2/7}$. -/
theorem isFPlusCP_unique {r₀ r₂ : ℝ} (h0 : 0 < r₀) (h2 : 0 < r₂)
    (hcp : IsFPlusCP r₀ r₂) : r₀ = Real.sqrt (2 / 7) ∧ r₂ = Real.sqrt (2 / 7) := by
  rw [isFPlusCP_iff] at hcp
  have hdiff : (r₀ - r₂) * ((r₀ + r₂) ^ 2 + r₀ * r₂) = 0 := by linarith [hcp.1, hcp.2]
  have hpos : 0 < (r₀ + r₂) ^ 2 + r₀ * r₂ := by positivity
  have h02 : r₀ = r₂ := by nlinarith
  have hsq : r₀ ^ 2 = 2 / 7 := by
    have h1 := hcp.1; rw [← h02] at h1
    have : r₀ * (2 - 7 * r₀ ^ 2) = 0 := by linarith
    nlinarith
  have hr0 : r₀ = Real.sqrt (2 / 7) := by rw [← Real.sqrt_sq h0.le, hsq]
  exact ⟨hr0, h02 ▸ hr0⟩

/-- Sum-and-difference reduction of Case-$-$ critical-point equations:
$r_0^2 - 3 r_0 r_2 + r_2^2 = 0$ and $3 r_0^2 - r_0 r_2 + 3 r_2^2 = 2$. -/
theorem isFMinusCP_sum_diff {r₀ r₂ : ℝ} (h0 : 0 < r₀) (h2 : 0 < r₂)
    (hcp : IsFMinusCP r₀ r₂) :
    r₀ ^ 2 - 3 * r₀ * r₂ + r₂ ^ 2 = 0 ∧ 3 * r₀ ^ 2 - r₀ * r₂ + 3 * r₂ ^ 2 = 2 := by
  rw [isFMinusCP_iff] at hcp
  have hsum : (r₀ + r₂) * (r₀ ^ 2 - 3 * r₀ * r₂ + r₂ ^ 2) = 0 := by linarith [hcp.1, hcp.2]
  have heq1 : r₀ ^ 2 - 3 * r₀ * r₂ + r₂ ^ 2 = 0 := by nlinarith
  have hne : r₀ - r₂ ≠ 0 := fun h ↦ by
    have h02 : r₀ = r₂ := sub_eq_zero.mp h
    rw [h02] at heq1; nlinarith [sq_pos_of_pos h2]
  have hdiff : (r₀ - r₂) * (2 - (3 * r₀ ^ 2 - r₀ * r₂ + 3 * r₂ ^ 2)) = 0 := by
    linarith [hcp.1, hcp.2]
  have heq2 : 3 * r₀ ^ 2 - r₀ * r₂ + 3 * r₂ ^ 2 = 2 := by
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd h hne
    · linarith
  exact ⟨heq1, heq2⟩

/-- Exact Case-$-$ interior critical points: the only solutions of `IsFMinusCP` with $r_0, r_2 > 0$
are $\left(\frac{\sqrt{5}+1}{4}, \frac{\sqrt{5}-1}{4}\right)$ and
$\left(\frac{\sqrt{5}-1}{4}, \frac{\sqrt{5}+1}{4}\right)$. -/
theorem isFMinusCP_solutions {r₀ r₂ : ℝ} (h0 : 0 < r₀) (h2 : 0 < r₂)
    (hcp : IsFMinusCP r₀ r₂) :
    (r₀ = (Real.sqrt 5 + 1) / 4 ∧ r₂ = (Real.sqrt 5 - 1) / 4) ∨
    (r₀ = (Real.sqrt 5 - 1) / 4 ∧ r₂ = (Real.sqrt 5 + 1) / 4) := by
  obtain ⟨heq1, heq2⟩ := isFMinusCP_sum_diff h0 h2 hcp
  have hprod : r₀ * r₂ = 1 / 4 := by linarith
  have hsqsum : r₀ ^ 2 + r₂ ^ 2 = 3 / 4 := by linarith
  have hsum_sq : (r₀ + r₂) ^ 2 = (Real.sqrt 5 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  have hsum_eq : r₀ + r₂ = Real.sqrt 5 / 2 := by
    have hs5 : 0 < Real.sqrt 5 / 2 := by positivity
    nlinarith
  have hdiff_sq : (r₀ - r₂) ^ 2 = (1 / 2 : ℝ) ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with hd | hd
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- Analytic $2 \times 2$ Hessian matrix of a two-variable real function $f : \mathbb{R} \to
\mathbb{R} \to \mathbb{R}$ at $(x, y)$, constructed from Lean's `deriv` and `Matrix.of`. -/
noncomputable def hessian2D (f : ℝ → ℝ → ℝ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => deriv (fun s ↦ deriv (fun t ↦ f t y) s) x
    | 0, 1 => deriv (fun s ↦ deriv (fun t ↦ f t s) x) y
    | 1, 0 => deriv (fun s ↦ deriv (fun t ↦ f s t) y) x
    | 1, 1 => deriv (fun s ↦ deriv (fun t ↦ f x t) s) y

private lemma deriv_FPlus_left (x y : ℝ) :
    deriv (fun t ↦ FPlus t y) x = 2 * (-(x + y) ^ 2 * x + (1 - x ^ 2 - y ^ 2) * (x + y) +
      x * y ^ 2) := by
  have hf : (fun t ↦ FPlus t y) =
      fun t : ℝ ↦ (-1) * t ^ 4 + (-2 * y) * t ^ 3 + (1 - y ^ 2) * t ^ 2 +
        (2 * y - 2 * y ^ 3) * t + (y ^ 2 - y ^ 4) := funext fun t ↦ by rw [FPlus_eq]; ring
  rw [hf, deriv_poly4]; ring

private lemma deriv_FPlus_right (x y : ℝ) :
    deriv (fun t ↦ FPlus x t) y = 2 * (-(x + y) ^ 2 * y + (1 - x ^ 2 - y ^ 2) * (x + y) +
      x ^ 2 * y) := by
  have hsym : (fun t ↦ FPlus x t) = fun t ↦ FPlus t x := funext fun t ↦ by
    rw [FPlus_eq, FPlus_eq]; ring
  rw [hsym, deriv_FPlus_left]; ring

private lemma deriv_FMinus_left (x y : ℝ) :
    deriv (fun t ↦ FMinus t y) x = 2 * (-(x - y) ^ 2 * x + (1 - x ^ 2 - y ^ 2) * (x - y) +
      x * y ^ 2) := by
  have hf : (fun t ↦ FMinus t y) =
      fun t : ℝ ↦ (-1) * t ^ 4 + (2 * y) * t ^ 3 + (1 - y ^ 2) * t ^ 2 +
        (-2 * y + 2 * y ^ 3) * t + (y ^ 2 - y ^ 4) := funext fun t ↦ by rw [FMinus_eq]; ring
  rw [hf, deriv_poly4]; ring

private lemma deriv_FMinus_right (x y : ℝ) :
    deriv (fun t ↦ FMinus x t) y = 2 * (-(x - y) ^ 2 * y - (1 - x ^ 2 - y ^ 2) * (x - y) +
      x ^ 2 * y) := by
  have hsym : (fun t ↦ FMinus x t) = fun t ↦ FMinus t x := funext fun t ↦ by
    rw [FMinus_eq, FMinus_eq]; ring
  rw [hsym, deriv_FMinus_left]; ring

/-- Analytic first-order characterization of `IsFPlusCP`: it coincides with the vanishing of both
first partial derivatives of `FPlus`. -/
theorem isFPlusCP_iff_deriv_eq_zero (r₀ r₂ : ℝ) :
    IsFPlusCP r₀ r₂ ↔ deriv (fun t ↦ FPlus t r₂) r₀ = 0 ∧ deriv (fun t ↦ FPlus r₀ t) r₂ = 0 := by
  rw [deriv_FPlus_left, deriv_FPlus_right, isFPlusCP_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Analytic first-order characterization of `IsFMinusCP`: it coincides with the vanishing of both
first partial derivatives of `FMinus`. -/
theorem isFMinusCP_iff_deriv_eq_zero (r₀ r₂ : ℝ) :
    IsFMinusCP r₀ r₂ ↔
      deriv (fun t ↦ FMinus t r₂) r₀ = 0 ∧ deriv (fun t ↦ FMinus r₀ t) r₂ = 0 := by
  rw [deriv_FMinus_left, deriv_FMinus_right, isFMinusCP_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma hessian2D_FPlus_entries (x y : ℝ) :
    hessian2D FPlus x y 0 0 = 2 - 12 * x ^ 2 - 12 * x * y - 2 * y ^ 2 ∧
    hessian2D FPlus x y 0 1 = 2 - 6 * x ^ 2 - 4 * x * y - 6 * y ^ 2 ∧
    hessian2D FPlus x y 1 0 = 2 - 6 * x ^ 2 - 4 * x * y - 6 * y ^ 2 ∧
    hessian2D FPlus x y 1 1 = 2 - 2 * x ^ 2 - 12 * x * y - 12 * y ^ 2 := by
  have h00 : (fun s ↦ deriv (fun t ↦ FPlus t y) s) =
      fun s ↦ (-4) * s ^ 3 + (-6 * y) * s ^ 2 + (2 - 2 * y ^ 2) * s + (2 * y - 2 * y ^ 3) :=
    funext fun s ↦ by rw [deriv_FPlus_left]; ring
  have h01 : (fun s ↦ deriv (fun t ↦ FPlus t s) x) =
      fun s ↦ (-2) * s ^ 3 + (-2 * x) * s ^ 2 + (2 - 6 * x ^ 2) * s + (2 * x - 4 * x ^ 3) :=
    funext fun s ↦ by rw [deriv_FPlus_left]; ring
  have h10 : (fun s ↦ deriv (fun t ↦ FPlus s t) y) =
      fun s ↦ (-2) * s ^ 3 + (-2 * y) * s ^ 2 + (2 - 6 * y ^ 2) * s + (2 * y - 4 * y ^ 3) :=
    funext fun s ↦ by rw [deriv_FPlus_right]; ring
  have h11 : (fun s ↦ deriv (fun t ↦ FPlus x t) s) =
      fun s ↦ (-4) * s ^ 3 + (-6 * x) * s ^ 2 + (2 - 2 * x ^ 2) * s + (2 * x - 2 * x ^ 3) :=
    funext fun s ↦ by rw [deriv_FPlus_right]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun s ↦ deriv (fun t ↦ FPlus t y) s) x = _; rw [h00, deriv_poly3]; ring
  · change deriv (fun s ↦ deriv (fun t ↦ FPlus t s) x) y = _; rw [h01, deriv_poly3]; ring
  · change deriv (fun s ↦ deriv (fun t ↦ FPlus s t) y) x = _; rw [h10, deriv_poly3]; ring
  · change deriv (fun s ↦ deriv (fun t ↦ FPlus x t) s) y = _; rw [h11, deriv_poly3]; ring

private lemma hessian2D_FMinus_entries (x y : ℝ) :
    hessian2D FMinus x y 0 0 = 2 - 12 * x ^ 2 + 12 * x * y - 2 * y ^ 2 ∧
    hessian2D FMinus x y 0 1 = -2 + 6 * x ^ 2 - 4 * x * y + 6 * y ^ 2 ∧
    hessian2D FMinus x y 1 0 = -2 + 6 * x ^ 2 - 4 * x * y + 6 * y ^ 2 ∧
    hessian2D FMinus x y 1 1 = 2 - 2 * x ^ 2 + 12 * x * y - 12 * y ^ 2 := by
  have h00 : (fun s ↦ deriv (fun t ↦ FMinus t y) s) =
      fun s ↦ (-4) * s ^ 3 + (6 * y) * s ^ 2 + (2 - 2 * y ^ 2) * s + (-2 * y + 2 * y ^ 3) :=
    funext fun s ↦ by rw [deriv_FMinus_left]; ring
  have h01 : (fun s ↦ deriv (fun t ↦ FMinus t s) x) =
      fun s ↦ 2 * s ^ 3 + (-2 * x) * s ^ 2 + (-2 + 6 * x ^ 2) * s + (2 * x - 4 * x ^ 3) :=
    funext fun s ↦ by rw [deriv_FMinus_left]; ring
  have h10 : (fun s ↦ deriv (fun t ↦ FMinus s t) y) =
      fun s ↦ 2 * s ^ 3 + (-2 * y) * s ^ 2 + (-2 + 6 * y ^ 2) * s + (2 * y - 4 * y ^ 3) :=
    funext fun s ↦ by rw [deriv_FMinus_right]; ring
  have h11 : (fun s ↦ deriv (fun t ↦ FMinus x t) s) =
      fun s ↦ (-4) * s ^ 3 + (6 * x) * s ^ 2 + (2 - 2 * x ^ 2) * s + (-2 * x + 2 * x ^ 3) :=
    funext fun s ↦ by rw [deriv_FMinus_right]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun s ↦ deriv (fun t ↦ FMinus t y) s) x = _; rw [h00, deriv_poly3]; ring
  · change deriv (fun s ↦ deriv (fun t ↦ FMinus t s) x) y = _; rw [h01, deriv_poly3]; ring
  · change deriv (fun s ↦ deriv (fun t ↦ FMinus s t) y) x = _; rw [h10, deriv_poly3]; ring
  · change deriv (fun s ↦ deriv (fun t ↦ FMinus x t) s) y = _; rw [h11, deriv_poly3]; ring

/-- Exact Hessian of `FPlus` at its unique interior critical point $(\sqrt{2/7}, \sqrt{2/7})$:
$\nabla^2 F_+ = -\frac{2}{7} \begin{pmatrix} 19 & 9 \\ 9 & 19 \end{pmatrix}$. -/
theorem hessian2D_FPlus_at_max :
    hessian2D FPlus (Real.sqrt (2 / 7)) (Real.sqrt (2 / 7)) =
      (-2 / 7 : ℝ) • Matrix.of fun i j : Fin 2 ↦ if i = j then (19 : ℝ) else 9 := by
  obtain ⟨h00, h01, h10, h11⟩ := hessian2D_FPlus_entries (Real.sqrt (2 / 7)) (Real.sqrt (2 / 7))
  have hs : Real.sqrt (2 / 7) * Real.sqrt (2 / 7) = 2 / 7 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt (2 / 7) ^ 2 = 2 / 7 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · rw [h00, hs2, mul_assoc, hs]; norm_num
  · rw [h01, hs2, mul_assoc, hs]; norm_num
  · rw [h10, hs2, mul_assoc, hs]; norm_num
  · rw [h11, hs2, mul_assoc, hs]; norm_num

/-- Strict negative definiteness and spectral invariants of $\nabla^2 F_+(\sqrt{2/7}, \sqrt{2/7})$:
trace $-76/7 < 0$, determinant $1120/49 > 0$, eigenvalues $-8$ and $-20/7$, and negative definite
quadratic form, confirming a strict local maximum. -/
theorem hessian2D_FPlus_at_max_properties :
    let H := hessian2D FPlus (Real.sqrt (2 / 7)) (Real.sqrt (2 / 7))
    Matrix.trace H = -76 / 7 ∧
    Matrix.det H = 1120 / 49 ∧
    H.mulVec (fun _ : Fin 2 ↦ (1 : ℝ)) = (-8 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) ∧
    H.mulVec (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1) =
      (-20 / 7 : ℝ) • (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1) ∧
    ∀ v : Fin 2 → ℝ, v ≠ 0 → dotProduct v (H.mulVec v) < 0 := by
  dsimp only; rw [hessian2D_FPlus_at_max]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace]; norm_num
  · rw [Matrix.det_fin_two]; simp; norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · intro v hv
    have hq : dotProduct v (((-2 / 7 : ℝ) • Matrix.of fun i j : Fin 2 ↦
        if i = j then (19 : ℝ) else 9).mulVec v) =
        -(2 / 7) * (14 * (v 0 + v 1) ^ 2 + 5 * (v 0 - v 1) ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hpos : 0 < 14 * (v 0 + v 1) ^ 2 + 5 * (v 0 - v 1) ^ 2 := by
      rcases hne with h0 | h1 <;> nlinarith [sq_pos_of_ne_zero (by assumption)]
    linarith

/-- Exact Hessian of `FMinus` at its first interior saddle point
$\left(\frac{\sqrt{5}+1}{4}, \frac{\sqrt{5}-1}{4}\right)$:
$\nabla^2 F_- = \frac{1}{4} \begin{pmatrix} -5\sqrt{5}-1 & 6 \\ 6 & 5\sqrt{5}-1 \end{pmatrix}$. -/
theorem hessian2D_FMinus_at_saddle :
    hessian2D FMinus ((Real.sqrt 5 + 1) / 4) ((Real.sqrt 5 - 1) / 4) =
      (1 / 4 : ℝ) • Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -5 * Real.sqrt 5 - 1
        | 0, 1 => 6
        | 1, 0 => 6
        | 1, 1 => 5 * Real.sqrt 5 - 1 := by
  obtain ⟨h00, h01, h10, h11⟩ :=
    hessian2D_FMinus_entries ((Real.sqrt 5 + 1) / 4) ((Real.sqrt 5 - 1) / 4)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hx2 : ((Real.sqrt 5 + 1) / 4) ^ 2 = (3 + Real.sqrt 5) / 8 := by nlinarith [hs5]
  have hy2 : ((Real.sqrt 5 - 1) / 4) ^ 2 = (3 - Real.sqrt 5) / 8 := by nlinarith [hs5]
  have hxy : ((Real.sqrt 5 + 1) / 4) * ((Real.sqrt 5 - 1) / 4) = 1 / 4 := by nlinarith [hs5]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Fin.zero_eta, Fin.mk_one]
  · rw [h00, hx2, hy2, mul_assoc, hxy]; ring
  · rw [h01, hx2, hy2, mul_assoc, hxy]; ring
  · rw [h10, hx2, hy2, mul_assoc, hxy]; ring
  · rw [h11, hx2, hy2, mul_assoc, hxy]; ring

/-- Indefiniteness of the Hessian at both Case-$-$ interior critical points: determinant $-10 < 0$
with explicit ascent and descent directions, confirming strict saddle points. -/
theorem hessian2D_FMinus_at_saddle_properties :
    let H₁ := hessian2D FMinus ((Real.sqrt 5 + 1) / 4) ((Real.sqrt 5 - 1) / 4)
    let H₂ := hessian2D FMinus ((Real.sqrt 5 - 1) / 4) ((Real.sqrt 5 + 1) / 4)
    Matrix.det H₁ = -10 ∧ Matrix.det H₂ = -10 ∧
    (∃ v : Fin 2 → ℝ, 0 < dotProduct v (H₁.mulVec v)) ∧
    (∃ v : Fin 2 → ℝ, dotProduct v (H₁.mulVec v) < 0) ∧
    (∃ v : Fin 2 → ℝ, 0 < dotProduct v (H₂.mulVec v)) ∧
    (∃ v : Fin 2 → ℝ, dotProduct v (H₂.mulVec v) < 0) := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : 2 < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hs5]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hH₂ : hessian2D FMinus ((Real.sqrt 5 - 1) / 4) ((Real.sqrt 5 + 1) / 4) =
      (1 / 4 : ℝ) • Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 5 * Real.sqrt 5 - 1
        | 0, 1 => 6
        | 1, 0 => 6
        | 1, 1 => -5 * Real.sqrt 5 - 1 := by
    obtain ⟨h00, h01, h10, h11⟩ :=
      hessian2D_FMinus_entries ((Real.sqrt 5 - 1) / 4) ((Real.sqrt 5 + 1) / 4)
    have hx2 : ((Real.sqrt 5 - 1) / 4) ^ 2 = (3 - Real.sqrt 5) / 8 := by nlinarith [hs5]
    have hy2 : ((Real.sqrt 5 + 1) / 4) ^ 2 = (3 + Real.sqrt 5) / 8 := by nlinarith [hs5]
    have hxy : ((Real.sqrt 5 - 1) / 4) * ((Real.sqrt 5 + 1) / 4) = 1 / 4 := by nlinarith [hs5]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    · rw [h00, hx2, hy2, mul_assoc, hxy]; ring
    · rw [h01, hx2, hy2, mul_assoc, hxy]; ring
    · rw [h10, hx2, hy2, mul_assoc, hxy]; ring
    · rw [h11, hx2, hy2, mul_assoc, hxy]; ring
  dsimp only; rw [hessian2D_FMinus_at_saddle, hH₂]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp; nlinarith [hs5]
  · rw [Matrix.det_fin_two]; simp; nlinarith [hs5]
  · refine ⟨fun i ↦ if i = 0 then 0 else 1, ?_⟩
    simp [dotProduct, Matrix.mulVec]; linarith
  · refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
    simp [dotProduct, Matrix.mulVec]; linarith
  · refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
    simp [dotProduct, Matrix.mulVec]; linarith
  · refine ⟨fun i ↦ if i = 0 then 0 else 1, ?_⟩
    simp [dotProduct, Matrix.mulVec]; linarith

/-! ### Section 2: Complete Seven-Row Classification and Anisotropic Boundary Behavior -/

private lemma cp_of_phase_val {x₀ x₁ x₂ : ℂ} {a b c d lam : ℝ}
    (ha : ‖x₀‖ ^ 2 = a) (hb : ‖x₁‖ ^ 2 = b) (hc : ‖x₂‖ ^ 2 = c)
    (ha_ne : a ≠ 0) (hb_ne : b ≠ 0) (hc_ne : c ≠ 0)
    (hph : x₀ * x₂ * star (x₁ ^ 2) = (d : ℂ))
    (h1 : b + c + d / a = lam) (h2 : a + c + 2 * d / b = lam) (h3 : b + a + d / c = lam) :
    IsTwoSiteCP x₀ x₁ x₂ lam := by
  have hst : star x₀ * (x₁ ^ 2 * star x₂) = (d : ℂ) := by
    have h := congrArg star hph
    simp only [star_mul, star_pow, Complex.star_def, Complex.conj_conj,
      Complex.conj_ofReal] at h ⊢
    linear_combination h
  have hterm0 : x₁ ^ 2 * star x₂ = ((d / a : ℝ) : ℂ) * x₀ := by
    have h := congrArg (x₀ * ·) hst
    have hl : x₀ * (star x₀ * (x₁ ^ 2 * star x₂)) = (a : ℂ) * (x₁ ^ 2 * star x₂) := by
      rw [← mul_assoc, mul_star_self_eq_norm_sq', ha]
    rw [hl] at h
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha_ne)
    rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ ha_ne]; ring
  have hterm1 : x₀ * star x₁ * x₂ = ((d / b : ℝ) : ℂ) * x₁ := by
    have h := congrArg (x₁ * ·) hph
    have hl : x₁ * (x₀ * x₂ * star (x₁ ^ 2)) = (b : ℂ) * (x₀ * star x₁ * x₂) := by
      calc x₁ * (x₀ * x₂ * star (x₁ ^ 2)) = (x₁ * star x₁) * (x₀ * star x₁ * x₂) := by
            simp only [star_pow]; ring
        _ = (b : ℂ) * (x₀ * star x₁ * x₂) := by rw [mul_star_self_eq_norm_sq', hb]
    rw [hl] at h
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb_ne)
    rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hb_ne]; ring
  have hterm2 : x₁ ^ 2 * star x₀ = ((d / c : ℝ) : ℂ) * x₂ := by
    have h := congrArg (x₂ * ·) hst
    have hl : x₂ * (star x₀ * (x₁ ^ 2 * star x₂)) = (c : ℂ) * (x₁ ^ 2 * star x₀) := by
      calc x₂ * (star x₀ * (x₁ ^ 2 * star x₂)) = (x₂ * star x₂) * (x₁ ^ 2 * star x₀) := by ring
        _ = (c : ℂ) * (x₁ ^ 2 * star x₀) := by rw [mul_star_self_eq_norm_sq', hc]
    rw [hl] at h
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc_ne)
    rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hc_ne]; ring
  rw [isTwoSiteCP_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hb, hc, hterm0, ← add_mul, ← Complex.ofReal_add, h1]
  · have hmul2 : 2 * x₀ * star x₁ * x₂ = 2 * (x₀ * star x₁ * x₂) := by ring
    rw [ha, hc, hmul2, hterm1]
    calc ((a + c : ℝ) : ℂ) * x₁ + 2 * (((d / b : ℝ) : ℂ) * x₁)
        = ((a + c + 2 * d / b : ℝ) : ℂ) * x₁ := by push_cast; ring
      _ = (lam : ℂ) * x₁ := by rw [h2]
  · rw [hb, ha, hterm2, ← add_mul, ← Complex.ofReal_add, h3]

private lemma phase_eq_of_real_and_sq {z : ℂ} {c : ℝ} (him : z.im = 0)
    (hsq : z.re ^ 2 = c ^ 2) (hsign : (0 < c ∧ 0 < z.re) ∨ (c < 0 ∧ z.re < 0)) :
    z = (c : ℂ) := by
  have hre : z.re = c := by rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  exact Complex.ext (by rw [hre, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])

/-- Complete seven-row critical-point classification:
every critical point of `twoSiteF` on the unit sphere $|x_0|^2 + |x_1|^2 + |x_2|^2 = 1$ falls into
exactly one of the seven families (three boundary minima with $F = 1$, one anisotropic boundary
family with $F = 3/2$, one global maximum family with $F = 15/7$, and two interior saddle families
with $F = 5/4$), and conversely every point in these seven families is a critical point. -/
theorem isTwoSiteCP_classification_iff {x₀ x₁ x₂ : ℂ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    (∃ lam : ℝ, IsTwoSiteCP x₀ x₁ x₂ lam) ↔
      (‖x₀‖ = 1 ∧ ‖x₁‖ = 0 ∧ ‖x₂‖ = 0 ∧ twoSiteF x₀ x₁ x₂ = 1) ∨
      (‖x₀‖ = 0 ∧ ‖x₁‖ = 1 ∧ ‖x₂‖ = 0 ∧ twoSiteF x₀ x₁ x₂ = 1) ∨
      (‖x₀‖ = 0 ∧ ‖x₁‖ = 0 ∧ ‖x₂‖ = 1 ∧ twoSiteF x₀ x₁ x₂ = 1) ∨
      (‖x₀‖ = Real.sqrt 2 / 2 ∧ ‖x₁‖ = 0 ∧ ‖x₂‖ = Real.sqrt 2 / 2 ∧
        twoSiteF x₀ x₁ x₂ = 3 / 2) ∨
      (‖x₀‖ = Real.sqrt (2 / 7) ∧ ‖x₁‖ = Real.sqrt (3 / 7) ∧ ‖x₂‖ = Real.sqrt (2 / 7) ∧
        x₀ * x₂ * star (x₁ ^ 2) = ((6 / 49 : ℝ) : ℂ) ∧ twoSiteF x₀ x₁ x₂ = 15 / 7) ∨
      (‖x₀‖ = (Real.sqrt 5 + 1) / 4 ∧ ‖x₁‖ = 1 / 2 ∧ ‖x₂‖ = (Real.sqrt 5 - 1) / 4 ∧
        x₀ * x₂ * star (x₁ ^ 2) = ((-1 / 16 : ℝ) : ℂ) ∧ twoSiteF x₀ x₁ x₂ = 5 / 4) ∨
      (‖x₀‖ = (Real.sqrt 5 - 1) / 4 ∧ ‖x₁‖ = 1 / 2 ∧ ‖x₂‖ = (Real.sqrt 5 + 1) / 4 ∧
        x₀ * x₂ * star (x₁ ^ 2) = ((-1 / 16 : ℝ) : ℂ) ∧ twoSiteF x₀ x₁ x₂ = 5 / 4) := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨lam, hcp⟩
    have hcp' := (isTwoSiteCP_iff x₀ x₁ x₂ lam).mp hcp
    by_cases hx₁ : x₁ = 0
    · subst hx₁
      by_cases hx₀ : x₀ = 0
      · subst hx₀
        have hr2 : ‖x₂‖ = 1 := by
          simp only [norm_zero, zero_pow two_ne_zero, zero_add] at hnorm
          nlinarith [norm_nonneg x₂]
        right; right; left
        exact ⟨norm_zero, norm_zero, hr2, by rw [twoSiteF_eq_modified hnorm]; simp [hr2]⟩
      · by_cases hx₂ : x₂ = 0
        · subst hx₂
          have hr0 : ‖x₀‖ = 1 := by
            simp only [norm_zero, zero_pow two_ne_zero, add_zero] at hnorm
            nlinarith [norm_nonneg x₀]
          left
          exact ⟨hr0, norm_zero, norm_zero, by rw [twoSiteF_eq_modified hnorm]; simp [hr0]⟩
        · have h1 := hcp'.1; have h3 := hcp'.2.2
          simp only [norm_zero, zero_pow two_ne_zero, zero_add, add_zero, zero_mul] at h1 h3 hnorm
          have hlam2 : ‖x₂‖ ^ 2 = lam := by exact_mod_cast mul_right_cancel₀ hx₀ h1
          have hlam0 : ‖x₀‖ ^ 2 = lam := by exact_mod_cast mul_right_cancel₀ hx₂ h3
          have hr0_sq : ‖x₀‖ ^ 2 = 1 / 2 := by linarith
          have hr2_sq : ‖x₂‖ ^ 2 = 1 / 2 := by linarith
          have hs2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have hr0 : ‖x₀‖ = Real.sqrt 2 / 2 := by nlinarith [norm_nonneg x₀, Real.sqrt_nonneg 2]
          have hr2 : ‖x₂‖ = Real.sqrt 2 / 2 := by nlinarith [norm_nonneg x₂, Real.sqrt_nonneg 2]
          right; right; right; left
          refine ⟨hr0, norm_zero, hr2, ?_⟩
          rw [twoSiteF_eq_modified (by simpa using hnorm)]
          simp [hr0_sq, hr2_sq]; norm_num
    · by_cases hx₀ : x₀ = 0
      · subst hx₀
        have h1 := hcp'.1; simp only [mul_zero, zero_add] at h1
        have hx₂ : x₂ = 0 := by
          have hs0 : star x₂ = 0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hx₁)
          simpa using congrArg star hs0
        subst hx₂
        have hr1 : ‖x₁‖ = 1 := by
          simp only [norm_zero, zero_pow two_ne_zero, zero_add, add_zero] at hnorm
          nlinarith [norm_nonneg x₁]
        right; left
        exact ⟨norm_zero, hr1, norm_zero, by rw [twoSiteF_eq_modified hnorm]; simp [hr1]⟩
      · by_cases hx₂ : x₂ = 0
        · subst hx₂
          have h3 := hcp'.2.2; simp only [mul_zero, zero_add] at h3
          have hs0 : star x₀ = 0 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hx₁)
          exact absurd (by simpa using congrArg star hs0) hx₀
        · rcases isTwoSiteCP_interior_phase_dichotomy hnorm hx₀ hx₁ hx₂ hcp with
            ⟨him, hre_pos, hFp⟩ | ⟨him, hre_neg, hFm⟩
          · obtain ⟨hr0, hr2⟩ := isFPlusCP_unique (norm_pos_iff.mpr hx₀) (norm_pos_iff.mpr hx₂) hFp
            have hr0_sq : ‖x₀‖ ^ 2 = 2 / 7 := by rw [hr0, Real.sq_sqrt (by norm_num)]
            have hr2_sq : ‖x₂‖ ^ 2 = 2 / 7 := by rw [hr2, Real.sq_sqrt (by norm_num)]
            have hr1_sq : ‖x₁‖ ^ 2 = 3 / 7 := by linarith
            have hr1 : ‖x₁‖ = Real.sqrt (3 / 7) := by rw [← Real.sqrt_sq (norm_nonneg x₁), hr1_sq]
            have hre_sq : (x₀ * x₂ * star (x₁ ^ 2)).re ^ 2 = (6 / 49 : ℝ) ^ 2 := by
              have hsq := Complex.sq_norm (x₀ * x₂ * star (x₁ ^ 2))
              rw [Complex.normSq_apply, him, norm_mul, norm_mul, norm_star, norm_pow] at hsq
              have h1 : (‖x₀‖ * ‖x₂‖ * ‖x₁‖ ^ 2) ^ 2 = ‖x₀‖ ^ 2 * ‖x₂‖ ^ 2 * (‖x₁‖ ^ 2) ^ 2 := by
                ring
              rw [h1, hr0_sq, hr2_sq, hr1_sq] at hsq; linarith
            have hph : x₀ * x₂ * star (x₁ ^ 2) = ((6 / 49 : ℝ) : ℂ) :=
              phase_eq_of_real_and_sq him hre_sq (Or.inl ⟨by norm_num, hre_pos⟩)
            right; right; right; right; left
            refine ⟨hr0, hr1, hr2, hph, ?_⟩
            rw [twoSiteF_eq_modified hnorm, hr0_sq, hr1_sq, hr2_sq, hph]; simp; norm_num
          · rcases isFMinusCP_solutions (norm_pos_iff.mpr hx₀) (norm_pos_iff.mpr hx₂) hFm with
              ⟨hr0, hr2⟩ | ⟨hr0, hr2⟩
            · have hr0_sq : ‖x₀‖ ^ 2 = (3 + Real.sqrt 5) / 8 := by rw [hr0]; nlinarith [hs5]
              have hr2_sq : ‖x₂‖ ^ 2 = (3 - Real.sqrt 5) / 8 := by rw [hr2]; nlinarith [hs5]
              have hr1_sq : ‖x₁‖ ^ 2 = 1 / 4 := by linarith
              have hr1 : ‖x₁‖ = 1 / 2 := by nlinarith [norm_nonneg x₁]
              have hre_sq : (x₀ * x₂ * star (x₁ ^ 2)).re ^ 2 = (-1 / 16 : ℝ) ^ 2 := by
                have hsq := Complex.sq_norm (x₀ * x₂ * star (x₁ ^ 2))
                rw [Complex.normSq_apply, him, norm_mul, norm_mul, norm_star, norm_pow] at hsq
                have hprod : ‖x₀‖ * ‖x₂‖ = 1 / 4 := by rw [hr0, hr2]; nlinarith [hs5]
                rw [hprod, hr1_sq] at hsq; nlinarith
              have hph : x₀ * x₂ * star (x₁ ^ 2) = ((-1 / 16 : ℝ) : ℂ) :=
                phase_eq_of_real_and_sq him hre_sq (Or.inr ⟨by norm_num, hre_neg⟩)
              right; right; right; right; right; left
              refine ⟨hr0, hr1, hr2, hph, ?_⟩
              rw [twoSiteF_eq_modified hnorm, hr0_sq, hr1_sq, hr2_sq, hph]; simp; nlinarith [hs5]
            · have hr0_sq : ‖x₀‖ ^ 2 = (3 - Real.sqrt 5) / 8 := by rw [hr0]; nlinarith [hs5]
              have hr2_sq : ‖x₂‖ ^ 2 = (3 + Real.sqrt 5) / 8 := by rw [hr2]; nlinarith [hs5]
              have hr1_sq : ‖x₁‖ ^ 2 = 1 / 4 := by linarith
              have hr1 : ‖x₁‖ = 1 / 2 := by nlinarith [norm_nonneg x₁]
              have hre_sq : (x₀ * x₂ * star (x₁ ^ 2)).re ^ 2 = (-1 / 16 : ℝ) ^ 2 := by
                have hsq := Complex.sq_norm (x₀ * x₂ * star (x₁ ^ 2))
                rw [Complex.normSq_apply, him, norm_mul, norm_mul, norm_star, norm_pow] at hsq
                have hprod : ‖x₀‖ * ‖x₂‖ = 1 / 4 := by rw [hr0, hr2]; nlinarith [hs5]
                rw [hprod, hr1_sq] at hsq; nlinarith
              have hph : x₀ * x₂ * star (x₁ ^ 2) = ((-1 / 16 : ℝ) : ℂ) :=
                phase_eq_of_real_and_sq him hre_sq (Or.inr ⟨by norm_num, hre_neg⟩)
              right; right; right; right; right; right
              refine ⟨hr0, hr1, hr2, hph, ?_⟩
              rw [twoSiteF_eq_modified hnorm, hr0_sq, hr1_sq, hr2_sq, hph]; simp; nlinarith [hs5]
  · rintro (⟨_, h1, h2, _⟩ | ⟨h0, _, h2, _⟩ | ⟨h0, h1, _, _⟩ | ⟨h0, h1, h2, _⟩ |
      ⟨h0, h1, h2, hph, _⟩ | ⟨h0, h1, h2, hph, _⟩ | ⟨h0, h1, h2, hph, _⟩)
    · rw [norm_eq_zero] at h1 h2; exact ⟨0, by simp [isTwoSiteCP_iff, h1, h2]⟩
    · rw [norm_eq_zero] at h0 h2; exact ⟨0, by simp [isTwoSiteCP_iff, h0, h2]⟩
    · rw [norm_eq_zero] at h0 h1; exact ⟨0, by simp [isTwoSiteCP_iff, h0, h1]⟩
    · rw [norm_eq_zero] at h1
      have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact ⟨1 / 2, by simp [isTwoSiteCP_iff, h0, h1, h2, hs]⟩
    · refine ⟨8 / 7, cp_of_phase_val (by rw [h0, Real.sq_sqrt (by norm_num)])
        (by rw [h1, Real.sq_sqrt (by norm_num)]) (by rw [h2, Real.sq_sqrt (by norm_num)])
        (by norm_num) (by norm_num) (by norm_num) hph (by norm_num) (by norm_num) (by norm_num)⟩
    · have ha : ‖x₀‖ ^ 2 = (3 + Real.sqrt 5) / 8 := by rw [h0]; ring_nf; rw [hs5]; ring
      have hb : ‖x₁‖ ^ 2 = 1 / 4 := by rw [h1]; norm_num
      have hc : ‖x₂‖ ^ 2 = (3 - Real.sqrt 5) / 8 := by rw [h2]; ring_nf; rw [hs5]; ring
      have hlt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hc_ne : (3 - Real.sqrt 5) / 8 ≠ 0 := by linarith
      refine ⟨1 / 4, cp_of_phase_val ha hb hc (by positivity) (by norm_num) hc_ne hph
        (by field_simp; ring_nf; rw [hs5]; ring) (by ring)
        (by field_simp; ring_nf; rw [hs5]; ring)⟩
    · have ha : ‖x₀‖ ^ 2 = (3 - Real.sqrt 5) / 8 := by rw [h0]; ring_nf; rw [hs5]; ring
      have hb : ‖x₁‖ ^ 2 = 1 / 4 := by rw [h1]; norm_num
      have hc : ‖x₂‖ ^ 2 = (3 + Real.sqrt 5) / 8 := by rw [h2]; ring_nf; rw [hs5]; ring
      have hlt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have ha_ne : (3 - Real.sqrt 5) / 8 ≠ 0 := by linarith
      refine ⟨1 / 4, cp_of_phase_val ha hb hc ha_ne (by norm_num) (by positivity) hph
        (by field_simp; ring_nf; rw [hs5]; ring) (by ring)
        (by field_simp; ring_nf; rw [hs5]; ring)⟩

/-- Anisotropic behavior near the boundary critical family $(e^{i\theta_0}/\sqrt{2}, 0,
e^{i\theta_2}/\sqrt{2})$: along the diagonal $r_0 = r_2 = r$, $r \mapsto F_+(r, r)$ is strictly
decreasing on $(\sqrt{2/7}, 1/\sqrt{2}]$. -/
theorem strictAntiOn_FPlus_diag :
    StrictAntiOn (fun r : ℝ ↦ FPlus r r) (Set.Ioc (Real.sqrt (2 / 7)) (1 / Real.sqrt 2)) := by
  intro r hr s hs hrs
  have hr_pos : 0 < r := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hr.1
  have hr2 : 2 / 7 < r ^ 2 := by
    have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hr.1
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
  have hs2 : 2 / 7 < s ^ 2 := lt_trans hr2 (sq_lt_sq' (by linarith) hrs)
  have hdiff : FPlus r r - FPlus s s = (s ^ 2 - r ^ 2) * (7 * (r ^ 2 + s ^ 2) - 4) := by
    rw [FPlus_eq, FPlus_eq]; ring
  have hlt : 0 < FPlus r r - FPlus s s := by
    rw [hdiff]; exact mul_pos (by nlinarith) (by linarith)
  linarith

/-- Anisotropic behavior near the boundary critical family: along the diagonal $r_0 = r_2 = r$,
$r \mapsto F_-(r, r) = r^4$ is strictly increasing on $(0, 1/\sqrt{2}]$. -/
theorem strictMonoOn_FMinus_diag :
    StrictMonoOn (fun r : ℝ ↦ FMinus r r) (Set.Ioc 0 (1 / Real.sqrt 2)) := by
  intro r hr s _ hrs
  have heq : ∀ t : ℝ, FMinus t t = t ^ 4 := fun t ↦ by rw [FMinus_eq]; ring
  dsimp only; rw [heq, heq]
  exact pow_lt_pow_left₀ hrs hr.1.le (by norm_num)

/-- Connection with Subsection 7.2: restricted to the 3-sphere $|x_1| = 0$ (where the support
$\{p^2, q^2\}$ is pairwise coprime), $F(x_0, 0, x_2) \le 3/2$ with equality iff
$|x_0|^2 = |x_2|^2 = 1/2$. -/
theorem twoSiteF_on_threeSphere_le_and_eq_iff {p q : Nat.Primes} (hpq : p ≠ q) {x₀ x₂ : ℂ}
    (hnorm : ‖x₀‖ ^ 2 + ‖x₂‖ ^ 2 = 1) :
    twoSiteF x₀ 0 x₂ ≤ 3 / 2 ∧
      (twoSiteF x₀ 0 x₂ = 3 / 2 ↔ ‖x₀‖ ^ 2 = 1 / 2 ∧ ‖x₂‖ ^ 2 = 1 / 2) := by
  let S : Finset ℕ+ := {(p : ℕ+) ^ 2, (q : ℕ+) ^ 2}
  have hval : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
  have hpq_cop : Nat.Coprime (p : ℕ) (q : ℕ) := (Nat.coprime_primes p.prop q.prop).mpr hval
  have hne : (p : ℕ+) ^ 2 ≠ (q : ℕ+) ^ 2 := fun h ↦
    hval (Nat.pow_left_injective two_ne_zero
      (by simpa [PNat.pow_coe, prime_val_coe'] using congrArg PNat.val h))
  have hScard : S.card = 2 := Finset.card_pair hne
  have hcop : IsPairwiseCoprime (S : Set ℕ+) := (isPairwiseCoprime_iff _).mpr fun a ha b hb hab ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simpa [PNat.pow_coe, prime_val_coe'] using (hpq_cop.pow_left 2).pow_right 2
    · simpa [PNat.pow_coe, prime_val_coe'] using (hpq_cop.symm.pow_left 2).pow_right 2
    · exact absurd rfl hab
  let ψ : FockSpace := twoSiteState p q x₀ 0 x₂
  have hsupp : ∀ k, k ∉ S → ψ k = 0 := fun k hk ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [ψ, twoSiteState_apply, ket_apply, hk.1, hk.2]
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq := norm_sq_twoSiteState hpq x₀ 0 x₂
    simp only [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [norm_nonneg ψ]
  have hF := symProdSqNorm_twoSiteState hpq x₀ 0 x₂
  have hle := symProdSqNorm_coprime_finset_le hcop hsupp hψ_norm
  have heq := symProdSqNorm_coprime_finset_eq_max_iff hcop hsupp hψ_norm
  rw [hF, hScard] at hle heq
  norm_num at hle heq
  have hψp : ψ ((p : ℕ+) ^ 2) = x₀ := by simp [ψ, twoSiteState_apply, ket_apply, hne]
  have hψq : ψ ((q : ℕ+) ^ 2) = x₂ := by simp [ψ, twoSiteState_apply, ket_apply, hne.symm]
  refine ⟨hle, heq.trans ⟨fun hall ↦ ?_, fun ⟨h0, h2⟩ k hk ↦ ?_⟩⟩
  · have hp0 := hall ((p : ℕ+) ^ 2) (by simp [S])
    have hq0 := hall ((q : ℕ+) ^ 2) (by simp [S])
    rw [hψp] at hp0; rw [hψq] at hq0
    exact ⟨by linarith, by linarith⟩
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hψp]; linarith
    · rw [hψq]; linarith

end Papers.arxiv_2609_21438

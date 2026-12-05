module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailun Jian, Xun Li, Weigang Sun, Gaohang
   Yu, "Explicit Convergence Regions of PID-Damped Accelerated Gradient Methods in Nonconvex
   Optimization", arXiv:2606.07340 (v1), https://arxiv.org/abs/2606.07340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2606_07340.Defs
public import Papers.arxiv_2606_07340.LyapunovStability

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# System Relaxation, Jury Schur Stability, KYP Feasibility, and Local Initialization

Formalization of Section 3 ("System Relaxation for KYP Feasibility", `\label{sec:stability}`) and
Appendix A.3–A.5 of `arXiv:2606.07340v1`:

1. **Modified Quadratic Constraint (Lemma 4, `\label{lem:relaxed_qc}`, `\eqref{eq:relaxed_qc}`)**:
   `relaxedQCMult_quadForm_eq`, `lemma4_relaxed_qc_of_rc_ineq`, `lemma4_relaxed_qc`,
   `lemma4_relaxed_qc_local`, and `lemma4_relaxed_qc_kronecker`.
2. **Jury Schur Stability of $\mathbf{\hat{A}}$ (`autosam.tex:720–729`)**:
   `relaxedA_isSchurStable_iff_general` and `relaxedA_isSchurStable_iff`, characterizing when
   `relaxedA α β γ δ` has all complex eigenvalues inside the open unit disk.
3. **KYP Prerequisites and Theorem 1 (`\label{thm:param_range}`, `\eqref{eq:param_condition}`,
   `\eqref{eq:delta}`)**: `SatisfiesRelaxedKYPC`, `relaxedR1_nonneg_iff`,
   `theorem1_delta_iff_general`, `theorem1_delta_iff`, `theorem1_param_range`, and the
   genuine-carrier counterexample `theorem1_paper_claim_counterexample` to the paper's unclipped
   upper endpoint `0` in `\eqref{eq:delta}`.
4. **Local RC Initialization (Lemma 5, `\label{lem:local_rc_init}`)**:
   `localInitRadius` and `lemma5_local_rc_init`.

## Main declarations

- `relaxedQCMult_quadForm_eq`, `lemma4_relaxed_qc_of_rc_ineq`, `lemma4_relaxed_qc`,
  `lemma4_relaxed_qc_local`, `lemma4_relaxed_qc_kronecker`.
- `relaxedA_isSchurStable_iff_general`, `relaxedA_isSchurStable_iff`.
- `SatisfiesRelaxedKYPC`, `relaxedR1_nonneg_iff`, `theorem1_delta_iff_general`,
  `theorem1_delta_iff`, `theorem1_param_range`, `theorem1_paper_claim_counterexample`.
- `localInitRadius`, `lemma5_local_rc_init`.

## Source correspondence

Anchored to `autosam.tex` (`arXiv:2606.07340v1`):
- `\label{lem:relaxed_qc}`, `\eqref{eq:relaxed_qc}`: `relaxedQCMult_quadForm_eq`,
  `lemma4_relaxed_qc_of_rc_ineq`, `lemma4_relaxed_qc`, `lemma4_relaxed_qc_local`,
  `lemma4_relaxed_qc_kronecker`.
- `\label{coro:kypc}`, `\label{thm:param_range}`, `\eqref{eq:param_condition}`,
  `\eqref{eq:delta}`: `SatisfiesRelaxedKYPC`, `relaxedR1_nonneg_iff`, `relaxedA_isSchurStable_iff`,
  `theorem1_delta_iff`, `theorem1_param_range`, `theorem1_paper_claim_counterexample`.
- `\label{lem:local_rc_init}`: `localInitRadius`, `lemma5_local_rc_init`.
- Note on Theorem 1 (see `README.md#formalization-notes`): the paper omits the upper bound
  $\delta \le -\lambda\gamma / (1 + \sqrt{1 - \mu\lambda})$ and lower bound
  $\delta \ge -\gamma(1 + \sqrt{1 - \mu\lambda}) / \mu$ imposed by $r_1 \ge 0$, and in Jury
  step 3 claims $\beta \in (-1, 1)$ rather than $\beta > -1$ with $\delta < 1 - \beta$. Both are
  repaired in `theorem1_delta_iff` / `theorem1_param_range` / `theorem1_delta_iff_general` and
  witnessed by `theorem1_paper_claim_counterexample`.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2606_07340

section DefsBridge

private lemma relaxedR1_eq (μ lam γ δ : ℝ) :
    relaxedR1 μ lam γ δ = -(γ ^ 2 * lam + 2 * γ * δ + μ * δ ^ 2) := rfl

private lemma relaxedR2_eq (μ γ δ : ℝ) :
    relaxedR2 μ γ δ = -(γ + μ * δ) := rfl

private lemma relaxedQCMult_eq (μ lam γ δ : ℝ) :
    relaxedQCMult μ lam γ δ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => relaxedR1 μ lam γ δ
        | 0, 1 => relaxedR2 μ γ δ
        | 1, 0 => relaxedR2 μ γ δ
        | 1, 1 => -μ := rfl

private lemma relaxedFeedback_eq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ δ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    relaxedFeedback f γ δ y = (-γ) • gradient f y - δ • y := rfl

private lemma relaxedA_eq (α β γ δ : ℝ) :
    relaxedA α β γ δ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 + β + ((α + γ) * δ) / γ
        | 0, 1 => -(β + δ)
        | 0, 2 => -1
        | 1, 0 => 1
        | 2, _ => 0
        | 1, 1 | 1, 2 => 0 := rfl

private lemma relaxedC_eq :
    relaxedC = Matrix.of fun (_ : Fin 1) j ↦ match j with | 0 => (1 : ℝ) | 1 | 2 => 0 := rfl

private lemma relaxedD_eq : relaxedD = (0 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

private lemma relaxedTraj_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α β γ δ : ℝ)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) :
    relaxedTraj f α β γ δ x0 xm1 0 = ![x0, xm1, relaxedFeedback f γ δ xm1] := rfl

end DefsBridge

section ModifiedQuadraticConstraint

/-- Expansion of the Kronecker quadratic form
$[\tilde{\boldsymbol{y}}^\top, \tilde{\boldsymbol{v}}^\top] (\mathbf{\hat{M}} \otimes \mathbf{I}_d)
[\tilde{\boldsymbol{y}}^\top, \tilde{\boldsymbol{v}}^\top]^\top$ in terms of inner products and
norms (`\eqref{eq:relaxed_qc}`). -/
theorem relaxedQCMult_quadForm_eq {d : ℕ} (μ lam γ δ : ℝ)
    (yTilde vTilde : EuclideanSpace ℝ (Fin d)) :
    let z : Fin 2 → EuclideanSpace ℝ (Fin d) := ![yTilde, vTilde]
    (∑ i : Fin 2, ∑ j : Fin 2, relaxedQCMult μ lam γ δ i j * ⟪z i, z j⟫) =
      relaxedR1 μ lam γ δ * ‖yTilde‖ ^ 2 +
        2 * relaxedR2 μ γ δ * ⟪yTilde, vTilde⟫ - μ * ‖vTilde‖ ^ 2 := by
  dsimp only
  rw [relaxedQCMult_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, real_inner_self_eq_norm_sq, real_inner_comm vTilde yTilde]
  ring

/-- Pointwise algebraic derivation of the modified quadratic constraint (`\label{lem:relaxed_qc}`,
`\eqref{eq:relaxed_qc}`) from the $\mathrm{RC}(\mu, \lambda)$ inequality at a point
$\boldsymbol{y}$ around a stationary point $\boldsymbol{y}_*$ with $\gamma \neq 0$. -/
theorem lemma4_relaxed_qc_of_rc_ineq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {yStar y : EuclideanSpace ℝ (Fin d)} {μ lam γ δ : ℝ}
    (hγ : γ ≠ 0) (hstat : gradient f yStar = 0)
    (hrc : (μ / 2) * ‖gradient f y‖ ^ 2 + (lam / 2) * ‖y - yStar‖ ^ 2 ≤
      ⟪gradient f y, y - yStar⟫) :
    0 ≤ relaxedR1 μ lam γ δ * ‖y - yStar‖ ^ 2 +
      2 * relaxedR2 μ γ δ *
        ⟪y - yStar, relaxedFeedback f γ δ y - relaxedFeedback f γ δ yStar⟫ -
      μ * ‖relaxedFeedback f γ δ y - relaxedFeedback f γ δ yStar‖ ^ 2 := by
  have _ := hγ
  set g : EuclideanSpace ℝ (Fin d) := gradient f y
  set yT : EuclideanSpace ℝ (Fin d) := y - yStar
  set vT : EuclideanSpace ℝ (Fin d) := relaxedFeedback f γ δ y - relaxedFeedback f γ δ yStar
  have hvT : vT = (-γ) • g - δ • yT := by
    dsimp only [vT, yT, g]
    rw [relaxedFeedback_eq, relaxedFeedback_eq, hstat]
    module
  have hsum : vT + δ • yT = (-γ) • g := by
    rw [hvT]
    module
  have hnorm_id : ‖vT‖ ^ 2 + 2 * δ * ⟪yT, vT⟫ + δ ^ 2 * ‖yT‖ ^ 2 = γ ^ 2 * ‖g‖ ^ 2 := by
    have h1 : ‖vT + δ • yT‖ ^ 2 = ‖(-γ) • g‖ ^ 2 := congrArg (fun u ↦ ‖u‖ ^ 2) hsum
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at h1
    have hcomm : ⟪vT, yT⟫ = ⟪yT, vT⟫ := real_inner_comm _ _
    rw [hcomm] at h1
    linear_combination h1
  have hinner_id : ⟪yT, vT⟫ + δ * ‖yT‖ ^ 2 = (-γ) * ⟪g, yT⟫ := by
    have h1 : ⟪vT + δ • yT, yT⟫ = ⟪(-γ) • g, yT⟫ := congrArg (fun u ↦ ⟪u, yT⟫) hsum
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have hcomm : ⟪vT, yT⟫ = ⟪yT, vT⟫ := real_inner_comm _ _
    simp only [starRingEnd_apply, star_trivial] at h1
    linarith
  have hmul : 0 ≤ (2 * γ ^ 2) *
      (⟪g, yT⟫ - ((μ / 2) * ‖g‖ ^ 2 + (lam / 2) * ‖yT‖ ^ 2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hrc)
  have halg : (2 * γ ^ 2) * (⟪g, yT⟫ - ((μ / 2) * ‖g‖ ^ 2 + (lam / 2) * ‖yT‖ ^ 2)) =
      (-2 * γ) * ((-γ) * ⟪g, yT⟫) - μ * (γ ^ 2 * ‖g‖ ^ 2) - lam * γ ^ 2 * ‖yT‖ ^ 2 := by
    ring
  rw [halg, ← hinner_id, ← hnorm_id] at hmul
  rw [relaxedR1_eq, relaxedR2_eq]
  linarith

/-- **Lemma 4 (Modified Quadratic Constraint, `\label{lem:relaxed_qc}`, `\eqref{eq:relaxed_qc}`)**:
under global $\mathrm{RC}(\mu, \lambda)$ around $\boldsymbol{y}_*$ and $\gamma \neq 0$, the
relaxed feedback error $\tilde{\boldsymbol{v}} = \boldsymbol{v}(\boldsymbol{y}) -
\boldsymbol{v}(\boldsymbol{y}_*)$ satisfies the quadratic inequality with coefficients $r_1, r_2,
-\mu$. -/
theorem lemma4_relaxed_qc {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {yStar : EuclideanSpace ℝ (Fin d)} {μ lam γ δ : ℝ}
    (hrc : SatisfiesGlobalRC f yStar μ lam) (hγ : γ ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ relaxedR1 μ lam γ δ * ‖y - yStar‖ ^ 2 +
      2 * relaxedR2 μ γ δ *
        ⟪y - yStar, relaxedFeedback f γ δ y - relaxedFeedback f γ δ yStar⟫ -
      μ * ‖relaxedFeedback f γ δ y - relaxedFeedback f γ δ yStar‖ ^ 2 :=
  lemma4_relaxed_qc_of_rc_ineq hγ hrc.2.2.1 (hrc.2.2.2 y)

/-- Local $\mathrm{RC}(\mu, \lambda, \epsilon)$ version of Lemma 4 (`\label{lem:relaxed_qc}`) on
the neighborhood $\|\boldsymbol{y} - \boldsymbol{y}_*\| \le \epsilon\|\boldsymbol{y}_*\|$. -/
theorem lemma4_relaxed_qc_local {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {yStar y : EuclideanSpace ℝ (Fin d)} {μ lam eps γ δ : ℝ}
    (hrc : SatisfiesLocalRC f yStar μ lam eps) (hγ : γ ≠ 0)
    (hy : ‖y - yStar‖ ≤ eps * ‖yStar‖) :
    0 ≤ relaxedR1 μ lam γ δ * ‖y - yStar‖ ^ 2 +
      2 * relaxedR2 μ γ δ *
        ⟪y - yStar, relaxedFeedback f γ δ y - relaxedFeedback f γ δ yStar⟫ -
      μ * ‖relaxedFeedback f γ δ y - relaxedFeedback f γ δ yStar‖ ^ 2 :=
  lemma4_relaxed_qc_of_rc_ineq hγ hrc.2.2.2.1 (hrc.2.2.2.2 y hy)

/-- Kronecker block-quadratic form of Lemma 4 (`\eqref{eq:relaxed_qc}`):
$[\tilde{\boldsymbol{y}}^\top, \tilde{\boldsymbol{v}}^\top] (\mathbf{\hat{M}} \otimes \mathbf{I}_d)
[\tilde{\boldsymbol{y}}^\top, \tilde{\boldsymbol{v}}^\top]^\top \ge 0$. -/
theorem lemma4_relaxed_qc_kronecker {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {yStar : EuclideanSpace ℝ (Fin d)} {μ lam γ δ : ℝ}
    (hrc : SatisfiesGlobalRC f yStar μ lam) (hγ : γ ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    let z : Fin 2 → EuclideanSpace ℝ (Fin d) :=
      ![y - yStar, relaxedFeedback f γ δ y - relaxedFeedback f γ δ yStar]
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, relaxedQCMult μ lam γ δ i j * ⟪z i, z j⟫ := by
  dsimp only
  rw [relaxedQCMult_quadForm_eq]
  exact lemma4_relaxed_qc hrc hγ y

end ModifiedQuadraticConstraint

section JuryStability

private lemma spectrum_relaxedA_norm_lt_one_iff (α β γ δ : ℝ) :
    (∀ z ∈ spectrum ℂ ((relaxedA α β γ δ).map Complex.ofRealHom), ‖z‖ < 1) ↔
      ∀ z : ℂ,
        z ^ 2 - ((1 + β + ((α + γ) * δ) / γ : ℝ) : ℂ) * z + ((β + δ : ℝ) : ℂ) = 0 →
          ‖z‖ < 1 := by
  set a11 : ℝ := 1 + β + ((α + γ) * δ) / γ
  set d : ℝ := β + δ
  set Aℂ : Matrix (Fin 3) (Fin 3) ℂ := (relaxedA α β γ δ).map Complex.ofRealHom
  refine ⟨fun hspec z hz ↦ ?_, fun hquad z hz ↦ ?_⟩
  · apply hspec z
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![z, 1, 0], ?_, ?_⟩
    · intro h0
      have h1 : (![z, 1, 0] : Fin 3 → ℂ) 1 = 0 := congrFun h0 1
      simp at h1
    · ext i
      fin_cases i
      · simp only [a11, d] at hz
        push_cast at hz
        have hrow :
            ((1 + (β : ℂ) + ((α : ℂ) + (γ : ℂ)) * (δ : ℂ) / (γ : ℂ)) * z +
              (-((β : ℂ) + (δ : ℂ))) * 1 + (-1 : ℂ) * 0) = z * z := by
          linear_combination -hz
        dsimp only [Aℂ]
        rw [relaxedA_eq]
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrow
      · dsimp only [Aℂ]
        rw [relaxedA_eq]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · dsimp only [Aℂ]
        rw [relaxedA_eq]
        simp [Matrix.mulVec, dotProduct]
  · by_cases hz0 : z = 0
    · simp [hz0]
    · apply hquad z
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
      obtain ⟨v, hv_ne, hAv⟩ := hz
      have h0 : (a11 : ℂ) * v 0 + (-(d : ℂ)) * v 1 + (-1 : ℂ) * v 2 = z * v 0 := by
        have h0' := congrFun hAv 0
        dsimp only [Aℂ] at h0'
        rw [relaxedA_eq] at h0'
        simpa [a11, d, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h0'
      have h1 : v 0 = z * v 1 := by
        have h1' := congrFun hAv 1
        dsimp only [Aℂ] at h1'
        rw [relaxedA_eq] at h1'
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1'
      have h2 : (0 : ℂ) = z * v 2 := by
        have h2' := congrFun hAv 2
        dsimp only [Aℂ] at h2'
        rw [relaxedA_eq] at h2'
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h2'
      have hv2 : v 2 = 0 := (mul_eq_zero.mp h2.symm).resolve_left hz0
      have hv1 : v 1 ≠ 0 := by
        intro hv1_0
        apply hv_ne
        ext i
        fin_cases i
        · simp [h1, hv1_0]
        · exact hv1_0
        · exact hv2
      have hfac : (z ^ 2 - (a11 : ℂ) * z + (d : ℂ)) * v 1 = 0 := by
        rw [h1, hv2] at h0
        linear_combination -h0
      exact (mul_eq_zero.mp hfac).resolve_right hv1

private lemma forall_quad_root_norm_lt_one_iff (t d : ℝ) :
    (∀ z : ℂ, z ^ 2 - (t : ℂ) * z + (d : ℂ) = 0 → ‖z‖ < 1) ↔
      d < 1 ∧ t - 1 < d ∧ -t - 1 < d := by
  refine ⟨fun hall ↦ ?_, fun ⟨hd1, htm1, hntm1⟩ z hz ↦ ?_⟩
  · by_cases hdisc : 0 ≤ t ^ 2 - 4 * d
    · set s : ℝ := Real.sqrt (t ^ 2 - 4 * d)
      have hs_sq : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc
      set x₁ : ℝ := (t + s) / 2
      set x₂ : ℝ := (t - s) / 2
      have hx₁_root : ((x₁ : ℂ)) ^ 2 - (t : ℂ) * (x₁ : ℂ) + (d : ℂ) = 0 := by
        exact_mod_cast
          (show x₁ ^ 2 - t * x₁ + d = 0 by dsimp only [x₁]; linear_combination hs_sq / 4)
      have hx₂_root : ((x₂ : ℂ)) ^ 2 - (t : ℂ) * (x₂ : ℂ) + (d : ℂ) = 0 := by
        exact_mod_cast
          (show x₂ ^ 2 - t * x₂ + d = 0 by dsimp only [x₂]; linear_combination hs_sq / 4)
      have hx₁_abs : |x₁| < 1 := by
        simpa [Complex.norm_real] using hall x₁ hx₁_root
      have hx₂_abs : |x₂| < 1 := by
        simpa [Complex.norm_real] using hall x₂ hx₂_root
      obtain ⟨hx₁_lo, hx₁_hi⟩ := abs_lt.mp hx₁_abs
      obtain ⟨hx₂_lo, hx₂_hi⟩ := abs_lt.mp hx₂_abs
      have hprod1 : 0 < (1 - x₁) * (1 - x₂) := mul_pos (by linarith) (by linarith)
      have hprod2 : 0 < (1 + x₁) * (1 + x₂) := mul_pos (by linarith) (by linarith)
      have hsum : x₁ + x₂ = t := by dsimp only [x₁, x₂]; ring
      have hmul : x₁ * x₂ = d := by dsimp only [x₁, x₂]; linear_combination -hs_sq / 4
      have hd_lt : d < 1 := by nlinarith
      refine ⟨hd_lt, by linarith, by linarith⟩
    · push Not at hdisc
      set s : ℝ := Real.sqrt (4 * d - t ^ 2)
      have hs_sq : s ^ 2 = 4 * d - t ^ 2 := Real.sq_sqrt (by linarith)
      set z : ℂ := ((t / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
      have hz_re : z.re = t / 2 := by simp [z]
      have hz_im : z.im = s / 2 := by simp [z]
      have hz_root : z ^ 2 - (t : ℂ) * z + (d : ℂ) = 0 := by
        apply Complex.ext
        · have hre : (z ^ 2 - (t : ℂ) * z + (d : ℂ)).re =
              z.re ^ 2 - z.im ^ 2 - t * z.re + d := by
            simp [sq, Complex.sub_re, Complex.add_re, Complex.mul_re]
          rw [hre, hz_re, hz_im, Complex.zero_re]
          linear_combination -hs_sq / 4
        · have him : (z ^ 2 - (t : ℂ) * z + (d : ℂ)).im =
              2 * z.re * z.im - t * z.im := by
            simp [sq, Complex.sub_im, Complex.add_im, Complex.mul_im]
            ring
          rw [him, hz_re, hz_im, Complex.zero_im]
          ring
      have hz_norm : ‖z‖ < 1 := hall z hz_root
      have hnsq : Complex.normSq z < 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg z]
      have hd_eq : Complex.normSq z = d := by
        rw [Complex.normSq_apply, hz_re, hz_im]
        linear_combination hs_sq / 4
      have hd_lt : d < 1 := hd_eq ▸ hnsq
      have ht_sq : t ^ 2 < 4 * d := sub_neg.mp hdisc
      refine ⟨hd_lt, ?_, ?_⟩ <;> nlinarith [sq_nonneg (2 + t), sq_nonneg (2 - t)]
  · set x : ℝ := z.re
    set y : ℝ := z.im
    have hre : x ^ 2 - y ^ 2 - t * x + d = 0 := by
      have h0 := congrArg Complex.re hz
      simpa [x, y, sq, Complex.sub_re, Complex.add_re, Complex.mul_re] using h0
    have him : y * (2 * x - t) = 0 := by
      have h0 := congrArg Complex.im hz
      have h1 : x * y + y * x - t * y = 0 := by
        simpa [x, y, sq, Complex.sub_im, Complex.add_im, Complex.mul_im] using h0
      linarith
    have hnsq : x ^ 2 + y ^ 2 < 1 := by
      rcases mul_eq_zero.mp him with hy0 | hxt
      · have hquad : x ^ 2 - t * x + d = 0 := by rw [hy0] at hre; linarith
        have hx_lt : x < 1 := by
          by_contra hx_ge
          push Not at hx_ge
          have hfac : (x - 1) * (x + 1 - t) + (1 - t + d) = x ^ 2 - t * x + d := by ring
          nlinarith
        have hx_gt : -1 < x := by
          by_contra hx_le
          push Not at hx_le
          have hfac : (x + 1) * (x - 1 - t) + (1 + t + d) = x ^ 2 - t * x + d := by ring
          have h1 : x + 1 ≤ 0 := by linarith
          have h2 : x - 1 - t < 0 := by linarith
          have h3 : 0 ≤ (x + 1) * (x - 1 - t) := mul_nonneg_of_nonpos_of_nonpos h1 h2.le
          linarith
        rw [hy0]
        nlinarith
      · have ht_eq : t = 2 * x := by linarith
        rw [ht_eq] at hre
        linarith
    have hnsq' : Complex.normSq z < 1 := by
      simpa [Complex.normSq_apply, x, y, sq] using hnsq
    rw [Complex.normSq_eq_norm_sq] at hnsq'
    nlinarith [norm_nonneg z]

/-- Exact Jury Schur-stability equivalence for $\mathbf{\hat{A}}(\alpha, \beta, \gamma, \delta)$
for arbitrary $\beta, \delta \in \mathbb{R}$ when $\alpha, \gamma > 0$ (`autosam.tex:720–729`):
$\mathbf{\hat{A}}$ is strictly Schur stable if and only if
$\max\{-1 - \beta, -\frac{2\gamma(1+\beta)}{2\gamma+\alpha}\} < \delta < \min\{0, 1 - \beta\}$. -/
theorem relaxedA_isSchurStable_iff_general {α β γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    (relaxedA α β γ δ).IsSchurStable ↔
      max (-1 - β) (-(2 * γ * (1 + β)) / (2 * γ + α)) < δ ∧ δ < min 0 (1 - β) := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one,
    spectrum_relaxedA_norm_lt_one_iff, forall_quad_root_norm_lt_one_iff]
  have h2γα : 0 < 2 * γ + α := by linarith
  have hpos_div : 0 < α / γ := div_pos hα hγ
  have hstep1 : β + δ < 1 ↔ δ < 1 - β := by constructor <;> intro h <;> linarith
  have hstep2 : (1 + β + ((α + γ) * δ) / γ) - 1 < β + δ ↔ δ < 0 := by
    have hid : (1 + β + ((α + γ) * δ) / γ) - 1 - (β + δ) = (α / γ) * δ := by
      field_simp
      ring
    constructor
    · intro h
      nlinarith
    · intro hδ
      nlinarith
  have hstep3 : -(1 + β + ((α + γ) * δ) / γ) - 1 < β + δ ↔
      -(2 * γ * (1 + β)) / (2 * γ + α) < δ := by
    rw [div_lt_iff₀ h2γα]
    have hid : (-(1 + β + ((α + γ) * δ) / γ) - 1 - (β + δ)) * (-γ) =
        δ * (2 * γ + α) - -(2 * γ * (1 + β)) := by
      field_simp
      ring
    constructor
    · intro h
      have hpos : 0 < (-(1 + β + ((α + γ) * δ) / γ) - 1 - (β + δ)) * (-γ) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · intro h
      have hpos : 0 < (-(1 + β + ((α + γ) * δ) / γ) - 1 - (β + δ)) * (-γ) := by linarith
      have hneg : -(1 + β + ((α + γ) * δ) / γ) - 1 - (β + δ) < 0 := by nlinarith
      linarith
  rw [hstep1, hstep2, hstep3]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨max_lt ?_ h3, lt_min h2 h1⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨(lt_min_iff.mp hhi).2, (lt_min_iff.mp hhi).1, (max_lt_iff.mp hlo).2⟩⟩
  have hbound : -(2 * γ * (1 + β)) < δ * (2 * γ + α) := (div_lt_iff₀ h2γα).mp h3
  nlinarith

/-- Jury Schur-stability characterization of $\mathbf{\hat{A}}$ in the standard momentum regime
$\beta < 1$ (`autosam.tex:720–729`): for $\alpha, \gamma > 0$ and $\beta < 1$,
$\mathbf{\hat{A}}$ is strictly Schur stable if and only if $-1 < \beta$ and
$\max\{-1 - \beta, -\frac{2\gamma(1+\beta)}{2\gamma+\alpha}\} < \delta < 0$. -/
theorem relaxedA_isSchurStable_iff {α β γ δ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hβ : β < 1) :
    (relaxedA α β γ δ).IsSchurStable ↔
      -1 < β ∧ max (-1 - β) (-(2 * γ * (1 + β)) / (2 * γ + α)) < δ ∧ δ < 0 := by
  rw [relaxedA_isSchurStable_iff_general hα hγ]
  have hmin : min (0 : ℝ) (1 - β) = 0 := min_eq_left (by linarith)
  rw [hmin]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨?_, hlo, hhi⟩, fun ⟨_, hlo, hhi⟩ ↦ ⟨hlo, hhi⟩⟩
  have h1 : -1 - β < 0 := lt_trans (lt_of_le_of_lt (le_max_left _ _) hlo) hhi
  linarith

end JuryStability

section KYPFeasibility

/-- KYP prerequisites $\mathrm{KYPC}(\mathbf{\hat{A}}, \mathbf{\hat{M}})$ specialized to the
relaxed PID state-space system (`\label{coro:kypc}`, `\label{thm:param_range}`):
1. $\det(e^{i\omega}\mathbf{I} - \mathbf{\hat{A}}) \neq 0$ for all $\omega \in \mathbb{R}$;
2. $\mathbf{\hat{A}}$ is strictly Schur stable (`Matrix.IsSchurStable`);
3. The upper-left scalar block $r_1$ of $\mathbf{\hat{M}}$ satisfies $r_1 \ge 0$. -/
def SatisfiesRelaxedKYPC (α β γ δ μ lam : ℝ) : Prop :=
  (∀ ω : ℝ,
      (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        (relaxedA α β γ δ).map Complex.ofRealHom).det ≠ 0) ∧
    (relaxedA α β γ δ).IsSchurStable ∧
    0 ≤ relaxedR1 μ lam γ δ

/-- Definitional unfolding of `SatisfiesRelaxedKYPC`. -/
theorem satisfiesRelaxedKYPC_def (α β γ δ μ lam : ℝ) :
    SatisfiesRelaxedKYPC α β γ δ μ lam =
      ((∀ ω : ℝ,
          (Complex.exp (Complex.I * ω) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (relaxedA α β γ δ).map Complex.ofRealHom).det ≠ 0) ∧
        (relaxedA α β γ δ).IsSchurStable ∧
        0 ≤ relaxedR1 μ lam γ δ) := rfl

private lemma det_exp_sub_ne_zero_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (ω : ℝ) :
    (Complex.exp (Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom).det ≠ 0 := by
  intro hdet
  have hmem : Complex.exp (Complex.I * ω) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    simpa [isUnit_iff_ne_zero] using hdet
  have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA _ hmem
  have hnorm : ‖Complex.exp (Complex.I * ω)‖ = 1 := by simp
  linarith

/-- Exact interval characterization of the upper-left multiplier nonnegativity condition
$r_1 = -(\gamma^2\lambda + 2\gamma\delta + \mu\delta^2) \ge 0$ (`autosam.tex:731–735`):
for $\mu > 0$, $\lambda > 0$, $\mu\lambda \le 1$, and $\gamma > 0$,
$r_1 \ge 0 \iff -\frac{\gamma(1 + \sqrt{1 - \mu\lambda})}{\mu} \le \delta \le
-\frac{\lambda\gamma}{1 + \sqrt{1 - \mu\lambda}}$. -/
theorem relaxedR1_nonneg_iff {μ lam γ δ : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hμlam : μ * lam ≤ 1) (hγ : 0 < γ) :
    0 ≤ relaxedR1 μ lam γ δ ↔
      -(γ * (1 + Real.sqrt (1 - μ * lam)) / μ) ≤ δ ∧
        δ ≤ -(lam * γ / (1 + Real.sqrt (1 - μ * lam))) := by
  set s : ℝ := Real.sqrt (1 - μ * lam)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - μ * lam := Real.sq_sqrt (sub_nonneg.mpr hμlam)
  have h1s_pos : 0 < 1 + s := by linarith
  set rLow : ℝ := -(γ * (1 + s) / μ)
  set rHigh : ℝ := -(lam * γ / (1 + s))
  have hsum : rLow + rHigh = -(2 * γ / μ) := by
    dsimp only [rLow, rHigh]
    field_simp
    linarith [hs_sq]
  have hprod : rLow * rHigh = γ ^ 2 * lam / μ := by
    dsimp only [rLow, rHigh]
    field_simp
  have hquad_fac : relaxedR1 μ lam γ δ = -μ * ((δ - rLow) * (δ - rHigh)) := by
    have h1 : -μ * ((δ - rLow) * (δ - rHigh)) =
        -(μ * δ ^ 2 - μ * (rLow + rHigh) * δ + μ * (rLow * rHigh)) := by ring
    rw [h1, hsum, hprod, relaxedR1_eq]
    field_simp
    ring
  have hr_le : rLow ≤ rHigh := by
    dsimp only [rLow, rHigh]
    rw [neg_le_neg_iff, div_le_div_iff₀ h1s_pos hμ]
    have hsq_ge : μ * lam ≤ (1 + s) ^ 2 := by nlinarith
    nlinarith
  rw [hquad_fac]
  constructor
  · intro h
    have hprod_le : (δ - rLow) * (δ - rHigh) ≤ 0 := by nlinarith
    rcases mul_nonpos_iff.mp hprod_le with ⟨hge, hle⟩ | ⟨hle, hge⟩
    · exact ⟨sub_nonneg.mp hge, sub_nonpos.mp hle⟩
    · exact ⟨by linarith, by linarith⟩
  · intro ⟨hge, hle⟩
    have hprod_le : (δ - rLow) * (δ - rHigh) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_nonpos.mpr hle)
    nlinarith

/-- Sharp necessary and sufficient condition on $\delta$ for $\mathrm{KYPC}(\mathbf{\hat{A}},
\mathbf{\hat{M}})$ across arbitrary $\beta \in \mathbb{R}$ (`\label{thm:param_range}`). -/
theorem theorem1_delta_iff_general {α β γ δ μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hμlam : μ * lam ≤ 1) (hα : 0 < α) (hγ : 0 < γ) :
    SatisfiesRelaxedKYPC α β γ δ μ lam ↔
      max (-1 - β) (-(2 * γ * (1 + β)) / (2 * γ + α)) < δ ∧
        -(γ * (1 + Real.sqrt (1 - μ * lam)) / μ) ≤ δ ∧
        δ < min 0 (1 - β) ∧
        δ ≤ -(lam * γ) / (1 + Real.sqrt (1 - μ * lam)) := by
  rw [satisfiesRelaxedKYPC_def, relaxedA_isSchurStable_iff_general hα hγ,
    relaxedR1_nonneg_iff hμ hlam hμlam hγ]
  refine ⟨fun ⟨_, ⟨hlo1, hhi1⟩, hlo2, hhi2⟩ ↦ ⟨hlo1, hlo2, hhi1, ?_⟩,
    fun ⟨hlo1, hlo2, hhi1, hhi2⟩ ↦ ⟨det_exp_sub_ne_zero_of_isSchurStable
      ((relaxedA_isSchurStable_iff_general hα hγ).mpr ⟨hlo1, hhi1⟩),
      ⟨hlo1, hhi1⟩, hlo2, ?_⟩⟩ <;> simpa [neg_div] using hhi2

/-- Sharp repaired interval for $\delta$ in Theorem 1 (`\label{thm:param_range}`,
`\eqref{eq:delta}`) under the momentum regime $\beta < 1$: $\mathrm{KYPC}(\mathbf{\hat{A}},
\mathbf{\hat{M}})$ holds if and only if $-1 < \beta$,
$\max\{-1 - \beta, -\frac{2\gamma(1+\beta)}{2\gamma+\alpha}\} < \delta$,
$-\frac{\gamma(1 + \sqrt{1 - \mu\lambda})}{\mu} \le \delta$, and
$\delta \le -\frac{\lambda\gamma}{1 + \sqrt{1 - \mu\lambda}}$. -/
theorem theorem1_delta_iff {α β γ δ μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hμlam : μ * lam ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hβ : β < 1) :
    SatisfiesRelaxedKYPC α β γ δ μ lam ↔
      -1 < β ∧
        max (-1 - β) (-(2 * γ * (1 + β)) / (2 * γ + α)) < δ ∧
        -(γ * (1 + Real.sqrt (1 - μ * lam)) / μ) ≤ δ ∧
        δ ≤ -(lam * γ) / (1 + Real.sqrt (1 - μ * lam)) := by
  rw [theorem1_delta_iff_general hμ hlam hμlam hα hγ]
  have hmin : min (0 : ℝ) (1 - β) = 0 := min_eq_left (by linarith)
  have hU_neg : -(lam * γ) / (1 + Real.sqrt (1 - μ * lam)) < 0 := by
    have h1s : 0 < 1 + Real.sqrt (1 - μ * lam) := by linarith [Real.sqrt_nonneg (1 - μ * lam)]
    exact div_neg_of_neg_of_pos (by nlinarith) h1s
  rw [hmin]
  refine ⟨fun ⟨hlo1, hlo2, hhi1, hhi2⟩ ↦ ⟨?_, hlo1, hlo2, hhi2⟩,
    fun ⟨_, hlo1, hlo2, hhi2⟩ ↦ ⟨hlo1, hlo2, lt_of_le_of_lt hhi2 hU_neg, hhi2⟩⟩
  have h1 : -1 - β < 0 := lt_trans (lt_of_le_of_lt (le_max_left _ _) hlo1) hhi1
  linarith

/-- **Theorem 1 (KYP Feasibility Conditions, `\label{thm:param_range}`,
`\eqref{eq:param_condition}`)**: for $\mu, \lambda > 0$ with $\mu\lambda \le 1$ and $\alpha,
\gamma > 0$, $\beta < 1$, there exists a relaxation parameter $\delta \in \mathbb{R}$ satisfying
$\mathrm{KYPC}(\mathbf{\hat{A}}, \mathbf{\hat{M}})$ if and only if
$-1 < \beta$, $\gamma < \frac{(1+\beta)(1+\sqrt{1-\mu\lambda})}{\lambda}$, and
$\alpha < \frac{2(1+\beta)(1+\sqrt{1-\mu\lambda})}{\lambda} - 2\gamma$. -/
theorem theorem1_param_range {α β γ μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hμlam : μ * lam ≤ 1)
    (hα : 0 < α) (hγ : 0 < γ) (hβ : β < 1) :
    (∃ δ : ℝ, SatisfiesRelaxedKYPC α β γ δ μ lam) ↔
      -1 < β ∧
        γ < (1 + β) * (1 + Real.sqrt (1 - μ * lam)) / lam ∧
        α < 2 * (1 + β) * (1 + Real.sqrt (1 - μ * lam)) / lam - 2 * γ := by
  simp_rw [theorem1_delta_iff hμ hlam hμlam hα hγ hβ]
  set s : ℝ := Real.sqrt (1 - μ * lam)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - μ * lam := Real.sq_sqrt (sub_nonneg.mpr hμlam)
  have h1s : 0 < 1 + s := by linarith
  have h2γα : 0 < 2 * γ + α := by linarith
  set L1 : ℝ := -1 - β
  set L2 : ℝ := -(2 * γ * (1 + β)) / (2 * γ + α)
  set L3 : ℝ := -(γ * (1 + s) / μ)
  set U : ℝ := -(lam * γ) / (1 + s)
  have hL3_le_U : L3 ≤ U := by
    dsimp only [L3, U]
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ h1s hμ]
    have hsq_ge : μ * lam ≤ (1 + s) ^ 2 := by nlinarith
    nlinarith
  have hL2_lt_U : L2 < U ↔ α < 2 * (1 + β) * (1 + s) / lam - 2 * γ := by
    dsimp only [L2, U]
    rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ h1s h2γα, lt_sub_iff_add_lt,
      lt_div_iff₀ hlam]
    constructor <;> intro h <;> nlinarith
  have hL1_lt_U : L1 < U ↔ γ < (1 + β) * (1 + s) / lam := by
    dsimp only [L1, U]
    have hneg_L1 : -(-1 - β) = 1 + β := by ring
    rw [neg_div, lt_neg, hneg_L1, div_lt_iff₀ h1s, lt_div_iff₀ hlam]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨δ, hβ_lo, hlo1, _, hhi⟩
    have hL2_lt : L2 < U := lt_of_le_of_lt (le_max_right L1 L2) (lt_of_lt_of_le hlo1 hhi)
    have hα_hi : α < 2 * (1 + β) * (1 + s) / lam - 2 * γ := hL2_lt_U.mp hL2_lt
    have hhalf : 2 * (1 + β) * (1 + s) / lam = 2 * ((1 + β) * (1 + s) / lam) := by ring
    have hγ_hi : γ < (1 + β) * (1 + s) / lam := by linarith
    exact ⟨hβ_lo, hγ_hi, hα_hi⟩
  · rintro ⟨hβ_lo, hγ_hi, hα_hi⟩
    have hL1_lt : L1 < U := hL1_lt_U.mpr hγ_hi
    have hL2_lt : L2 < U := hL2_lt_U.mpr hα_hi
    have hmax_lt : max L1 L2 < U := max_lt hL1_lt hL2_lt
    refine ⟨U, hβ_lo, hmax_lt, hL3_le_U, le_rfl⟩

/-- Genuine-carrier counterexample to the paper's unclipped relaxation interval
`\eqref{eq:delta}` ($\delta \in (\max\{-1 - \beta, -\frac{2\gamma(1+\beta)}{2\gamma+\alpha}\},
0)$) in Theorem 1 (`\label{thm:param_range}`): on $\mathbb{R}^1$ with
$f(\boldsymbol{x}) = \frac{1}{2}\|\boldsymbol{x}\|^2$ (`SatisfiesGlobalRC f 0 1 1`),
$\mu = \lambda = 1$, $\alpha = 1/2$, $\beta = 0$, $\gamma = 1/2$ satisfy
`\eqref{eq:param_condition}`, and $\delta = -1/4 \in (-2/3, 0)$ satisfies `\eqref{eq:delta}`,
yet $r_1 = -1/16 < 0$, so $\mathrm{KYPC}(\mathbf{\hat{A}}, \mathbf{\hat{M}})$ fails. -/
theorem theorem1_paper_claim_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let α : ℝ := 1 / 2
    let β : ℝ := 0
    let γ : ℝ := 1 / 2
    let δ : ℝ := -(1 / 4)
    let μ : ℝ := 1
    let lam : ℝ := 1
    SatisfiesGlobalRC f 0 μ lam ∧
      (-1 < β ∧ β < 1 ∧
        0 < γ ∧ γ < (1 + β) * (1 + Real.sqrt (1 - μ * lam)) / lam ∧
        0 < α ∧ α < 2 * (1 + β) * (1 + Real.sqrt (1 - μ * lam)) / lam - 2 * γ) ∧
      (max (-1 - β) (-(2 * γ * (1 + β)) / (2 * γ + α)) < δ ∧ δ < 0) ∧
      relaxedR1 μ lam γ δ = -(1 / 16) ∧
      ¬ SatisfiesRelaxedKYPC α β γ δ μ lam := by
  dsimp only
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
    intro x
    have hhg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        ((1 : ℝ) • x) x := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) x
    simpa using hhg.gradient
  have hrc : SatisfiesGlobalRC (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      0 1 1 := by
    refine ⟨zero_lt_one, zero_lt_one, ?_, fun x ↦ ?_⟩
    · rw [hgrad 0]
    · rw [hgrad x, sub_zero, real_inner_self_eq_norm_sq]
      linarith
  have hsqrt : Real.sqrt (1 - (1 : ℝ) * 1) = 0 := by norm_num
  have hr1 : relaxedR1 1 1 (1 / 2) (-(1 / 4)) = -(1 / 16) := by
    rw [relaxedR1_eq]
    norm_num
  refine ⟨hrc, ?_, ?_, hr1, ?_⟩
  · rw [hsqrt]
    norm_num
  · norm_num [max_lt_iff]
  · intro hkypc
    have hnonneg := hkypc.2.2
    rw [hr1] at hnonneg
    norm_num at hnonneg

end KYPFeasibility

section LocalInitialization

/-- Local RC initialization ball radius (`\label{lem:local_rc_init}`):
$r_0 = \frac{\epsilon \|\boldsymbol{x}_*\|}{\sqrt{\kappa(\mathbf{P})\left(2 +
\left(\frac{2\gamma}{\mu} + |\delta|\right)^2\right)}}$. -/
noncomputable def localInitRadius (μ γ δ eps xStarNorm kappaP : ℝ) : ℝ :=
  eps * xStarNorm / Real.sqrt (kappaP * (2 + (2 * γ / μ + |δ|) ^ 2))

/-- Definitional unfolding of `localInitRadius`. -/
theorem localInitRadius_def (μ γ δ eps xStarNorm kappaP : ℝ) :
    localInitRadius μ γ δ eps xStarNorm kappaP =
      eps * xStarNorm / Real.sqrt (kappaP * (2 + (2 * γ / μ + |δ|) ^ 2)) := rfl

private theorem relaxed_supply_quad_coord (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (u : ℝ) :
    let w : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim x (fun _ ↦ u)
    dotProduct w (lmiSupplyMat relaxedC relaxedD M *ᵥ w) =
      M 0 0 * (x 0) ^ 2 + (M 0 1 + M 1 0) * (x 0 * u) + M 1 1 * u ^ 2 := by
  intro w; rw [lmiSupplyMat_def, relaxedC_eq, relaxedD_eq]; dsimp only
  set W : Matrix (Fin 1 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ j ↦ match j with | 0 => (1 : ℝ) | 1 | 2 => 0) 0 0 1
  set M' := M.submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
  have hassoc : dotProduct w ((Wᵀ * M' * W) *ᵥ w) = dotProduct (W *ᵥ w) (M' *ᵥ (W *ᵥ w)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  rw [hassoc]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
    Fin.sum_univ_three, W, w, M', Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.one_apply_eq, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.of_apply]
  change (1 * x 0 + 0 * x 1 + 0 * x 2 + 0 * u) *
        (M 0 0 * (1 * x 0 + 0 * x 1 + 0 * x 2 + 0 * u) +
          M 0 1 * (0 * x 0 + 0 * x 1 + 0 * x 2 + 1 * u)) +
      (0 * x 0 + 0 * x 1 + 0 * x 2 + 1 * u) *
        (M 1 0 * (1 * x 0 + 0 * x 1 + 0 * x 2 + 0 * u) +
          M 1 1 * (0 * x 0 + 0 * x 1 + 0 * x 2 + 1 * u)) =
    M 0 0 * x 0 ^ 2 + (M 0 1 + M 1 0) * (x 0 * u) + M 1 1 * u ^ 2
  ring

private theorem relaxed_lyap_block_coord (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 1) ℝ) {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.IsSymm) (ρ : ℝ)
    (x xNext : Fin 3 → ℝ) (u : ℝ)
    (hxNext : ∀ i : Fin 3, xNext i = ∑ k : Fin 3, A i k * x k + B i 0 * u) :
    let w : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim x (fun _ ↦ u)
    dotProduct w (Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P) (Aᵀ * P * B)
      (Bᵀ * P * A) (Bᵀ * P * B) *ᵥ w) =
      dotProduct xNext (P *ᵥ xNext) - ρ ^ 2 * dotProduct x (P *ᵥ x) := by
  intro w
  set z : Fin 3 → ℝ := fun i ↦ ∑ k : Fin 3, A i k * x k
  set b : Fin 3 → ℝ := fun i ↦ B i 0 * u
  have hAz : A *ᵥ x = z := rfl
  have hxNext_eq : xNext = z + b := funext fun i ↦ hxNext i
  have hBu : (B *ᵥ fun _ : Fin 1 ↦ u) = b := by ext i; simp [b, Matrix.mulVec, dotProduct]
  have hquad {m n : Type} [Fintype m] [Fintype n]
      (L : Matrix (Fin 3) m ℝ) (R : Matrix (Fin 3) n ℝ) (v₁ : m → ℝ) (v₂ : n → ℝ) :
      dotProduct v₁ ((Lᵀ * P * R) *ᵥ v₂) = dotProduct (L *ᵥ v₁) (P *ᵥ (R *ᵥ v₂)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  have h11 : dotProduct x ((Aᵀ * P * A - ρ ^ 2 • P) *ᵥ x) =
      dotProduct z (P *ᵥ z) - ρ ^ 2 * dotProduct x (P *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hquad A A x x, hAz]
  have hsymm_cross : dotProduct b (P *ᵥ z) = dotProduct z (P *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hP.apply i j]; ring
  have hblock :
      dotProduct w (Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P) (Aᵀ * P * B)
        (Bᵀ * P * A) (Bᵀ * P * B) *ᵥ w) =
        dotProduct x ((Aᵀ * P * A - ρ ^ 2 • P) *ᵥ x) +
          dotProduct x ((Aᵀ * P * B) *ᵥ fun _ ↦ u) +
          dotProduct (fun _ ↦ u) ((Bᵀ * P * A) *ᵥ x) +
          dotProduct (fun _ ↦ u) ((Bᵀ * P * B) *ᵥ fun _ ↦ u) := by
    simp only [w, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, mul_add, Finset.sum_add_distrib]
    ring
  rw [hblock, h11, hquad A B x _, hquad B A _ x, hquad B B _ _, hAz, hBu, hxNext_eq,
    Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  linarith [hsymm_cross]

private theorem lyapVal_fin3_coords {d : ℕ} (P : Matrix (Fin 3) (Fin 3) ℝ)
    (phi : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    lyapVal P phi = ∑ j : Fin d, dotProduct (fun i ↦ phi i j) (P *ᵥ fun i ↦ phi i j) := by
  rw [lyapVal_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem relaxed_lmi_one_step {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {α β γ δ μ lam : ℝ}
    {P : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hγ : γ ≠ 0) (hstat : gradient f xStar = 0)
    (hP : P.PosDef) (hLMI : RelaxedLMIHolds α β γ δ μ lam P ρ)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hrc_k : (μ / 2) * ‖gradient f (relaxedTraj f α β γ δ x0 xm1 k 0)‖ ^ 2 +
        (lam / 2) * ‖relaxedTraj f α β γ δ x0 xm1 k 0 - xStar‖ ^ 2 ≤
      ⟪gradient f (relaxedTraj f α β γ δ x0 xm1 k 0),
        relaxedTraj f α β γ δ x0 xm1 k 0 - xStar⟫) :
    lyapVal P (fun i ↦ relaxedTraj f α β γ δ x0 xm1 (k + 1) i - relaxedEquil δ xStar i) ≤
      ρ ^ 2 * lyapVal P (fun i ↦ relaxedTraj f α β γ δ x0 xm1 k i - relaxedEquil δ xStar i) := by
  set phi := relaxedTraj f α β γ δ x0 xm1
  set eCurr : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i ↦ phi k i - relaxedEquil δ xStar i
  set eNext : Fin 3 → EuclideanSpace ℝ (Fin d) := fun i ↦ phi (k + 1) i - relaxedEquil δ xStar i
  set ey : EuclideanSpace ℝ (Fin d) := phi k 0 - xStar
  set ev : EuclideanSpace ℝ (Fin d) :=
    relaxedFeedback f γ δ (phi k 0) - relaxedFeedback f γ δ xStar
  have hvStar : relaxedFeedback f γ δ xStar = (-δ) • xStar := by
    rw [relaxedFeedback_eq, hstat, smul_zero, zero_sub, neg_smul]
  have hstepStar : ∀ i : Fin 3,
      relaxedEquil δ xStar i = ∑ r : Fin 3, relaxedA α β γ δ i r • relaxedEquil δ xStar r +
        relaxedB α γ i 0 • relaxedFeedback f γ δ xStar := by
    intro i; fin_cases i <;> ext j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three,
        relaxedEquil_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hvStar, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · change xStar.ofLp j = (1 + β + ((α + γ) * δ) / γ) * xStar.ofLp j + -(β + δ) * xStar.ofLp j +
        -1 * (-δ * xStar.ofLp j) + ((α + γ) / γ) * (-δ * xStar.ofLp j); ring
    · change xStar.ofLp j = 1 * xStar.ofLp j + 0 * xStar.ofLp j + 0 * (-δ * xStar.ofLp j) +
        0 * (-δ * xStar.ofLp j); ring
    · change -δ * xStar.ofLp j = 0 * xStar.ofLp j + 0 * xStar.ofLp j + 0 * (-δ * xStar.ofLp j) +
        1 * (-δ * xStar.ofLp j); ring
  have hstep : ∀ i : Fin 3,
      eNext i = ∑ r : Fin 3, relaxedA α β γ δ i r • eCurr r + relaxedB α γ i 0 • ev := by
    intro i; dsimp only [eNext, eCurr, ev]
    have hphiNext : phi (k + 1) i =
        ∑ r : Fin 3, relaxedA α β γ δ i r • phi k r +
          relaxedB α γ i 0 • relaxedFeedback f γ δ (phi k 0) := rfl
    rw [hphiNext, hstepStar i]; simp only [Fin.sum_univ_three, sub_eq_add_neg]; module
  have hey0 : ey = eCurr 0 := by simp [ey, eCurr]
  have hqc := relaxed_quad_constraint_of_rc_ineq (δ := δ) hγ hstat hrc_k
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.1
  have hsum_le :
      (∑ j : Fin d, dotProduct (Sum.elim (fun i ↦ eCurr i j) (fun _ ↦ ev j))
        (decayLMI (relaxedA α β γ δ) (relaxedB α γ) relaxedC relaxedD
          (relaxedQCMult μ lam γ δ) P ρ *ᵥ Sum.elim (fun i ↦ eCurr i j) (fun _ ↦ ev j))) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ (relaxedLMIHolds_iff _ _ _ _ _ _ _ _).mp hLMI _
  have hsum_eq :
      (∑ j : Fin d, dotProduct (Sum.elim (fun i ↦ eCurr i j) (fun _ ↦ ev j))
        (decayLMI (relaxedA α β γ δ) (relaxedB α γ) relaxedC relaxedD
          (relaxedQCMult μ lam γ δ) P ρ *ᵥ Sum.elim (fun i ↦ eCurr i j) (fun _ ↦ ev j))) =
        dotProduct (flattenState ![ey, ev])
          (Matrix.kronecker (relaxedQCMult μ lam γ δ) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
            flattenState ![ey, ev]) + (lyapVal P eNext - ρ ^ 2 * lyapVal P eCurr) := by
    rw [← lyapVal_eq_kronecker, lyapVal_fin3_coords P eNext, lyapVal_fin3_coords P eCurr]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hM_coord :
        lyapVal (relaxedQCMult μ lam γ δ) ![ey, ev] =
          ∑ j : Fin d, (relaxedQCMult μ lam γ δ 0 0 * (eCurr 0 j) ^ 2 +
            (relaxedQCMult μ lam γ δ 0 1 + relaxedQCMult μ lam γ δ 1 0) * (eCurr 0 j * ev j) +
            relaxedQCMult μ lam γ δ 1 1 * (ev j) ^ 2) := by
      rw [hey0, lyapVal_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hM_coord, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [decayLMI_def, Matrix.add_mulVec, dotProduct_add]
    have hs1 :=
      relaxed_supply_quad_coord (relaxedQCMult μ lam γ δ) (fun i ↦ eCurr i j) (ev j)
    have hs2 := relaxed_lyap_block_coord (relaxedA α β γ δ) (relaxedB α γ) hP_symm ρ
      (fun i ↦ eCurr i j) (fun i ↦ eNext i j) (ev j) (fun i ↦ by
        have := congr_fun (congr_arg WithLp.ofLp (hstep i)) j
        simpa [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul] using this)
    rw [hs1, hs2]
  linarith

/-- **Lemma 5 (Local RC Initialization, `\label{lem:local_rc_init}`)**: suppose a local minimizer
$\boldsymbol{x}_*$ of $f$ satisfies local $\mathrm{RC}(\mu, \lambda, \epsilon)$ and
$\mathbf{P} \succ 0$ is a feasible solution to the relaxed decay LMI (`RelaxedLMIHolds`) with
$0 < \rho \le 1$ and $\gamma > 0$. If $\boldsymbol{x}_0, \boldsymbol{x}_{-1} \in
\mathcal{B}_{r_0}(\boldsymbol{x}_*)$ with $r_0 = \mathrm{localInitRadius}$, then the PID output
sequence satisfies $\boldsymbol{y}_k \in
\mathcal{B}_{\epsilon \|\boldsymbol{x}_*\|}(\boldsymbol{x}_*)$ for all $k \ge 0$. -/
theorem lemma5_local_rc_init {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar x0 xm1 : EuclideanSpace ℝ (Fin d)} {α β γ δ μ lam eps : ℝ}
    {P : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hrc : SatisfiesLocalRC f xStar μ lam eps)
    (hγ : 0 < γ) (hP : P.PosDef) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hLMI : RelaxedLMIHolds α β γ δ μ lam P ρ)
    (hx0 : ‖x0 - xStar‖ ≤ localInitRadius μ γ δ eps ‖xStar‖ (condNum P hP))
    (hxm1 : ‖xm1 - xStar‖ ≤ localInitRadius μ γ δ eps ‖xStar‖ (condNum P hP)) :
    ∀ k : ℕ, ‖(pidTraj f (pidParams α β γ) x0 xm1 k).1 - xStar‖ ≤ eps * ‖xStar‖ := by
  have hμ : 0 < μ := hrc.1; have heps : 0 < eps := hrc.2.2.1
  set c : ℝ := 2 + (2 * γ / μ + |δ|) ^ 2
  set r0 : ℝ := localInitRadius μ γ δ eps ‖xStar‖ (condNum P hP)
  set e : ℕ → Fin 3 → EuclideanSpace ℝ (Fin d) :=
    fun n i ↦ relaxedTraj f α β γ δ x0 xm1 n i - relaxedEquil δ xStar i
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hκc_ge_one : 1 ≤ condNum P hP * c := by
    have : 2 ≤ c := by dsimp only [c]; linarith [sq_nonneg (2 * γ / μ + |δ|)]
    nlinarith [one_le_condNum P hP]
  have hr0_nonneg : 0 ≤ r0 := by dsimp only [r0, localInitRadius]; positivity
  have hr0_le : r0 ≤ eps * ‖xStar‖ :=
    div_le_self (by positivity) (Real.sqrt_one ▸ Real.sqrt_le_sqrt hκc_ge_one)
  have hV_thresh : maxEig P hP * (c * r0 ^ 2) = minEig P hP * (eps * ‖xStar‖) ^ 2 := by
    have hr0_sq : r0 ^ 2 = (eps * ‖xStar‖) ^ 2 / (condNum P hP * c) := by
      dsimp only [r0, localInitRadius]; rw [div_pow, Real.sq_sqrt (by linarith)]
    have := (pos_minEig P hP).ne'; have := (pos_maxEig P hP).ne'; have := hc_pos.ne'
    rw [hr0_sq, condNum_def]; field_simp
  have hinv : ∀ n : ℕ,
      ‖e n 0‖ ≤ eps * ‖xStar‖ ∧ lyapVal P (e n) ≤ maxEig P hP * (c * r0 ^ 2) := by
    intro n; induction n with
    | zero =>
      have he00 : e 0 0 = x0 - xStar := by dsimp only [e]; rw [relaxedTraj_zero]; simp
      have he01 : e 0 1 = xm1 - xStar := by dsimp only [e]; rw [relaxedTraj_zero]; simp
      have he02 : e 0 2 = (-γ) • gradient f xm1 - δ • (xm1 - xStar) := by
        dsimp only [e]; rw [relaxedTraj_zero]; simp [relaxedFeedback_eq]; module
      have hg_bound : ‖gradient f xm1‖ ≤ (2 / μ) * r0 :=
        (hrc.norm_gradient_le (le_trans hxm1 hr0_le)).trans (by gcongr)
      have hcoeff_nonneg : 0 ≤ 2 * γ / μ + |δ| := by positivity
      have he02_norm : ‖e 0 2‖ ≤ (2 * γ / μ + |δ|) * r0 := by
        calc ‖e 0 2‖ ≤ ‖(-γ) • gradient f xm1‖ + ‖δ • (xm1 - xStar)‖ := by
              rw [he02]; exact norm_sub_le _ _
          _ = γ * ‖gradient f xm1‖ + |δ| * ‖xm1 - xStar‖ := by
              simp [norm_smul, abs_of_pos hγ]
          _ ≤ γ * ((2 / μ) * r0) + |δ| * r0 := by gcongr
          _ = (2 * γ / μ + |δ|) * r0 := by ring
      have hsum0 : ∑ i : Fin 3, ‖e 0 i‖ ^ 2 ≤ c * r0 ^ 2 := by
        rw [Fin.sum_univ_three, he00, he01]
        have : ‖x0 - xStar‖ ^ 2 ≤ r0 ^ 2 := by nlinarith [norm_nonneg (x0 - xStar)]
        have : ‖xm1 - xStar‖ ^ 2 ≤ r0 ^ 2 := by nlinarith [norm_nonneg (xm1 - xStar)]
        have : ‖e 0 2‖ ^ 2 ≤ (2 * γ / μ + |δ|) ^ 2 * r0 ^ 2 := by
          nlinarith [norm_nonneg (e 0 2), mul_nonneg hcoeff_nonneg hr0_nonneg]
        dsimp only [c]; linarith
      exact ⟨he00 ▸ le_trans hx0 hr0_le, le_trans (lyapVal_le_maxEig_mul_norm_sq P hP (e 0))
        (mul_le_mul_of_nonneg_left hsum0 (pos_maxEig P hP).le)⟩
    | succ n ih =>
      obtain ⟨hyn, hVn⟩ := ih
      have hyn' : ‖relaxedTraj f α β γ δ x0 xm1 n 0 - xStar‖ ≤ eps * ‖xStar‖ := by
        simpa [e] using hyn
      have hstep_n := relaxed_lmi_one_step hγ.ne' hrc.2.2.2.1 hP hLMI x0 xm1 n
        (hrc.2.2.2.2 (relaxedTraj f α β γ δ x0 xm1 n 0) hyn')
      have hV_succ : lyapVal P (e (n + 1)) ≤ maxEig P hP * (c * r0 ^ 2) := by
        have hVn0 : 0 ≤ lyapVal P (e n) := le_trans
          (mul_nonneg (pos_minEig P hP).le (by positivity)) (minEig_mul_norm_sq_le_lyapVal P hP _)
        have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hnorm0 : minEig P hP * ‖e (n + 1) 0‖ ^ 2 ≤ minEig P hP * (eps * ‖xStar‖) ^ 2 := by
        have h0 := Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖e (n + 1) i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
        calc minEig P hP * ‖e (n + 1) 0‖ ^ 2
            ≤ minEig P hP * ∑ i : Fin 3, ‖e (n + 1) i‖ ^ 2 :=
              mul_le_mul_of_nonneg_left h0 (pos_minEig P hP).le
          _ ≤ lyapVal P (e (n + 1)) := minEig_mul_norm_sq_le_lyapVal P hP (e (n + 1))
          _ ≤ minEig P hP * (eps * ‖xStar‖) ^ 2 := hV_thresh ▸ hV_succ
      have hsq : ‖e (n + 1) 0‖ ^ 2 ≤ (eps * ‖xStar‖) ^ 2 :=
        le_of_mul_le_mul_left hnorm0 (pos_minEig P hP)
      exact ⟨le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq, hV_succ⟩
  intro k
  have htraj_eq : e k 0 = (pidTraj f (pidParams α β γ) x0 xm1 k).1 - xStar := by
    simp only [e, relaxedEquil_apply, Matrix.cons_val_zero]
    rw [relaxedTraj_eq_pidTraj f hγ.ne' x0 xm1 k]; rfl
  exact htraj_eq ▸ (hinv k).1

end LocalInitialization

end Papers.arxiv_2606_07340

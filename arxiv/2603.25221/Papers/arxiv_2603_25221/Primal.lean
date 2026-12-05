module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Hau Nguyen, Thu-Le Tran, Kien Trung
   Nguyen, "Gap Safe Screening Rules for Fast Training of Robust Support Vector Machines under
   Feature Noise", arXiv:2603.25221 (v1), https://arxiv.org/abs/2603.25221. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Primal Formulation and Strong Convexity of Robust Support Vector Machines

This module formalizes Section 2 of Tan-Hau Nguyen, Thu-Le Tran, and
Kien Trung Nguyen, *Gap Safe Screening Rules for Fast Training of Robust Support Vector Machines
under Feature Noise* (`arXiv:2603.25221v1`):

1. **Classifier, hinge loss, and $\ell_2$-ball uncertainty sets**: `linearScore`, `hingeLoss`,
   `softSvmObj`, `uncertaintySet`, `robustLoss`, and `robustSvmObj`.
2. **Closed-form robust hinge loss**: `robustLoss_eq` proves that for binary labels
   $y_i \in \{-1, +1\}$ and radii $\rho_i \ge 0$, the worst-case hinge loss over the Euclidean
   ball $\{\delta \mid \|\delta\| \le \rho_i\}$ equals
   $\max(1 - y_i \langle w, \tilde{x}_i \rangle + \rho_i \|w\|, 0)$ and is attained at an
   explicit perturbation in the uncertainty ball.
3. **Closed-form R-SVM primal and $1$-strong convexity**: `robustSvmObj_eq_closedForm` and
   `strongConvexOn_robustSvmObj` establish the closed-form primal objective and prove that it is
   $1$-strongly convex on the entire inner product space whenever $C \ge 0$ and $\rho_i \ge 0$.
4. **Zero-uncertainty reduction and Hilbert-space attainment**:
   `robustSvmObj_zero_radius_eq_softSvmObj`, `unique_isMinOn_robustSvmObj`, and
   `exists_isMinOn_robustSvmObj`.

## Main declarations

- `Papers.arxiv_2603_25221.linearScore`, `Papers.arxiv_2603_25221.hingeLoss`,
  `Papers.arxiv_2603_25221.softSvmObj`.
- `Papers.arxiv_2603_25221.uncertaintySet`, `Papers.arxiv_2603_25221.robustLoss`,
  `Papers.arxiv_2603_25221.robustSvmObj`.
- `Papers.arxiv_2603_25221.robustLoss_eq`, `Papers.arxiv_2603_25221.robustSvmObj_eq_closedForm`,
  `Papers.arxiv_2603_25221.strongConvexOn_robustSvmObj`.
- `Papers.arxiv_2603_25221.robustSvmObj_zero_radius_eq_softSvmObj`,
  `Papers.arxiv_2603_25221.unique_isMinOn_robustSvmObj`,
  `Papers.arxiv_2603_25221.exists_isMinOn_robustSvmObj`.

## Source correspondence

From `doc2-main.tex` (`arXiv:2603.25221v1`, Section 2,
):

- : `linearScore`.
- : `hingeLoss`.
- : `softSvmObj`.
- : `uncertaintySet`.
- , : `robustLoss`, `robustSvmObj`.
- , : `robustLoss_eq`,
  `exists_mem_uncertaintySet_robustLoss_eq`.
- , : `robustSvmObj_eq_closedForm`,
  `strongConvexOn_robustSvmObj`.
- Section 2 Remark 1: `robustSvmObj_zero_radius_eq_softSvmObj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_25221

open Set
open scoped BigOperators InnerProductSpace

section UncertaintySet

variable {E : Type*} [NormedAddCommGroup E]

/-- Euclidean-ball uncertainty set $\mathcal{U}_i = \{\delta \in E \mid \|\delta\| \le \rho_i\}$
for sample $i$. -/
def uncertaintySet {ι : Type*} (ρ : ι → ℝ) (i : ι) : Set E :=
  Metric.closedBall (0 : E) (ρ i)

/-- Definitional unfolding of `uncertaintySet`. -/
theorem uncertaintySet_def {ι : Type*} (ρ : ι → ℝ) (i : ι) :
    uncertaintySet (E := E) ρ i = Metric.closedBall (0 : E) (ρ i) := rfl

/-- Membership characterization for `uncertaintySet`. -/
@[simp, grind =]
theorem mem_uncertaintySet_iff {ι : Type*} {ρ : ι → ℝ} {i : ι} {δ : E} :
    δ ∈ uncertaintySet ρ i ↔ ‖δ‖ ≤ ρ i := by
  simp [uncertaintySet_def]

end UncertaintySet

section PrimalDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear classifier score $f(x) = \langle w, x \rangle$ on a real inner product space. -/
def linearScore (w x : E) : ℝ :=
  ⟪w, x⟫_ℝ

/-- Definitional unfolding of `linearScore`. -/
theorem linearScore_def (w x : E) : linearScore w x = ⟪w, x⟫_ℝ := rfl

/-- Evaluation lemma for `linearScore`. -/
@[simp, grind =]
theorem linearScore_apply (w x : E) : linearScore w x = ⟪w, x⟫_ℝ := rfl

/-- Standard hinge loss $[t]_+ = \max(t, 0)$. -/
def hingeLoss (t : ℝ) : ℝ :=
  max t 0

/-- Definitional unfolding of `hingeLoss`. -/
theorem hingeLoss_def (t : ℝ) : hingeLoss t = max t 0 := rfl

/-- Evaluation lemma for `hingeLoss`. -/
@[simp, grind =]
theorem hingeLoss_apply (t : ℝ) : hingeLoss t = max t 0 := rfl

/-- Nonnegativity of the hinge loss. -/
theorem hingeLoss_nonneg (t : ℝ) : 0 ≤ hingeLoss t :=
  le_max_right t 0

/-- Monotonicity of the hinge loss. -/
theorem hingeLoss_monotone : Monotone hingeLoss :=
  fun _ _ h ↦ max_le_max_right 0 h

/-- Classical soft-margin SVM objective
$\mathcal{P}_0(w) = \frac{1}{2}\|w\|^2 +
C \sum_{i \in \iota} [1 - y_i \langle w, x_i \rangle]_+$. -/
noncomputable def softSvmObj {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y : ι → ℝ)
    (w : E) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, hingeLoss (1 - y i * linearScore w (x i))

/-- Definitional unfolding of `softSvmObj`. -/
theorem softSvmObj_def {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y : ι → ℝ) (w : E) :
    softSvmObj C x y w =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, hingeLoss (1 - y i * linearScore w (x i)) := rfl

/-- Worst-case robust hinge loss
$\ell_i^{\mathrm{rob}}(w) =
\sup_{\delta \in \mathcal{U}_i} [1 - y_i \langle w, \tilde{x}_i + \delta \rangle]_+$. -/
noncomputable def robustLoss {ι : Type*} (x : ι → E) (y ρ : ι → ℝ) (i : ι) (w : E) : ℝ :=
  sSup ((fun δ : E ↦ hingeLoss (1 - y i * linearScore w (x i + δ))) '' uncertaintySet ρ i)

/-- Definitional unfolding of `robustLoss`. -/
theorem robustLoss_def {ι : Type*} (x : ι → E) (y ρ : ι → ℝ) (i : ι) (w : E) :
    robustLoss x y ρ i w =
      sSup ((fun δ : E ↦ hingeLoss (1 - y i * linearScore w (x i + δ))) '' uncertaintySet ρ i) :=
  rfl

/-- Primal R-SVM objective
$\mathcal{P}(w) = \frac{1}{2}\|w\|^2 + C \sum_{i \in \iota} \ell_i^{\mathrm{rob}}(w)$. -/
noncomputable def robustSvmObj {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, robustLoss x y ρ i w

/-- Definitional unfolding of `robustSvmObj`. -/
theorem robustSvmObj_def {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ) (w : E) :
    robustSvmObj C x y ρ w = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * ∑ i : ι, robustLoss x y ρ i w := rfl

end PrimalDefinitions

section RobustLossAndStrongConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma abs_mul_inner_le_of_sign {y : ℝ} (hy : y = 1 ∨ y = -1) (w δ : E) :
    -y * ⟪w, δ⟫_ℝ ≤ ‖w‖ * ‖δ‖ := by
  have hyabs : |y| = 1 := by
    rcases hy with rfl | rfl <;> norm_num
  calc
    -y * ⟪w, δ⟫_ℝ ≤ |-y * ⟪w, δ⟫_ℝ| := le_abs_self _
    _ = |y| * |⟪w, δ⟫_ℝ| := by rw [abs_mul, abs_neg]
    _ = |⟪w, δ⟫_ℝ| := by rw [hyabs, one_mul]
    _ ≤ ‖w‖ * ‖δ‖ := abs_real_inner_le_norm w δ

/-- Explicit attainment witness in `uncertaintySet ρ i` realizing the worst-case perturbation
for `robustLoss`. -/
theorem exists_mem_uncertaintySet_robustLoss_eq {ι : Type*} {x : ι → E} {y ρ : ι → ℝ} {i : ι}
    (hy : y i = 1 ∨ y i = -1) (hρ : 0 ≤ ρ i) (w : E) :
    ∃ δ ∈ uncertaintySet ρ i,
      hingeLoss (1 - y i * linearScore w (x i + δ)) =
        hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖) := by
  by_cases hw : w = 0
  · refine ⟨0, by simp [hρ], ?_⟩
    simp [hw]
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hy2 : y i * y i = 1 := by
      rcases hy with h | h <;> simp [h]
    have hyabs : |y i| = 1 := by
      rcases hy with h | h <;> simp [h]
    let δ : E := (-y i * ρ i / ‖w‖) • w
    refine ⟨δ, ?_, ?_⟩
    · rw [mem_uncertaintySet_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
        hyabs, abs_of_nonneg hρ, abs_of_pos hwnorm]
      field_simp [hwnorm.ne']
      linarith
    · simp only [hingeLoss_apply, linearScore_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, δ]
      congr 1
      have hterm : y i * (-y i * ρ i / ‖w‖ * ‖w‖ ^ 2) = -(ρ i * ‖w‖) := by
        calc
          y i * (-y i * ρ i / ‖w‖ * ‖w‖ ^ 2)
              = -(y i * y i) * (ρ i * (‖w‖ ^ 2 / ‖w‖)) := by ring
          _ = -1 * (ρ i * ‖w‖) := by
              rw [hy2, sq, mul_div_cancel_right₀ _ hwnorm.ne']
          _ = -(ρ i * ‖w‖) := by ring
      linarith

/-- **Lemma 1**: for binary labels
$y_i \in \{-1, +1\}$ and uncertainty radius $\rho_i \ge 0$, the worst-case robust hinge loss
admits the closed form
$\ell_i^{\mathrm{rob}}(w) = [1 - y_i \langle w, \tilde{x}_i \rangle + \rho_i \|w\|]_+$. -/
theorem robustLoss_eq {ι : Type*} {x : ι → E} {y ρ : ι → ℝ} {i : ι}
    (hy : y i = 1 ∨ y i = -1) (hρ : 0 ≤ ρ i) (w : E) :
    robustLoss x y ρ i w = hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖) := by
  rw [robustLoss_def]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, ⟨0, by simp [hρ], rfl⟩⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      rw [mem_uncertaintySet_iff] at hδ
      apply hingeLoss_monotone
      simp only [linearScore_apply, inner_add_right]
      have hcs : -y i * ⟪w, δ⟫_ℝ ≤ ‖w‖ * ‖δ‖ := abs_mul_inner_le_of_sign hy w δ
      have hrad : ‖w‖ * ‖δ‖ ≤ ρ i * ‖w‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hδ (norm_nonneg w)
      linarith
  · obtain ⟨δ, hδ, heq⟩ := exists_mem_uncertaintySet_robustLoss_eq hy hρ w
    rw [← heq]
    refine le_csSup ?_ ⟨δ, hδ, rfl⟩
    refine ⟨hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖), ?_⟩
    rintro _ ⟨δ', hδ', rfl⟩
    rw [mem_uncertaintySet_iff] at hδ'
    apply hingeLoss_monotone
    simp only [linearScore_apply, inner_add_right]
    have hcs : -y i * ⟪w, δ'⟫_ℝ ≤ ‖w‖ * ‖δ'‖ := abs_mul_inner_le_of_sign hy w δ'
    have hrad : ‖w‖ * ‖δ'‖ ≤ ρ i * ‖w‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hδ' (norm_nonneg w)
    linarith

/-- **Theorem 1, Part 1**: closed-form
expression for the R-SVM primal objective
$\mathcal{P}(w) = \frac{1}{2}\|w\|^2 +
C \sum_{i \in \iota}
[1 - y_i \langle w, \tilde{x}_i \rangle + \rho_i \|w\|]_+$. -/
theorem robustSvmObj_eq_closedForm {ι : Type*} [Fintype ι] (C : ℝ) {x : ι → E} {y ρ : ι → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) (w : E) :
    robustSvmObj C x y ρ w =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 +
        C * ∑ i : ι, hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖) := by
  rw [robustSvmObj_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ robustLoss_eq (hy i) (hρ i) w

/-- Remark 1: when $\rho_i = 0$ for all $i$, the R-SVM objective
reduces identically to the classical soft-margin SVM objective $\mathcal{P}_0(w)$. -/
theorem robustSvmObj_zero_radius_eq_softSvmObj {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E)
    {y : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (w : E) :
    robustSvmObj C x y (fun _ ↦ 0) w = softSvmObj C x y w := by
  rw [robustSvmObj_eq_closedForm C hy (fun _ ↦ le_rfl) w, softSvmObj_def]
  simp

private lemma convexOn_robustHingeTerm (xi : E) (yi ρi : ℝ) (hρi : 0 ≤ ρi) :
    ConvexOn ℝ univ (fun w : E ↦ hingeLoss (1 - yi * linearScore w xi + ρi * ‖w‖)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [hingeLoss_apply, linearScore_apply, smul_eq_mul, inner_add_left,
    real_inner_smul_left]
  have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    calc
      ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = |a| * ‖u‖ + |b| * ‖v‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * ‖u‖ + b * ‖v‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hcomb :
      1 - yi * (a * ⟪u, xi⟫_ℝ + b * ⟪v, xi⟫_ℝ) + ρi * ‖a • u + b • v‖ ≤
        a * max (1 - yi * ⟪u, xi⟫_ℝ + ρi * ‖u‖) 0 +
          b * max (1 - yi * ⟪v, xi⟫_ℝ + ρi * ‖v‖) 0 := by
    have hu_le : 1 - yi * ⟪u, xi⟫_ℝ + ρi * ‖u‖ ≤ max (1 - yi * ⟪u, xi⟫_ℝ + ρi * ‖u‖) 0 :=
      le_max_left _ _
    have hv_le : 1 - yi * ⟪v, xi⟫_ℝ + ρi * ‖v‖ ≤ max (1 - yi * ⟪v, xi⟫_ℝ + ρi * ‖v‖) 0 :=
      le_max_left _ _
    have h1 :
        1 - yi * (a * ⟪u, xi⟫_ℝ + b * ⟪v, xi⟫_ℝ) + ρi * ‖a • u + b • v‖ ≤
          a * (1 - yi * ⟪u, xi⟫_ℝ + ρi * ‖u‖) + b * (1 - yi * ⟪v, xi⟫_ℝ + ρi * ‖v‖) := by
      have hρnorm : ρi * ‖a • u + b • v‖ ≤ ρi * (a * ‖u‖ + b * ‖v‖) :=
        mul_le_mul_of_nonneg_left hnorm hρi
      have hlin :
          1 - yi * (a * ⟪u, xi⟫_ℝ + b * ⟪v, xi⟫_ℝ) + ρi * (a * ‖u‖ + b * ‖v‖) =
            a * (1 - yi * ⟪u, xi⟫_ℝ + ρi * ‖u‖) + b * (1 - yi * ⟪v, xi⟫_ℝ + ρi * ‖v‖) := by
        calc
          1 - yi * (a * ⟪u, xi⟫_ℝ + b * ⟪v, xi⟫_ℝ) + ρi * (a * ‖u‖ + b * ‖v‖)
              = (a + b) * 1 - yi * (a * ⟪u, xi⟫_ℝ + b * ⟪v, xi⟫_ℝ) +
                  ρi * (a * ‖u‖ + b * ‖v‖) := by rw [hab, one_mul]
          _ = a * (1 - yi * ⟪u, xi⟫_ℝ + ρi * ‖u‖) +
                b * (1 - yi * ⟪v, xi⟫_ℝ + ρi * ‖v‖) := by ring
      linarith
    nlinarith
  have hnonneg :
      0 ≤ a * max (1 - yi * ⟪u, xi⟫_ℝ + ρi * ‖u‖) 0 +
        b * max (1 - yi * ⟪v, xi⟫_ℝ + ρi * ‖v‖) 0 := by
    have := le_max_right (1 - yi * ⟪u, xi⟫_ℝ + ρi * ‖u‖) 0
    have := le_max_right (1 - yi * ⟪v, xi⟫_ℝ + ρi * ‖v‖) 0
    nlinarith
  exact max_le hcomb hnonneg

/-- **Theorem 1, Part 2**: for $C \ge 0$, binary labels
$y_i \in \{-1, +1\}$, and radii $\rho_i \ge 0$, the R-SVM primal objective $\mathcal{P}(w)$ is
$1$-strongly convex on the entire space. -/
theorem strongConvexOn_robustSvmObj {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) {x : ι → E}
    {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) :
    StrongConvexOn univ 1 (robustSvmObj C x y ρ) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : ∀ w : E,
      robustSvmObj C x y ρ w - 1 / (2 : ℝ) * ‖w‖ ^ 2 =
        C * ∑ i : ι, hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖) := by
    intro w
    rw [robustSvmObj_eq_closedForm C hy hρ w]
    ring
  rw [hdiff, hdiff, hdiff]
  have hsum :
      ∑ i : ι, hingeLoss (1 - y i * linearScore (a • u + b • v) (x i) + ρ i * ‖a • u + b • v‖) ≤
        a * ∑ i : ι, hingeLoss (1 - y i * linearScore u (x i) + ρ i * ‖u‖) +
          b * ∑ i : ι, hingeLoss (1 - y i * linearScore v (x i) + ρ i * ‖v‖) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [smul_eq_mul] using
      (convexOn_robustHingeTerm (x i) (y i) (ρ i) (hρ i)).2 (mem_univ u) (mem_univ v) ha hb hab
  exact (mul_le_mul_of_nonneg_left hsum hC).trans_eq (by ring)

/-- Continuity of the R-SVM primal objective $\mathcal{P}(w)$. -/
theorem continuous_robustSvmObj {ι : Type*} [Fintype ι] (C : ℝ) {x : ι → E} {y ρ : ι → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) :
    Continuous (robustSvmObj C x y ρ) := by
  have heq : robustSvmObj C x y ρ = fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 +
      C * ∑ i : ι, max (1 - y i * ⟪w, x i⟫_ℝ + ρ i * ‖w‖) 0 := by
    ext w
    rw [robustSvmObj_eq_closedForm C hy hρ w]
    simp [hingeLoss_apply, linearScore_apply]
  rw [heq]
  fun_prop

/-- Quadratic lower bound $\frac{1}{2}\|w\|^2 \le \mathcal{P}(w)$ for $C \ge 0$. -/
theorem half_norm_sq_le_robustSvmObj {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) {x : ι → E}
    {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) (w : E) :
    (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ robustSvmObj C x y ρ w := by
  rw [robustSvmObj_eq_closedForm C hy hρ w]
  have hsum : 0 ≤ ∑ i : ι, hingeLoss (1 - y i * linearScore w (x i) + ρ i * ‖w‖) :=
    Finset.sum_nonneg fun i _ ↦ hingeLoss_nonneg _
  nlinarith

/-- Uniqueness of the global minimizer of $\mathcal{P}(w)$ by strict convexity. -/
theorem unique_isMinOn_robustSvmObj {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) {x : ι → E}
    {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) {w₁ w₂ : E}
    (h₁ : IsMinOn (robustSvmObj C x y ρ) univ w₁)
    (h₂ : IsMinOn (robustSvmObj C x y ρ) univ w₂) :
    w₁ = w₂ := by
  have hsc : StrictConvexOn ℝ univ (robustSvmObj C x y ρ) :=
    (strongConvexOn_robustSvmObj hC hy hρ).strictConvexOn zero_lt_one
  by_contra hne
  have hmid : robustSvmObj C x y ρ ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) <
      (1 / 2 : ℝ) * robustSvmObj C x y ρ w₁ + (1 / 2 : ℝ) * robustSvmObj C x y ρ w₂ :=
    hsc.2 (mem_univ w₁) (mem_univ w₂) hne (by norm_num) (by norm_num) (by norm_num)
  have hle₁ :
      robustSvmObj C x y ρ w₁ ≤ robustSvmObj C x y ρ ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) :=
    h₁ (mem_univ _)
  have hle₂ : robustSvmObj C x y ρ w₂ ≤ robustSvmObj C x y ρ w₁ := h₂ (mem_univ _)
  linarith

/-- Existence of a global minimizer of $\mathcal{P}(w)$ on any complete real inner product space
(in particular on $\mathbb{R}^d$). -/
theorem exists_isMinOn_robustSvmObj [CompleteSpace E] {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) :
    ∃ wStar : E, IsMinOn (robustSvmObj C x y ρ) univ wStar := by
  let f := robustSvmObj C x y ρ
  have hbdd : BddBelow (range f) := ⟨0, by
    rintro _ ⟨w, rfl⟩
    exact le_trans (by positivity) (half_norm_sq_le_robustSvmObj hC hy hρ w)⟩
  let m : ℝ := sInf (range f)
  have hm_le : ∀ w : E, m ≤ f w := fun w ↦ csInf_le hbdd ⟨w, rfl⟩
  have hex : ∀ n : ℕ, ∃ w : E, f w < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := exists_lt_of_csInf_lt (range_nonempty f) hlt
    exact ⟨w, hw⟩
  choose u hu using hex
  have hstrong : StrongConvexOn univ 1 f := strongConvexOn_robustSvmObj hC hy hρ
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε ^ 2)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hb : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hconv := hstrong.2 (mem_univ (u p)) (mem_univ (u q)) ha hb hab
    have hmid : m ≤ f ((1 / 2 : ℝ) • u p + (1 / 2 : ℝ) • u q) := hm_le _
    have hsq : ‖u p - u q‖ ^ 2 ≤ 4 * (f (u p) - m) + 4 * (f (u q) - m) := by
      simp only [smul_eq_mul] at hconv
      linarith
    have hp_lt : f (u p) - m < 1 / ((N : ℝ) + 1) := by
      have h1 : (N : ℝ) + 1 ≤ (p : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hp
      have h2 : 1 / ((p : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h1
      linarith [hu p]
    have hq_lt : f (u q) - m < 1 / ((N : ℝ) + 1) := by
      have h1 : (N : ℝ) + 1 ≤ (q : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hq
      have h2 : 1 / ((q : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h1
      linarith [hu q]
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hbound : 8 / ((N : ℝ) + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ hNpos]
      have hN' : 8 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN
      nlinarith
    have hdist_sq : dist (u p) (u q) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm]
      have hsum8 : 4 * (f (u p) - m) + 4 * (f (u q) - m) < 8 / ((N : ℝ) + 1) := by
        calc
          4 * (f (u p) - m) + 4 * (f (u q) - m)
              < 4 * (1 / ((N : ℝ) + 1)) + 4 * (1 / ((N : ℝ) + 1)) := by linarith
          _ = 8 / ((N : ℝ) + 1) := by ring
      linarith
    nlinarith [dist_nonneg (x := u p) (y := u q)]
  obtain ⟨wStar, hwStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont : Continuous f := continuous_robustSvmObj C hy hρ
  have hlim : f wStar = m :=
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hwStar) <|
      tendsto_iff_norm_sub_tendsto_zero.mpr <| by
        refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
          (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
        · simp only [Function.comp_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hm_le (u n)))]
          linarith [hu n]
        · exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨wStar, fun w _ ↦ ?_⟩
  change f wStar ≤ f w
  rw [hlim]
  exact hm_le w

end RobustLossAndStrongConvexity

end Papers.arxiv_2603_25221

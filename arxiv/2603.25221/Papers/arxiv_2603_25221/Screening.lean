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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_25221.Duality

import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Ideal and Practical GAP-Ball Safe Screening Rules for Robust SVMs

This module formalizes Section 4 of Tan-Hau Nguyen, Thu-Le Tran, and
Kien Trung Nguyen, *Gap Safe Screening Rules for Fast Training of Robust Support Vector Machines
under Feature Noise* (`arXiv:2603.25221v1`), together with an explicit non-degenerate
2-dimensional intended-domain witness:

1. **Robust margin and ideal safe screening**: `robustMargin`, Lemma 2
   (, `dual_eq_zero_imp_one_le_robustMargin`,
   `dual_mem_Ioo_imp_robustMargin_eq_one`, `dual_eq_C_imp_robustMargin_le_one`), and Theorem 3
   (, `ideal_safe_screen_zero`, `ideal_safe_screen_C`).
2. **Strong convexity quadratic bound and GAP safe ball**: Lemma 3 (,
   `robustSvmObj_sub_opt_ge_half_norm_sq`), `dualityGap`, `gapSafeRadius`, and Lemma 4
   (, `mem_closedBall_gapSafe`).
3. **Deterministic margin bounds and practical safe screening rules**: `safeMarginLB`,
   `safeMarginUB`, Lemma 5 (, `safeMarginLB_le_robustMargin`,
   `robustMargin_le_safeMarginUB`), and Theorem 4 (,
   `practical_safe_screen_zero`, `practical_safe_screen_C`).
4. **Safe sample partition, active-set invariance, and dynamic screening**: `inactiveSet`,
   `saturatedSet`, `freeSet`, `activeSet`, `dualObj_eq_of_isSafePartition`,
   `dynamicScreenStep`, and `dynamicScreenStep_preserves_safety`.
5. **Concrete 2D intended-domain witness**: `rsvm2d_safe_screening_witness` on
   `EuclideanSpace ℝ (Fin 2)` simultaneously instantiating support vectors on the margin, a
   safely eliminated inactive sample (`LB > 1`), and a safely identified margin violator (`UB < 1`).

## Main declarations

- `Papers.arxiv_2603_25221.robustMargin`,
  `Papers.arxiv_2603_25221.dual_eq_zero_imp_one_le_robustMargin`,
  `Papers.arxiv_2603_25221.dual_mem_Ioo_imp_robustMargin_eq_one`,
  `Papers.arxiv_2603_25221.dual_eq_C_imp_robustMargin_le_one`.
- `Papers.arxiv_2603_25221.ideal_safe_screen_zero`,
  `Papers.arxiv_2603_25221.ideal_safe_screen_C`.
- `Papers.arxiv_2603_25221.robustSvmObj_sub_opt_ge_half_norm_sq`,
  `Papers.arxiv_2603_25221.dualityGap`, `Papers.arxiv_2603_25221.gapSafeRadius`,
  `Papers.arxiv_2603_25221.mem_closedBall_gapSafe`.
- `Papers.arxiv_2603_25221.safeMarginLB`, `Papers.arxiv_2603_25221.safeMarginUB`,
  `Papers.arxiv_2603_25221.safeMarginLB_le_robustMargin`,
  `Papers.arxiv_2603_25221.robustMargin_le_safeMarginUB`,
  `Papers.arxiv_2603_25221.practical_safe_screen_zero`,
  `Papers.arxiv_2603_25221.practical_safe_screen_C`.
- `Papers.arxiv_2603_25221.inactiveSet`, `Papers.arxiv_2603_25221.saturatedSet`,
  `Papers.arxiv_2603_25221.freeSet`, `Papers.arxiv_2603_25221.activeSet`,
  `Papers.arxiv_2603_25221.dualObj_eq_of_isSafePartition`,
  `Papers.arxiv_2603_25221.dynamicScreenStep`,
  `Papers.arxiv_2603_25221.dynamicScreenStep_preserves_safety`.
- `Papers.arxiv_2603_25221.rsvm2d_safe_screening_witness`.

## Source correspondence

From `doc2-main.tex` (`arXiv:2603.25221v1`, Section 4,
):

- , : `robustMargin`,
  `dual_eq_zero_imp_one_le_robustMargin`, `dual_mem_Ioo_imp_robustMargin_eq_one`,
  `dual_eq_C_imp_robustMargin_le_one`.
- : `ideal_safe_screen_zero`, `ideal_safe_screen_C`.
- , :
  `robustSvmObj_sub_opt_ge_half_norm_sq`.
- , : `dualityGap`, `gapSafeRadius`,
  `dualityGap_nonneg`, `mem_closedBall_gapSafe`.
- , , ,
  : `safeMarginLB`, `safeMarginUB`,
  `safeMarginLB_le_robustMargin`, `robustMargin_le_safeMarginUB`.
- : `practical_safe_screen_zero`, `practical_safe_screen_C`.
- : `inactiveSet`, `saturatedSet`, `freeSet`, `activeSet`,
  `disjoint_inactiveSet_saturatedSet`, `activeSet_eq_compl_inactiveSet`,
  `dualObj_eq_of_isSafePartition`.
- : `IsSafePartition`, `isSafePartition_gapSafe`,
  `dynamicScreenStep`, `dynamicScreenStep_preserves_safety`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_25221

open Set
open scoped BigOperators InnerProductSpace

section IdealSafeScreening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Robust classification margin $\psi_i(w) = y_i \langle w, \tilde{x}_i \rangle - \rho_i \|w\|$. -/
def robustMargin {ι : Type*} (w : E) (x : ι → E) (y ρ : ι → ℝ) (i : ι) : ℝ :=
  y i * linearScore w (x i) - ρ i * ‖w‖

/-- Definitional unfolding of `robustMargin`. -/
theorem robustMargin_def {ι : Type*} (w : E) (x : ι → E) (y ρ : ι → ℝ) (i : ι) :
    robustMargin w x y ρ i = y i * linearScore w (x i) - ρ i * ‖w‖ := rfl

/-- Evaluation lemma for `robustMargin`. -/
@[simp, grind =]
theorem robustMargin_apply {ι : Type*} (w : E) (x : ι → E) (y ρ : ι → ℝ) (i : ι) :
    robustMargin w x y ρ i = y i * linearScore w (x i) - ρ i * ‖w‖ := rfl

private lemma dual_mul_one_sub_robustMargin_eq {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    (i : ι) :
    αStar i * (1 - robustMargin wStar x y ρ i) =
      C * max (1 - robustMargin wStar x y ρ i) 0 := by
  obtain ⟨α₀, hα₀, hgap₀, _⟩ := strong_duality_of_isMinOn hC hy hρ hwStar
  have hle₁ : dualObj x y ρ αStar ≤ robustSvmObj C x y ρ wStar :=
    weak_duality_primal hy hρ wStar hαStar
  have hle₂ : robustSvmObj C x y ρ wStar ≤ dualObj x y ρ αStar := by
    rw [← hgap₀]
    exact hαMax hα₀
  have hgap : dualObj x y ρ αStar = robustSvmObj C x y ρ wStar := le_antisymm hle₁ hle₂
  have hcs := (isKktTuple_of_zero_duality_gap hy hρ hαStar hgap).2.1 i
  have hlin :
      1 - y i * linearScore wStar (x i) + ρ i * ‖wStar‖ =
        1 - robustMargin wStar x y ρ i := by
    rw [robustMargin_apply]
    ring
  rw [hlin, hingeLoss_apply] at hcs
  exact hcs

/-- **Lemma 2, Case 1**: for $C > 0$, if $\alpha_i^\star = 0$ at
optimality, then $\psi_i^\star \ge 1$. -/
theorem dual_eq_zero_imp_one_le_robustMargin {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    {i : ι} (hαi : αStar i = 0) :
    1 ≤ robustMargin wStar x y ρ i := by
  have hcs := dual_mul_one_sub_robustMargin_eq hC.le hy hρ hwStar hαStar hαMax i
  rw [hαi, zero_mul] at hcs
  have hmax0 : max (1 - robustMargin wStar x y ρ i) 0 = 0 :=
    (mul_eq_zero.mp hcs.symm).resolve_left hC.ne'
  have hle : 1 - robustMargin wStar x y ρ i ≤ 0 := by
    have := le_max_left (1 - robustMargin wStar x y ρ i) 0
    linarith
  linarith

/-- **Lemma 2, Case 2**: if $0 < \alpha_i^\star < C$ at
optimality, then $\psi_i^\star = 1$. -/
theorem dual_mem_Ioo_imp_robustMargin_eq_one {ι : Type*} [Fintype ι] {C : ℝ}
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    {i : ι} (hpos : 0 < αStar i) (hltC : αStar i < C) :
    robustMargin wStar x y ρ i = 1 := by
  have hC : 0 ≤ C := le_of_lt (lt_trans hpos hltC)
  have hcs := dual_mul_one_sub_robustMargin_eq hC hy hρ hwStar hαStar hαMax i
  by_cases hm : 0 ≤ 1 - robustMargin wStar x y ρ i
  · rw [max_eq_left hm] at hcs
    have hzero : (αStar i - C) * (1 - robustMargin wStar x y ρ i) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hneC | h1
    · linarith
    · linarith
  · push Not at hm
    rw [max_eq_right hm.le, mul_zero] at hcs
    rcases mul_eq_zero.mp hcs with h0 | h1
    · linarith
    · linarith

/-- **Lemma 2, Case 3**: for $C > 0$, if $\alpha_i^\star = C$ at
optimality, then $\psi_i^\star \le 1$. -/
theorem dual_eq_C_imp_robustMargin_le_one {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    {i : ι} (hαi : αStar i = C) :
    robustMargin wStar x y ρ i ≤ 1 := by
  have hcs := dual_mul_one_sub_robustMargin_eq hC.le hy hρ hwStar hαStar hαMax i
  rw [hαi] at hcs
  have heq : 1 - robustMargin wStar x y ρ i = max (1 - robustMargin wStar x y ρ i) 0 :=
    mul_left_cancel₀ hC.ne' hcs
  have hnonneg : 0 ≤ 1 - robustMargin wStar x y ρ i := by
    rw [heq]
    exact le_max_right _ _
  linarith

/-- **Theorem 3, Part 1 (Ideal Safe Screening — Inactive)**: if
$\psi_i^\star > 1$, then $\alpha_i^\star = 0$. -/
theorem ideal_safe_screen_zero {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    {i : ι} (hgt : 1 < robustMargin wStar x y ρ i) :
    αStar i = 0 := by
  have hbox := mem_dualBox_iff.mp hαStar i
  rcases eq_or_lt_of_le hbox.1 with h0 | hpos
  · exact h0.symm
  · rcases eq_or_lt_of_le hbox.2 with hCeq | hltC
    · have hle := dual_eq_C_imp_robustMargin_le_one hC hy hρ hwStar hαStar hαMax hCeq
      linarith
    · have heq := dual_mem_Ioo_imp_robustMargin_eq_one hy hρ hwStar hαStar hαMax hpos hltC
      linarith

/-- **Theorem 3, Part 2 (Ideal Safe Screening — Saturated)**: if
$\psi_i^\star < 1$, then $\alpha_i^\star = C$. -/
theorem ideal_safe_screen_C {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    {i : ι} (hlt : robustMargin wStar x y ρ i < 1) :
    αStar i = C := by
  have hbox := mem_dualBox_iff.mp hαStar i
  rcases eq_or_lt_of_le hbox.2 with hCeq | hltC
  · exact hCeq
  · rcases eq_or_lt_of_le hbox.1 with h0 | hpos
    · have hge := dual_eq_zero_imp_one_le_robustMargin hC hy hρ hwStar hαStar hαMax h0.symm
      linarith
    · have heq := dual_mem_Ioo_imp_robustMargin_eq_one hy hρ hwStar hαStar hαMax hpos hltC
      linarith

end IdealSafeScreening

section GapBallAndPracticalScreening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3**: by $1$-strong
convexity of $\mathcal{P}$, at any global minimizer $w^\star$,
$\mathcal{P}(w) \ge \mathcal{P}(w^\star) + \frac{1}{2}\|w - w^\star\|^2$ for all $w \in E$. -/
theorem robustSvmObj_sub_opt_ge_half_norm_sq {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar) (w : E) :
    robustSvmObj C x y ρ wStar + (1 / 2 : ℝ) * ‖w - wStar‖ ^ 2 ≤
      robustSvmObj C x y ρ w := by
  have h := (strongConvexOn_robustSvmObj hC hy hρ).half_mul_norm_sub_sq_le_of_isMin hwStar w
  linarith

/-- Primal--dual gap $\mathrm{G}(w, \alpha) = \mathcal{P}(w) - \mathcal{D}(\alpha)$. -/
noncomputable def dualityGap {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (α : ι → ℝ) : ℝ :=
  robustSvmObj C x y ρ w - dualObj x y ρ α

/-- Definitional unfolding of `dualityGap`. -/
theorem dualityGap_def {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (α : ι → ℝ) :
    dualityGap C x y ρ w α = robustSvmObj C x y ρ w - dualObj x y ρ α := rfl

/-- Nonnegativity of `dualityGap` for dual-feasible $\alpha \in [0, C]^\iota$. -/
theorem dualityGap_nonneg {ι : Type*} [Fintype ι] {C : ℝ} {x : ι → E} {y ρ : ι → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i) (w : E)
    {α : ι → ℝ} (hα : α ∈ dualBox C) :
    0 ≤ dualityGap C x y ρ w α :=
  sub_nonneg.mpr (weak_duality_primal hy hρ w hα)

/-- GAP safe ball radius $R = \sqrt{2 \cdot \mathrm{G}(w, \alpha)}$. -/
noncomputable def gapSafeRadius {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (α : ι → ℝ) : ℝ :=
  Real.sqrt (2 * dualityGap C x y ρ w α)

/-- Definitional unfolding of `gapSafeRadius`. -/
theorem gapSafeRadius_def {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (α : ι → ℝ) :
    gapSafeRadius C x y ρ w α = Real.sqrt (2 * dualityGap C x y ρ w α) := rfl

/-- Nonnegativity of `gapSafeRadius`. -/
theorem gapSafeRadius_nonneg {ι : Type*} [Fintype ι] (C : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (w : E) (α : ι → ℝ) :
    0 ≤ gapSafeRadius C x y ρ w α :=
  Real.sqrt_nonneg _

/-- **Lemma 4 (GAP Safe Ball)**: for any
$w^{(k)} \in E$ and any dual feasible $\alpha^{(k)} \in [0, C]^\iota$, the optimal primal
solution $w^\star$ lies in the closed Euclidean ball
$\Theta(w^{(k)}, \sqrt{2 (\mathcal{P}(w^{(k)}) - \mathcal{D}(\alpha^{(k)}))})$. -/
theorem mem_closedBall_gapSafe {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (w_k : E) {α_k : ι → ℝ} (hα_k : α_k ∈ dualBox C) :
    wStar ∈ Metric.closedBall w_k (gapSafeRadius C x y ρ w_k α_k) := by
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, gapSafeRadius_def, Real.le_sqrt
    (norm_nonneg _) (mul_nonneg (by norm_num) (dualityGap_nonneg hy hρ w_k hα_k)), dualityGap_def]
  have hsc := robustSvmObj_sub_opt_ge_half_norm_sq hC hy hρ hwStar w_k
  have hweak := weak_duality_primal (x := x) hy hρ wStar hα_k
  linarith

/-- Lower safe margin bound:
$\mathrm{LB}_i = y_i \langle w^{(k)}, \tilde{x}_i \rangle - \rho_i(\|w^{(k)}\| + R^{(k)}) -
R^{(k)} \|\tilde{x}_i\|$. -/
def safeMarginLB {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ) (i : ι) : ℝ :=
  y i * linearScore w_k (x i) - ρ i * (‖w_k‖ + R_k) - R_k * ‖x i‖

/-- Definitional unfolding of `safeMarginLB`. -/
theorem safeMarginLB_def {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ) (i : ι) :
    safeMarginLB w_k R_k x y ρ i =
      y i * linearScore w_k (x i) - ρ i * (‖w_k‖ + R_k) - R_k * ‖x i‖ := rfl

/-- Upper safe margin bound:
$\mathrm{UB}_i = y_i \langle w^{(k)}, \tilde{x}_i \rangle - \rho_i \max(\|w^{(k)}\| - R^{(k)}, 0) +
R^{(k)} \|\tilde{x}_i\|$. -/
def safeMarginUB {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ) (i : ι) : ℝ :=
  y i * linearScore w_k (x i) - ρ i * max (‖w_k‖ - R_k) 0 + R_k * ‖x i‖

/-- Definitional unfolding of `safeMarginUB`. -/
theorem safeMarginUB_def {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ) (i : ι) :
    safeMarginUB w_k R_k x y ρ i =
      y i * linearScore w_k (x i) - ρ i * max (‖w_k‖ - R_k) 0 + R_k * ‖x i‖ := rfl

/-- Ordering $\mathrm{LB}_i \le \mathrm{UB}_i$ whenever $R^{(k)} \ge 0$ and $\rho_i \ge 0$. -/
theorem safeMarginLB_le_safeMarginUB {ι : Type*} (w_k : E) {R_k : ℝ} (hR : 0 ≤ R_k)
    (x : ι → E) (y ρ : ι → ℝ) {i : ι} (hρ : 0 ≤ ρ i) :
    safeMarginLB w_k R_k x y ρ i ≤ safeMarginUB w_k R_k x y ρ i := by
  rw [safeMarginLB_def, safeMarginUB_def]
  have hmax : max (‖w_k‖ - R_k) 0 ≤ ‖w_k‖ + R_k := by
    refine max_le ?_ ?_
    · linarith
    · linarith [norm_nonneg w_k]
  have h1 : ρ i * max (‖w_k‖ - R_k) 0 ≤ ρ i * (‖w_k‖ + R_k) :=
    mul_le_mul_of_nonneg_left hmax hρ
  have h2 : 0 ≤ R_k * ‖x i‖ := mul_nonneg hR (norm_nonneg _)
  linarith

/-- **Lemma 5, Lower Bound**:
for every $w \in \Theta(w^{(k)}, R^{(k)})$, $\mathrm{LB}_i \le \psi_i(w)$. -/
theorem safeMarginLB_le_robustMargin {ι : Type*} {w_k w : E} {R_k : ℝ}
    (hw : w ∈ Metric.closedBall w_k R_k) {x : ι → E} {y ρ : ι → ℝ} {i : ι}
    (hy : y i = 1 ∨ y i = -1) (hρ : 0 ≤ ρ i) :
    safeMarginLB w_k R_k x y ρ i ≤ robustMargin w x y ρ i := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [safeMarginLB_def, robustMargin_def, linearScore_apply, linearScore_apply]
  have hyabs : |y i| = 1 := by rcases hy with h | h <;> simp [h]
  have hinner_split : y i * ⟪w, x i⟫_ℝ = y i * ⟪w_k, x i⟫_ℝ + y i * ⟪w - w_k, x i⟫_ℝ := by
    have : w = w_k + (w - w_k) := (add_sub_cancel w_k w).symm
    conv_lhs => rw [this, inner_add_left]
    ring
  have hcs : -y i * ⟪w - w_k, x i⟫_ℝ ≤ R_k * ‖x i‖ := by
    calc
      -y i * ⟪w - w_k, x i⟫_ℝ ≤ |-y i * ⟪w - w_k, x i⟫_ℝ| := le_abs_self _
      _ = |y i| * |⟪w - w_k, x i⟫_ℝ| := by rw [abs_mul, abs_neg]
      _ = |⟪w - w_k, x i⟫_ℝ| := by rw [hyabs, one_mul]
      _ ≤ ‖w - w_k‖ * ‖x i‖ := abs_real_inner_le_norm (w - w_k) (x i)
      _ ≤ R_k * ‖x i‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hnorm_le : ‖w‖ ≤ ‖w_k‖ + R_k := by
    calc
      ‖w‖ = ‖w_k + (w - w_k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w_k‖ + ‖w - w_k‖ := norm_add_le _ _
      _ ≤ ‖w_k‖ + R_k := by linarith
  have hρ_le : ρ i * ‖w‖ ≤ ρ i * (‖w_k‖ + R_k) := mul_le_mul_of_nonneg_left hnorm_le hρ
  linarith

/-- **Lemma 5, Upper Bound**:
for every $w \in \Theta(w^{(k)}, R^{(k)})$, $\psi_i(w) \le \mathrm{UB}_i$. -/
theorem robustMargin_le_safeMarginUB {ι : Type*} {w_k w : E} {R_k : ℝ}
    (hw : w ∈ Metric.closedBall w_k R_k) {x : ι → E} {y ρ : ι → ℝ} {i : ι}
    (hy : y i = 1 ∨ y i = -1) (hρ : 0 ≤ ρ i) :
    robustMargin w x y ρ i ≤ safeMarginUB w_k R_k x y ρ i := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [safeMarginUB_def, robustMargin_def, linearScore_apply, linearScore_apply]
  have hyabs : |y i| = 1 := by rcases hy with h | h <;> simp [h]
  have hinner_split : y i * ⟪w, x i⟫_ℝ = y i * ⟪w_k, x i⟫_ℝ + y i * ⟪w - w_k, x i⟫_ℝ := by
    have : w = w_k + (w - w_k) := (add_sub_cancel w_k w).symm
    conv_lhs => rw [this, inner_add_left]
    ring
  have hcs : y i * ⟪w - w_k, x i⟫_ℝ ≤ R_k * ‖x i‖ := by
    calc
      y i * ⟪w - w_k, x i⟫_ℝ ≤ |y i * ⟪w - w_k, x i⟫_ℝ| := le_abs_self _
      _ = |y i| * |⟪w - w_k, x i⟫_ℝ| := abs_mul _ _
      _ = |⟪w - w_k, x i⟫_ℝ| := by rw [hyabs, one_mul]
      _ ≤ ‖w - w_k‖ * ‖x i‖ := abs_real_inner_le_norm (w - w_k) (x i)
      _ ≤ R_k * ‖x i‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hnorm_ge : max (‖w_k‖ - R_k) 0 ≤ ‖w‖ := by
    refine max_le ?_ (norm_nonneg w)
    have htri : ‖w_k‖ ≤ ‖w‖ + ‖w - w_k‖ := by
      calc
        ‖w_k‖ = ‖w - (w - w_k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖w‖ + ‖w - w_k‖ := norm_sub_le _ _
    linarith
  have hρ_ge : ρ i * max (‖w_k‖ - R_k) 0 ≤ ρ i * ‖w‖ :=
    mul_le_mul_of_nonneg_left hnorm_ge hρ
  linarith

/-- **Theorem 4, Part 1 (Practical Safe Screening — Inactive)**:
if $\mathrm{LB}_i > 1$ over the GAP ball, then sample $i$ is guaranteed inactive at optimality
($\alpha_i^\star = 0$). -/
theorem practical_safe_screen_zero {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    (w_k : E) {α_k : ι → ℝ} (hα_k : α_k ∈ dualBox C) {i : ι}
    (hlb : 1 < safeMarginLB w_k (gapSafeRadius C x y ρ w_k α_k) x y ρ i) :
    αStar i = 0 := by
  have hball := mem_closedBall_gapSafe hC.le hy hρ hwStar w_k hα_k
  have hle := safeMarginLB_le_robustMargin (x := x) hball (hy i) (hρ i)
  exact ideal_safe_screen_zero hC hy hρ hwStar hαStar hαMax (lt_of_lt_of_le hlb hle)

/-- **Theorem 4, Part 2 (Practical Safe Screening — Saturated)**:
if $\mathrm{UB}_i < 1$ over the GAP ball, then sample $i$ is guaranteed saturated at optimality
($\alpha_i^\star = C$). -/
theorem practical_safe_screen_C {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    (w_k : E) {α_k : ι → ℝ} (hα_k : α_k ∈ dualBox C) {i : ι}
    (hub : safeMarginUB w_k (gapSafeRadius C x y ρ w_k α_k) x y ρ i < 1) :
    αStar i = C := by
  have hball := mem_closedBall_gapSafe hC.le hy hρ hwStar w_k hα_k
  have hle := robustMargin_le_safeMarginUB (x := x) hball (hy i) (hρ i)
  exact ideal_safe_screen_C hC hy hρ hwStar hαStar hαMax (lt_of_le_of_lt hle hub)

end GapBallAndPracticalScreening

section SafePartitionAndDynamicScreening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Screened inactive set $\mathcal{R} = \{i \mid \mathrm{LB}_i > 1\}$. -/
def inactiveSet {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ) : Set ι :=
  {i : ι | 1 < safeMarginLB w_k R_k x y ρ i}

/-- Screened saturated set $\mathcal{S} = \{i \mid \mathrm{UB}_i < 1\}$. -/
def saturatedSet {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ) : Set ι :=
  {i : ι | safeMarginUB w_k R_k x y ρ i < 1}

/-- Undecided free set $\mathcal{F} = \mathcal{N} \setminus (\mathcal{R} \cup \mathcal{S})$. -/
def freeSet {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ) : Set ι :=
  univ \ (inactiveSet w_k R_k x y ρ ∪ saturatedSet w_k R_k x y ρ)

/-- Active set $\mathcal{A} = \mathcal{S} \cup \mathcal{F}$. -/
def activeSet {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ) : Set ι :=
  saturatedSet w_k R_k x y ρ ∪ freeSet w_k R_k x y ρ

/-- Disjointness of $\mathcal{R}$ and $\mathcal{S}$ whenever $R^{(k)} \ge 0$ and $\rho_i \ge 0$. -/
theorem disjoint_inactiveSet_saturatedSet {ι : Type*} (w_k : E) {R_k : ℝ} (hR : 0 ≤ R_k)
    (x : ι → E) (y ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    Disjoint (inactiveSet w_k R_k x y ρ) (saturatedSet w_k R_k x y ρ) := by
  rw [Set.disjoint_left]
  intro i hR_mem hS_mem
  have hle := safeMarginLB_le_safeMarginUB w_k hR x y ρ (hρ i)
  change 1 < safeMarginLB w_k R_k x y ρ i at hR_mem
  change safeMarginUB w_k R_k x y ρ i < 1 at hS_mem
  linarith

/-- Exact complement identity $\mathcal{A} = \mathcal{N} \setminus \mathcal{R}$. -/
theorem activeSet_eq_compl_inactiveSet {ι : Type*} (w_k : E) {R_k : ℝ} (hR : 0 ≤ R_k)
    (x : ι → E) (y ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    activeSet w_k R_k x y ρ = univ \ inactiveSet w_k R_k x y ρ := by
  ext i
  simp only [activeSet, freeSet, mem_union, mem_sdiff, mem_univ, true_and, not_or]
  constructor
  · rintro (hS | ⟨hnotR, _⟩)
    · exact fun hR_mem ↦
        Set.disjoint_left.mp (disjoint_inactiveSet_saturatedSet w_k hR x y ρ hρ) hR_mem hS
    · exact hnotR
  · intro hnotR
    by_cases hS : i ∈ saturatedSet w_k R_k x y ρ
    · exact Or.inl hS
    · exact Or.inr ⟨hnotR, hS⟩

/-- Safety predicate for a tri-partition $(\mathcal{R}, \mathcal{S}, \mathcal{F})$ with respect to
a dual optimal solution $\alpha^\star$. -/
def IsSafePartition {ι : Type*} (C : ℝ) (αStar : ι → ℝ) (R S F : Set ι) : Prop :=
  (∀ i ∈ R, αStar i = 0) ∧
    (∀ i ∈ S, αStar i = C) ∧
    R ∪ S ∪ F = univ ∧
    Disjoint R S ∧ Disjoint R F ∧ Disjoint S F

/-- The GAP-ball tri-partition $(\mathcal{R}^{(k)}, \mathcal{S}^{(k)}, \mathcal{F}^{(k)})$ is
always a safe partition at optimality. -/
theorem isSafePartition_gapSafe {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    (w_k : E) {α_k : ι → ℝ} (hα_k : α_k ∈ dualBox C) :
    IsSafePartition C αStar
      (inactiveSet w_k (gapSafeRadius C x y ρ w_k α_k) x y ρ)
      (saturatedSet w_k (gapSafeRadius C x y ρ w_k α_k) x y ρ)
      (freeSet w_k (gapSafeRadius C x y ρ w_k α_k) x y ρ) := by
  set R_k := gapSafeRadius C x y ρ w_k α_k
  have hR_nn : 0 ≤ R_k := gapSafeRadius_nonneg C x y ρ w_k α_k
  refine ⟨fun i hi ↦ practical_safe_screen_zero hC hy hρ hwStar hαStar hαMax w_k hα_k hi,
    fun i hi ↦ practical_safe_screen_C hC hy hρ hwStar hαStar hαMax w_k hα_k hi, ?_,
    disjoint_inactiveSet_saturatedSet w_k hR_nn x y ρ hρ, ?_, ?_⟩
  · ext i
    simp only [freeSet, mem_union, mem_sdiff, mem_univ, true_and, iff_true]
    tauto
  · rw [Set.disjoint_left]
    intro i hR_mem hF_mem
    exact hF_mem.2 (Or.inl hR_mem)
  · rw [Set.disjoint_left]
    intro i hS_mem hF_mem
    exact hF_mem.2 (Or.inr hS_mem)

/-- **Active-set invariance**: fixing $i \in \mathcal{R}$ to
$\alpha_i = 0$ and $i \in \mathcal{S}$ to $\alpha_i = C$ preserves $d(\alpha)$, $s(\alpha)$,
$w(\alpha)$, and $\mathcal{D}(\alpha)$ identically. -/
theorem dualObj_eq_of_isSafePartition {ι : Type*} [Fintype ι] {C : ℝ}
    (x : ι → E) (y ρ : ι → ℝ) {αStar α : ι → ℝ} {R S F : Set ι}
    (hsafe : IsSafePartition C αStar R S F)
    (hR_zero : ∀ i ∈ R, α i = 0)
    (hS_C : ∀ i ∈ S, α i = C)
    (hF_eq : ∀ i ∈ F, α i = αStar i) :
    dualVec x y α = dualVec x y αStar ∧
      dualRadiusSum ρ α = dualRadiusSum ρ αStar ∧
      primalWeightOfDual x y ρ α = primalWeightOfDual x y ρ αStar ∧
      dualObj x y ρ α = dualObj x y ρ αStar := by
  have hα_eq : α = αStar := by
    ext i
    have hmem : i ∈ R ∪ S ∪ F := by
      rw [hsafe.2.2.1]
      exact mem_univ i
    rcases hmem with (hR | hS) | hF
    · rw [hR_zero i hR, hsafe.1 i hR]
    · rw [hS_C i hS, hsafe.2.1 i hS]
    · exact hF_eq i hF
  subst hα_eq
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- One dynamic screening partition refinement step: given current
tri-partition $(\mathcal{R}, \mathcal{S}, \mathcal{F})$ and GAP-ball bounds, newly certified
samples in $\mathcal{F}$ move into $\mathcal{R}'$ or $\mathcal{S}'$ while $\mathcal{F}'$
shrinks monotonically. -/
def dynamicScreenStep {ι : Type*} (w_k : E) (R_k : ℝ) (x : ι → E) (y ρ : ι → ℝ)
    (R S F : Set ι) : Set ι × Set ι × Set ι :=
  let R_new := F ∩ inactiveSet w_k R_k x y ρ
  let S_new := F ∩ saturatedSet w_k R_k x y ρ
  (R ∪ R_new, S ∪ S_new, F \ (R_new ∪ S_new))

/-- **Algorithm 1 loop invariant**: `dynamicScreenStep` preserves
`IsSafePartition` and monotonically expands $\mathcal{R}$ and $\mathcal{S}$ while shrinking
$\mathcal{F}$. -/
theorem dynamicScreenStep_preserves_safety {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C)
    {x : ι → E} {y ρ : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (hρ : ∀ i, 0 ≤ ρ i)
    {wStar : E} {αStar : ι → ℝ}
    (hwStar : IsMinOn (robustSvmObj C x y ρ) univ wStar)
    (hαStar : αStar ∈ dualBox C) (hαMax : IsMaxOn (dualObj x y ρ) (dualBox C) αStar)
    (w_k : E) {α_k : ι → ℝ} (hα_k : α_k ∈ dualBox C)
    {R S F : Set ι} (hsafe : IsSafePartition C αStar R S F) :
    let step := dynamicScreenStep w_k (gapSafeRadius C x y ρ w_k α_k) x y ρ R S F
    IsSafePartition C αStar step.1 step.2.1 step.2.2 ∧
      R ⊆ step.1 ∧ S ⊆ step.2.1 ∧ step.2.2 ⊆ F := by
  dsimp only [dynamicScreenStep]
  set R_k := gapSafeRadius C x y ρ w_k α_k
  have hR_nn : 0 ≤ R_k := gapSafeRadius_nonneg C x y ρ w_k α_k
  have hdisjRS_step :
      Disjoint (inactiveSet w_k R_k x y ρ) (saturatedSet w_k R_k x y ρ) :=
    disjoint_inactiveSet_saturatedSet w_k hR_nn x y ρ hρ
  rcases hsafe with ⟨hR_safe, hS_safe, huniv, hRS, hRF, hSF⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, subset_union_left, subset_union_left, sdiff_subset⟩
  · rintro i (hi | ⟨_, hi⟩)
    · exact hR_safe i hi
    · exact practical_safe_screen_zero hC hy hρ hwStar hαStar hαMax w_k hα_k hi
  · rintro i (hi | ⟨_, hi⟩)
    · exact hS_safe i hi
    · exact practical_safe_screen_C hC hy hρ hwStar hαStar hαMax w_k hα_k hi
  · ext i
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    have hi : i ∈ R ∪ S ∪ F := by rw [huniv]; exact mem_univ i
    simp only [mem_union] at hi
    tauto
  · rw [Set.disjoint_left]
    rintro i (hiR | ⟨hiF, hiR⟩) (hiS | ⟨hiF', hiS⟩)
    · exact Set.disjoint_left.mp hRS hiR hiS
    · exact Set.disjoint_left.mp hRF hiR hiF'
    · exact Set.disjoint_left.mp hSF hiS hiF
    · exact Set.disjoint_left.mp hdisjRS_step hiR hiS
  · rw [Set.disjoint_left]
    rintro i (hiR | ⟨_, hiR⟩) ⟨hiF, hnot⟩
    · exact Set.disjoint_left.mp hRF hiR hiF
    · exact hnot (Or.inl ⟨hiF, hiR⟩)
  · rw [Set.disjoint_left]
    rintro i (hiS | ⟨_, hiS⟩) ⟨hiF, hnot⟩
    · exact Set.disjoint_left.mp hSF hiS hiF
    · exact hnot (Or.inr ⟨hiF, hiS⟩)

end SafePartitionAndDynamicScreening

section IntendedDomainWitness

/-- Non-degenerate 2D intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with $4$ training
samples across both classes $y_i \in \{+1, -1\}$, positive uncertainty radii $\rho_i = 1/2 > 0$,
and regularization $C = 1 > 0$:
- Samples $0, 1$ are active support vectors on the robust margin ($\psi_i^\star = 1$,
  $\alpha_i^\star = 3/4 \in (0, C)$);
- Sample $2$ is a non-support vector certified inactive ($\mathrm{LB}_2 > 1 \implies
  \alpha_2^\star = 0$);
- Sample $3$ is a margin violator certified saturated ($\mathrm{UB}_3 < 1 \implies
  \alpha_3^\star = C = 1$). -/
theorem rsvm2d_safe_screening_witness :
    let x : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3 / 2, 0], WithLp.toLp 2 ![-3 / 2, 0],
        WithLp.toLp 2 ![6, 0], WithLp.toLp 2 ![0, 0]]
    let y : Fin 4 → ℝ := ![1, -1, 1, 1]
    let ρ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    let wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let αStar : Fin 4 → ℝ := ![3 / 4, 3 / 4, 0, 1]
    let α_k : Fin 4 → ℝ := ![7 / 10, 7 / 10, 0, 1]
    IsMinOn (robustSvmObj 1 x y ρ) univ wStar ∧
      αStar ∈ dualBox 1 ∧
      IsMaxOn (dualObj x y ρ) (dualBox 1) αStar ∧
      wStar ≠ 0 ∧
      0 < dualityGap 1 x y ρ wStar α_k ∧
      (2 : Fin 4) ∈ inactiveSet wStar (gapSafeRadius 1 x y ρ wStar α_k) x y ρ ∧
      (3 : Fin 4) ∈ saturatedSet wStar (gapSafeRadius 1 x y ρ wStar α_k) x y ρ ∧
      αStar 2 = 0 ∧
      αStar 3 = 1 := by
  intro x y ρ wStar αStar α_k
  have hy : ∀ i : Fin 4, y i = 1 ∨ y i = -1 := by
    intro i
    fin_cases i <;> simp [y]
  have hρ : ∀ i : Fin 4, 0 ≤ ρ i := by
    intro i
    fin_cases i <;> norm_num [ρ]
  have hαStarBox : αStar ∈ dualBox 1 := by
    rw [mem_dualBox_iff]
    intro i
    fin_cases i <;> norm_num [αStar]
  have hαkBox : α_k ∈ dualBox 1 := by
    rw [mem_dualBox_iff]
    intro i
    fin_cases i <;> norm_num [α_k]
  have hwStar_norm : ‖wStar‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [wStar, Fin.sum_univ_two]
  have hx2_norm : ‖x 2‖ = 6 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hx3_norm : ‖x 3‖ = 0 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
  have hsc0 : linearScore wStar (x 0) = 3 / 2 := by
    simp [linearScore_apply, PiLp.inner_apply, wStar, x, Fin.sum_univ_two]
  have hsc1 : linearScore wStar (x 1) = -3 / 2 := by
    simp [linearScore_apply, PiLp.inner_apply, wStar, x, Fin.sum_univ_two]
  have hsc2 : linearScore wStar (x 2) = 6 := by
    simp [linearScore_apply, PiLp.inner_apply, wStar, x, Fin.sum_univ_two]
  have hsc3 : linearScore wStar (x 3) = 0 := by
    simp [linearScore_apply, PiLp.inner_apply, wStar, x, Fin.sum_univ_two]
  have hP_val : robustSvmObj 1 x y ρ wStar = 2 := by
    rw [robustSvmObj_eq_closedForm 1 hy hρ wStar, Fin.sum_univ_four, hsc0, hsc1, hsc2, hsc3]
    simp [y, ρ, hwStar_norm, hingeLoss_apply]
    norm_num
  have hdStar : dualVec x y αStar = WithLp.toLp 2 ![9 / 4, 0] := by
    ext j
    fin_cases j <;>
      simp [dualVec_def, Fin.sum_univ_four, x, y, αStar];
      norm_num
  have hdStar_norm : ‖dualVec x y αStar‖ = 9 / 4 := by
    rw [hdStar, EuclideanSpace.norm_eq]
    suffices √((9 / 4 : ℝ) ^ 2) = 9 / 4 by simpa [Fin.sum_univ_two]
    exact Real.sqrt_sq (by norm_num)
  have hsStar : dualRadiusSum ρ αStar = 5 / 4 := by
    simp [dualRadiusSum_def, Fin.sum_univ_four, ρ, αStar]
    norm_num
  have hDStar_val : dualObj x y ρ αStar = 2 := by
    rw [dualObj_def, Fin.sum_univ_four, hdStar_norm, hsStar, hingeLoss_apply]
    simp [αStar]
    norm_num
  have hwStar_min : IsMinOn (robustSvmObj 1 x y ρ) univ wStar := by
    intro w _
    change robustSvmObj 1 x y ρ wStar ≤ robustSvmObj 1 x y ρ w
    rw [hP_val, ← hDStar_val]
    exact weak_duality_primal (x := x) hy hρ w hαStarBox
  have hαStar_max : IsMaxOn (dualObj x y ρ) (dualBox 1) αStar := by
    intro α hα
    change dualObj x y ρ α ≤ dualObj x y ρ αStar
    rw [hDStar_val, ← hP_val]
    exact weak_duality_primal (x := x) hy hρ wStar hα
  have hdk : dualVec x y α_k = WithLp.toLp 2 ![21 / 10, 0] := by
    ext j
    fin_cases j <;>
      simp [dualVec_def, Fin.sum_univ_four, x, y, α_k];
      norm_num
  have hdk_norm : ‖dualVec x y α_k‖ = 21 / 10 := by
    rw [hdk, EuclideanSpace.norm_eq]
    suffices √((21 / 10 : ℝ) ^ 2) = 21 / 10 by simpa [Fin.sum_univ_two]
    exact Real.sqrt_sq (by norm_num)
  have hsk : dualRadiusSum ρ α_k = 6 / 5 := by
    simp [dualRadiusSum_def, Fin.sum_univ_four, ρ, α_k]
    norm_num
  have hDk_val : dualObj x y ρ α_k = 12 / 5 - (1 / 2 : ℝ) * (9 / 10) ^ 2 := by
    rw [dualObj_def, Fin.sum_univ_four, hdk_norm, hsk, hingeLoss_apply]
    simp [α_k]
    norm_num
  have hgap_pos : 0 < dualityGap 1 x y ρ wStar α_k := by
    rw [dualityGap_def, hP_val, hDk_val]
    norm_num
  have hrad_le : gapSafeRadius 1 x y ρ wStar α_k ≤ 1 / 10 := by
    rw [gapSafeRadius_def, Real.sqrt_le_left (by norm_num), dualityGap_def, hP_val, hDk_val]
    norm_num
  have hrad_nn : 0 ≤ gapSafeRadius 1 x y ρ wStar α_k :=
    gapSafeRadius_nonneg 1 x y ρ wStar α_k
  have hw_ne : wStar ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hwStar_norm
    norm_num at hwStar_norm
  set R_k := gapSafeRadius 1 x y ρ wStar α_k
  have h2_in : (2 : Fin 4) ∈ inactiveSet wStar R_k x y ρ := by
    change 1 < safeMarginLB wStar R_k x y ρ 2
    rw [safeMarginLB_def, hsc2, hwStar_norm, hx2_norm]
    have hy2 : y 2 = 1 := by simp [y]
    have hρ2 : ρ 2 = 1 / 2 := by simp [ρ]
    rw [hy2, hρ2]
    linarith
  have h3_in : (3 : Fin 4) ∈ saturatedSet wStar R_k x y ρ := by
    change safeMarginUB wStar R_k x y ρ 3 < 1
    rw [safeMarginUB_def, hsc3, hwStar_norm, hx3_norm]
    have hy3 : y 3 = 1 := by simp [y]
    have hρ3 : ρ 3 = 1 / 2 := by simp [ρ]
    rw [hy3, hρ3]
    have hmax_nn : 0 ≤ max (1 - R_k) 0 := le_max_right _ _
    linarith
  refine ⟨hwStar_min, hαStarBox, hαStar_max, hw_ne, hgap_pos, h2_in, h3_in, ?_, ?_⟩
  · simp [αStar]
  · simp [αStar]

end IntendedDomainWitness

end Papers.arxiv_2603_25221

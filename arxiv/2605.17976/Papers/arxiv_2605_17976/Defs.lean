module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinzhe Yuan, Zhuo Chen, Jianshu Zhang, Huan
   Xiong, Nanyang Ye, Yuqiang Li, Qinying Gu, "Unleashing LLMs in Bayesian Optimization:
   Preference-Guided Framework for Scientific Discovery", arXiv:2605.17976 (v1),
   https://arxiv.org/abs/2605.17976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.InformationGain
public import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
# RKHS Preference Lifts, Alignment Radii, and Lifted-GP-UCB Definitions

This module defines the reproducing-kernel Hilbert space (RKHS) preference-direction lift,
Hilbert-space cosine and radius-normalized alignment coefficients, effective in-region and
conservative RKHS radii, Gaussian process upper-confidence-bound (GP-UCB) confidence parameters,
residual-label Lifted-GP-UCB acquisition scores, and instantaneous and cumulative regret
quantities, together with their core algebraic and geometric identities proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_17976.rkhsPrefDir`, `Papers.arxiv_2605_17976.rkhsLift`,
  `Papers.arxiv_2605_17976.residualElement`, `Papers.arxiv_2605_17976.norm_rkhsPrefDir_sq`:
  grid-weighted RKHS preference direction $g = \sum_i a_i k(\cdot, x_i)$, scaled lift
  $\tau = \lambda g$, residual target $f_0 - \tau$, and exact Gram quadratic-form norm identity.
* `Papers.arxiv_2605_17976.rkhsCosineAlignment`, `Papers.arxiv_2605_17976.radiusAlignment`,
  `Papers.arxiv_2605_17976.norm_sub_smul_sq_eq_aligned`,
  `Papers.arxiv_2605_17976.norm_sub_smul_sq_le_aligned`,
  `Papers.arxiv_2605_17976.norm_sub_smul_le_aligned_of_step`,
  `Papers.arxiv_2605_17976.norm_sub_orthProj_eq`: cosine and $B_0$-normalized alignment
  coefficients, quadratic completion, and optimal step-size radius contraction.
* `Papers.arxiv_2605_17976.inRegionRadius`, `Papers.arxiv_2605_17976.conservativeRadius`,
  `Papers.arxiv_2605_17976.alignedRadiusBound`: effective RKHS radii $B_{\mathrm{in}}$,
  $B_{\mathrm{out}}$, and $B_0\sqrt{1 - c^2}$.
* `Papers.arxiv_2605_17976.paperBetaParam`, `Papers.arxiv_2605_17976.ucbBetaParam`,
  `Papers.arxiv_2605_17976.residualLabels`, `Papers.arxiv_2605_17976.liftedUCBScore`,
  `Papers.arxiv_2605_17976.unshiftedResidualUCBScore`,
  `Papers.arxiv_2605_17976.IsLiftedGPSelection`: confidence parameters, residual labels,
  mean-restored and unshifted acquisition scores, and greedy selection predicate.
* `Papers.arxiv_2605_17976.instRegret`, `Papers.arxiv_2605_17976.cumRegret`,
  `Papers.arxiv_2605_17976.instRegret_le_two_mul_gpPostStd`: instantaneous and cumulative
  regret and the deterministic one-step UCB regret bound.

## Source correspondence

* `iclr2026_conference.tex` (`arXiv:2605.17976v1`):
  - Section 3.4: fixed RKHS preference direction
    $g$, scaled lift $\tau = \lambda g$, alignment coefficient $c$, effective radii
    $B_{\mathrm{out}}$ and $B_{\mathrm{in}}$, and lifted regret setup.
  - Appendix A:
    Gram norm identity $\|g\|_{\mathcal H_k}^2 = a^\top \Sigma_{\mathcal G \mathcal G} a$,
    confidence multipliers, residual-label GP regression, acquisition rule, quadratic completion,
    and one-step instantaneous regret inequality.
-/

public section

namespace Papers.arxiv_2605_17976

open Finset Matrix ProbabilityTheory Real
open scoped InnerProductSpace

/-! ### 1. RKHS preference direction, scaled lift, and residual element -/

/-- Finite-grid RKHS preference direction $g = \sum_{i \in G} a_i k(\cdot, x_i) \in H$. -/
noncomputable def rkhsPrefDir (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) : H :=
  ∑ g : G, a g • RKHS.kerFun H (xGrid g) 1

/-- Definitional expansion of `rkhsPrefDir`. -/
theorem rkhsPrefDir_def (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) :
    rkhsPrefDir H xGrid a = ∑ g : G, a g • RKHS.kerFun H (xGrid g) 1 := by rfl

/-- Pointwise evaluation of `rkhsPrefDir` in terms of `RKHS.kernel`. -/
@[simp, grind =]
theorem rkhsPrefDir_apply (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) (x : X) :
    rkhsPrefDir H xGrid a x = ∑ g : G, a g * RKHS.kernel H x (xGrid g) 1 := by
  rw [← RKHS.eval_apply x (rkhsPrefDir H xGrid a), rkhsPrefDir_def, map_sum]
  simp

/-- Pointwise evaluation of `rkhsPrefDir` for a scalar kernel `k` representing `RKHS.kernel`. -/
theorem rkhsPrefDir_apply_kernel {H X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    {k : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (xGrid : G → X) (a : G → ℝ) (x : X) :
    rkhsPrefDir H xGrid a x = ∑ g : G, a g * k x (xGrid g) := by
  simp [hker]

/-- At zero weights, `rkhsPrefDir` vanishes. -/
@[simp, grind =]
theorem rkhsPrefDir_zero (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) : rkhsPrefDir H xGrid 0 = 0 := by
  simp [rkhsPrefDir]

/-- Squared RKHS norm of `rkhsPrefDir` equals the Gram quadratic form $a^\top K_{\mathcal G} a$. -/
theorem norm_rkhsPrefDir_sq {H X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    {k : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (xGrid : G → X) (a : G → ℝ) :
    ‖rkhsPrefDir H xGrid a‖ ^ 2 = a ⬝ᵥ (RKHS.gramMatrix k xGrid *ᵥ a) := by
  have hinner : ∀ u v : X, ⟪RKHS.kerFun H u 1, RKHS.kerFun H v 1⟫_ℝ = k v u := fun u v ↦ by
    simp [hker]
  have hsymm : ∀ u v : X, k u v = k v u := fun u v ↦ by
    rw [← hinner v u, real_inner_comm, hinner u v]
  rw [← real_inner_self_eq_norm_sq, rkhsPrefDir_def, sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [inner_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, hinner, hsymm (xGrid g₂) (xGrid g₁),
    RKHS.gramMatrix_apply]
  ring

/-- Scaled RKHS preference lift $\tau = \lambda g \in H$. -/
noncomputable def rkhsLift (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) : H :=
  lam • rkhsPrefDir H xGrid a

/-- Definitional expansion of `rkhsLift`. -/
theorem rkhsLift_def (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) :
    rkhsLift H xGrid a lam = lam • rkhsPrefDir H xGrid a := by rfl

/-- Pointwise evaluation of `rkhsLift` in terms of `RKHS.kernel`. -/
@[simp, grind =]
theorem rkhsLift_apply (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) (x : X) :
    rkhsLift H xGrid a lam x = lam * ∑ g : G, a g * RKHS.kernel H x (xGrid g) 1 := by
  simp [rkhsLift]

/-- Pointwise evaluation of `rkhsLift` as `lam * rkhsPrefDir H xGrid a x`. -/
theorem rkhsLift_apply_eq_mul_rkhsPrefDir (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) (x : X) :
    rkhsLift H xGrid a lam x = lam * rkhsPrefDir H xGrid a x := by
  simp [rkhsLift]

/-- Pointwise evaluation of `rkhsLift` for a scalar kernel `k` representing `RKHS.kernel`. -/
theorem rkhsLift_apply_kernel {H X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    {k : X → X → ℝ} (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) (x : X) :
    rkhsLift H xGrid a lam x = lam * ∑ g : G, a g * k x (xGrid g) := by
  simp [hker]

/-- At zero guidance strength `lam = 0`, `rkhsLift` vanishes. -/
@[simp, grind =]
theorem rkhsLift_zero (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) :
    rkhsLift H xGrid a 0 = 0 := by
  simp [rkhsLift]

/-- Norm of `rkhsLift` equals `|lam| * ‖rkhsPrefDir H xGrid a‖`. -/
@[simp, grind =]
theorem norm_rkhsLift (H : Type*) {X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (xGrid : G → X) (a : G → ℝ) (lam : ℝ) :
    ‖rkhsLift H xGrid a lam‖ = |lam| * ‖rkhsPrefDir H xGrid a‖ := by
  rw [rkhsLift_def, norm_smul, Real.norm_eq_abs]

/-- Residual element $f - \tau$ after subtracting a lift $\tau$. -/
def residualElement {H : Type*} [Sub H] (f τ : H) : H :=
  f - τ

/-- Definitional expansion of `residualElement`. -/
theorem residualElement_def {H : Type*} [Sub H] (f τ : H) :
    residualElement f τ = f - τ := by rfl

/-- Pointwise evaluation of `residualElement` in an RKHS. -/
@[simp, grind =]
theorem residualElement_apply {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (f τ : H) (x : X) :
    residualElement f τ x = f x - τ x := by
  simp [residualElement]

/-- Subtracting zero lift leaves the element unchanged. -/
@[simp, grind =]
theorem residualElement_zero {H : Type*} [AddGroup H] (f : H) :
    residualElement f 0 = f := by
  simp [residualElement]

/-- Triangle-inequality norm bound for `residualElement` under `rkhsLift`. -/
theorem norm_residualElement_le {H X G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [Fintype G]
    (f₀ : H) (xGrid : G → X) (a : G → ℝ) (lam : ℝ) :
    ‖residualElement f₀ (rkhsLift H xGrid a lam)‖ ≤
      ‖f₀‖ + |lam| * ‖rkhsPrefDir H xGrid a‖ := by
  rw [residualElement_def]
  calc
    ‖f₀ - rkhsLift H xGrid a lam‖
      ≤ ‖f₀‖ + ‖rkhsLift H xGrid a lam‖ := norm_sub_le f₀ _
    _ = ‖f₀‖ + |lam| * ‖rkhsPrefDir H xGrid a‖ := by rw [norm_rkhsLift]

/-! ### 2. Alignment coefficients, quadratic completion, and effective RKHS radii -/

/-- Hilbert-space cosine alignment $\langle h, g \rangle / (\|h\| \|g\|)$. -/
noncomputable def rkhsCosineAlignment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H) : ℝ :=
  ⟪h, g⟫_ℝ / (‖h‖ * ‖g‖)

/-- Definitional expansion of `rkhsCosineAlignment`. -/
theorem rkhsCosineAlignment_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H) : rkhsCosineAlignment h g = ⟪h, g⟫_ℝ / (‖h‖ * ‖g‖) := by rfl

/-- Cosine alignment with `0` on the left vanishes. -/
@[simp, grind =]
theorem rkhsCosineAlignment_zero_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H) : rkhsCosineAlignment 0 g = 0 := by
  simp [rkhsCosineAlignment]

/-- Cosine alignment with `0` on the right vanishes. -/
@[simp, grind =]
theorem rkhsCosineAlignment_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H) : rkhsCosineAlignment h 0 = 0 := by
  simp [rkhsCosineAlignment]

/-- Symmetry of `rkhsCosineAlignment`. -/
theorem rkhsCosineAlignment_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H) : rkhsCosineAlignment h g = rkhsCosineAlignment g h := by
  rw [rkhsCosineAlignment_def, rkhsCosineAlignment_def, real_inner_comm, mul_comm ‖h‖ ‖g‖]

/-- Cauchy--Schwarz bound `|rkhsCosineAlignment h g| ≤ 1` (including degenerate zero vectors). -/
theorem abs_rkhsCosineAlignment_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H) : |rkhsCosineAlignment h g| ≤ 1 := by
  rw [rkhsCosineAlignment_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg g))]
  exact div_le_one_of_le₀ (abs_real_inner_le_norm h g)
    (mul_nonneg (norm_nonneg h) (norm_nonneg g))

/-- Cosine alignment always lies in `[-1, 1]`. -/
theorem rkhsCosineAlignment_mem_Icc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H) : rkhsCosineAlignment h g ∈ Set.Icc (-1) 1 := by
  exact abs_le.mp (abs_rkhsCosineAlignment_le_one h g)

/-- Squared cosine alignment never exceeds `1`. -/
theorem sq_rkhsCosineAlignment_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h g : H) : rkhsCosineAlignment h g ^ 2 ≤ 1 := by
  have ⟨h₁, h₂⟩ := abs_le.mp (abs_rkhsCosineAlignment_le_one h g)
  nlinarith

/-- Radius-normalized alignment $\tilde c = \langle f_0, g \rangle / (B_0 \|g\|)$. -/
noncomputable def radiusAlignment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f₀ g : H) (B₀ : ℝ) : ℝ :=
  ⟪f₀, g⟫_ℝ / (B₀ * ‖g‖)

/-- Definitional expansion of `radiusAlignment`. -/
theorem radiusAlignment_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f₀ g : H) (B₀ : ℝ) : radiusAlignment f₀ g B₀ = ⟪f₀, g⟫_ℝ / (B₀ * ‖g‖) := by rfl

/-- Radius-normalized alignment with `0` target vanishes. -/
@[simp, grind =]
theorem radiusAlignment_zero_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H) (B₀ : ℝ) : radiusAlignment 0 g B₀ = 0 := by
  simp [radiusAlignment]

/-- Radius-normalized alignment with `0` direction vanishes. -/
@[simp, grind =]
theorem radiusAlignment_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f₀ : H) (B₀ : ℝ) : radiusAlignment f₀ 0 B₀ = 0 := by
  simp [radiusAlignment]

/-- Radius-normalized alignment at `B₀ = 0` vanishes. -/
@[simp, grind =]
theorem radiusAlignment_zero_radius {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f₀ g : H) : radiusAlignment f₀ g 0 = 0 := by
  simp [radiusAlignment]

/-- When `B₀ = ‖f₀‖`, `radiusAlignment` coincides with `rkhsCosineAlignment`. -/
theorem radiusAlignment_eq_rkhsCosineAlignment {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₀ g : H} {B₀ : ℝ} (hB₀ : ‖f₀‖ = B₀) :
    radiusAlignment f₀ g B₀ = rkhsCosineAlignment f₀ g := by
  rw [radiusAlignment_def, rkhsCosineAlignment_def, hB₀]

/-- When `‖f₀‖ ≤ B₀`, `|radiusAlignment f₀ g B₀| ≤ 1`. -/
theorem abs_radiusAlignment_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ g : H} {B₀ : ℝ} (hB₀ : ‖f₀‖ ≤ B₀) :
    |radiusAlignment f₀ g B₀| ≤ 1 := by
  have hB₀_nonneg : 0 ≤ B₀ := (norm_nonneg f₀).trans hB₀
  have hprod : 0 ≤ B₀ * ‖g‖ := mul_nonneg hB₀_nonneg (norm_nonneg g)
  rw [radiusAlignment_def, abs_div, abs_of_nonneg hprod]
  refine div_le_one_of_le₀ ?_ hprod
  exact (abs_real_inner_le_norm f₀ g).trans (mul_le_mul_of_nonneg_right hB₀ (norm_nonneg g))

/-- When `‖f₀‖ ≤ B₀`, `radiusAlignment f₀ g B₀ ∈ [-1, 1]`. -/
theorem radiusAlignment_mem_Icc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ g : H} {B₀ : ℝ} (hB₀ : ‖f₀‖ ≤ B₀) :
    radiusAlignment f₀ g B₀ ∈ Set.Icc (-1) 1 := by
  exact abs_le.mp (abs_radiusAlignment_le_one hB₀)

/-- When `‖f₀‖ ≤ B₀`, `radiusAlignment f₀ g B₀ ^ 2 ≤ 1`. -/
theorem sq_radiusAlignment_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ g : H} {B₀ : ℝ} (hB₀ : ‖f₀‖ ≤ B₀) :
    radiusAlignment f₀ g B₀ ^ 2 ≤ 1 := by
  have ⟨h₁, h₂⟩ := abs_le.mp (abs_radiusAlignment_le_one (g := g) hB₀)
  nlinarith

private lemma norm_sub_smul_sq_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f₀ g : H) (lam : ℝ) :
    ‖f₀ - lam • g‖ ^ 2 = ‖f₀‖ ^ 2 - 2 * lam * ⟪f₀, g⟫_ℝ + lam ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma aligned_quad_rhs_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f₀ g : H) {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (hg : g ≠ 0) (lam : ℝ) :
    (lam * ‖g‖ - radiusAlignment f₀ g B₀ * B₀) ^ 2 + B₀ ^ 2 * (1 - radiusAlignment f₀ g B₀ ^ 2) =
      B₀ ^ 2 - 2 * lam * ⟪f₀, g⟫_ℝ + lam ^ 2 * ‖g‖ ^ 2 := by
  have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [radiusAlignment_def]
  field_simp
  ring

/-- Exact Hilbert-space quadratic completion when `‖f₀‖ = B₀`. -/
theorem norm_sub_smul_sq_eq_aligned {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ : H} (g : H) {B₀ : ℝ} (hB₀ : ‖f₀‖ = B₀) (lam : ℝ) :
    ‖f₀ - lam • g‖ ^ 2 =
      (lam * ‖g‖ - radiusAlignment f₀ g B₀ * B₀) ^ 2 +
        B₀ ^ 2 * (1 - radiusAlignment f₀ g B₀ ^ 2) := by
  by_cases hB₀0 : B₀ = 0
  · have hf₀ : f₀ = 0 := norm_eq_zero.mp (hB₀.trans hB₀0)
    subst hf₀ hB₀0
    simp [norm_smul, mul_pow]
  · by_cases hg : g = 0
    · subst hg
      simp [hB₀]
    · rw [aligned_quad_rhs_eq f₀ g hB₀0 hg lam, norm_sub_smul_sq_expand, hB₀]

/-- Quadratic completion upper bound when `‖f₀‖ ≤ B₀`. -/
theorem norm_sub_smul_sq_le_aligned {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ : H} (g : H) {B₀ : ℝ} (hB₀ : ‖f₀‖ ≤ B₀) (lam : ℝ) :
    ‖f₀ - lam • g‖ ^ 2 ≤
      (lam * ‖g‖ - radiusAlignment f₀ g B₀ * B₀) ^ 2 +
        B₀ ^ 2 * (1 - radiusAlignment f₀ g B₀ ^ 2) := by
  by_cases hB₀0 : B₀ = 0
  · have hf₀ : ‖f₀‖ = B₀ := le_antisymm hB₀ (hB₀0 ▸ norm_nonneg f₀)
    exact (norm_sub_smul_sq_eq_aligned g hf₀ lam).le
  · by_cases hg : g = 0
    · subst hg
      simp only [smul_zero, sub_zero, norm_zero, mul_zero, radiusAlignment_zero_right, zero_mul]
      have hsq : ‖f₀‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg f₀) hB₀ 2
      linarith
    · rw [aligned_quad_rhs_eq f₀ g hB₀0 hg lam, norm_sub_smul_sq_expand]
      have hsq : ‖f₀‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg f₀) hB₀ 2
      linarith

/-- Optimal radius-aligned step `lam = radiusAlignment f₀ g B₀ * B₀ / ‖g‖` contracts the residual
norm to at most `B₀ * Real.sqrt (1 - radiusAlignment f₀ g B₀ ^ 2)`. -/
theorem norm_sub_smul_le_aligned_of_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ g : H} {B₀ lam : ℝ} (hB₀ : ‖f₀‖ ≤ B₀)
    (hlam : lam = radiusAlignment f₀ g B₀ * B₀ / ‖g‖) :
    ‖f₀ - lam • g‖ ≤ B₀ * Real.sqrt (1 - radiusAlignment f₀ g B₀ ^ 2) := by
  have hB₀_nonneg : 0 ≤ B₀ := (norm_nonneg f₀).trans hB₀
  by_cases hg : g = 0
  · subst hg
    simpa [hlam] using hB₀
  · have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    have hstep : lam * ‖g‖ - radiusAlignment f₀ g B₀ * B₀ = 0 := by
      rw [hlam, div_mul_cancel₀ _ hg', sub_self]
    have h1 : 0 ≤ 1 - radiusAlignment f₀ g B₀ ^ 2 :=
      sub_nonneg.mpr (sq_radiusAlignment_le_one hB₀)
    have hsq := norm_sub_smul_sq_le_aligned g hB₀ lam
    rw [hstep, zero_pow two_ne_zero, zero_add, ← Real.sq_sqrt h1, ← mul_pow] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg hB₀_nonneg (Real.sqrt_nonneg _))

/-- Equivalence of the inner-product and cosine formulas for the orthogonal-projection step. -/
theorem inner_div_norm_sq_eq_rkhsCosineAlignment {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f₀ g : H) :
    ⟪f₀, g⟫_ℝ / ‖g‖ ^ 2 = rkhsCosineAlignment f₀ g * ‖f₀‖ / ‖g‖ := by
  by_cases hf₀ : f₀ = 0
  · subst hf₀; simp
  · by_cases hg : g = 0
    · subst hg; simp
    · have hf₀' : ‖f₀‖ ≠ 0 := norm_ne_zero_iff.mpr hf₀
      have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      rw [rkhsCosineAlignment_def]
      field_simp

/-- Orthogonal-projection step `lam = ⟪f₀, g⟫_ℝ / ‖g‖ ^ 2` contracts the residual norm to
`‖f₀‖ * Real.sqrt (1 - rkhsCosineAlignment f₀ g ^ 2)`. -/
theorem norm_sub_orthProj_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f₀ g : H) :
    ‖f₀ - (⟪f₀, g⟫_ℝ / ‖g‖ ^ 2) • g‖ =
      ‖f₀‖ * Real.sqrt (1 - rkhsCosineAlignment f₀ g ^ 2) := by
  by_cases hg : g = 0
  · subst hg; simp
  · have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    have h1 : 0 ≤ 1 - rkhsCosineAlignment f₀ g ^ 2 :=
      sub_nonneg.mpr (sq_rkhsCosineAlignment_le_one f₀ g)
    have hstep : (⟪f₀, g⟫_ℝ / ‖g‖ ^ 2) * ‖g‖ - rkhsCosineAlignment f₀ g * ‖f₀‖ = 0 := by
      rw [inner_div_norm_sq_eq_rkhsCosineAlignment, div_mul_cancel₀ _ hg', sub_self]
    have hsq := norm_sub_smul_sq_eq_aligned (f₀ := f₀) g rfl (⟪f₀, g⟫_ℝ / ‖g‖ ^ 2)
    rw [radiusAlignment_eq_rkhsCosineAlignment rfl, hstep, zero_pow two_ne_zero, zero_add,
      ← Real.sq_sqrt h1, ← mul_pow] at hsq
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (norm_nonneg f₀) (Real.sqrt_nonneg _))] at hsqrt

/-- Orthogonal-projection step written in cosine form `lam = rkhsCosineAlignment f₀ g * ‖f₀‖ / ‖g‖`
yields exact norm `‖f₀‖ * Real.sqrt (1 - rkhsCosineAlignment f₀ g ^ 2)`. -/
theorem norm_sub_smul_eq_orthProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ g : H} {lam : ℝ} (hlam : lam = rkhsCosineAlignment f₀ g * ‖f₀‖ / ‖g‖) :
    ‖f₀ - lam • g‖ = ‖f₀‖ * Real.sqrt (1 - rkhsCosineAlignment f₀ g ^ 2) := by
  rw [hlam, ← inner_div_norm_sq_eq_rkhsCosineAlignment, norm_sub_orthProj_eq]

/-- Under `‖f₀‖ ≤ B₀`, the orthogonal-projection step achieves residual norm at most
`B₀ * Real.sqrt (1 - rkhsCosineAlignment f₀ g ^ 2)`. -/
theorem norm_sub_orthProj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f₀ : H} (g : H) {B₀ : ℝ} (hB₀ : ‖f₀‖ ≤ B₀) :
    ‖f₀ - (⟪f₀, g⟫_ℝ / ‖g‖ ^ 2) • g‖ ≤
      B₀ * Real.sqrt (1 - rkhsCosineAlignment f₀ g ^ 2) := by
  rw [norm_sub_orthProj_eq]
  exact mul_le_mul_of_nonneg_right hB₀ (Real.sqrt_nonneg _)

/-- In-region RKHS radius $B_{\mathrm{in}} = \|f_0 - \tau\|_H$. -/
noncomputable def inRegionRadius {H : Type*} [NormedAddCommGroup H] (f₀ τ : H) : ℝ :=
  ‖f₀ - τ‖

/-- Definitional expansion of `inRegionRadius`. -/
theorem inRegionRadius_def {H : Type*} [NormedAddCommGroup H] (f₀ τ : H) :
    inRegionRadius f₀ τ = ‖f₀ - τ‖ := by rfl

/-- At zero lift, `inRegionRadius` equals `‖f₀‖`. -/
@[simp, grind =]
theorem inRegionRadius_zero {H : Type*} [NormedAddCommGroup H] (f₀ : H) :
    inRegionRadius f₀ 0 = ‖f₀‖ := by
  simp [inRegionRadius]

/-- `inRegionRadius` is always nonnegative. -/
theorem inRegionRadius_nonneg {H : Type*} [NormedAddCommGroup H] (f₀ τ : H) :
    0 ≤ inRegionRadius f₀ τ := by
  rw [inRegionRadius_def]
  exact norm_nonneg _

/-- Conservative RKHS radius $B_{\mathrm{out}} = B_0 + |\lambda| \|g\|_H$. -/
noncomputable def conservativeRadius {H : Type*} [NormedAddCommGroup H]
    (B₀ lam : ℝ) (g : H) : ℝ :=
  B₀ + |lam| * ‖g‖

/-- Definitional expansion of `conservativeRadius`. -/
theorem conservativeRadius_def {H : Type*} [NormedAddCommGroup H]
    (B₀ lam : ℝ) (g : H) :
    conservativeRadius B₀ lam g = B₀ + |lam| * ‖g‖ := by rfl

/-- At `lam = 0`, `conservativeRadius` reduces to `B₀`. -/
@[simp, grind =]
theorem conservativeRadius_zero_lam {H : Type*} [NormedAddCommGroup H]
    (B₀ : ℝ) (g : H) :
    conservativeRadius B₀ 0 g = B₀ := by
  simp [conservativeRadius]

/-- For a zero direction `g = 0`, `conservativeRadius` reduces to `B₀`. -/
@[simp, grind =]
theorem conservativeRadius_zero_dir {H : Type*} [NormedAddCommGroup H]
    (B₀ lam : ℝ) :
    conservativeRadius B₀ lam (0 : H) = B₀ := by
  simp [conservativeRadius]

/-- When `0 ≤ lam`, `conservativeRadius B₀ lam g = B₀ + lam * ‖g‖`. -/
theorem conservativeRadius_of_nonneg {H : Type*} [NormedAddCommGroup H]
    (B₀ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (g : H) :
    conservativeRadius B₀ lam g = B₀ + lam * ‖g‖ := by
  rw [conservativeRadius_def, abs_of_nonneg hlam]

/-- `conservativeRadius` dominates `B₀`. -/
theorem le_conservativeRadius {H : Type*} [NormedAddCommGroup H]
    (B₀ lam : ℝ) (g : H) :
    B₀ ≤ conservativeRadius B₀ lam g := by
  rw [conservativeRadius_def]
  exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg lam) (norm_nonneg g))

/-- Under `‖f₀‖ ≤ B₀`, `inRegionRadius f₀ (lam • g) ≤ conservativeRadius B₀ lam g`. -/
theorem inRegionRadius_le_conservativeRadius {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f₀ : H} {B₀ : ℝ} (hB₀ : ‖f₀‖ ≤ B₀) (lam : ℝ) (g : H) :
    inRegionRadius f₀ (lam • g) ≤ conservativeRadius B₀ lam g := by
  rw [inRegionRadius_def, conservativeRadius_def]
  have h1 : ‖f₀ - lam • g‖ ≤ ‖f₀‖ + ‖lam • g‖ := norm_sub_le f₀ (lam • g)
  rw [norm_smul, Real.norm_eq_abs] at h1
  linarith

/-- Aligned RKHS radius bound $B_0 \sqrt{1 - c^2}$. -/
noncomputable def alignedRadiusBound (B₀ c : ℝ) : ℝ :=
  B₀ * Real.sqrt (1 - c ^ 2)

/-- Definitional expansion of `alignedRadiusBound`. -/
theorem alignedRadiusBound_def (B₀ c : ℝ) :
    alignedRadiusBound B₀ c = B₀ * Real.sqrt (1 - c ^ 2) := by rfl

/-- At zero alignment `c = 0`, `alignedRadiusBound B₀ 0 = B₀`. -/
@[simp, grind =]
theorem alignedRadiusBound_zero_align (B₀ : ℝ) :
    alignedRadiusBound B₀ 0 = B₀ := by
  simp [alignedRadiusBound]

/-- At zero initial radius `B₀ = 0`, `alignedRadiusBound 0 c = 0`. -/
@[simp, grind =]
theorem alignedRadiusBound_zero_radius (c : ℝ) :
    alignedRadiusBound 0 c = 0 := by
  simp [alignedRadiusBound]

/-- For `0 ≤ B₀`, `alignedRadiusBound B₀ c` is nonnegative. -/
theorem alignedRadiusBound_nonneg {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (c : ℝ) :
    0 ≤ alignedRadiusBound B₀ c := by
  rw [alignedRadiusBound_def]
  exact mul_nonneg hB₀ (Real.sqrt_nonneg _)

/-- For `0 ≤ B₀` and `|c| ≤ 1`, `alignedRadiusBound B₀ c ≤ B₀`. -/
theorem alignedRadiusBound_le {B₀ c : ℝ} (hB₀ : 0 ≤ B₀) (hc : |c| ≤ 1) :
    alignedRadiusBound B₀ c ≤ B₀ := by
  rw [alignedRadiusBound_def]
  have hnonneg : 0 ≤ 1 - c ^ 2 := sub_nonneg.mpr (sq_abs c ▸ pow_le_one₀ (abs_nonneg c) hc)
  have hsq : Real.sqrt (1 - c ^ 2) ^ 2 ≤ 1 ^ 2 := by
    rw [Real.sq_sqrt hnonneg]; linarith [sq_nonneg c]
  have hsqrt : Real.sqrt (1 - c ^ 2) ≤ 1 := by nlinarith [Real.sqrt_nonneg (1 - c ^ 2)]
  exact mul_le_of_le_one_right hB₀ hsqrt

/-- Strict contraction `alignedRadiusBound B₀ c < B₀` whenever `0 < B₀`, `0 < |c|`, and
`|c| ≤ 1`. -/
theorem alignedRadiusBound_lt {B₀ c : ℝ} (hB₀ : 0 < B₀) (hc_pos : 0 < |c|) (hc_le : |c| ≤ 1) :
    alignedRadiusBound B₀ c < B₀ := by
  rw [alignedRadiusBound_def]
  have hc_ne : c ≠ 0 := abs_pos.mp hc_pos
  have hsq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
  have hnonneg : 0 ≤ 1 - c ^ 2 := sub_nonneg.mpr (sq_abs c ▸ pow_le_one₀ (abs_nonneg c) hc_le)
  have hsq_lt : Real.sqrt (1 - c ^ 2) ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt hnonneg]; linarith
  have hsqrt : Real.sqrt (1 - c ^ 2) < 1 := by nlinarith [Real.sqrt_nonneg (1 - c ^ 2)]
  exact mul_lt_of_lt_one_right hB₀ hsqrt

/-! ### 3. GP-UCB confidence multipliers, Lifted-GP-UCB acquisition, and regret -/

/-- Uncrossed GP-UCB confidence formula $B^2 + 2 R^2 (\gamma_t + 1 + \ln(1 / \delta))$. -/
noncomputable def paperBetaParam {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ) (B : ℝ) : ℝ :=
  B ^ 2 + 2 * R ^ 2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ))

/-- Definitional expansion of `paperBetaParam`. -/
theorem paperBetaParam_def {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ) (B : ℝ) :
    paperBetaParam k σ R δ t B =
      B ^ 2 + 2 * R ^ 2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ)) := by rfl

/-- Monotonicity of `paperBetaParam` in the sample count `t`. -/
theorem paperBetaParam_mono_time {X : Type*} [Nonempty X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    (R δ B : ℝ) : Monotone fun t ↦ paperBetaParam k σ R δ t B := by
  intro t₁ t₂ ht
  simp only [paperBetaParam_def]
  have hγ := gpMaxInfoGain_mono hk hσ hC ht
  have hR2 : 0 ≤ 2 * R ^ 2 := by positivity
  nlinarith

/-- Monotonicity of `paperBetaParam` in the RKHS radius `B ≥ 0`. -/
theorem paperBetaParam_mono_radius {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    paperBetaParam k σ R δ t B₁ ≤ paperBetaParam k σ R δ t B₂ := by
  simp only [paperBetaParam_def]
  have hsq : B₁ ^ 2 ≤ B₂ ^ 2 := pow_le_pow_left₀ hB₁ hB 2
  linarith

/-- Strict monotonicity of `paperBetaParam` in the RKHS radius `0 ≤ B₁ < B₂`. -/
theorem paperBetaParam_strictMono_radius {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ < B₂) :
    paperBetaParam k σ R δ t B₁ < paperBetaParam k σ R δ t B₂ := by
  simp only [paperBetaParam_def]
  have hsq : B₁ ^ 2 < B₂ ^ 2 := pow_lt_pow_left₀ hB hB₁ two_ne_zero
  linarith

/-- Exact Chowdhury--Gopalan squared confidence multiplier
$\big(B + |\sigma|^{-1} R \sqrt{2(\gamma_t + 1 + \ln(1 / \delta))}\big)^2$. -/
noncomputable def ucbBetaParam {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ) (B : ℝ) : ℝ :=
  (B + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ)))) ^ 2

/-- Definitional expansion of `ucbBetaParam`. -/
theorem ucbBetaParam_def {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ) (B : ℝ) :
    ucbBetaParam k σ R δ t B =
      (B + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ)))) ^ 2 := by rfl

/-- `ucbBetaParam` is always nonnegative. -/
theorem ucbBetaParam_nonneg {X : Type*} (k : X → X → ℝ) (σ R δ : ℝ) (t : ℕ) (B : ℝ) :
    0 ≤ ucbBetaParam k σ R δ t B := by
  rw [ucbBetaParam_def]
  exact sq_nonneg _

/-- Square root of `ucbBetaParam` when `0 ≤ B` and `0 ≤ R`. -/
theorem sqrt_ucbBetaParam {X : Type*} (k : X → X → ℝ) (σ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (δ : ℝ) (t : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Real.sqrt (ucbBetaParam k σ R δ t B) =
      B + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ))) := by
  rw [ucbBetaParam_def]
  exact Real.sqrt_sq (by positivity)

/-- Monotonicity of `ucbBetaParam` in the sample count `t` when `0 ≤ R` and `0 ≤ B`. -/
theorem ucbBetaParam_mono_time {X : Type*} [Nonempty X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C)
    {R : ℝ} (hR : 0 ≤ R) (δ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Monotone fun t ↦ ucbBetaParam k σ R δ t B := by
  intro t₁ t₂ ht
  simp only [ucbBetaParam_def]
  have hγ := gpMaxInfoGain_mono hk hσ hC ht
  have hsqrt :
      Real.sqrt (2 * (gpMaxInfoGain k σ t₁ + 1 + Real.log (1 / δ))) ≤
        Real.sqrt (2 * (gpMaxInfoGain k σ t₂ + 1 + Real.log (1 / δ))) :=
    Real.sqrt_le_sqrt (by linarith)
  have hterm :
      |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t₁ + 1 + Real.log (1 / δ))) ≤
        |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t₂ + 1 + Real.log (1 / δ))) :=
    mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hbase :
      B + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t₁ + 1 + Real.log (1 / δ))) ≤
        B + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t₂ + 1 + Real.log (1 / δ))) := by
    linarith
  exact pow_le_pow_left₀ (by positivity) hbase 2

/-- Monotonicity of `ucbBetaParam` in the RKHS radius `0 ≤ B₁ ≤ B₂` when `0 ≤ R`. -/
theorem ucbBetaParam_mono_radius {X : Type*} (k : X → X → ℝ) (σ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (δ : ℝ) (t : ℕ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    ucbBetaParam k σ R δ t B₁ ≤ ucbBetaParam k σ R δ t B₂ := by
  rw [ucbBetaParam_def, ucbBetaParam_def]
  have hbase :
      B₁ + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ))) ≤
        B₂ + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ))) := by
    linarith
  exact pow_le_pow_left₀ (by positivity) hbase 2

/-- Strict monotonicity of `ucbBetaParam` in the RKHS radius `0 ≤ B₁ < B₂` when `0 ≤ R`. -/
theorem ucbBetaParam_strictMono_radius {X : Type*} (k : X → X → ℝ) (σ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (δ : ℝ) (t : ℕ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ < B₂) :
    ucbBetaParam k σ R δ t B₁ < ucbBetaParam k σ R δ t B₂ := by
  rw [ucbBetaParam_def, ucbBetaParam_def]
  have hlt :
      B₁ + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ))) <
        B₂ + |σ|⁻¹ * R * Real.sqrt (2 * (gpMaxInfoGain k σ t + 1 + Real.log (1 / δ))) := by
    linarith
  exact pow_lt_pow_left₀ hlt (by positivity) two_ne_zero

/-- Residual observation vector $y'_i = y_i - \mu(x_i) - \tau(x_i)$ on `Fin t`. -/
def residualLabels {X : Type*} (y : ℕ → ℝ) (μ τ : X → ℝ) (x : ℕ → X) (t : ℕ) : Fin t → ℝ :=
  fun i ↦ y i - μ (x i) - τ (x i)

/-- Definitional expansion of `residualLabels`. -/
theorem residualLabels_def {X : Type*} (y : ℕ → ℝ) (μ τ : X → ℝ) (x : ℕ → X) (t : ℕ) :
    residualLabels y μ τ x t = fun (i : Fin t) ↦ y i - μ (x i) - τ (x i) := by rfl

/-- Coordinate evaluation of `residualLabels`. -/
@[simp, grind =]
theorem residualLabels_apply {X : Type*} (y : ℕ → ℝ) (μ τ : X → ℝ) (x : ℕ → X) (t : ℕ)
    (i : Fin t) :
    residualLabels y μ τ x t i = y i - μ (x i) - τ (x i) := by rfl

/-- Mean-restored Lifted-GP-UCB acquisition score at step `t` with confidence multiplier `βSqrt`. -/
noncomputable def liftedUCBScore {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ)
    (x : ℕ → X) (y : ℕ → ℝ) (t : ℕ) (βSqrt : ℝ) (z : X) : ℝ :=
  μ z + τ z + gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) z +
    βSqrt * gpPostStd k σ (fun i : Fin t ↦ x i) z

/-- Definitional expansion of `liftedUCBScore`. -/
theorem liftedUCBScore_def {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ)
    (x : ℕ → X) (y : ℕ → ℝ) (t : ℕ) (βSqrt : ℝ) (z : X) :
    liftedUCBScore k σ μ τ x y t βSqrt z =
      μ z + τ z + gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) z +
        βSqrt * gpPostStd k σ (fun i : Fin t ↦ x i) z := by rfl

/-- At `t = 0`, `liftedUCBScore` reduces to prior mean plus lift plus initial confidence width. -/
@[simp, grind =]
theorem liftedUCBScore_zero_step {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ)
    (x : ℕ → X) (y : ℕ → ℝ) (βSqrt : ℝ) (z : X) :
    liftedUCBScore k σ μ τ x y 0 βSqrt z = μ z + τ z + βSqrt * Real.sqrt (k z z) := by
  simp [liftedUCBScore]

/-- Unshifted residual UCB score omitting the prior-plus-lift restoration $\mu(z) + \tau(z)$. -/
noncomputable def unshiftedResidualUCBScore {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ)
    (x : ℕ → X) (y : ℕ → ℝ) (t : ℕ) (βSqrt : ℝ) (z : X) : ℝ :=
  gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) z +
    βSqrt * gpPostStd k σ (fun i : Fin t ↦ x i) z

/-- Definitional expansion of `unshiftedResidualUCBScore`. -/
theorem unshiftedResidualUCBScore_def {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ)
    (x : ℕ → X) (y : ℕ → ℝ) (t : ℕ) (βSqrt : ℝ) (z : X) :
    unshiftedResidualUCBScore k σ μ τ x y t βSqrt z =
      gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) z +
        βSqrt * gpPostStd k σ (fun i : Fin t ↦ x i) z := by rfl

/-- At `t = 0`, `unshiftedResidualUCBScore` equals `βSqrt * Real.sqrt (k z z)`. -/
@[simp, grind =]
theorem unshiftedResidualUCBScore_zero_step {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ)
    (x : ℕ → X) (y : ℕ → ℝ) (βSqrt : ℝ) (z : X) :
    unshiftedResidualUCBScore k σ μ τ x y 0 βSqrt z = βSqrt * Real.sqrt (k z z) := by
  simp [unshiftedResidualUCBScore]

/-- `liftedUCBScore` equals `μ z + τ z` plus `unshiftedResidualUCBScore`. -/
theorem liftedUCBScore_eq_add_unshiftedResidualUCBScore {X : Type*} (k : X → X → ℝ) (σ : ℝ)
    (μ τ : X → ℝ) (x : ℕ → X) (y : ℕ → ℝ) (t : ℕ) (βSqrt : ℝ) (z : X) :
    liftedUCBScore k σ μ τ x y t βSqrt z =
      μ z + τ z + unshiftedResidualUCBScore k σ μ τ x y t βSqrt z := by
  rw [liftedUCBScore_def, unshiftedResidualUCBScore_def, add_assoc]

/-- Greedy maximization of `liftedUCBScore` at every round `t`. -/
def IsLiftedGPSelection {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ) (βSqrt : ℕ → ℝ)
    (x : ℕ → X) (y : ℕ → ℝ) : Prop :=
  ∀ (t : ℕ) (z : X),
    liftedUCBScore k σ μ τ x y t (βSqrt t) z ≤ liftedUCBScore k σ μ τ x y t (βSqrt t) (x t)

/-- Definitional equation for `IsLiftedGPSelection`. -/
theorem isLiftedGPSelection_def {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ)
    (βSqrt : ℕ → ℝ) (x : ℕ → X) (y : ℕ → ℝ) :
    IsLiftedGPSelection k σ μ τ βSqrt x y =
      ∀ (t : ℕ) (z : X),
        liftedUCBScore k σ μ τ x y t (βSqrt t) z ≤
          liftedUCBScore k σ μ τ x y t (βSqrt t) (x t) := by rfl

/-- Characterization of `IsLiftedGPSelection`. -/
@[simp, grind =]
theorem isLiftedGPSelection_iff {X : Type*} (k : X → X → ℝ) (σ : ℝ) (μ τ : X → ℝ)
    (βSqrt : ℕ → ℝ) (x : ℕ → X) (y : ℕ → ℝ) :
    IsLiftedGPSelection k σ μ τ βSqrt x y ↔
      ∀ (t : ℕ) (z : X),
        liftedUCBScore k σ μ τ x y t (βSqrt t) z ≤
          liftedUCBScore k σ μ τ x y t (βSqrt t) (x t) := by rfl

/-- Instantaneous regret $r_t = f(x^\star) - f(x_t)$ relative to a reference point `xStar`. -/
def instRegret {X : Type*} (f : X → ℝ) (xStar x_t : X) : ℝ :=
  f xStar - f x_t

/-- Definitional expansion of `instRegret`. -/
theorem instRegret_def {X : Type*} (f : X → ℝ) (xStar x_t : X) :
    instRegret f xStar x_t = f xStar - f x_t := by rfl

/-- Instantaneous regret at `xStar` itself vanishes. -/
@[simp, grind =]
theorem instRegret_self {X : Type*} (f : X → ℝ) (xStar : X) :
    instRegret f xStar xStar = 0 := by
  rw [instRegret_def]
  exact sub_self (f xStar)

/-- Cumulative regret $R_T = \sum_{t = 0}^{T - 1} (f(x^\star) - f(x_t))$ over `T` rounds. -/
def cumRegret {X : Type*} (f : X → ℝ) (xStar : X) (x : ℕ → X) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, instRegret f xStar (x t)

/-- Definitional expansion of `cumRegret`. -/
theorem cumRegret_def {X : Type*} (f : X → ℝ) (xStar : X) (x : ℕ → X) (T : ℕ) :
    cumRegret f xStar x T = ∑ t ∈ Finset.range T, instRegret f xStar (x t) := by rfl

/-- Over `0` rounds, `cumRegret` vanishes. -/
@[simp, grind =]
theorem cumRegret_zero {X : Type*} (f : X → ℝ) (xStar : X) (x : ℕ → X) :
    cumRegret f xStar x 0 = 0 := by
  simp [cumRegret]

/-- One-step recursion for `cumRegret` at horizon `T + 1`. -/
theorem cumRegret_succ {X : Type*} (f : X → ℝ) (xStar : X) (x : ℕ → X) (T : ℕ) :
    cumRegret f xStar x (T + 1) = cumRegret f xStar x T + instRegret f xStar (x T) := by
  rw [cumRegret_def, cumRegret_def, Finset.sum_range_succ]

/-- Deterministic one-step Lifted-GP-UCB regret inequality: under residual posterior confidence
bounds at `xStar` and `x t` together with `liftedUCBScore` optimality of `x t` against `xStar`,
`instRegret f xStar (x t) ≤ 2 * βSqrt * gpPostStd k σ (fun i : Fin t ↦ x i) (x t)`. -/
theorem instRegret_le_two_mul_gpPostStd {X : Type*} {k : X → X → ℝ} {σ : ℝ}
    {f μ τ fRes : X → ℝ} {x : ℕ → X} {y : ℕ → ℝ} {t : ℕ} {βSqrt : ℝ} {xStar : X}
    (hf : ∀ z, f z = μ z + τ z + fRes z)
    (hStar :
      |fRes xStar - gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) xStar| ≤
        βSqrt * gpPostStd k σ (fun i : Fin t ↦ x i) xStar)
    (hxt :
      |fRes (x t) - gpPostMean k σ (fun i : Fin t ↦ x i) (residualLabels y μ τ x t) (x t)| ≤
        βSqrt * gpPostStd k σ (fun i : Fin t ↦ x i) (x t))
    (hsel :
      liftedUCBScore k σ μ τ x y t βSqrt xStar ≤ liftedUCBScore k σ μ τ x y t βSqrt (x t)) :
    instRegret f xStar (x t) ≤ 2 * βSqrt * gpPostStd k σ (fun i : Fin t ↦ x i) (x t) := by
  rw [instRegret_def, hf xStar, hf (x t)]
  rw [liftedUCBScore_def, liftedUCBScore_def] at hsel
  have hStar' := (abs_le.mp hStar).2
  have hxt' := (abs_le.mp hxt).1
  linarith

end Papers.arxiv_2605_17976

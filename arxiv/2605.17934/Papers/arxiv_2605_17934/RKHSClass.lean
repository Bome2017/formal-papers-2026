module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2605_17934.PinballOptimality
public import Papers.arxiv_2605_17934.Preliminaries

/-!
# RKHS Function Class for C-SymmPI

This module formalizes Appendix D and Section G.5 (Reproducing Kernel Hilbert Space function class,
Assumption D.1, Gram-matrix representer theorem via orthogonal projection, existence and uniqueness
of regularized weighted pinball minimizers, Bousquet–Elisseeff leave-one-out stability, conditional
density slab bound, and Theorem D.1) from `arXiv:2605.17934v1` under standard Lean axioms, together
with the `1/(m-1)` leave-one-out stability counterexample
(`exists_rkhsLooInv_stability_counterexample`). The Section 5 errata counterexamples and joint
non-vacuity witness live in `Papers.arxiv_2605_17934.RKHSExamples`.

## Source correspondence

* Appendix D & Section G.5: `rkhsScalarKernel`,
  `rkhsFeature`, `rkhsBall`, `IsBoundedKernel`, `norm_rkhsFeature_le`, `abs_rkhs_apply_le`,
  `abs_rkhs_apply_le_of_mem_rkhsBall`, `rkhs_leaveOneOut_sup_le`, `rkhsGramMatrix`,
  `rkhsFiniteExpansion`, `rkhs_representer_of_isMin`,
  `existsUnique_rkhsWeightedPinball_minimizer`, `rkhsLooEstimator`,
  `bousquet_elisseeff_rkhs_loo_stability`, `measureReal_abs_sub_le_of_condDistrib_le`,
  `rkhsCSymmpiSet`, `rkhsCSymmpi_near_conditional_coverage_of_lam`,
  `rkhsCSymmpi_near_conditional_coverage`.

## Formalization Notes

* Section G.5: the leave-one-out objective displayed with weight
  $1 / (m - 1)$ can reach instability $(1 - \alpha) / (2 \lambda) > \kappa / (2 \lambda m)$ at
  $m = 2$, whereas the $1 / m$-weighted leave-one-out objective of Bousquet–Elisseeff gives
  $\kappa / (2 \lambda m)$ (`exists_rkhsLooInv_stability_counterexample`).
* For the equation (D.1) ball-constraint counterexample and Theorem D.1 marginal-vs-conditional
  density counterexample, see `Papers.arxiv_2605_17934.RKHSExamples`.
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace Matrix ENNReal

/-! ### Section 1: RKHS Interface, Bounded Kernel, Gram Matrix, and Penalty -/

/-- The scalar reproducing kernel $K(o_1, o_2) = \mathrm{RKHS.kernel}\ H\ o_1\ o_2\ 1$ of a real-
valued reproducing kernel Hilbert space $H \subseteq (\mathcal{O} \to \mathbb{R})$. -/
noncomputable def rkhsScalarKernel (H : Type*) {O : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o₁ o₂ : O) : ℝ :=
  RKHS.kernel H o₁ o₂ 1

theorem rkhsScalarKernel_def (H : Type*) {O : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o₁ o₂ : O) :
    rkhsScalarKernel H o₁ o₂ = RKHS.kernel H o₁ o₂ 1 := by
  unfold rkhsScalarKernel; rfl

/-- The kernel feature vector $K(\cdot, o) = \mathrm{RKHS.kerFun}\ H\ o\ 1 \in H$ representing point
evaluation at $o \in \mathcal{O}$. -/
noncomputable def rkhsFeature (H : Type*) {O : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : O) : H :=
  RKHS.kerFun H o 1

theorem rkhsFeature_def (H : Type*) {O : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : O) :
    rkhsFeature H o = RKHS.kerFun H o 1 := by
  unfold rkhsFeature; rfl

/-- Reproducing property (right version): $\langle f, K(\cdot, o)\rangle_K = f(o)$. -/
@[simp, grind =]
theorem inner_rkhsFeature {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (f : H) (o : O) : ⟪f, rkhsFeature H o⟫_ℝ = f o := by
  simp [rkhsFeature_def, RKHS.inner_kerFun]

/-- Reproducing property (left version): $\langle K(\cdot, o), f\rangle_K = f(o)$. -/
@[simp, grind =]
theorem rkhsFeature_inner {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (o : O) (f : H) : ⟪rkhsFeature H o, f⟫_ℝ = f o := by
  simp [rkhsFeature_def, RKHS.kerFun_inner]

/-- Evaluating `rkhsFeature H o₂` at `o₁` gives `rkhsScalarKernel H o₁ o₂`. -/
@[simp, grind =]
theorem rkhsFeature_apply {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (o₁ o₂ : O) :
    rkhsFeature H o₂ o₁ = rkhsScalarKernel H o₁ o₂ := by
  simp [rkhsFeature_def, rkhsScalarKernel_def, RKHS.kerFun_apply]

/-- Inner product of two kernel feature vectors:
$\langle K(\cdot, o_2), K(\cdot, o_1)\rangle_K = K(o_1, o_2)$. -/
theorem inner_rkhsFeature_rkhsFeature {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (o₁ o₂ : O) :
    ⟪rkhsFeature H o₂, rkhsFeature H o₁⟫_ℝ = rkhsScalarKernel H o₁ o₂ := by
  rw [inner_rkhsFeature, rkhsFeature_apply]

/-- Symmetry of the scalar reproducing kernel: $K(o_1, o_2) = K(o_2, o_1)$. -/
theorem rkhsScalarKernel_symm {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (o₁ o₂ : O) :
    rkhsScalarKernel H o₁ o₂ = rkhsScalarKernel H o₂ o₁ := by
  rw [← inner_rkhsFeature_rkhsFeature, real_inner_comm, inner_rkhsFeature_rkhsFeature]

/-- Squared RKHS norm of a kernel feature vector: $\|K(\cdot, o)\|_K^2 = K(o, o)$. -/
theorem norm_rkhsFeature_sq {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (o : O) :
    ‖rkhsFeature H o‖ ^ 2 = rkhsScalarKernel H o o := by
  rw [← real_inner_self_eq_norm_sq, inner_rkhsFeature_rkhsFeature]

/-- Non-negativity of the kernel diagonal: $0 \le K(o, o)$. -/
theorem rkhsScalarKernel_diag_nonneg {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (o : O) : 0 ≤ rkhsScalarKernel H o o := by
  rw [← norm_rkhsFeature_sq]; positivity

/-- The closed ball $B_M(H) = \{f \in H : \|f\|_K \le M\}$ of radius $M$ in an RKHS $H$. -/
def rkhsBall (H : Type*) [SeminormedAddCommGroup H] (M : ℝ) : Set H := {f : H | ‖f‖ ≤ M}

theorem rkhsBall_def (H : Type*) [SeminormedAddCommGroup H] (M : ℝ) :
    rkhsBall H M = {f : H | ‖f‖ ≤ M} := by
  unfold rkhsBall; rfl

@[simp, grind =]
theorem mem_rkhsBall_iff {H : Type*} [SeminormedAddCommGroup H] {M : ℝ} {f : H} :
    f ∈ rkhsBall H M ↔ ‖f‖ ≤ M := by
  unfold rkhsBall; rfl

/-- Bounded kernel condition (Assumption D.1): $\kappa > 0$ and $K(o, o) \le \kappa^2$ for all
$o \in \mathcal{O}$. -/
def IsBoundedKernel (H : Type*) {O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ o : O, rkhsScalarKernel H o o ≤ κ ^ 2

theorem isBoundedKernel_def (H : Type*) {O : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (κ : ℝ) :
    IsBoundedKernel H κ ↔ 0 < κ ∧ ∀ o : O, rkhsScalarKernel H o o ≤ κ ^ 2 := by
  unfold IsBoundedKernel; rfl

/-- Under `IsBoundedKernel H κ`, $\|K(\cdot, o)\|_K \le \kappa$ for every $o \in \mathcal{O}$. -/
theorem norm_rkhsFeature_le {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] {κ : ℝ} (hκ : IsBoundedKernel H κ) (o : O) :
    ‖rkhsFeature H o‖ ≤ κ := by
  have hsq : ‖rkhsFeature H o‖ ^ 2 ≤ κ ^ 2 := by
    rw [norm_rkhsFeature_sq]; exact ((isBoundedKernel_def H κ).mp hκ).2 o
  exact (abs_le_of_sq_le_sq' hsq ((isBoundedKernel_def H κ).mp hκ).1.le).2

/-- Pointwise evaluation bound: $|f(o)| \le \|f\|_K \kappa$ for all $f \in H, o \in \mathcal{O}$. -/
theorem abs_rkhs_apply_le {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] {κ : ℝ} (hκ : IsBoundedKernel H κ) (f : H) (o : O) :
    |f o| ≤ ‖f‖ * κ := by
  rw [← inner_rkhsFeature f o]
  exact (abs_real_inner_le_norm f (rkhsFeature H o)).trans
    (mul_le_mul_of_nonneg_left (norm_rkhsFeature_le hκ o) (norm_nonneg f))

/-- Pointwise difference bound: $|f(o) - g(o)| \le \|f - g\|_K \kappa$. -/
theorem abs_rkhs_sub_apply_le {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] {κ : ℝ} (hκ : IsBoundedKernel H κ) (f g : H) (o : O) :
    |f o - g o| ≤ ‖f - g‖ * κ := by
  have hsub : f o - g o = (f - g) o := by simp
  rw [hsub]; exact abs_rkhs_apply_le hκ (f - g) o

/-- Uniform supremum bound on $B_M(H)$: if $f \in B_M(H)$, then $|f(o)| \le \kappa M$. -/
theorem abs_rkhs_apply_le_of_mem_rkhsBall {H O : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {κ M : ℝ}
    (hκ : IsBoundedKernel H κ) {f : H} (hf : f ∈ rkhsBall H M) (o : O) :
    |f o| ≤ κ * M := by
  calc |f o| ≤ ‖f‖ * κ := abs_rkhs_apply_le hκ f o
    _ ≤ M * κ := mul_le_mul_of_nonneg_right (mem_rkhsBall_iff.mp hf)
        ((isBoundedKernel_def H κ).mp hκ).1.le
    _ = κ * M := mul_comm M κ

/-- Leave-one-out uniform stability bound: if $\|\hat{t} - \hat{t}^{-e}\|_K \le \frac{\kappa}
{2 \lambda m}$, then $|\hat{t}(o) - \hat{t}^{-e}(o)| \le \frac{\kappa^2}{2 \lambda m}$. -/
theorem rkhs_leaveOneOut_sup_le {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] {κ lam : ℝ} {m : ℕ} (hκ : IsBoundedKernel H κ)
    {t_hat t_loo : H} (hstab : ‖t_hat - t_loo‖ ≤ κ / (2 * lam * (m : ℝ))) (o : O) :
    |t_hat o - t_loo o| ≤ κ ^ 2 / (2 * lam * (m : ℝ)) := by
  calc |t_hat o - t_loo o| ≤ ‖t_hat - t_loo‖ * κ := abs_rkhs_sub_apply_le hκ t_hat t_loo o
    _ ≤ (κ / (2 * lam * (m : ℝ))) * κ :=
        mul_le_mul_of_nonneg_right hstab ((isBoundedKernel_def H κ).mp hκ).1.le
    _ = κ ^ 2 / (2 * lam * (m : ℝ)) := by ring

/-- The Gram matrix $\mathbf{K}_{i j} = K(x_i, x_j)$ of $H$ at `pts : Fin m → O`. -/
noncomputable def rkhsGramMatrix (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (pts : Fin m → O) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ rkhsScalarKernel H (pts i) (pts j)

theorem rkhsGramMatrix_def (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (pts : Fin m → O) :
    rkhsGramMatrix H pts = Matrix.of fun i j ↦ rkhsScalarKernel H (pts i) (pts j) := by
  unfold rkhsGramMatrix; rfl

@[simp, grind =]
theorem rkhsGramMatrix_apply (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (pts : Fin m → O) (i j : Fin m) :
    rkhsGramMatrix H pts i j = rkhsScalarKernel H (pts i) (pts j) := by
  unfold rkhsGramMatrix; rfl

/-- The finite kernel expansion $\sum_{j=1}^m c_j K(\cdot, x_j) \in H$. -/
noncomputable def rkhsFiniteExpansion (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (pts : Fin m → O)
    (c : Fin m → ℝ) : H :=
  ∑ j : Fin m, c j • rkhsFeature H (pts j)

theorem rkhsFiniteExpansion_def (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (pts : Fin m → O)
    (c : Fin m → ℝ) :
    rkhsFiniteExpansion H pts c = ∑ j : Fin m, c j • rkhsFeature H (pts j) := by
  unfold rkhsFiniteExpansion; rfl

/-- Evaluating $\sum_j c_j K(\cdot, x_j)$ at $x_i$ gives $(\mathbf{K} c)_i$. -/
theorem rkhsFiniteExpansion_apply {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (pts : Fin m → O)
    (c : Fin m → ℝ) (i : Fin m) :
    rkhsFiniteExpansion H pts c (pts i) = (rkhsGramMatrix H pts).mulVec c i := by
  rw [← inner_rkhsFeature (rkhsFiniteExpansion H pts c) (pts i), rkhsFiniteExpansion_def,
    sum_inner]
  simp only [real_inner_smul_left, inner_rkhsFeature_rkhsFeature, Matrix.mulVec, dotProduct,
    rkhsGramMatrix_apply, mul_comm]

/-- The squared RKHS norm of $\sum_j c_j K(\cdot, x_j)$ equals $c^\top \mathbf{K} c$. -/
theorem norm_rkhsFiniteExpansion_sq {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (pts : Fin m → O)
    (c : Fin m → ℝ) :
    ‖rkhsFiniteExpansion H pts c‖ ^ 2 = dotProduct c ((rkhsGramMatrix H pts).mulVec c) := by
  rw [← real_inner_self_eq_norm_sq]; nth_rw 1 [rkhsFiniteExpansion_def]; rw [sum_inner]
  simp only [real_inner_smul_left, rkhsFeature_inner, rkhsFiniteExpansion_apply, dotProduct]

/-- The RKHS Gram matrix $\mathbf{K}_{i j} = K(x_i, x_j)$ is symmetric positive semidefinite. -/
theorem posSemidef_rkhsGramMatrix {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (pts : Fin m → O) :
    (rkhsGramMatrix H pts).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext i j; simp [rkhsGramMatrix_apply, rkhsScalarKernel_symm]
  · simp [← norm_rkhsFiniteExpansion_sq]

/-- The quadratic RKHS norm regularizer $\mathcal{R}(t) = \lambda \|t\|_K^2$. -/
def rkhsPenalty {H : Type*} [SeminormedAddCommGroup H] (lam : ℝ) (t : H) : ℝ := lam * ‖t‖ ^ 2

theorem rkhsPenalty_def {H : Type*} [SeminormedAddCommGroup H] (lam : ℝ) (t : H) :
    rkhsPenalty lam t = lam * ‖t‖ ^ 2 := by
  unfold rkhsPenalty; rfl

@[simp, grind =]
theorem rkhsPenalty_apply {H : Type*} [SeminormedAddCommGroup H] (lam : ℝ) (t : H) :
    rkhsPenalty lam t = lam * ‖t‖ ^ 2 := by
  unfold rkhsPenalty; rfl

/-- Directional derivative of $\mathcal{R}(t) = \lambda \|t\|_K^2$ at $t$ in direction $f$:
$2 \lambda \langle t, f\rangle_K$. -/
theorem tendsto_rkhsPenalty_dirDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lam : ℝ) (t f : H) :
    Filter.Tendsto (fun ε : ℝ ↦ (rkhsPenalty lam (t + ε • f) - rkhsPenalty lam t) / ε)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * lam * ⟪t, f⟫_ℝ)) := by
  have hcont : Continuous (fun ε : ℝ ↦ 2 * lam * ⟪t, f⟫_ℝ + ε * (lam * ‖f‖ ^ 2)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlin : Filter.Tendsto (fun ε : ℝ ↦ 2 * lam * ⟪t, f⟫_ℝ + ε * (lam * ‖f‖ ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (2 * lam * ⟪t, f⟫_ℝ)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε
  have hexp : ‖t + ε • f‖ ^ 2 = ‖t‖ ^ 2 + 2 * ε * ⟪t, f⟫_ℝ + ε ^ 2 * ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq t,
      ← real_inner_self_eq_norm_sq f, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm f t]
    ring
  rw [rkhsPenalty_def, rkhsPenalty_def, hexp]
  have hring : lam * (‖t‖ ^ 2 + 2 * ε * ⟪t, f⟫_ℝ + ε ^ 2 * ‖f‖ ^ 2) - lam * ‖t‖ ^ 2 =
      ε * (2 * lam * ⟪t, f⟫_ℝ + ε * (lam * ‖f‖ ^ 2)) := by ring
  rw [hring, mul_div_cancel_left₀ _ hε0]

/-- Cauchy–Schwarz bound on the RKHS penalty directional derivative: if $\lambda \ge 0$, $M \ge 0$,
and $t, f \in B_M(H)$, then $|2 \lambda \langle t, f\rangle_K| \le 2 \lambda M^2$. -/
theorem abs_rkhsPenalty_dirDeriv_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M) {t f : H}
    (ht : t ∈ rkhsBall H M) (hf : f ∈ rkhsBall H M) :
    |2 * lam * ⟪t, f⟫_ℝ| ≤ 2 * lam * M ^ 2 := by
  have h2lam : 0 ≤ 2 * lam := by linarith
  rw [abs_mul, abs_of_nonneg h2lam]
  have hinner : |⟪t, f⟫_ℝ| ≤ M ^ 2 := by
    calc |⟪t, f⟫_ℝ| ≤ ‖t‖ * ‖f‖ := abs_real_inner_le_norm t f
      _ ≤ M * M := mul_le_mul (mem_rkhsBall_iff.mp ht) (mem_rkhsBall_iff.mp hf) (norm_nonneg f) hM
      _ = M ^ 2 := (sq M).symm
  exact mul_le_mul_of_nonneg_left hinner h2lam

/-- Pointwise first-order subgradient inequality for an RKHS minimizer of the
$\lambda \|\cdot\|_K^2$-regularized weighted pinball loss. -/
theorem abs_sum_pinball_first_order_add_rkhsPenalty_le {O H ι : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H O ℝ] {α lam : ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (o : ι → O) (s : ι → ℝ) {t_hat : H} (f : H)
    (hopt : ∀ ε : ℝ,
      (∑ i : ι, w i * pinballLoss α (t_hat (o i)) (s i)) + rkhsPenalty lam t_hat ≤
        (∑ i : ι, w i * pinballLoss α ((t_hat + ε • f) (o i)) (s i)) +
          rkhsPenalty lam (t_hat + ε • f)) :
    |(∑ i : ι, w i * (f (o i) * (α - if t_hat (o i) < s i then 1 else 0))) +
        2 * lam * ⟪t_hat, f⟫_ℝ| ≤
      ∑ i : ι, w i * (if s i = t_hat (o i) then |f (o i)| else 0) := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  · have hex : ∃ o₀ : O, f o₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf0 (RKHS.ext fun o ↦ by simp [hall o])
    obtain ⟨o₀, ho₀⟩ := hex
    let R : (O → ℝ) → ℝ := fun g ↦ rkhsPenalty lam (t_hat + ((g o₀ - t_hat o₀) / f o₀) • f)
    have hR_line : ∀ ε : ℝ, R ((t_hat : O → ℝ) + ε • (f : O → ℝ)) =
        rkhsPenalty lam (t_hat + ε • f) := fun ε ↦ by
      dsimp [R]; rw [add_sub_cancel_left, mul_div_cancel_right₀ ε ho₀]
    have hR0 : R (t_hat : O → ℝ) = rkhsPenalty lam t_hat := by simpa using hR_line 0
    have hR_deriv : HasDirectionalDeriv R (t_hat : O → ℝ) (f : O → ℝ)
        (2 * lam * ⟪t_hat, f⟫_ℝ) := by
      rw [HasDirectionalDeriv_def]
      simpa only [hR_line, hR0] using tendsto_rkhsPenalty_dirDeriv lam t_hat f
    exact abs_sum_pinball_first_order_add_dirDeriv_le hw o s hR_deriv fun ε ↦ by
      rw [hR_line ε, hR0]; simpa using hopt ε

/-- The RKHS C-SymmPI prediction set
$T^{\mathrm{C\text{-}SymmPI}}_K(z_{\mathrm{obs}}) =
\{z \in \mathcal{Z} : \psi(V(z)) \le \hat{t}_z^K(z_{\mathrm{obs}}) \land
\mathrm{obs}(z) = z_{\mathrm{obs}}\}$. -/
def rkhsCSymmpiSet {Z O Ztilde H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H O ℝ] (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat : Z → H)
    (z_obs : O) : Set Z :=
  {z : Z | ψ (V z) ≤ (t_hat z) z_obs ∧ obs z = z_obs}

theorem rkhsCSymmpiSet_def {Z O Ztilde H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H O ℝ] (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (t_hat : Z → H)
    (z_obs : O) :
    rkhsCSymmpiSet obs V ψ t_hat z_obs =
      {z : Z | ψ (V z) ≤ (t_hat z) z_obs ∧ obs z = z_obs} := by
  unfold rkhsCSymmpiSet; rfl

@[simp, grind =]
theorem mem_rkhsCSymmpiSet_iff {Z O Ztilde H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H O ℝ] {obs : Z → O} {V : Z → Ztilde} {ψ : Ztilde → ℝ}
    {t_hat : Z → H} {z_obs : O} {z : Z} :
    z ∈ rkhsCSymmpiSet obs V ψ t_hat z_obs ↔ ψ (V z) ≤ (t_hat z) z_obs ∧ obs z = z_obs := by
  unfold rkhsCSymmpiSet; rfl

@[grind =]
theorem mem_covSet_rkhsCSymmpiSet_iff {Z O Ztilde H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H O ℝ] {obs : Z → O} {V : Z → Ztilde} {ψ : Ztilde → ℝ}
    {t_hat : Z → H} {z : Z} :
    z ∈ covSet obs (rkhsCSymmpiSet obs V ψ t_hat) ↔ ψ (V z) ≤ (t_hat z) (obs z) := by
  rw [mem_covSet_iff, mem_rkhsCSymmpiSet_iff]; simp

/-- Pointwise identity relating the coverage residual of `rkhsCSymmpiSet` to the subgradient step
indicator $\alpha - \mathbf{1}\{\hat{t}_z(\mathrm{obs}(z)) < \psi(V(z))\}$. -/
theorem covIndicator_rkhsCSymmpiSet_sub_eq {Z O Ztilde H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H O ℝ] (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ)
    (t_hat : Z → H) (α : ℝ) (z : Z) :
    covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α) =
      α - if (t_hat z) (obs z) < ψ (V z) then 1 else 0 := by
  by_cases h : ψ (V z) ≤ (t_hat z) (obs z)
  · have hmem : z ∈ rkhsCSymmpiSet obs V ψ t_hat (obs z) := ⟨h, rfl⟩
    rw [covIndicator_of_mem hmem, ite_eq_right (not_lt_of_ge h)]; ring
  · have hnot : z ∉ rkhsCSymmpiSet obs V ψ t_hat (obs z) := fun hm ↦ h hm.1
    rw [covIndicator_of_notMem hnot, ite_eq_left (not_le.mp h)]; ring

/-! ### Section 2: Representer Theorem, Unique Minimizers, and Strong Convexity -/

/-- The nodal kernel subspace `RKHS.nodalSubspace H o` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_nodalSubspace (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : Fin m → O) :
    FiniteDimensional ℝ (RKHS.nodalSubspace H o) := by
  rw [RKHS.nodalSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The finite-dimensional nodal kernel subspace `RKHS.nodalSubspace H o` is closed in `H`. -/
theorem isClosed_nodalSubspace (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : Fin m → O) :
    IsClosed (RKHS.nodalSubspace H o : Set H) := by
  have : FiniteDimensional ℝ (RKHS.nodalSubspace H o) := finiteDimensional_nodalSubspace H o
  exact Submodule.isClosed_of_finiteDimensional (RKHS.nodalSubspace H o)

/-- The finite-dimensional nodal kernel subspace `RKHS.nodalSubspace H o` is complete. -/
theorem completeSpace_nodalSubspace (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : Fin m → O) :
    CompleteSpace (RKHS.nodalSubspace H o) :=
  (isClosed_nodalSubspace H o).completeSpace_coe

/-- Orthogonal projection onto `RKHS.nodalSubspace H o` preserves point evaluations at `o i`. -/
theorem rkhs_starProjection_apply {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : Fin m → O)
    [(RKHS.nodalSubspace H o).HasOrthogonalProjection] (t : H) (i : Fin m) :
    (RKHS.nodalSubspace H o).starProjection t (o i) = t (o i) := by
  have horth := Submodule.starProjection_inner_eq_zero t (rkhsFeature H (o i))
    (by simpa [rkhsFeature_def] using RKHS.kerFun_mem_nodalSubspace o i)
  rw [inner_sub_left, inner_rkhsFeature, inner_rkhsFeature, sub_eq_zero] at horth
  exact horth.symm

/-- Pythagorean norm decomposition for orthogonal projection onto `RKHS.nodalSubspace H o`. -/
theorem norm_sq_eq_norm_starProjection_sq_add {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : Fin m → O)
    [(RKHS.nodalSubspace H o).HasOrthogonalProjection] (t : H) :
    ‖t‖ ^ 2 = ‖(RKHS.nodalSubspace H o).starProjection t‖ ^ 2 +
      ‖t - (RKHS.nodalSubspace H o).starProjection t‖ ^ 2 := by
  set S := RKHS.nodalSubspace H o
  have horth : ⟪S.starProjection t, t - S.starProjection t⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero t _ (Submodule.starProjection_apply_mem S t)
  calc ‖t‖ ^ 2 = ‖S.starProjection t + (t - S.starProjection t)‖ ^ 2 := by rw [add_sub_cancel]
    _ = ‖S.starProjection t‖ ^ 2 + 2 * ⟪S.starProjection t, t - S.starProjection t⟫_ℝ +
          ‖t - S.starProjection t‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖S.starProjection t‖ ^ 2 + ‖t - S.starProjection t‖ ^ 2 := by rw [horth]; ring

/-- Orthogonal projection onto `RKHS.nodalSubspace H o` decreases squared norm strictly outside. -/
theorem norm_rkhs_starProjection_sq_lt_of_notMem {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : Fin m → O)
    [(RKHS.nodalSubspace H o).HasOrthogonalProjection] {t : H}
    (ht : t ∉ RKHS.nodalSubspace H o) :
    ‖(RKHS.nodalSubspace H o).starProjection t‖ ^ 2 < ‖t‖ ^ 2 := by
  have hne : t - (RKHS.nodalSubspace H o).starProjection t ≠ 0 := fun h0 ↦
    ht (sub_eq_zero.mp h0 ▸ Submodule.starProjection_apply_mem (RKHS.nodalSubspace H o) t)
  have hpos : 0 < ‖t - (RKHS.nodalSubspace H o).starProjection t‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  linarith [norm_sq_eq_norm_starProjection_sq_add o t]

/-- Membership in `RKHS.nodalSubspace H o` is equivalent to `rkhsFiniteExpansion H o c`. -/
theorem mem_nodalSubspace_iff_exists_rkhsFiniteExpansion {H O : Type*} {m : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ]
    (o : Fin m → O) (t : H) :
    t ∈ RKHS.nodalSubspace H o ↔ ∃ c : Fin m → ℝ, t = rkhsFiniteExpansion H o c := by
  rw [RKHS.nodalSubspace_def, Submodule.mem_span_range_iff_exists_fun ℝ]
  exact ⟨fun ⟨c, h⟩ ↦ ⟨c, by simp [rkhsFiniteExpansion_def, rkhsFeature_def, h]⟩,
    fun ⟨c, h⟩ ↦ ⟨c, by simp [rkhsFiniteExpansion_def, rkhsFeature_def, h]⟩⟩

/-- **Representer Theorem** (`appendix.tex:256-261`): for any loss `L : (Fin m → ℝ) → ℝ` and
`0 < lam`, any global minimizer $\hat{t} \in H$ of $t \mapsto L(t(o_1), \dots, t(o_m)) +
\lambda \|t\|_K^2$ lies in `RKHS.nodalSubspace H o` and equals `rkhsFiniteExpansion H o c`. -/
theorem rkhs_representer_of_isMin {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (o : Fin m → O)
    (L : (Fin m → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) {t_hat : H}
    (hmin : ∀ t : H, L (fun i ↦ t_hat (o i)) + rkhsPenalty lam t_hat ≤
      L (fun i ↦ t (o i)) + rkhsPenalty lam t) :
    t_hat ∈ RKHS.nodalSubspace H o ∧ ∃ c : Fin m → ℝ, t_hat = rkhsFiniteExpansion H o c := by
  have : CompleteSpace (RKHS.nodalSubspace H o) := completeSpace_nodalSubspace H o
  have hmem : t_hat ∈ RKHS.nodalSubspace H o := by
    by_contra hnot
    let t_S := (RKHS.nodalSubspace H o).starProjection t_hat
    have heval : (fun i : Fin m ↦ t_S (o i)) = fun i : Fin m ↦ t_hat (o i) :=
      funext fun i ↦ rkhs_starProjection_apply o t_hat i
    have hpen : rkhsPenalty lam t_S < rkhsPenalty lam t_hat := by
      rw [rkhsPenalty_def, rkhsPenalty_def]
      exact mul_lt_mul_of_pos_left (norm_rkhs_starProjection_sq_lt_of_notMem o hnot) hlam
    have hobj := hmin t_S
    rw [heval] at hobj
    linarith
  exact ⟨hmem, (mem_nodalSubspace_iff_exists_rkhsFiniteExpansion o t_hat).mp hmem⟩

private theorem norm_convex_comb_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (ε : ℝ) :
    ‖(1 - ε) • u + ε • v‖ ^ 2 =
      (1 - ε) * ‖u‖ ^ 2 + ε * ‖v‖ ^ 2 - ε * (1 - ε) * ‖v - u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v, ← real_inner_self_eq_norm_sq (v - u)]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm v u]
  ring

/-- Strong-convexity quadratic growth for the regularized weighted pinball objective: at any
global minimizer $u \in H$ of $J(t) = \sum_i w_i \ell_\alpha(t(o_i), s_i) + \lambda \|t\|_K^2$,
one has $\lambda \|v - u\|_K^2 \le J(v) - J(u)$ for every $v \in H$. -/
theorem rkhsWeightedPinball_sub_ge {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H O ℝ] {α lam : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (o : Fin m → O) (s : Fin m → ℝ) {u : H}
    (hmin : ∀ t : H,
      (∑ i : Fin m, w i * pinballLoss α (u (o i)) (s i)) + rkhsPenalty lam u ≤
        (∑ i : Fin m, w i * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t)
    (v : H) :
    lam * ‖v - u‖ ^ 2 ≤
      ((∑ i : Fin m, w i * pinballLoss α (v (o i)) (s i)) + rkhsPenalty lam v) -
        ((∑ i : Fin m, w i * pinballLoss α (u (o i)) (s i)) + rkhsPenalty lam u) := by
  let J : H → ℝ := fun t ↦ (∑ i : Fin m, w i * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t
  have hε_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (1 - ε) * (lam * ‖v - u‖ ^ 2) ≤ J v - J u := by
    intro ε hε
    let t_ε : H := (1 - ε) • u + ε • v
    have hsum_conv :
        ∑ i : Fin m, w i * pinballLoss α (t_ε (o i)) (s i) ≤
          (1 - ε) * (∑ i : Fin m, w i * pinballLoss α (u (o i)) (s i)) +
            ε * (∑ i : Fin m, w i * pinballLoss α (v (o i)) (s i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heval : t_ε (o i) = (1 - ε) * u (o i) + ε * v (o i) := by simp [t_ε, smul_eq_mul]
      have hconv := (convexOn_pinballLoss hα₀ hα₁ (s i)).2 (Set.mem_univ (u (o i)))
        (Set.mem_univ (v (o i))) (sub_nonneg.mpr hε.2.le) hε.1.le (sub_add_cancel 1 ε)
      simp only [smul_eq_mul] at hconv
      rw [heval]
      have hmul := mul_le_mul_of_nonneg_left hconv (hw i)
      linarith
    have hpen_eq : rkhsPenalty lam t_ε =
        (1 - ε) * rkhsPenalty lam u + ε * rkhsPenalty lam v -
          ε * ((1 - ε) * (lam * ‖v - u‖ ^ 2)) := by
      rw [rkhsPenalty_def, norm_convex_comb_sq, rkhsPenalty_def, rkhsPenalty_def]; ring
    have hJu : J u ≤ J t_ε := hmin t_ε
    have hcomb : J t_ε ≤ (1 - ε) * J u + ε * J v - ε * ((1 - ε) * (lam * ‖v - u‖ ^ 2)) := by
      dsimp [J]; linarith
    exact (mul_le_mul_iff_of_pos_left hε.1).mp (by linarith)
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ (1 - ε) * (lam * ‖v - u‖ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam * ‖v - u‖ ^ 2)) := by
    have hcont : Continuous (fun ε : ℝ ↦ (1 - ε) * (lam * ‖v - u‖ ^ 2)) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  exact hε_bound ε hε

/-- **Existence and uniqueness** of the global minimizer of the $\lambda \|\cdot\|_K^2$-regularized
weighted pinball objective over an RKHS $H$ for $0 \le \alpha \le 1$, $w_i \ge 0$, and
$\lambda > 0$. -/
theorem existsUnique_rkhsWeightedPinball_minimizer {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {α lam : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hlam : 0 < lam)
    (o : Fin m → O) (s : Fin m → ℝ) :
    ∃! u : H, ∀ t : H,
      (∑ i : Fin m, w i * pinballLoss α (u (o i)) (s i)) + rkhsPenalty lam u ≤
        (∑ i : Fin m, w i * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t := by
  let J : H → ℝ := fun t ↦ (∑ i : Fin m, w i * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t
  have huniq : ∀ u₁ u₂ : H, (∀ t : H, J u₁ ≤ J t) → (∀ t : H, J u₂ ≤ J t) → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂
    have hgrowth := rkhsWeightedPinball_sub_ge hα₀ hα₁ hw o s hu₂ u₁
    have hle : J u₁ - J u₂ ≤ 0 := sub_nonpos.mpr (hu₁ u₂)
    have hsq0 : ‖u₁ - u₂‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u₁ - u₂‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
  let S := RKHS.nodalSubspace H o
  have : FiniteDimensional ℝ S := finiteDimensional_nodalSubspace H o
  have : CompleteSpace S := completeSpace_nodalSubspace H o
  let R : ℝ := Real.sqrt (J 0 / lam) + 1
  have hR_pos : 0 < R := by positivity
  have hJ_nonneg : ∀ t : H, rkhsPenalty lam t ≤ J t := fun t ↦ by
    have hsum : 0 ≤ ∑ i : Fin m, w i * pinballLoss α (t (o i)) (s i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (pinballLoss_nonneg hα₀ hα₁ _ _)
    dsimp [J]; linarith
  have hJ0_nonneg : 0 ≤ J 0 := by simpa [rkhsPenalty_def] using hJ_nonneg 0
  have hcont_S : Continuous (fun t : S ↦ J (t : H)) := by
    refine Continuous.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
      (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2))
    exact continuous_const.mul ((lipschitzWith_pinballLoss hα₀ hα₁ (s i)).continuous.comp
      ((RKHS.continuous_eval_const (H := H) (o i)).comp continuous_subtype_val))
  obtain ⟨u_S, _, hu_S_min⟩ := (isCompact_closedBall (0 : S) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont_S.continuousOn
  have hS_min : ∀ t : S, J (u_S : H) ≤ J (t : H) := by
    intro t
    by_cases ht : t ∈ Metric.closedBall (0 : S) R
    · exact hu_S_min ht
    · have hnorm_gt : R < ‖t‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
      have hsq_gt : J 0 / lam < ‖(t : H)‖ ^ 2 := by
        have hsq : Real.sqrt (J 0 / lam) ^ 2 < ‖t‖ ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (div_nonneg hJ0_nonneg hlam.le)] at hsq
      have hpen_gt : J 0 < rkhsPenalty lam (t : H) := by
        rw [rkhsPenalty_def]; exact (div_lt_iff₀' hlam).mp hsq_gt
      exact (hu_S_min (Metric.mem_closedBall_self hR_pos.le)).trans
        (hpen_gt.trans_le (hJ_nonneg (t : H))).le
  have hproj_min : ∀ t : H, J (u_S : H) ≤ J t := fun t ↦ by
    have hproj := hS_min ⟨S.starProjection t, Submodule.starProjection_apply_mem S t⟩
    have hle_t : J (S.starProjection t) ≤ J t := by
      have heval : ∀ i : Fin m, (S.starProjection t) (o i) = t (o i) :=
        rkhs_starProjection_apply o t
      have hnorm_sq : ‖S.starProjection t‖ ^ 2 ≤ ‖t‖ ^ 2 := by
        linarith [norm_sq_eq_norm_starProjection_sq_add o t, sq_nonneg ‖t - S.starProjection t‖]
      dsimp [J]; simp_rw [heval, rkhsPenalty_def]; gcongr
    exact hproj.trans hle_t
  exact ⟨(u_S : H), hproj_min, fun u' hu' ↦ huniq u' (u_S : H) hu' hproj_min⟩

/-- Canonical global minimizer of the $\lambda \|\cdot\|_K^2$-regularized weighted pinball
objective over $H$ (totalized to $0$ outside $0 \le \alpha \le 1$, $w_i \ge 0$, $\lambda > 0$). -/
noncomputable def rkhsWeightedPinballMinimizer (H : Type*) {O : Type*} {m : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ]
    (α lam : ℝ) (w : Fin m → ℝ) (o : Fin m → O) (s : Fin m → ℝ) : H := by
  classical
  exact if h : 0 ≤ α ∧ α ≤ 1 ∧ (∀ i, 0 ≤ w i) ∧ 0 < lam then
    Classical.choose (existsUnique_rkhsWeightedPinball_minimizer h.1 h.2.1 h.2.2.1 h.2.2.2 o s)
  else 0

theorem rkhsWeightedPinballMinimizer_isMin {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {α lam : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hlam : 0 < lam)
    (o : Fin m → O) (s : Fin m → ℝ) (t : H) :
    (∑ i : Fin m, w i * pinballLoss α (rkhsWeightedPinballMinimizer H α lam w o s (o i)) (s i)) +
        rkhsPenalty lam (rkhsWeightedPinballMinimizer H α lam w o s) ≤
      (∑ i : Fin m, w i * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t := by
  classical
  have h : 0 ≤ α ∧ α ≤ 1 ∧ (∀ i, 0 ≤ w i) ∧ 0 < lam := ⟨hα₀, hα₁, hw, hlam⟩
  rw [rkhsWeightedPinballMinimizer]
  split_ifs
  exact (Classical.choose_spec
    (existsUnique_rkhsWeightedPinball_minimizer h.1 h.2.1 h.2.2.1 h.2.2.2 o s)).1 t

theorem rkhsWeightedPinballMinimizer_eq_of_isMin {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {α lam : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (hlam : 0 < lam)
    (o : Fin m → O) (s : Fin m → ℝ) {u : H}
    (hu : ∀ t : H, (∑ i : Fin m, w i * pinballLoss α (u (o i)) (s i)) + rkhsPenalty lam u ≤
      (∑ i : Fin m, w i * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t) :
    u = rkhsWeightedPinballMinimizer H α lam w o s := by
  classical
  have h : 0 ≤ α ∧ α ≤ 1 ∧ (∀ i, 0 ≤ w i) ∧ 0 < lam := ⟨hα₀, hα₁, hw, hlam⟩
  rw [rkhsWeightedPinballMinimizer]
  split_ifs
  exact (Classical.choose_spec
    (existsUnique_rkhsWeightedPinball_minimizer h.1 h.2.1 h.2.2.1 h.2.2.2 o s)).2 u hu

/-- The canonical leave-`e`-out RKHS estimator $\hat{t}^{-e}$ minimizing the $1/m$-weighted
leave-one-out objective $t \mapsto \frac{1}{m} \sum_{i \ne e} \ell_\alpha(t(o_i), s_i) +
\lambda \|t\|_K^2$. -/
noncomputable def rkhsLooEstimator (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (α lam : ℝ)
    (o : Fin m → O) (s : Fin m → ℝ) (e : Fin m) : H :=
  rkhsWeightedPinballMinimizer H α lam (fun i ↦ if i = e then 0 else 1 / (m : ℝ)) o s

theorem rkhsLooEstimator_def (H : Type*) {O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] (α lam : ℝ)
    (o : Fin m → O) (s : Fin m → ℝ) (e : Fin m) :
    rkhsLooEstimator H α lam o s e =
      rkhsWeightedPinballMinimizer H α lam (fun i ↦ if i = e then 0 else 1 / (m : ℝ)) o s := by
  unfold rkhsLooEstimator; rfl

private theorem sum_looWeight_eq_erase {m : ℕ} (e : Fin m) (g : Fin m → ℝ) :
    (∑ i : Fin m, (if i = e then (0 : ℝ) else 1 / (m : ℝ)) * g i) =
      (1 / (m : ℝ)) * ∑ i ∈ Finset.univ.erase e, g i := by
  classical
  rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
  simp only [↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]

theorem rkhsLooEstimator_isMin {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {α lam : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hlam : 0 < lam) (o : Fin m → O) (s : Fin m → ℝ) (e : Fin m) (t : H) :
    (1 / (m : ℝ)) * (∑ i ∈ Finset.univ.erase e,
        pinballLoss α (rkhsLooEstimator H α lam o s e (o i)) (s i)) +
        rkhsPenalty lam (rkhsLooEstimator H α lam o s e) ≤
      (1 / (m : ℝ)) * (∑ i ∈ Finset.univ.erase e, pinballLoss α (t (o i)) (s i)) +
        rkhsPenalty lam t := by
  have hw : ∀ i : Fin m, 0 ≤ if i = e then (0 : ℝ) else 1 / (m : ℝ) :=
    fun i ↦ by split_ifs <;> positivity
  have hmin := rkhsWeightedPinballMinimizer_isMin hα₀ hα₁ hw hlam o s t
  rw [rkhsLooEstimator_def]
  rwa [sum_looWeight_eq_erase e, sum_looWeight_eq_erase e] at hmin

theorem rkhsLooEstimator_eq_of_isMin {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {α lam : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hlam : 0 < lam) (o : Fin m → O) (s : Fin m → ℝ) (e : Fin m) {u : H}
    (hu : ∀ t : H,
      (1 / (m : ℝ)) * (∑ i ∈ Finset.univ.erase e, pinballLoss α (u (o i)) (s i)) +
          rkhsPenalty lam u ≤
        (1 / (m : ℝ)) * (∑ i ∈ Finset.univ.erase e, pinballLoss α (t (o i)) (s i)) +
          rkhsPenalty lam t) :
    u = rkhsLooEstimator H α lam o s e := by
  have hw : ∀ i : Fin m, 0 ≤ if i = e then (0 : ℝ) else 1 / (m : ℝ) :=
    fun i ↦ by split_ifs <;> positivity
  rw [rkhsLooEstimator_def]
  refine rkhsWeightedPinballMinimizer_eq_of_isMin hα₀ hα₁ hw hlam o s fun t ↦ ?_
  rw [sum_looWeight_eq_erase e, sum_looWeight_eq_erase e]
  exact hu t

/-! ### Section 3: Bousquet–Elisseeff Leave-One-Out Stability -/

/-- **Bousquet–Elisseeff leave-one-out stability** (`appendix.tex:740-746`): for any unconstrained
global minimizer $\hat{t}$ of the $1/m$-weighted regularized pinball objective over $H$, its
leave-`e`-out counterpart $\hat{t}^{-e} = \mathrm{rkhsLooEstimator}$ satisfies
$\|\hat{t} - \hat{t}^{-e}\|_K \le \frac{\kappa}{2 \lambda m}$. -/
theorem bousquet_elisseeff_rkhs_loo_stability {H O : Type*} {m : ℕ} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {α lam κ : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hlam : 0 < lam) (hm : 0 < m) (hκ : IsBoundedKernel H κ)
    (o : Fin m → O) (s : Fin m → ℝ) (e : Fin m) {t_hat : H}
    (hopt : ∀ t : H,
      (∑ i : Fin m, (1 / (m : ℝ)) * pinballLoss α (t_hat (o i)) (s i)) +
          rkhsPenalty lam t_hat ≤
        (∑ i : Fin m, (1 / (m : ℝ)) * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t) :
    ‖t_hat - rkhsLooEstimator H α lam o s e‖ ≤ κ / (2 * lam * (m : ℝ)) := by
  set t_loo := rkhsLooEstimator H α lam o s e
  have hκ_pos : 0 < κ := ((isBoundedKernel_def H κ).mp hκ).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2lam_pos : 0 < 2 * lam := by linarith
  have hw_full : ∀ _ : Fin m, 0 ≤ 1 / (m : ℝ) := fun _ ↦ by positivity
  have hw_loo : ∀ i : Fin m, 0 ≤ if i = e then (0 : ℝ) else 1 / (m : ℝ) :=
    fun i ↦ by split_ifs <;> positivity
  have hfull_ge := rkhsWeightedPinball_sub_ge hα₀ hα₁ hw_full o s hopt t_loo
  have hloo_min : ∀ t : H,
      (∑ i : Fin m, (if i = e then (0 : ℝ) else 1 / (m : ℝ)) *
          pinballLoss α (t_loo (o i)) (s i)) + rkhsPenalty lam t_loo ≤
        (∑ i : Fin m, (if i = e then (0 : ℝ) else 1 / (m : ℝ)) * pinballLoss α (t (o i)) (s i)) +
          rkhsPenalty lam t := fun t ↦ by
    rw [sum_looWeight_eq_erase e, sum_looWeight_eq_erase e]
    exact rkhsLooEstimator_isMin hα₀ hα₁ hlam o s e t
  have hloo_ge := rkhsWeightedPinball_sub_ge hα₀ hα₁ hw_loo o s hloo_min t_hat
  rw [norm_sub_rev t_loo t_hat] at hfull_ge
  have hdiff_obj : ∀ t : H,
      ((∑ i : Fin m, (1 / (m : ℝ)) * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t) -
        ((∑ i : Fin m, (if i = e then (0 : ℝ) else 1 / (m : ℝ)) * pinballLoss α (t (o i)) (s i)) +
          rkhsPenalty lam t) =
      (1 / (m : ℝ)) * pinballLoss α (t (o e)) (s e) := fun t ↦ by
    rw [← Finset.mul_sum, sum_looWeight_eq_erase e,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
    ring
  have hsum_ge : 2 * lam * ‖t_hat - t_loo‖ ^ 2 ≤
      (1 / (m : ℝ)) * (pinballLoss α (t_loo (o e)) (s e) - pinballLoss α (t_hat (o e)) (s e)) := by
    have h1 := hdiff_obj t_loo; have h2 := hdiff_obj t_hat; linarith
  have hlip : pinballLoss α (t_loo (o e)) (s e) - pinballLoss α (t_hat (o e)) (s e) ≤
      ‖t_hat - t_loo‖ * κ := by
    calc pinballLoss α (t_loo (o e)) (s e) - pinballLoss α (t_hat (o e)) (s e)
        ≤ |pinballLoss α (t_loo (o e)) (s e) - pinballLoss α (t_hat (o e)) (s e)| :=
          le_abs_self _
      _ ≤ |t_loo (o e) - t_hat (o e)| := abs_pinballLoss_sub_le hα₀ hα₁ _ _ _
      _ = |t_hat (o e) - t_loo (o e)| := abs_sub_comm _ _
      _ ≤ ‖t_hat - t_loo‖ * κ := abs_rkhs_sub_apply_le hκ t_hat t_loo (o e)
  have hquad : 2 * lam * ‖t_hat - t_loo‖ ^ 2 ≤ ‖t_hat - t_loo‖ * (κ / (m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 1 / (m : ℝ))
    have heq : (1 / (m : ℝ)) * (‖t_hat - t_loo‖ * κ) = ‖t_hat - t_loo‖ * (κ / (m : ℝ)) := by ring
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (t_hat - t_loo)) with h0 | hpos
  · rw [← h0]; positivity
  · have hstep : 2 * lam * ‖t_hat - t_loo‖ ≤ κ / (m : ℝ) :=
      (mul_le_mul_iff_of_pos_left hpos).mp (by linarith)
    calc ‖t_hat - t_loo‖ ≤ (κ / (m : ℝ)) / (2 * lam) := (le_div_iff₀' h2lam_pos).mpr hstep
      _ = κ / (2 * lam * (m : ℝ)) := by ring

private def SignBoolRKHS : Type := ℝ

private noncomputable instance instNormedAddCommGroupSignBool : NormedAddCommGroup SignBoolRKHS :=
  inferInstanceAs (NormedAddCommGroup ℝ)
private noncomputable instance instInnerProductSpaceSignBool :
    InnerProductSpace ℝ SignBoolRKHS :=
  inferInstanceAs (InnerProductSpace ℝ ℝ)
private instance instCompleteSpaceSignBool : CompleteSpace SignBoolRKHS :=
  inferInstanceAs (CompleteSpace ℝ)

private noncomputable instance instRKHSSignBool : RKHS ℝ SignBoolRKHS Bool ℝ where
  coeCLM := ContinuousLinearMap.pi fun b : Bool ↦
    if b then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ
  coeCLM_injective _ _ h := congr_fun h true

private def mkSignBool (r : ℝ) : SignBoolRKHS := r
private def signBoolVal (c : SignBoolRKHS) : ℝ := c

private theorem signBoolRKHS_apply (c : SignBoolRKHS) (b : Bool) :
    c b = if b then signBoolVal c else -signBoolVal c := by
  have h : c b = (if b then ContinuousLinearMap.id ℝ ℝ else
      -ContinuousLinearMap.id ℝ ℝ) c := rfl
  rw [h]; cases b <;> rfl

private theorem isBoundedKernel_signBoolRKHS : IsBoundedKernel SignBoolRKHS 1 := by
  rw [isBoundedKernel_def]
  refine ⟨one_pos, fun b ↦ ?_⟩
  let oneS : SignBoolRKHS := mkSignBool 1
  have h1 : ⟪oneS, rkhsFeature SignBoolRKHS b⟫_ℝ = oneS b := inner_rkhsFeature oneS b
  have h2 : ⟪oneS, rkhsFeature SignBoolRKHS b⟫_ℝ = signBoolVal (rkhsFeature SignBoolRKHS b) := by
    change signBoolVal (rkhsFeature SignBoolRKHS b) * (1 : ℝ) = _; ring
  have hc : signBoolVal (rkhsFeature SignBoolRKHS b) = if b then 1 else -1 := by
    rw [← h2, h1, signBoolRKHS_apply]; rfl
  rw [← rkhsFeature_apply, signBoolRKHS_apply, hc]
  cases b <;> norm_num

/-- Note on `appendix.tex:741`: replacing `1/m` leave-one-out weights by `1/(m-1)` yields
instability `(1 - α)/(2 * λ) = 9/20 > 1/4 = κ/(2 * λ * m)` at `m = 2, κ = 1, λ = 1, α = 1/10`. -/
theorem exists_rkhsLooInv_stability_counterexample :
    ∃ (H O : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H O ℝ) (m : ℕ) (κ lam α : ℝ) (o : Fin m → O) (s : Fin m → ℝ)
      (e : Fin m) (t_hat t_loo_inv : H),
      m = 2 ∧ κ = 1 ∧ lam = 1 ∧ α = 1 / 10 ∧ IsBoundedKernel H κ ∧
      (∀ t : H, (∑ i : Fin m, (1 / (m : ℝ)) * pinballLoss α (t_hat (o i)) (s i)) +
          rkhsPenalty lam t_hat ≤
        (∑ i : Fin m, (1 / (m : ℝ)) * pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t) ∧
      (∀ t : H, (1 / ((m : ℝ) - 1)) * (∑ i ∈ Finset.univ.erase e,
            pinballLoss α (t_loo_inv (o i)) (s i)) + rkhsPenalty lam t_loo_inv ≤
        (1 / ((m : ℝ) - 1)) * (∑ i ∈ Finset.univ.erase e,
          pinballLoss α (t (o i)) (s i)) + rkhsPenalty lam t) ∧
      ‖t_hat - t_loo_inv‖ = (1 - α) / (2 * lam) ∧
      κ / (2 * lam * (m : ℝ)) < ‖t_hat - t_loo_inv‖ := by
  let o : Fin 2 → Bool := ![true, false]
  let s : Fin 2 → ℝ := ![10, 10]
  let t_hat : SignBoolRKHS := mkSignBool 0
  let t_inv : SignBoolRKHS := mkSignBool (-(9 / 20 : ℝ))
  refine ⟨SignBoolRKHS, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    2, 1, 1, 1 / 10, o, s, 0, t_hat, t_inv, rfl, rfl, rfl, rfl,
    isBoundedKernel_signBoolRKHS, ?_, ?_, ?_, ?_⟩
  · intro t
    have h0 := mul_sub_le_pinballLoss (α := 1 / 10) (lam := 9 / 10) ⟨by norm_num, by norm_num⟩
      (t true) 10
    have h1 := mul_sub_le_pinballLoss (α := 1 / 10) (lam := 9 / 10) ⟨by norm_num, by norm_num⟩
      (t false) 10
    rw [signBoolRKHS_apply] at h0 h1
    simp only [↓reduceIte, Bool.false_eq_true] at h0 h1
    have ho0 : o 0 = true := rfl
    have ho1 : o 1 = false := rfl
    have hs0 : s 0 = 10 := rfl
    have hs1 : s 1 = 10 := rfl
    rw [Fin.sum_univ_two, Fin.sum_univ_two, ho0, ho1, hs0, hs1]
    simp only [t_hat, signBoolRKHS_apply, ↓reduceIte, Bool.false_eq_true, rkhsPenalty_apply]
    have hhat0 : signBoolVal (mkSignBool 0) = 0 := rfl
    have hn0 : ‖mkSignBool 0‖ ^ 2 = (0 : ℝ) ^ 2 := by
      change |(0 : ℝ)| ^ 2 = _; norm_num
    have hn_t : ‖t‖ ^ 2 = (signBoolVal t) ^ 2 := by
      change |(signBoolVal t)| ^ 2 = _; exact sq_abs _
    have hpin0 : pinballLoss (1 / 10) (0 : ℝ) 10 = 9 := by
      rw [pinballLoss_eq_of_le _ _ _ (by norm_num)]; norm_num
    rw [hhat0, neg_zero, hpin0, hn0, hn_t]
    norm_num at h0 h1 ⊢
    nlinarith [sq_nonneg (signBoolVal t)]
  · intro t
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.sum_singleton, Finset.sum_singleton]
    have h1 := mul_sub_le_pinballLoss (α := 1 / 10) (lam := 9 / 10) ⟨by norm_num, by norm_num⟩
      (t false) 10
    rw [signBoolRKHS_apply] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have ho1 : o 1 = false := rfl
    have hs1 : s 1 = 10 := rfl
    rw [ho1, hs1, signBoolRKHS_apply, signBoolRKHS_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, rkhsPenalty_apply, one_mul]
    have hinv : signBoolVal t_inv = -(9 / 20 : ℝ) := rfl
    have hval : pinballLoss (1 / 10) (-(signBoolVal t_inv)) 10 = 9 * (10 - 9 / 20) / 10 := by
      rw [hinv, neg_neg, pinballLoss_eq_of_le _ _ _ (by norm_num)]; norm_num
    have hn_inv : ‖t_inv‖ ^ 2 = (-(9 / 20 : ℝ)) ^ 2 := by
      change |(signBoolVal t_inv)| ^ 2 = _; rw [hinv, sq_abs]
    have hn_t : ‖t‖ ^ 2 = (signBoolVal t) ^ 2 := by
      change |(signBoolVal t)| ^ 2 = _; exact sq_abs _
    rw [hval, hn_inv, hn_t]
    nlinarith [sq_nonneg (signBoolVal t + 9 / 20)]
  · change |(0 : ℝ) - -(9 / 20 : ℝ)| = _; norm_num
  · change _ < |(0 : ℝ) - -(9 / 20 : ℝ)|; norm_num

/-! ### Section 4: Conditional-Density Slab Bound and Theorem D.1 -/

/-- Conditional-density slab probability bound: if `Y, X : Z → ℝ` are measurable under a
probability measure `P`, `0 ≤ δ`, `0 ≤ b_ψ`, and `condDistrib Y X P x s ≤ ENNReal.ofReal b_ψ *
volume s` for `P.map X`-almost all `x`, then `P.real {z : Z | |Y z - X z| ≤ δ} ≤ 2 * δ * b_ψ`. -/
theorem measureReal_abs_sub_le_of_condDistrib_le {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {Y X : Z → ℝ} (hY : Measurable Y)
    (hX : Measurable X) {δ b_ψ : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b_ψ)
    (hcond : ∀ᵐ x ∂(P.map X), ∀ s : Set ℝ, MeasurableSet s →
      ProbabilityTheory.condDistrib Y X P x s ≤ ENNReal.ofReal b_ψ * volume s) :
    P.real {z : Z | |Y z - X z| ≤ δ} ≤ 2 * δ * b_ψ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2 - p.1| ≤ δ}
  have hS_meas : MeasurableSet S :=
    (continuous_abs.comp (continuous_snd.sub continuous_fst)).measurable measurableSet_Iic
  have hmeas_eq : P {z : Z | |Y z - X z| ≤ δ} = ((P.map X) ⊗ₘ condDistrib Y X P) S := by
    rw [show {z : Z | |Y z - X z| ≤ δ} = (fun z ↦ (X z, Y z)) ⁻¹' S from rfl,
      ← Measure.map_apply (hX.prodMk hY) hS_meas,
      compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
  have hcomp_le : ((P.map X) ⊗ₘ condDistrib Y X P) S ≤ ENNReal.ofReal (2 * δ * b_ψ) := by
    rw [Measure.compProd_apply hS_meas]
    have hae : ∀ᵐ x ∂(P.map X), condDistrib Y X P x (Prod.mk x ⁻¹' S) ≤
        ENNReal.ofReal (2 * δ * b_ψ) := by
      filter_upwards [hcond] with x hx
      have hslice : Prod.mk x ⁻¹' S = Set.Icc (x - δ) (x + δ) := by
        ext y; simp [S, abs_le, le_sub_iff_add_le, add_comm]
      rw [hslice]
      calc condDistrib Y X P x (Set.Icc (x - δ) (x + δ))
          ≤ ENNReal.ofReal b_ψ * volume (Set.Icc (x - δ) (x + δ)) := hx _ measurableSet_Icc
        _ = ENNReal.ofReal b_ψ * ENNReal.ofReal ((x + δ) - (x - δ)) := by rw [Real.volume_Icc]
        _ = ENNReal.ofReal b_ψ * ENNReal.ofReal (2 * δ) := by ring_nf
        _ = ENNReal.ofReal (b_ψ * (2 * δ)) := (ENNReal.ofReal_mul hb).symm
        _ = ENNReal.ofReal (2 * δ * b_ψ) := by ring_nf
    calc ∫⁻ x, condDistrib Y X P x (Prod.mk x ⁻¹' S) ∂(P.map X)
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (2 * δ * b_ψ) ∂(P.map X) := lintegral_mono_ae hae
      _ = ENNReal.ofReal (2 * δ * b_ψ) * (P.map X) Set.univ := lintegral_const _
      _ = ENNReal.ofReal (2 * δ * b_ψ) := by
          rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  rw [Measure.real, hmeas_eq]
  calc (((P.map X) ⊗ₘ condDistrib Y X P) S).toReal
      ≤ (ENNReal.ofReal (2 * δ * b_ψ)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp_le
    _ = 2 * δ * b_ψ := ENNReal.toReal_ofReal (by positivity)

/-- Canonical leave-`e`-out threshold map $\hat{t}_z^{-e} \in H$ along $i \mapsto g_i \cdot z$. -/
noncomputable def rkhsLooThreshold {G Z O Ztilde : Type*} (H : Type*) [Group G] [MulAction G Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {m : ℕ}
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (α lam : ℝ) (e : Fin m)
    (z : Z) : H :=
  rkhsLooEstimator H α lam (fun i ↦ obs (g_rep i • z)) (fun i ↦ ψ (V (g_rep i • z))) e

theorem rkhsLooThreshold_def {G Z O Ztilde : Type*} (H : Type*) [Group G] [MulAction G Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {m : ℕ}
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (α lam : ℝ) (e : Fin m)
    (z : Z) :
    rkhsLooThreshold H obs V ψ g_rep α lam e z =
      rkhsLooEstimator H α lam (fun i ↦ obs (g_rep i • z)) (fun i ↦ ψ (V (g_rep i • z))) e := by
  unfold rkhsLooThreshold; rfl

@[simp, grind =]
theorem rkhsLooThreshold_apply {G Z O Ztilde : Type*} (H : Type*) [Group G] [MulAction G Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H O ℝ] {m : ℕ}
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (α lam : ℝ) (e : Fin m)
    (z : Z) :
    rkhsLooThreshold H obs V ψ g_rep α lam e z =
      rkhsLooEstimator H α lam (fun i ↦ obs (g_rep i • z)) (fun i ↦ ψ (V (g_rep i • z))) e := by
  unfold rkhsLooThreshold; rfl

/-- General-$\lambda$ near-conditional coverage bound for an RKHS function class:
$\left|\mathbb{E}_Z\left[f(Z_{\mathrm{obs}})(\mathbf{1}\{Z \in T^{\mathrm{C\text{-}SymmPI}}_K
(Z_{\mathrm{obs}})\} - (1 - \alpha))\right]\right| \le 2 \lambda M^2 +
\frac{b_\psi \kappa^3 M}{\lambda m}$. -/
theorem rkhsCSymmpi_near_conditional_coverage_of_lam {G Z O Ztilde H : Type*} [Group G]
    [MulAction G Z] [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (P : Measure Z) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (e : Fin m)
    {κ M b_ψ lam α : ℝ} (hκ : IsBoundedKernel H κ) (hM : 0 ≤ M) (hlam : 0 < lam)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hb : 0 ≤ b_ψ)
    (hact : ∀ i : Fin m, Measurable (fun z : Z ↦ g_rep i • z))
    (hdist : IsDistInvariant (fun (g : G) (z : Z) ↦ g • z) P)
    (t_hat : Z → H) (ht_ball : ∀ z : Z, t_hat z ∈ rkhsBall H M)
    (ht_inv : ∀ (i : Fin m) (z : Z), t_hat (g_rep i • z) = t_hat z)
    (hopt : ∀ (z : Z) (t : H),
      (∑ i : Fin m, (1 / (m : ℝ)) *
        pinballLoss α ((t_hat z) (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
          rkhsPenalty lam (t_hat z) ≤
      (∑ i : Fin m, (1 / (m : ℝ)) *
        pinballLoss α (t (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
          rkhsPenalty lam t)
    (hX_meas : Measurable (fun z : Z ↦ (rkhsLooThreshold H obs V ψ g_rep α lam e z) (obs z)))
    (hψV_meas : Measurable (fun z : Z ↦ ψ (V z)))
    (hcond : ∀ᵐ x ∂(P.map (fun z : Z ↦ (rkhsLooThreshold H obs V ψ g_rep α lam e z) (obs z))),
      ∀ s : Set ℝ, MeasurableSet s →
        ProbabilityTheory.condDistrib (fun z : Z ↦ ψ (V z))
          (fun z : Z ↦ (rkhsLooThreshold H obs V ψ g_rep α lam e z) (obs z)) P x s ≤
          ENNReal.ofReal b_ψ * volume s)
    {f : H} (hf : f ∈ rkhsBall H M)
    (hint : Integrable (fun z : Z ↦ f (obs z) *
      (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α))) P) :
    |∫ z, f (obs z) * (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P| ≤
      2 * lam * M ^ 2 + (b_ψ * κ ^ 3 * M) / (lam * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hκ_pos : 0 < κ := ((isBoundedKernel_def H κ).mp hκ).1
  let t_loo := rkhsLooThreshold H obs V ψ g_rep α lam e
  let δ : ℝ := κ ^ 2 / (2 * lam * (m : ℝ))
  have hstab : ∀ z : Z, ‖t_hat z - t_loo z‖ ≤ κ / (2 * lam * (m : ℝ)) := fun z ↦
    bousquet_elisseeff_rkhs_loo_stability hα₀ hα₁ hlam hm hκ
      (fun i ↦ obs (g_rep i • z)) (fun i ↦ ψ (V (g_rep i • z))) e (hopt z)
  let T : Set Z := {z : Z | |ψ (V z) - (t_loo z) (obs z)| ≤ δ}
  have hS_meas : MeasurableSet T :=
    measurableSet_le (continuous_abs.measurable.comp (hψV_meas.sub hX_meas)) measurable_const
  have hdens : P.real T ≤ 2 * δ * b_ψ :=
    measureReal_abs_sub_le_of_condDistrib_le P hψV_meas hX_meas (by positivity) hb hcond
  set g : Z → ℝ := fun z ↦ f (obs z) *
    (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α))
  have hint_comp : ∀ i : Fin m, Integrable (fun z : Z ↦ g (g_rep i • z)) P := fun i ↦ by
    have hmap : Integrable g (Measure.map (fun z ↦ g_rep i • z) P) := by
      rwa [(isDistInvariant_def _ _).mp hdist (g_rep i)]
    exact hmap.comp_aemeasurable (hact i).aemeasurable
  have hint_T : ∀ i : Fin m,
      Integrable (fun z : Z ↦ T.indicator (fun _ ↦ (1 : ℝ)) (g_rep i • z)) P :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (hS_meas.preimage (hact i))
  have havg_int : ∫ z, g z ∂P = ∫ z, (∑ i : Fin m, (1 / (m : ℝ)) * g (g_rep i • z)) ∂P := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ (hint_comp i).const_mul (1 / (m : ℝ)))]
    have hterm : ∀ i : Fin m, (∫ z, (1 / (m : ℝ)) * g (g_rep i • z) ∂P) =
        (1 / (m : ℝ)) * ∫ z, g z ∂P := fun i ↦ by
      rw [integral_const_mul,
        hdist.integral_comp (g_rep i) (hact i).aemeasurable hint.aestronglyMeasurable]
    simp_rw [hterm]; simp [hm_ne]
  have hpt : ∀ z : Z,
      |∑ i : Fin m, (1 / (m : ℝ)) * g (g_rep i • z)| ≤
        2 * lam * M ^ 2 + (κ * M) *
          ∑ i : Fin m, (1 / (m : ℝ)) * T.indicator (fun _ ↦ (1 : ℝ)) (g_rep i • z) := by
    intro z
    have hfirst := abs_sum_pinball_first_order_add_rkhsPenalty_le (ι := Fin m) (α := α) (lam := lam)
      (w := fun _ ↦ 1 / (m : ℝ)) (fun _ ↦ by positivity)
      (fun i ↦ obs (g_rep i • z)) (fun i ↦ ψ (V (g_rep i • z))) f fun ε ↦ hopt z (t_hat z + ε • f)
    have hrew : (∑ i : Fin m, (1 / (m : ℝ)) * g (g_rep i • z)) =
        ∑ i : Fin m, (1 / (m : ℝ)) * (f (obs (g_rep i • z)) *
          (α - if (t_hat z) (obs (g_rep i • z)) < ψ (V (g_rep i • z)) then 1 else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [g]; rw [covIndicator_rkhsCSymmpiSet_sub_eq, ht_inv i z]
    rw [hrew]
    have hpen := abs_rkhsPenalty_dirDeriv_le hlam.le hM (ht_ball z) hf
    have htri : |∑ i : Fin m, (1 / (m : ℝ)) * (f (obs (g_rep i • z)) *
          (α - if (t_hat z) (obs (g_rep i • z)) < ψ (V (g_rep i • z)) then 1 else 0))| ≤
        |(∑ i : Fin m, (1 / (m : ℝ)) * (f (obs (g_rep i • z)) *
          (α - if (t_hat z) (obs (g_rep i • z)) < ψ (V (g_rep i • z)) then 1 else 0))) +
          2 * lam * ⟪t_hat z, f⟫_ℝ| + |2 * lam * ⟪t_hat z, f⟫_ℝ| := by
      simpa using abs_sub_le ((∑ i : Fin m, (1 / (m : ℝ)) * (f (obs (g_rep i • z)) *
          (α - if (t_hat z) (obs (g_rep i • z)) < ψ (V (g_rep i • z)) then 1 else 0))) +
          2 * lam * ⟪t_hat z, f⟫_ℝ) 0 (2 * lam * ⟪t_hat z, f⟫_ℝ)
    have hinterp_le : (∑ i : Fin m, (1 / (m : ℝ)) *
          (if ψ (V (g_rep i • z)) = (t_hat z) (obs (g_rep i • z)) then
            |f (obs (g_rep i • z))| else 0)) ≤
        (κ * M) * ∑ i : Fin m, (1 / (m : ℝ)) * T.indicator (fun _ ↦ (1 : ℝ)) (g_rep i • z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_left_comm (1 / (m : ℝ)) (κ * M)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs with heq
      · have hmem_T : g_rep i • z ∈ T := by
          dsimp [T, δ]; rw [heq, ← ht_inv i z]
          exact rkhs_leaveOneOut_sup_le hκ (hstab (g_rep i • z)) (obs (g_rep i • z))
        rw [Set.indicator_of_mem hmem_T, mul_one]
        exact abs_rkhs_apply_le_of_mem_rkhsBall hκ hf (obs (g_rep i • z))
      · exact mul_nonneg (mul_nonneg hκ_pos.le hM)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    linarith
  rw [havg_int]
  refine (abs_integral_le_integral_abs).trans ?_
  have hint_lhs : Integrable (fun z : Z ↦ |∑ i : Fin m, (1 / (m : ℝ)) * g (g_rep i • z)|) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hint_comp i).const_mul (1 / (m : ℝ))).norm
  have hint_rhs : Integrable (fun z : Z ↦ 2 * lam * M ^ 2 + (κ * M) *
      ∑ i : Fin m, (1 / (m : ℝ)) * T.indicator (fun _ ↦ (1 : ℝ)) (g_rep i • z)) P :=
    (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ (hint_T i).const_mul (1 / (m : ℝ))).const_mul
        (κ * M))
  refine (integral_mono hint_lhs hint_rhs hpt).trans ?_
  rw [integral_add (integrable_const _)
    ((integrable_finsetSum Finset.univ fun i _ ↦ (hint_T i).const_mul (1 / (m : ℝ))).const_mul
      (κ * M)), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ (hint_T i).const_mul (1 / (m : ℝ))]
  have hT_each : ∀ i : Fin m,
      (∫ z, (1 / (m : ℝ)) * T.indicator (fun _ ↦ (1 : ℝ)) (g_rep i • z) ∂P) =
        (1 / (m : ℝ)) * P.real T := fun i ↦ by
    rw [integral_const_mul, hdist.integral_comp (g_rep i) (hact i).aemeasurable
      ((integrable_const (1 : ℝ)).indicator hS_meas).aestronglyMeasurable,
      integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hT_sum : (∑ i : Fin m, ∫ z, (1 / (m : ℝ)) *
      T.indicator (fun _ ↦ (1 : ℝ)) (g_rep i • z) ∂P) = P.real T := by
    simp_rw [hT_each]; simp [hm_ne]
  rw [hT_sum]
  have hprod_le : (κ * M) * P.real T ≤ (b_ψ * κ ^ 3 * M) / (lam * (m : ℝ)) := by
    calc (κ * M) * P.real T ≤ (κ * M) * (2 * δ * b_ψ) :=
        mul_le_mul_of_nonneg_left hdens (mul_nonneg hκ_pos.le hM)
      _ = (b_ψ * κ ^ 3 * M) / (lam * (m : ℝ)) := by dsimp [δ]; field_simp [hlam_ne, hm_ne]
  linarith

/-- **Theorem D.1**: near-conditional coverage guarantee for an RKHS function
class with regularization parameter $\lambda = 1 / \sqrt{|\mathcal{G}| / |\mathcal{H}|}$:
every $f \in B_M(H)$ satisfies
$\left|\mathbb{E}_Z\left[f(Z_{\mathrm{obs}})(\mathbf{1}\{Z \in T^{\mathrm{C\text{-}SymmPI}}_K
(Z_{\mathrm{obs}})\} - (1 - \alpha))\right]\right| \le
\frac{2 M^2 + b_\psi \kappa^3 M}{\sqrt{m}}$. -/
theorem rkhsCSymmpi_near_conditional_coverage {G Z O Ztilde H : Type*} [Group G]
    [MulAction G Z] [MeasurableSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H O ℝ] (P : Measure Z) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (e : Fin m)
    {κ M b_ψ α : ℝ} (hκ : IsBoundedKernel H κ) (hM : 0 ≤ M) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hb : 0 ≤ b_ψ) (hact : ∀ i : Fin m, Measurable (fun z : Z ↦ g_rep i • z))
    (hdist : IsDistInvariant (fun (g : G) (z : Z) ↦ g • z) P)
    (t_hat : Z → H) (ht_ball : ∀ z : Z, t_hat z ∈ rkhsBall H M)
    (ht_inv : ∀ (i : Fin m) (z : Z), t_hat (g_rep i • z) = t_hat z)
    (hopt : ∀ (z : Z) (t : H),
      (∑ i : Fin m, (1 / (m : ℝ)) *
        pinballLoss α ((t_hat z) (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
          rkhsPenalty (1 / Real.sqrt (m : ℝ)) (t_hat z) ≤
      (∑ i : Fin m, (1 / (m : ℝ)) *
        pinballLoss α (t (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
          rkhsPenalty (1 / Real.sqrt (m : ℝ)) t)
    (hX_meas : Measurable (fun z : Z ↦
      (rkhsLooThreshold H obs V ψ g_rep α (1 / Real.sqrt (m : ℝ)) e z) (obs z)))
    (hψV_meas : Measurable (fun z : Z ↦ ψ (V z)))
    (hcond : ∀ᵐ x ∂(P.map (fun z : Z ↦
        (rkhsLooThreshold H obs V ψ g_rep α (1 / Real.sqrt (m : ℝ)) e z) (obs z))),
      ∀ s : Set ℝ, MeasurableSet s →
        ProbabilityTheory.condDistrib (fun z : Z ↦ ψ (V z))
          (fun z : Z ↦
            (rkhsLooThreshold H obs V ψ g_rep α (1 / Real.sqrt (m : ℝ)) e z) (obs z)) P x s ≤
          ENNReal.ofReal b_ψ * volume s)
    {f : H} (hf : f ∈ rkhsBall H M)
    (hint : Integrable (fun z : Z ↦ f (obs z) *
      (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α))) P) :
    |∫ z, f (obs z) * (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P| ≤
      (2 * M ^ 2 + b_ψ * κ ^ 3 * M) / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hbound := rkhsCSymmpi_near_conditional_coverage_of_lam P hm obs V ψ g_rep e hκ hM
    (div_pos one_pos hsqrt_pos) hα₀ hα₁ hb hact hdist t_hat ht_ball ht_inv hopt
    hX_meas hψV_meas hcond hf hint
  have hprod : (1 / Real.sqrt (m : ℝ)) * (m : ℝ) = Real.sqrt (m : ℝ) := by
    calc (1 / Real.sqrt (m : ℝ)) * (m : ℝ)
        = (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
          rw [one_div, Real.mul_self_sqrt hm_pos.le]
      _ = Real.sqrt (m : ℝ) := inv_mul_cancel_left₀ hsqrt_pos.ne' _
  have hrhs : 2 * (1 / Real.sqrt (m : ℝ)) * M ^ 2 +
      (b_ψ * κ ^ 3 * M) / ((1 / Real.sqrt (m : ℝ)) * (m : ℝ)) =
      (2 * M ^ 2 + b_ψ * κ ^ 3 * M) / Real.sqrt (m : ℝ) := by rw [hprod]; ring
  rwa [hrhs] at hbound

end Papers.arxiv_2605_17934

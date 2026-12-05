module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Papers.arxiv_2603_00491.Formulation
public import Papers.arxiv_2603_00491.RankNormalCone

/-!
# Lagrangian, KKT Stationarity, Constraint Qualification, and Sufficient Optimality

This module formalizes Subsection 3.2 (`\subsection{Optimality Conditions}`, lines 460–607) of
Xianchao Xiu, Shenghao Sun, Xinrong Li, and Jiyuan Tao, *Heaviside Low-Rank Support Matrix Machine*
(`arXiv:2603.00491v1`), up to Theorem 2 (sufficient optimality condition):

1. **Lagrangian and matrix gradient**: `hlSmmLagrangian` ($\mathscr{L}(\hat{\mathbf{W}}, \mathbf{z},
   \bm{\lambda})$) and `gradWLagrangian` ($\nabla_{\hat{\mathbf{W}}} \mathscr{L}$), with
   quadratic objective expansion `hlSmmObj_sub_eq_quadratic_add_gradWLagrangian` on $\mathcal{L}$.
2. **Regular subdifferential of $\|\mathbf{z}_+\|_0$**: `heavisideLossSubdiff` and its exact
   identification `mem_heavisideLossSubdiff_iff_mem_innerFrechetSubdiff` with
   `VariationalAnalysis.innerFrechetSubdiff`.
3. **KKT stationarity (`\label{stat}`)**: `IsKKTPoint` and its intrinsic Fréchet normal-cone
   equivalence `isKKTPoint_iff_innerFrechetNormalCone`.
4. **Rank constraint qualification (`\label{ass1}`)**: `tangentTestMatrix`, `reducedTestMatrix`,
   and `SatisfiesRankCQ`.
5. **Theorem 2 (`Sufficient optimality condition`, lines 581–607)**:
   `IsKKTPoint.isLocalMinRSMM3_of_curv_bound` (plus `isLocalMinRSMM3_of_rank_lt` and
   `isLocalMinRSMM3_of_gradWLagrangian_eq_zero`), together with the counterexample
   `exists_isKKTPoint_not_isLocalMinRSMM3` showing that the second-order normal-curvature bound
   cannot be omitted.

## Main declarations

- `Papers.«arxiv-2603.00491».hlSmmLagrangian`, `Papers.«arxiv-2603.00491».gradWLagrangian`,
  `Papers.«arxiv-2603.00491».hlSmmObj_sub_eq_quadratic_add_gradWLagrangian`.
- `Papers.«arxiv-2603.00491».heavisideLossSubdiff`,
  `Papers.«arxiv-2603.00491».exists_pos_forall_heavisideLoss_add_inner_le`,
  `Papers.«arxiv-2603.00491».mem_heavisideLossSubdiff_iff_mem_innerFrechetSubdiff`.
- `Papers.«arxiv-2603.00491».IsKKTPoint`,
  `Papers.«arxiv-2603.00491».isKKTPoint_iff_innerFrechetNormalCone`,
  `Papers.«arxiv-2603.00491».mem_innerFrechetNormalCone_hlSmmFeasibleSet_iff`,
  `Papers.«arxiv-2603.00491».isKKTPoint_iff_mem_innerFrechetNormalCone_hlSmmFeasibleSet`.
- `Papers.«arxiv-2603.00491».tangentTestMatrix`, `Papers.«arxiv-2603.00491».reducedTestMatrix`,
  `Papers.«arxiv-2603.00491».SatisfiesRankCQ`.
- `Papers.«arxiv-2603.00491».IsKKTPoint.isLocalMinRSMM3_of_curv_bound`,
  `Papers.«arxiv-2603.00491».IsKKTPoint.isLocalMinRSMM3_of_rank_lt`,
  `Papers.«arxiv-2603.00491».IsKKTPoint.isLocalMinRSMM3_of_gradWLagrangian_eq_zero`,
  `Papers.«arxiv-2603.00491».exists_isKKTPoint_not_isLocalMinRSMM3`.

## Source correspondence

- `\subsection{Optimality Conditions}` (`manuscript.tex`,
  lines 460–607): Lagrangian $\mathscr{L}$ (lines 464–477), regular subdifferential
  $\partial \|\mathbf{z}_+\|_0$ (lines 479–480), Definition `\label{stat}` (lines 492–502),
  test matrices `\label{Ti}` and Assumption `\label{ass1}` (lines 504–525), and Theorem 2
  (lines 581–607).

## Formalization notes

- **Theorem 2 (`Sufficient optimality condition`, `arXiv:2603.00491v1`,
  `manuscript.tex`, lines 581–607)**: In Case 1
  ($\mathrm{rank}(\hat{\mathbf{W}}^*) = r$), lines 589–593 assert that
  $\langle \nabla_{\hat{\mathbf{W}}} \mathscr{L}(\hat{\mathbf{W}}^*, \mathbf{z}^*,
  \bm{\lambda}^*), \hat{\mathbf{W}} - \hat{\mathbf{W}}^* \rangle = 0$ on $\mathcal{F} \cap
  U(\hat{\mathbf{W}}^*; \delta_1)$. Because $\{\mathrm{rank}(\hat{\mathbf{W}}) \le r\}$ is curved,
  this inner product is only $O(\|\hat{\mathbf{W}} - \hat{\mathbf{W}}^*\|_{\mathrm{F}}^2)$ (bounded
  by $\frac{2\|\nabla_{\hat{\mathbf{W}}} \mathscr{L}\|_{\mathrm{F}}}{\sigma_r(\hat{\mathbf{W}}^*)}
  \|\hat{\mathbf{W}} - \hat{\mathbf{W}}^*\|_{\mathrm{F}}^2$). Without a curvature bound such as
  $2\|\nabla_{\hat{\mathbf{W}}} \mathscr{L}\|_{\mathrm{F}} / \sigma_r(\hat{\mathbf{W}}^*) \le 1/2$,
  a KKT point satisfying Assumption 1 can fail to be a local minimizer
  (`exists_isKKTPoint_not_isLocalMinRSMM3`); `IsKKTPoint.isLocalMinRSMM3_of_curv_bound` proves the
  repaired sufficiency theorem under this curvature condition.
-/
@[expose] public section
namespace Papers.arxiv_2603_00491
open Filter Set
open scoped InnerProductSpace Matrix Topology
/-! ### 1. Lagrangian Function and Matrix Gradient -/
section Lagrangian
/-- The Lagrangian function of `\eqref{RSMM3}`:
$\mathscr{L}(\hat{\mathbf{W}}, \mathbf{z}, \bm{\lambda}) =
\frac{1}{2}\|\hat{\mathbf{W}}\|_{\mathrm{F}}^2 + \beta\|\mathbf{z}_+\|_0 +
\langle \bm{\lambda}, \mathbf{1} + \mathscr{A}(\hat{\mathbf{W}}) - \mathbf{z} \rangle$. -/
noncomputable def hlSmmLagrangian {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (β : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + β * heavisideLoss z +
    ⟪lam, allOnesVec m + matrixMeasurementOp A W - z⟫_ℝ

/-- Definitional expansion of `hlSmmLagrangian`. -/
theorem hlSmmLagrangian_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (β : ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) (z lam : EuclideanSpace ℝ (Fin m)) :
    hlSmmLagrangian A β W z lam = (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + β * heavisideLoss z +
      ⟪lam, allOnesVec m + matrixMeasurementOp A W - z⟫_ℝ := rfl

/-- Gradient of the Lagrangian with respect to $\hat{\mathbf{W}}$:
$\nabla_{\hat{\mathbf{W}}} \mathscr{L}(\hat{\mathbf{W}}, \mathbf{z}, \bm{\lambda}) =
\hat{\mathbf{W}} + \mathscr{A}^*(\bm{\lambda})$. -/
def gradWLagrangian {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin p) (Fin q) ℝ := W + matrixMeasurementAdjoint A lam

/-- Definitional expansion of `gradWLagrangian`. -/
theorem gradWLagrangian_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    gradWLagrangian A W lam = W + matrixMeasurementAdjoint A lam := rfl

/-- On the affine manifold $\mathcal{L}$, `hlSmmLagrangian` coincides with `hlSmmObj`. -/
theorem hlSmmLagrangian_eq_hlSmmObj_of_mem_hlSmmAffineSet {p q m : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} (β : ℝ) {W : Matrix (Fin p) (Fin q) ℝ}
    {z : EuclideanSpace ℝ (Fin m)} (haff : (W, z) ∈ hlSmmAffineSet A)
    (lam : EuclideanSpace ℝ (Fin m)) :
    hlSmmLagrangian A β W z lam = hlSmmObj β W z := by
  rw [hlSmmLagrangian_def, hlSmmObj_def, sub_eq_zero.mpr (mem_hlSmmAffineSet_iff.mp haff),
    inner_zero_right, add_zero]

/-- Exact quadratic objective difference identity along the affine set $\mathcal{L}$ for any
multiplier vector $\bm{\lambda} \in \mathbb{R}^m$. -/
theorem hlSmmObj_sub_eq_quadratic_add_gradWLagrangian {p q m : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} (β : ℝ)
    {W W' : Matrix (Fin p) (Fin q) ℝ} {z z' : EuclideanSpace ℝ (Fin m)}
    (haff : (W, z) ∈ hlSmmAffineSet A) (haff' : (W', z') ∈ hlSmmAffineSet A)
    (lam : EuclideanSpace ℝ (Fin m)) :
    hlSmmObj β W' z' - hlSmmObj β W z =
      (1 / 2) * Matrix.matrixFrobNorm (W' - W) ^ 2 +
        (open scoped Matrix.Norms.Frobenius in ⟪gradWLagrangian A W lam, W' - W⟫_ℝ) +
        β * (heavisideLoss z' - heavisideLoss z) - ⟪lam, z' - z⟫_ℝ := by
  have hdz : z' - z = matrixMeasurementOp A (W' - W) := by
    have hz1 : allOnesVec m + matrixMeasurementOp A W = z := haff
    have hz2 : allOnesVec m + matrixMeasurementOp A W' = z' := haff'
    ext i; rw [← hz2, ← hz1]; simp only [PiLp.sub_apply, PiLp.add_apply, map_sub]; ring
  have hadj : ⟪lam, z' - z⟫_ℝ =
      (open scoped Matrix.Norms.Frobenius in ⟪matrixMeasurementAdjoint A lam, W' - W⟫_ℝ) := by
    rw [hdz, real_inner_comm, inner_matrixMeasurementOp_eq_frobenius_inner_adjoint]
    open scoped Matrix.Norms.Frobenius in rw [real_inner_comm]
  have hnorm_sq : Matrix.matrixFrobNorm W' ^ 2 = Matrix.matrixFrobNorm W ^ 2 +
      2 * (open scoped Matrix.Norms.Frobenius in ⟪W, W' - W⟫_ℝ) +
      Matrix.matrixFrobNorm (W' - W) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.sub_apply]; ring
  open scoped Matrix.Norms.Frobenius in
  rw [hlSmmObj_def, hlSmmObj_def, hnorm_sq, gradWLagrangian_def, inner_add_left, hadj]; ring

end Lagrangian
/-! ### 2. Regular Subdifferential of $\|\mathbf{z}_+\|_0$ -/
section Subdifferential
/-- Regular subdifferential $\partial \|\mathbf{z}_+\|_0 = \{ \mathbf{d} \in \mathbb{R}^m \mid
(z_i \ne 0 \Rightarrow d_i = 0) \land (z_i = 0 \Rightarrow d_i \ge 0) \}$. -/
def heavisideLossSubdiff {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) := {d | ∀ i : Fin m, (z i ≠ 0 → d i = 0) ∧ (z i = 0 → 0 ≤ d i)}

/-- Definitional expansion of `heavisideLossSubdiff`. -/
theorem heavisideLossSubdiff_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    heavisideLossSubdiff z = {d | ∀ i : Fin m, (z i ≠ 0 → d i = 0) ∧ (z i = 0 → 0 ≤ d i)} := rfl

@[simp, grind =] theorem mem_heavisideLossSubdiff_iff {m : ℕ} {z d : EuclideanSpace ℝ (Fin m)} :
    d ∈ heavisideLossSubdiff z ↔ ∀ i : Fin m, (z i ≠ 0 → d i = 0) ∧ (z i = 0 → 0 ≤ d i) := Iff.rfl

/-- Every regular subgradient $\mathbf{d} \in \partial \|\mathbf{z}_+\|_0$ satisfies the exact
non-asymptotic inequality $\|\mathbf{z}_+\|_0 + \langle \mathbf{d}, \mathbf{y} - \mathbf{z}
\rangle \le \|\mathbf{y}_+\|_0$ on an explicit open ball around $\mathbf{z}$. -/
theorem exists_pos_forall_heavisideLoss_add_inner_le {m : ℕ}
    {z d : EuclideanSpace ℝ (Fin m)} (hd : d ∈ heavisideLossSubdiff z) :
    ∃ δ > (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin m),
      ‖y - z‖ < δ → heavisideLoss z + ⟪d, y - z⟫_ℝ ≤ heavisideLoss y := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ z i ≠ 0
  let δ₁ : ℝ := if hS : S.Nonempty then S.inf' hS fun i ↦ |z i| else 1
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hS
    · exact (Finset.lt_inf'_iff hS).mpr fun i hi ↦ abs_pos.mpr (Finset.mem_filter.mp hi).2
    · exact zero_lt_one
  refine ⟨min δ₁ (1 / (‖d‖ + 1)), lt_min hδ₁ (div_pos zero_lt_one (by positivity)), fun y hy ↦ ?_⟩
  rw [heavisideLoss_def, heavisideLoss_def, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial]
  have hcoord : |y i - z i| < min δ₁ (1 / (‖d‖ + 1)) := ((EuclideanSpace.abs_apply_le_pi_norm
    (y - z) i).trans (EuclideanSpace.pi_norm_le_norm (y - z))).trans_lt hy
  by_cases hzi : z i = 0
  · rw [PiLp.sub_apply, hzi, heavisideStep_zero, zero_add, sub_zero]
    rcases le_or_gt (y i) 0 with hyi | hyi
    · rw [heavisideStep_of_nonpos hyi]; exact mul_nonpos_of_nonpos_of_nonneg hyi ((hd i).2 hzi)
    · rw [heavisideStep_of_pos hyi]
      have hdi_le : |d i| ≤ ‖d‖ :=
        (EuclideanSpace.abs_apply_le_pi_norm d i).trans (EuclideanSpace.pi_norm_le_norm d)
      have hyi_le : |y i| ≤ 1 / (‖d‖ + 1) := by
        simpa [hzi] using (hcoord.trans_le (min_le_right _ _)).le
      have hprod : |y i| * |d i| ≤ 1 :=
        (mul_le_mul hyi_le hdi_le (abs_nonneg _) (by positivity)).trans <|
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
            (one_div_mul_cancel (by positivity))
      exact (le_abs_self _).trans ((abs_mul (y i) (d i)).le.trans hprod)
  · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
    have hδ₁_eq : δ₁ = S.inf' ⟨i, hiS⟩ fun j ↦ |z j| := by dsimp [δ₁]; rw [dite_eq_left ⟨i, hiS⟩]
    have hlt_abs : |y i - z i| < |z i| :=
      hcoord.trans_le ((min_le_left _ _).trans (hδ₁_eq ▸ Finset.inf'_le _ hiS))
    rw [PiLp.sub_apply, (hd i).1 hzi, mul_zero, add_zero]
    rcases lt_or_gt_of_ne hzi with hneg | hpos
    · rw [abs_of_neg hneg] at hlt_abs
      rw [heavisideStep_of_nonpos hneg.le,
        heavisideStep_of_nonpos (by linarith [(abs_lt.mp hlt_abs).2])]
    · rw [abs_of_pos hpos] at hlt_abs
      rw [heavisideStep_of_pos hpos,
        heavisideStep_of_pos (by linarith [(abs_lt.mp hlt_abs).1])]

/-- Exact characterization of the regular subdifferential $\partial \|\mathbf{z}_+\|_0$ via
`VariationalAnalysis.innerFrechetSubdiff` (lines 479–480). -/
theorem mem_heavisideLossSubdiff_iff_mem_innerFrechetSubdiff {m : ℕ}
    {z d : EuclideanSpace ℝ (Fin m)} :
    d ∈ heavisideLossSubdiff z ↔
      d ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun w : EuclideanSpace ℝ (Fin m) ↦ (heavisideLoss w : EReal)) z := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨fun hd ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩,
    fun ⟨_, _, hfrechet⟩ i ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := exists_pos_forall_heavisideLoss_add_inner_le hd
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
    linarith [hball y hy, mul_nonneg hε.le (norm_nonneg (y - z))]
  · have hcoord_inner (t : ℝ) :
        ⟪d, (z + t • EuclideanSpace.single i (1 : ℝ)) - z⟫_ℝ = d i * t := by
      rw [add_sub_cancel_left, inner_smul_right, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real]; ring
    have hnorm_single (t : ℝ) : ‖(z + t • EuclideanSpace.single i (1 : ℝ)) - z‖ = |t| := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
        Real.norm_eq_abs, abs_one, mul_one]
    refine ⟨fun hzi ↦ abs_eq_zero.mp (le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)),
      fun hzi ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    · obtain ⟨δ, hδ, hball⟩ := hfrechet ε hε
      let t : ℝ := min (δ / 2) (|z i| / 2)
      have ht : 0 < t := lt_min (half_pos hδ) (half_pos (abs_pos.mpr hzi))
      have hloss_eq (s : ℝ) (hs : |s| < |z i|) :
          heavisideLoss (z + s • EuclideanSpace.single i (1 : ℝ)) = heavisideLoss z := by
        rw [heavisideLoss_def, heavisideLoss_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
            smul_eq_mul, mul_one]
          rcases lt_or_gt_of_ne hzi with hneg | hpos
          · rw [abs_of_neg hneg] at hs
            rw [heavisideStep_of_nonpos hneg.le,
              heavisideStep_of_nonpos (by linarith [(abs_lt.mp hs).2])]
          · rw [abs_of_pos hpos] at hs
            rw [heavisideStep_of_pos hpos,
              heavisideStep_of_pos (by linarith [(abs_lt.mp hs).1])]
        · simp [PiLp.add_apply, PiLp.smul_apply, hji]
      have ht_lt_abs : t < |z i| := (min_le_right _ _).trans_lt (half_lt_self (abs_pos.mpr hzi))
      have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hpos := hball (z + t • EuclideanSpace.single i (1 : ℝ))
        (by rw [hnorm_single, abs_of_pos ht]; exact ht_lt_δ)
      have hneg := hball (z + (-t) • EuclideanSpace.single i (1 : ℝ))
        (by rw [hnorm_single, abs_neg, abs_of_pos ht]; exact ht_lt_δ)
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff, hcoord_inner, hnorm_single, abs_of_pos ht,
        hloss_eq t (by rwa [abs_of_pos ht])] at hpos
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff, hcoord_inner, hnorm_single, abs_neg,
        abs_of_pos ht, hloss_eq (-t) (by rwa [abs_neg, abs_of_pos ht])] at hneg
      rw [zero_add]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · obtain ⟨δ, hδ, hball⟩ := hfrechet ε hε
      let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
      have hloss_neg :
          heavisideLoss (z + (-t) • EuclideanSpace.single i (1 : ℝ)) = heavisideLoss z := by
        rw [heavisideLoss_def, heavisideLoss_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
            smul_eq_mul, mul_one, hzi, zero_add, heavisideStep_zero]
          exact heavisideStep_of_nonpos (by linarith)
        · simp [PiLp.add_apply, PiLp.smul_apply, hji]
      have hneg := hball (z + (-t) • EuclideanSpace.single i (1 : ℝ))
        (by rw [hnorm_single, abs_neg, abs_of_pos ht]; exact half_lt_self hδ)
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff, hcoord_inner, hnorm_single, abs_neg,
        abs_of_pos ht, hloss_neg] at hneg
      nlinarith
end Subdifferential
/-! ### 3. KKT Point Definition (`\label{stat}`) and Constraint Qualification (`\label{ass1}`) -/
section KKTAndCQ

/-- **Definition 1 (`\label{stat}`, lines 492–502)**: $(\hat{\mathbf{W}}, \mathbf{z})$ is a KKT
point of `\eqref{RSMM3}` with parameter $\beta$ if $(\hat{\mathbf{W}}, \mathbf{z}) \in
\mathcal{F}$ and there exists $\bm{\lambda} = \beta \mathbf{d}$ ($\mathbf{d} \in \partial
\|\mathbf{z}_+\|_0$) such that $-\nabla_{\hat{\mathbf{W}}} \mathscr{L}(\hat{\mathbf{W}},
\mathbf{z}, \bm{\lambda}) \in \mathrm{N}_{\mathcal{R}}(\hat{\mathbf{W}})$. -/
def IsKKTPoint {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) (β : ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin m)) : Prop :=
  (W, z) ∈ hlSmmFeasibleSet A r ∧
    ∃ (D : Matrix.FullSVD p q) (lam : EuclideanSpace ℝ (Fin m)),
      D.IsFullSVD W ∧ -(gradWLagrangian A W lam) ∈ rankRegularNormalCone r D W ∧
        ∃ d ∈ heavisideLossSubdiff z, lam = β • d

/-- Definitional expansion of `IsKKTPoint`. -/
theorem isKKTPoint_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) (β : ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    IsKKTPoint A r β W z ↔ (W, z) ∈ hlSmmFeasibleSet A r ∧
      ∃ (D : Matrix.FullSVD p q) (lam : EuclideanSpace ℝ (Fin m)), D.IsFullSVD W ∧
        -(gradWLagrangian A W lam) ∈ rankRegularNormalCone r D W ∧
          ∃ d ∈ heavisideLossSubdiff z, lam = β • d := Iff.rfl

/-- SVD-free characterization of `IsKKTPoint` via the intrinsic Riesz-identified Fréchet normal
cone `VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W`. -/
theorem isKKTPoint_iff_innerFrechetNormalCone {p q m : ℕ}
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) (β : ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    IsKKTPoint A r β W z ↔
      (W, z) ∈ hlSmmFeasibleSet A r ∧
        ∃ lam : EuclideanSpace ℝ (Fin m),
          -(gradWLagrangian A W lam) ∈
            (open scoped Matrix.Norms.Frobenius in
              VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W) ∧
          ∃ d ∈ heavisideLossSubdiff z, lam = β • d := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨fun ⟨hmem, D, lam, hD, hcone, hd⟩ ↦ ⟨hmem, lam, ?_, hd⟩,
    fun ⟨hmem, lam, hcone, hd⟩ ↦ ?_⟩
  · rwa [innerFrechetNormalCone_rankConstraintSet_eq hmem.2 hD]
  · obtain ⟨D, hD⟩ := Matrix.exists_fullSVD W
    refine ⟨hmem, D, lam, hD, ?_, hd⟩; rwa [← innerFrechetNormalCone_rankConstraintSet_eq hmem.2 hD]

open scoped Matrix.Norms.Frobenius in
/-- Exact characterization of the joint Fréchet normal cone
$\mathrm{N}_{\mathcal{F}}(\hat{\mathbf{W}}, \mathbf{z})$ on the $L^2$ product Hilbert space
`WithLp 2 (Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m))`:
$(\mathbf{U}, \mathbf{u}) \in \mathrm{N}_{\mathcal{F}}(\hat{\mathbf{W}}, \mathbf{z})$ iff
$(\hat{\mathbf{W}}, \mathbf{z}) \in \mathcal{F}$ and
$\mathbf{U} + \mathscr{A}^*(\mathbf{u}) \in \mathrm{N}_{\mathcal{R}}(\hat{\mathbf{W}})$. -/
theorem mem_innerFrechetNormalCone_hlSmmFeasibleSet_iff {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {W U : Matrix (Fin p) (Fin q) ℝ} {z u : EuclideanSpace ℝ (Fin m)} :
    WithLp.toLp 2 (U, u) ∈
        VariationalAnalysis.innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' hlSmmFeasibleSet A r) (WithLp.toLp 2 (W, z)) ↔
      (W, z) ∈ hlSmmFeasibleSet A r ∧
        U + matrixMeasurementAdjoint A u ∈
          VariationalAnalysis.innerFrechetNormalCone (rankConstraintSet p q r) W := by
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
  let C : ℝ := Real.sqrt (∑ i : Fin m, ‖A i‖ ^ 2)
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  have hop_le (H : Matrix (Fin p) (Fin q) ℝ) : ‖matrixMeasurementOp A H‖ ≤ C * ‖H‖ := by
    have hsq : ‖matrixMeasurementOp A H‖ ^ 2 ≤ (C * ‖H‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [matrixMeasurementOp_apply, show Matrix.frobeniusBilin (Fin p) (Fin q) (A i) H =
        ⟪A i, H⟫_ℝ by rw [Matrix.frobenius_real_inner_eq_sum_mul]; rfl, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (A i) H) 2).trans_eq
        (mul_pow _ _ 2)
    nlinarith [norm_nonneg (matrixMeasurementOp A H), mul_nonneg hC_nonneg (norm_nonneg H)]
  have hinner_eq {W' : Matrix (Fin p) (Fin q) ℝ} {z' : EuclideanSpace ℝ (Fin m)}
      (haff : (W, z) ∈ hlSmmAffineSet A) (haff' : (W', z') ∈ hlSmmAffineSet A) :
      ⟪WithLp.toLp 2 (U, u), WithLp.toLp 2 (W', z') - WithLp.toLp 2 (W, z)⟫_ℝ =
        ⟪U + matrixMeasurementAdjoint A u, W' - W⟫_ℝ := by
    have hdz : z' - z = matrixMeasurementOp A (W' - W) := by
      have hz1 : allOnesVec m + matrixMeasurementOp A W = z := haff
      have hz2 : allOnesVec m + matrixMeasurementOp A W' = z' := haff'
      ext i; rw [← hz2, ← hz1]; simp only [PiLp.sub_apply, PiLp.add_apply, map_sub]; ring
    rw [WithLp.prod_inner_apply]
    change ⟪U, W' - W⟫_ℝ + ⟪u, z' - z⟫_ℝ = ⟪U + matrixMeasurementAdjoint A u, W' - W⟫_ℝ
    rw [hdz, real_inner_comm (matrixMeasurementOp A (W' - W)) u,
      inner_matrixMeasurementOp_eq_frobenius_inner_adjoint,
      real_inner_comm (matrixMeasurementAdjoint A u) (W' - W), inner_add_left]
  refine ⟨fun ⟨hmem, hcone⟩ ↦ ⟨hmem, hmem.2, fun ε hε ↦ ?_⟩,
    fun ⟨hmem, _, hcone⟩ ↦ ⟨hmem, fun ε hε ↦ ?_⟩⟩
  · have hC1 : 0 < 1 + C := by linarith
    obtain ⟨δ, hδ, hball⟩ := hcone (ε / (1 + C)) (div_pos hε hC1)
    refine ⟨δ / (1 + C), div_pos hδ hC1, fun W' hW' hlt ↦ ?_⟩
    let z' : EuclideanSpace ℝ (Fin m) := allOnesVec m + matrixMeasurementOp A W'
    have hmem' : (W', z') ∈ hlSmmFeasibleSet A r := ⟨rfl, hW'⟩
    have hdz : z' - z = matrixMeasurementOp A (W' - W) := by
      have hz1 : allOnesVec m + matrixMeasurementOp A W = z := hmem.1
      dsimp only [z']; rw [← hz1, map_sub]; abel
    have hnorm_le : ‖WithLp.toLp 2 (W', z') - WithLp.toLp 2 (W, z)‖ ≤ (1 + C) * ‖W' - W‖ := by
      have hsq : ‖WithLp.toLp 2 (W', z') - WithLp.toLp 2 (W, z)‖ ^ 2 ≤
          ((1 + C) * ‖W' - W‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖W' - W‖ ^ 2 + ‖z' - z‖ ^ 2 ≤ ((1 + C) * ‖W' - W‖) ^ 2
        have h1 : ‖z' - z‖ ^ 2 ≤ (C * ‖W' - W‖) ^ 2 := by
          rw [hdz]; exact pow_le_pow_left₀ (norm_nonneg _) (hop_le (W' - W)) 2
        nlinarith [sq_nonneg ‖W' - W‖, mul_nonneg hC_nonneg (sq_nonneg ‖W' - W‖)]
      nlinarith [norm_nonneg (WithLp.toLp 2 (W', z') - WithLp.toLp 2 (W, z)),
        mul_nonneg hC1.le (norm_nonneg (W' - W))]
    have hball' := hball (WithLp.toLp 2 (W', z')) hmem'
      (hnorm_le.trans_lt (by rwa [← lt_div_iff₀' hC1]))
    rw [hinner_eq hmem.1 hmem'.1] at hball'
    calc ⟪U + matrixMeasurementAdjoint A u, W' - W⟫_ℝ
        ≤ (ε / (1 + C)) * ‖WithLp.toLp 2 (W', z') - WithLp.toLp 2 (W, z)‖ := hball'
      _ ≤ (ε / (1 + C)) * ((1 + C) * ‖W' - W‖) :=
            mul_le_mul_of_nonneg_left hnorm_le (div_pos hε hC1).le
      _ = ε * ‖W' - W‖ := by field_simp [hC1.ne']
  · obtain ⟨δ, hδ, hball⟩ := hcone ε hε
    refine ⟨δ, hδ, fun y hy hlt ↦ ?_⟩
    rcases y with ⟨⟨W', z'⟩⟩
    change (W', z') ∈ hlSmmFeasibleSet A r at hy
    have hfst_le : ‖W' - W‖ ≤ ‖WithLp.toLp 2 (W', z') - WithLp.toLp 2 (W, z)‖ := by
      have hsq : ‖W' - W‖ ^ 2 ≤ ‖WithLp.toLp 2 (W', z') - WithLp.toLp 2 (W, z)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖W' - W‖ ^ 2 ≤ ‖W' - W‖ ^ 2 + ‖z' - z‖ ^ 2
        linarith [sq_nonneg ‖z' - z‖]
      nlinarith [norm_nonneg (W' - W),
        norm_nonneg (WithLp.toLp 2 (W', z') - WithLp.toLp 2 (W, z))]
    rw [hinner_eq hmem.1 hy.1]
    exact (hball W' hy.2 (hfst_le.trans_lt hlt)).trans
      (mul_le_mul_of_nonneg_left hfst_le hε.le)

open scoped Matrix.Norms.Frobenius in
/-- Exact equivalence between `IsKKTPoint` and the literal Definition 1 (`\label{stat}`,
lines 492–502) normal-cone inclusion
$-\partial_{(\hat{\mathbf{W}}, \mathbf{z})} \mathscr{L}(\hat{\mathbf{W}}, \mathbf{z},
\bm{\lambda}) \cap \mathrm{N}_{\mathcal{F}}(\hat{\mathbf{W}}, \mathbf{z}) \ne \emptyset$. -/
theorem isKKTPoint_iff_mem_innerFrechetNormalCone_hlSmmFeasibleSet {p q m : ℕ}
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ) (β : ℝ)
    (W : Matrix (Fin p) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    IsKKTPoint A r β W z ↔
      (W, z) ∈ hlSmmFeasibleSet A r ∧
        ∃ (lam d : EuclideanSpace ℝ (Fin m)),
          d ∈ heavisideLossSubdiff z ∧
          WithLp.toLp 2 (-(gradWLagrangian A W lam), -(β • d - lam)) ∈
            VariationalAnalysis.innerFrechetNormalCone
              (WithLp.ofLp ⁻¹' hlSmmFeasibleSet A r) (WithLp.toLp 2 (W, z)) := by
  have hcancel (lam d : EuclideanSpace ℝ (Fin m)) :
      -(gradWLagrangian A W lam) + matrixMeasurementAdjoint A (-(β • d - lam)) =
        -(gradWLagrangian A W (β • d)) := by
    rw [gradWLagrangian_def, gradWLagrangian_def, map_neg, map_sub]; abel
  rw [isKKTPoint_iff_innerFrechetNormalCone]
  refine ⟨fun ⟨hmem, lam, hcone, d, hd, hlam⟩ ↦ ⟨hmem, lam, d, hd, ?_⟩,
    fun ⟨hmem, lam, d, hd, hcone⟩ ↦ ⟨hmem, β • d, ?_, d, hd, rfl⟩⟩
  · rw [mem_innerFrechetNormalCone_hlSmmFeasibleSet_iff, hcancel, ← hlam]
    exact ⟨hmem, hcone⟩
  · rw [mem_innerFrechetNormalCone_hlSmmFeasibleSet_iff, hcancel] at hcone
    exact hcone.2

/-- Tangent-projected test matrix $\mathbf{T}_{\hat{\mathbf{W}}}^i$ (`\label{Ti}`, lines 508–516)
at rank $s$, keeping the first $s$ rows/columns of $\mathbf{U}^\top \mathbf{A}_i \mathbf{V}$ and
zeroing the trailing $(p - s) \times (q - s)$ block. -/
def tangentTestMatrix {p q m : ℕ} (D : Matrix.FullSVD p q) (s : ℕ)
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (i : Fin m) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun (a : Fin p) (b : Fin q) ↦ if a.1 < s ∨ b.1 < s then (D.Uᵀ * A i * D.V) a b else 0

/-- Definitional expansion of `tangentTestMatrix`. -/
theorem tangentTestMatrix_def {p q m : ℕ} (D : Matrix.FullSVD p q) (s : ℕ)
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (i : Fin m) :
    tangentTestMatrix D s A i = Matrix.of fun (a : Fin p) (b : Fin q) ↦
      if a.1 < s ∨ b.1 < s then (D.Uᵀ * A i * D.V) a b else 0 := rfl

@[simp, grind =] theorem tangentTestMatrix_apply {p q m : ℕ} (D : Matrix.FullSVD p q) (s : ℕ)
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (i : Fin m) (a : Fin p) (b : Fin q) :
    tangentTestMatrix D s A i a b =
      if a.1 < s ∨ b.1 < s then (D.Uᵀ * A i * D.V) a b else 0 := rfl

/-- When `D.IsFullSVD W` and `W.rank = r`, `tangentTestMatrix D r A i` coincides with
$\mathbf{U}^\top \mathcal{P}_{T_{\hat{\mathbf{W}}}}(\mathbf{A}_i) \mathbf{V}$. -/
theorem tangentTestMatrix_eq_transpose_mul_lowRankTangentProj_mul {p q m r : ℕ}
    {D : Matrix.FullSVD p q} {W : Matrix (Fin p) (Fin q) ℝ}
    (hD : D.IsFullSVD W) (hW : W.rank = r)
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (i : Fin m) :
    tangentTestMatrix D r A i = D.Uᵀ * Matrix.lowRankTangentProj W (A i) * D.V := by
  ext a b; rw [tangentTestMatrix_apply]
  by_cases hab : ((a : ℕ) < r) ∨ ((b : ℕ) < r)
  · rw [ite_eq_left hab]
    have hzero : (D.Uᵀ * (A i - Matrix.lowRankTangentProj W (A i)) * D.V) a b = 0 :=
      (mem_rankRegularNormalCone_iff_forall_mul_eq_zero hD hW).mp
        ((mem_rankRegularNormalCone_iff_lowRankTangentProj_eq_zero hD hW).mpr
          (by rw [Matrix.lowRankTangentProj_sub, Matrix.lowRankTangentProj_idem, sub_self]))
        a b hab
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero] at hzero; exact hzero
  · rw [ite_eq_right hab]
    rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨hU, hV, -, -, -⟩
    let G := D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ
    have hG_normal : G ∈ rankRegularNormalCone r D W := by
      rw [mem_rankRegularNormalCone_iff_forall_mul_eq_zero hD hW]; intro x y hxy
      have hconj : D.Uᵀ * G * D.V = Matrix.single a b (1 : ℝ) := by
        calc D.Uᵀ * (D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ) * D.V
            = (D.Uᵀ * D.U) * Matrix.single a b (1 : ℝ) * (D.Vᵀ * D.V) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.single a b (1 : ℝ) := by
                rw [(Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU,
                  (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hV, Matrix.one_mul, Matrix.mul_one]
      rw [hconj, Matrix.single, Matrix.of_apply, ite_eq_right]; rintro ⟨rfl, rfl⟩; exact hab hxy
    open scoped Matrix.Norms.Frobenius in
    have horth : ⟪Matrix.lowRankTangentProj W (A i), G⟫_ℝ = 0 := by
      rw [Matrix.frobenius_inner_lowRankTangentProj_left,
        (mem_rankRegularNormalCone_iff_lowRankTangentProj_eq_zero hD hW).mp hG_normal,
        inner_zero_right]
    have hG_entry (x : Fin p) (y : Fin q) : G x y = D.U x a * D.V y b := by
      dsimp [G]; rw [Matrix.mul_apply, Fintype.sum_eq_single b]
      · rw [Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_eq_single a]
        · simp [Matrix.single]
        · intro u hu; simp [Matrix.single, Ne.symm hu]
      · intro v hv; rw [Matrix.mul_apply]
        exact mul_eq_zero_of_left
          (Finset.sum_eq_zero fun u _ ↦ by simp [Matrix.single, Ne.symm hv]) _
    have htr : (open scoped Matrix.Norms.Frobenius in ⟪Matrix.lowRankTangentProj W (A i), G⟫_ℝ) =
        (D.Uᵀ * Matrix.lowRankTangentProj W (A i) * D.V) a b := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [hG_entry]
      rw [Finset.sum_comm, Matrix.mul_apply]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.transpose_apply]; ring
    exact (htr.symm.trans horth).symm

/-- Reduced test matrix $\mathbf{R}_{\hat{\mathbf{W}}}^i = \mathbf{U}^\top \mathbf{A}_i
\mathbf{V}_\Gamma$ (`\label{Ti}`, line 518) retaining the leading $s$ columns of
$\mathbf{U}^\top \mathbf{A}_i \mathbf{V}$. -/
def reducedTestMatrix {p q m : ℕ} (D : Matrix.FullSVD p q) (s : ℕ)
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (i : Fin m) :
    Matrix (Fin p) {j : Fin q // (j : ℕ) < s} ℝ :=
  Matrix.of fun a b ↦ (D.Uᵀ * A i * D.V) a b.1

/-- Definitional expansion of `reducedTestMatrix`. -/
theorem reducedTestMatrix_def {p q m : ℕ} (D : Matrix.FullSVD p q) (s : ℕ)
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (i : Fin m) :
    reducedTestMatrix D s A i = Matrix.of fun a b ↦ (D.Uᵀ * A i * D.V) a b.1 := rfl

@[simp, grind =] theorem reducedTestMatrix_apply {p q m : ℕ} (D : Matrix.FullSVD p q) (s : ℕ)
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (i : Fin m)
    (a : Fin p) (b : {j : Fin q // (j : ℕ) < s}) :
    reducedTestMatrix D s A i a b = (D.Uᵀ * A i * D.V) a b.1 := rfl

/-- **Assumption 1 (`\label{ass1}`, lines 523–525)**: rank constraint qualification at
$\hat{\mathbf{W}}$ with full SVD `D`, requiring linear independence of
$\{\mathbf{T}_{\hat{\mathbf{W}}}^i\}_{i=1}^m$ when $\mathrm{rank}(\hat{\mathbf{W}}) = r$ and
linear independence of $\{\mathbf{R}_{\hat{\mathbf{W}}}^i\}_{i=1}^m$ when
$\mathrm{rank}(\hat{\mathbf{W}}) < r$. -/
def SatisfiesRankCQ {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ)
    (D : Matrix.FullSVD p q) (W : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  (W.rank = r → LinearIndependent ℝ (fun i : Fin m ↦ tangentTestMatrix D W.rank A i)) ∧
    (W.rank < r → LinearIndependent ℝ (fun i : Fin m ↦ reducedTestMatrix D W.rank A i))

/-- Definitional expansion of `SatisfiesRankCQ`. -/
theorem satisfiesRankCQ_def {p q m : ℕ} (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (r : ℕ)
    (D : Matrix.FullSVD p q) (W : Matrix (Fin p) (Fin q) ℝ) :
    SatisfiesRankCQ A r D W ↔
      (W.rank = r → LinearIndependent ℝ (fun i : Fin m ↦ tangentTestMatrix D W.rank A i)) ∧
        (W.rank < r → LinearIndependent ℝ (fun i : Fin m ↦ reducedTestMatrix D W.rank A i)) :=
  Iff.rfl

end KKTAndCQ

/-! ### 4. Theorem 2: Sufficient Optimality Condition and Curvature Counterexample -/

section SufficientOptimality

/-- **Repaired Theorem 2 (`Sufficient optimality condition`, lines 581–607)**: for $\beta \ge 0$,
a KKT point $(\hat{\mathbf{W}}, \mathbf{z})$ of `\eqref{RSMM3}` satisfying the second-order
normal-curvature bound
$2 \|\nabla_{\hat{\mathbf{W}}} \mathscr{L}(\hat{\mathbf{W}}, \mathbf{z},
\bm{\lambda})\|_{\mathrm{F}} / \sigma_r(\hat{\mathbf{W}}) \le 1 / 2$ whenever
$\mathrm{rank}(\hat{\mathbf{W}}) = r \ge 1$ is a feasible local minimizer. -/
theorem IsKKTPoint.isLocalMinRSMM3_of_curv_bound {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hfeas : (W, z) ∈ hlSmmFeasibleSet A r)
    {D : Matrix.FullSVD p q} {lam : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD W)
    (hnormCone : -(gradWLagrangian A W lam) ∈ rankRegularNormalCone r D W)
    (hcurv : W.rank = r → 1 ≤ r →
      2 * Matrix.matrixFrobNorm (gradWLagrangian A W lam) / W.minPosSingularValue ≤ 1 / 2)
    (hlam : ∃ d ∈ heavisideLossSubdiff z, lam = β • d) :
    IsLocalMinRSMM3 A r β (W, z) := by
  open scoped Matrix.Norms.Frobenius in
  rcases hlam with ⟨d, hd, rfl⟩
  refine ⟨hfeas, ?_⟩
  obtain ⟨δz, hδz, hsubz⟩ := exists_pos_forall_heavisideLoss_add_inner_le hd
  have hev_z : ∀ᶠ T' : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) in 𝓝 (W, z),
      heavisideLoss z + ⟪d, T'.2 - z⟫_ℝ ≤ heavisideLoss T'.2 := by
    have hcont : ContinuousAt (fun T' : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) ↦
        ‖T'.2 - z‖) (W, z) :=
      (continuous_norm.comp (continuous_snd.sub continuous_const)).continuousAt
    filter_upwards [hcont.eventually (Iio_mem_nhds (by simpa using hδz))] with T' hT'
    exact hsubz T'.2 hT'
  have hquad_bound : ∀ᶠ T' : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) in 𝓝 (W, z),
      T'.1 ∈ rankConstraintSet p q r →
        -(1 / 2) * Matrix.matrixFrobNorm (T'.1 - W) ^ 2 ≤
          ⟪gradWLagrangian A W (β • d), T'.1 - W⟫_ℝ := by
    rcases lt_or_eq_of_le (mem_rankConstraintSet_iff.mp hfeas.2) with hlt | heq
    · rw [rankRegularNormalCone_of_rank_lt D hlt, mem_singleton_iff, neg_eq_zero] at hnormCone
      refine Eventually.of_forall fun T' _ ↦ ?_
      rw [hnormCone, inner_zero_left]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    · rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · refine Eventually.of_forall fun T' hT'1 ↦ ?_
        rw [frobenius_inner_eq_zero_of_mem_rankConstraintSet_zero
          (G := gradWLagrangian A W (β • d)) hfeas.2 hT'1]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
      · have hσ : 0 < W.minPosSingularValue :=
          Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (heq ▸ hrpos)
        have hC_le : 2 * Matrix.matrixFrobNorm (-(gradWLagrangian A W (β • d))) /
            W.minPosSingularValue ≤ 1 / 2 := by
          rw [Matrix.matrixFrobNorm_neg]; exact hcurv heq hrpos
        have hcontW : ContinuousAt (fun T' : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) ↦
            Matrix.matrixFrobNorm (T'.1 - W)) (W, z) :=
          (Matrix.continuous_matrixFrobNorm.comp (continuous_fst.sub continuous_const)).continuousAt
        have hhalf : (0 : ℝ) < W.minPosSingularValue / 2 := half_pos hσ
        filter_upwards [hcontW.eventually (Iio_mem_nhds (by simpa only [sub_self,
          Matrix.matrixFrobNorm_zero] using hhalf))] with T' hT' hT'1
        have hle_half : |⟪-(gradWLagrangian A W (β • d)), T'.1 - W⟫_ℝ| ≤
            (1 / 2) * Matrix.matrixFrobNorm (T'.1 - W) ^ 2 :=
          (abs_frobenius_inner_le_of_mem_rankRegularNormalCone heq hrpos hD hnormCone hT'1
            hT').trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))
        rw [inner_neg_left, abs_neg] at hle_half; linarith [(abs_le.mp hle_half).1]
  rw [IsLocalMinOn, IsMinFilter]
  filter_upwards [nhdsWithin_le_nhds hev_z, nhdsWithin_le_nhds hquad_bound, self_mem_nhdsWithin]
    with T' hzT hqT hfeasT
  have hdiff := hlSmmObj_sub_eq_quadratic_add_gradWLagrangian β hfeas.1 hfeasT.1 (β • d)
  have hinner_smul : ⟪β • d, T'.2 - z⟫_ℝ = β * ⟪d, T'.2 - z⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real]
  have hq := hqT hfeasT.2
  have hz_term : 0 ≤ β * (heavisideLoss T'.2 - (heavisideLoss z + ⟪d, T'.2 - z⟫_ℝ)) :=
    mul_nonneg hβ (by linarith)
  linarith

/-- Unconditional local optimality for strict-rank-deficient KKT points
($\mathrm{rank}(\hat{\mathbf{W}}) < r$). -/
theorem IsKKTPoint.isLocalMinRSMM3_of_rank_lt {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hkkt : IsKKTPoint A r β W z) (hlt : W.rank < r) : IsLocalMinRSMM3 A r β (W, z) := by
  rcases hkkt with ⟨hfeas, D, lam, hD, hnormCone, hlam⟩
  exact IsKKTPoint.isLocalMinRSMM3_of_curv_bound hβ hfeas hD hnormCone
    (fun heq _ ↦ absurd heq hlt.ne) hlam

/-- Unconditional local optimality for KKT points with vanishing Lagrangian matrix gradient
$\nabla_{\hat{\mathbf{W}}} \mathscr{L}(\hat{\mathbf{W}}, \mathbf{z}, \bm{\lambda}) = \mathbf{0}$. -/
theorem IsKKTPoint.isLocalMinRSMM3_of_gradWLagrangian_eq_zero {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hfeas : (W, z) ∈ hlSmmFeasibleSet A r) {lam : EuclideanSpace ℝ (Fin m)}
    (hgrad : gradWLagrangian A W lam = 0)
    (hlam : ∃ d ∈ heavisideLossSubdiff z, lam = β • d) : IsLocalMinRSMM3 A r β (W, z) := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD W
  have hnormCone : -(gradWLagrangian A W lam) ∈ rankRegularNormalCone r D W := by
    rw [hgrad, neg_zero]
    rcases lt_or_eq_of_le (mem_rankConstraintSet_iff.mp hfeas.2) with hlt | heq
    · rw [rankRegularNormalCone_of_rank_lt D hlt]; exact mem_singleton 0
    · rw [rankRegularNormalCone_of_rank_eq D heq]; exact ⟨0, by simp [svdNormalConeBlock_def]⟩
  exact IsKKTPoint.isLocalMinRSMM3_of_curv_bound hβ hfeas hD hnormCone
    (fun _ _ ↦ by simp [hgrad]) hlam

/-- **Counterexample to unguarded Theorem 2 (`arXiv:2603.00491v1`, lines 581–607)**: for
$p = q = 2$, $r = m = \beta = 1$, there exist $\mathbf{A}_1$, a full SVD `D`, and a KKT point
$(\hat{\mathbf{W}}^*, \mathbf{z}^*)$ satisfying Assumption 1 (`SatisfiesRankCQ`) that is **not** a
local minimizer of `\eqref{RSMM3}`. -/
theorem exists_isKKTPoint_not_isLocalMinRSMM3 :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix.FullSVD 2 2)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      D.IsFullSVD W ∧ SatisfiesRankCQ A 1 D W ∧ IsKKTPoint A 1 1 W z ∧
        ¬ IsLocalMinRSMM3 A 1 1 (W, z) := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let A₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 2 else 0
  let z₀ : EuclideanSpace ℝ (Fin 1) := 0; let D₀ : Matrix.FullSVD 2 2 := ⟨1, ![1, 0], 1⟩
  have hD₀ : D₀.IsFullSVD W₀ := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _,
      fun i ↦ by dsimp [D₀]; fin_cases i <;> norm_num,
      fun i j hij ↦ by dsimp [D₀]; fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W₀, D₀, Matrix.FullSVD.eval_def, Matrix.FullSVD.sigmaMatrix_apply, Matrix.mul_apply]
  have hW₀_rk : W₀.rank = 1 := by
    have h0 := (hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨0, by decide⟩).mp
      (by simp [D₀])
    have h1 : ¬ ((1 : ℕ) < W₀.rank) := fun hlt ↦ by
      have hp := (hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨1, by decide⟩).mpr hlt
      simp [D₀] at hp
    omega
  have hfeas₀ : (W₀, z₀) ∈ hlSmmFeasibleSet A₀ 1 :=
    ⟨by ext i; fin_cases i; simp [W₀, A₀, z₀, Matrix.frobeniusBilin_apply, Fin.sum_univ_two],
      by rw [mem_rankConstraintSet_iff, hW₀_rk]⟩
  have hcq₀ : SatisfiesRankCQ A₀ 1 D₀ W₀ :=
    ⟨fun _ ↦ by rw [hW₀_rk, Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
                simpa [tangentTestMatrix_apply, D₀, A₀, Matrix.mul_apply, Fin.sum_univ_two] using
                  congrFun (congrFun hg 0) 0,
      fun hlt ↦ absurd hW₀_rk hlt.ne⟩
  have hkkt₀ : IsKKTPoint A₀ 1 1 W₀ z₀ := by
    let lam₀ : EuclideanSpace ℝ (Fin 1) := allOnesVec 1
    refine ⟨hfeas₀, D₀, lam₀, hD₀, ?_, lam₀, fun i ↦ by fin_cases i; simp [z₀, lam₀], by simp⟩
    rw [rankRegularNormalCone_of_rank_eq D₀ hW₀_rk]; refine ⟨Matrix.of fun _ _ ↦ (-2 : ℝ), ?_⟩
    have hsub1 : ∀ b : {i : Fin 2 // 1 ≤ (i : ℕ)}, b ≠ ⟨1, le_rfl⟩ → False := by
      rintro ⟨k, hk⟩ hb; fin_cases k <;> simp at hk hb
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [gradWLagrangian_def, matrixMeasurementAdjoint_def, svdNormalConeBlock_def,
          W₀, A₀, D₀, lam₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
          id_eq, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_one, allOnesVec_apply]
        rw [Fintype.sum_eq_single ⟨1, le_rfl⟩ (fun b hb ↦ absurd hb (hsub1 b)),
          Fintype.sum_eq_single ⟨1, le_rfl⟩ (fun b hb ↦ absurd hb (hsub1 b))]; norm_num
  refine ⟨A₀, D₀, W₀, z₀, hD₀, hcq₀, hkkt₀, fun hmin ↦ ?_⟩
  let c : ℝ → ℝ := fun t ↦ 1 - (3 / 2) * t ^ 2
  let Wcurve : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c t
    | 0, 1 => t
    | 1, 0 => -t
    | 1, 1 => -(t ^ 2) / c t
  let zcurve : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ allOnesVec 1 + matrixMeasurementOp A₀ (Wcurve t)
  have hc_ge {t : ℝ} (ht4 : t ≤ 1 / 4) (ht0 : 0 < t) : 3 / 4 ≤ c t := by dsimp [c]; nlinarith
  have hW_rk {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) : (Wcurve t).rank ≤ 1 := by
    have hc0 : c t ≠ 0 := by linarith [hc_ge ht4 ht0]
    let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then c t else -t
    let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else t / c t
    have hLR : Wcurve t = L * R := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Wcurve, L, R, Matrix.mul_apply] <;>
        field_simp [hc0]
    rw [hLR]; exact (Matrix.rank_mul_le_left L R).trans
      ((Matrix.rank_le_card_width (A := L)).trans_eq (Fintype.card_fin 1))
  have hz_neg {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) : zcurve t 0 < 0 := by
    have hc0 : 0 < c t := by linarith [hc_ge ht4 ht0]
    have hc_lt : c t < 1 := by dsimp [c]; nlinarith [sq_pos_of_pos ht0]
    have hval : zcurve t 0 = (3 / 2) * t ^ 2 - 2 * (t ^ 2 / c t) := by
      simp [zcurve, Wcurve, A₀, c, Matrix.frobeniusBilin_apply, Fin.sum_univ_two]; ring
    rw [hval, sub_lt_zero, mul_div_assoc', lt_div_iff₀ hc0]; nlinarith [sq_pos_of_pos ht0]
  have hobj_lt {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
      hlSmmObj (1 : ℝ) (Wcurve t) (zcurve t) < hlSmmObj (1 : ℝ) W₀ z₀ := by
    have hc0 : 0 < c t := by linarith [hc_ge ht4 ht0]
    have hloss : heavisideLoss (zcurve t) = 0 := by
      rw [heavisideLoss_def, Fin.sum_univ_one, heavisideStep_of_nonpos (hz_neg ht0 ht4).le]
    have hnorm0 : Matrix.matrixFrobNorm W₀ ^ 2 = 1 := by
      rw [Matrix.matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [W₀]
    have hnorm_t : Matrix.matrixFrobNorm (Wcurve t) ^ 2 < 1 := by
      rw [Matrix.matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Wcurve, Fin.sum_univ_two, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      have hsq1 : (c t) ^ 2 = 1 - 3 * t ^ 2 + (9 / 4) * t ^ 4 := by dsimp [c]; ring
      have hc_sq : (9 / 16 : ℝ) ≤ (c t) ^ 2 := by nlinarith [hc_ge ht4 ht0]
      have hsq2 : (-(t ^ 2) / c t) ^ 2 ≤ (16 / 9) * t ^ 4 := by
        rw [div_pow, neg_sq, div_le_iff₀ (sq_pos_of_pos hc0)]; nlinarith [sq_nonneg (t ^ 2)]
      have hneg_sq : (-t) ^ 2 = t ^ 2 := neg_sq _; have ht2_le : t ^ 2 ≤ 1 / 16 := by nlinarith
      have ht4_le : t ^ 4 ≤ (1 / 16) * t ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
      linarith [sq_pos_of_pos ht0]
    rw [hlSmmObj_def, hlSmmObj_def, hloss, heavisideLoss_zero, hnorm0]; linarith
  have hW_tendsto : Tendsto Wcurve (𝓝 (0 : ℝ)) (𝓝 W₀) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Wcurve, W₀, c, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, and_self, and_false, false_and, ↓reduceIte, one_ne_zero]
    · exact (continuous_const.sub (continuous_const.mul ((continuous_id (X := ℝ)).pow 2))).tendsto'
        0 1 (by norm_num)
    · exact (continuous_id (X := ℝ)).tendsto 0
    · exact (continuous_neg (G := ℝ)).tendsto' 0 0 (by norm_num)
    · have hnum : Tendsto (fun t : ℝ ↦ -(t ^ 2)) (𝓝 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).neg
      have hden : Tendsto (fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t ^ 2) (𝓝 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).const_mul (3 / 2))
      exact (by simpa using hnum.div hden one_ne_zero :
        Tendsto ((fun t : ℝ ↦ -(t ^ 2)) / fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t ^ 2) (𝓝 0) (𝓝 0))
  have hz_tendsto : Tendsto zcurve (𝓝 (0 : ℝ)) (𝓝 z₀) := by
    have hlim := (tendsto_const_nhds (x := allOnesVec 1)).add
      (((LinearMap.continuous_of_finiteDimensional (matrixMeasurementOp A₀)).tendsto W₀).comp
        hW_tendsto)
    rwa [mem_hlSmmAffineSet_iff.mp hfeas₀.1] at hlim
  have hcont_pair : Tendsto (fun t ↦ (Wcurve t, zcurve t)) (𝓝[>] (0 : ℝ)) (𝓝 (W₀, z₀)) :=
    (hW_tendsto.prodMk_nhds hz_tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hmin_t, ht0, ht4⟩ := (Filter.Eventually.and
    (hcont_pair.eventually (eventually_nhdsWithin_iff.mp hmin.2))
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ))
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))).exists
  exact not_le_of_gt (hobj_lt ht0 ht4.le) (hmin_t ⟨rfl, hW_rk ht0 ht4.le⟩)
end SufficientOptimality
end Papers.arxiv_2603_00491

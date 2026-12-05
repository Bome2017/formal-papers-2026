module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihao Tang, Hongjin He, "A Robust Low-Rank
   Prior Model for Structured Cartoon-Texture Image Decomposition with Heavy-Tailed Noise",
   arXiv:2603.27579 (v1), https://arxiv.org/abs/2603.27579. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_27579/README.md.
-/

public import Papers.arxiv_2603_27579.Model

/-!
# Closed-Form Subproblem Optimality and Saddle-Point Equivalence

Formalizes the exact closed-form optimality characterizations for the subproblems of Algorithm 1
(`\eqref{u_update}`, `\eqref{v_update}`, `\eqref{y_update}`, `\eqref{z_update}`) and Algorithm 2
(`\eqref{dual_update-1}`, `\eqref{dual_update-2}`, `\eqref{primal_update-1}`,
`\eqref{primal_update-2}`), together with the saddle-point reformulation (`\eqref{dual_pro}`,
`\eqref{saddle}`, `\eqref{c-p_problem}`) and its equivalence to minimizing the RLRP objective
(`\eqref{RLRP}`), from Sections 2, 3.2, and 3.3 of Tang and He (`arXiv:2603.27579v1`).

## Main declarations

- **Normal equation & PDHG primal $u$-update (`\eqref{u_update}`, `\eqref{primal_update-1}`)**:
  `gradNormalOp`, `inner_gradNormalOp_self`, `strict_pos_gradNormalOp`,
  `injective_gradNormalOp`, `surjective_gradNormalOp`, `isMin_uSubproblem_iff_gradNormalOp`,
  `isMin_uPDHGSubproblem_iff`.
- **Texture & Huber proximal subproblems (`\eqref{v_update}`, `\eqref{z_update}`,
  `\eqref{dual_update-2}`, `\eqref{primal_update-2}`)**: `isMin_vSubproblem_iff_svt`,
  `isMin_zSubproblem_iff_proxHuber`, `huberConjMatrix`,
  `isMin_lambda2Subproblem_iff_proxHuberConj`.
- **Isotropic vs. anisotropic TV subproblems (`\eqref{y_update}`, `\eqref{dual_update-1}`)**:
  `vectorSoftThreshold2D`, `isMin_ySubproblem_isotropic_iff`, `isMin_ySubproblem_anisotropic_iff`,
  `IsAnisotropicDualFeasible`, `projBall2D`, `isMin_lambda1Subproblem_isotropic_iff`,
  `isMin_lambda1Subproblem_anisotropic_iff`.
- **Saddle-point equivalence (`\eqref{c-p_problem}`)**: `IsIsotropicDualFeasible`,
  `IsHuberDualFeasible`, `rlrpSaddleObj`, `IsRLRPSaddlePoint`,
  `rlrpSaddleObj_le_rlrpObjective`, `isMinOn_rlrpObjective_of_isSaddlePoint`.
- **Errata witnesses**: `printed_yUpdate_not_isotropic_minimizer_witness`,
  `printed_dualUpdate1_not_isotropic_feasible_witness`, `openBall_prox_not_attained_witness`.

## Source correspondence

Corresponds to `RLRP_0329.tex` (`arXiv:2603.27579v1`):
- Section 2 (`\eqref{clip_op}`): `openBall_prox_not_attained_witness`.
- Section 3.2 (`\eqref{u_update}`–`\eqref{z_update}`): `isMin_uSubproblem_iff_gradNormalOp`,
  `isMin_vSubproblem_iff_svt`, `isMin_ySubproblem_isotropic_iff`,
  `isMin_zSubproblem_iff_proxHuber`.
- Section 3.3 (`\eqref{dual_pro}`–`\eqref{primal_update-2}`):
  `isMin_lambda1Subproblem_isotropic_iff`, `isMin_lambda2Subproblem_iff_proxHuberConj`,
  `isMin_uPDHGSubproblem_iff`, `rlrpSaddleObj`, `isMinOn_rlrpObjective_of_isSaddlePoint`.

## Formalization Notes

- In `\eqref{clip_op}` (lines 175–177), $\mathbb{B}_\tau^\infty$ is defined with strict inequality
  $\max_i |x_i| < \tau$ and `\eqref{clip_op}` is restricted to $\bm{a} \in \mathbb{B}_\tau^\infty$;
  on the strict open ball, the projection infimum is unattained
  (`openBall_prox_not_attained_witness`).
- In `\eqref{y_update}` (lines 374–376) and `\eqref{dual_update-1}` (lines 531–532), the updates
  use coordinatewise `shrink` and `Clip`, which solve the anisotropic $\ell_1$ TV subproblems rather
  than the isotropic $\ell_{2,1}$ TV subproblems (`\label{sec_pre}`, line 168); see
  `printed_yUpdate_not_isotropic_minimizer_witness` and
  `printed_dualUpdate1_not_isotropic_feasible_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2603_27579

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Closed-Form Subproblem Optimality (`\eqref{u_update}`–`\eqref{primal_update-2}`) -/

section SubproblemOptimality

/-- Normal-equation operator $\nabla^\top \nabla + I$ governing the $u$-subproblem
(`\eqref{u_update}`, line 312). -/
def gradNormalOp (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  (gradAdjLin m n).comp (gradLin m n) + LinearMap.id

theorem gradNormalOp_def (m n : ℕ) :
    gradNormalOp m n = (gradAdjLin m n).comp (gradLin m n) + LinearMap.id := rfl

/-- Quadratic form identity
$\langle (\nabla^\top \nabla + I)u, u \rangle = \|\nabla u\|^2 + \|u\|^2$. -/
theorem inner_gradNormalOp_self {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) :
    ⟪gradNormalOp m n u, u⟫_ℝ = gradNormSq (gradLin m n u) + ‖u‖ ^ 2 := by
  have hadj : ⟪gradAdjLin m n (gradLin m n u), u⟫_ℝ =
      gradInner (gradLin m n u) (gradLin m n u) := by
    rw [real_inner_comm, ← inner_gradLin_eq_inner_gradAdjLin]
  simp only [gradNormalOp, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.id_apply, inner_add_left, gradNormSq_def, hadj, real_inner_self_eq_norm_sq]

/-- Strict positive definiteness of $\nabla^\top \nabla + I$ on nonzero images. -/
theorem strict_pos_gradNormalOp {m n : ℕ} {u : Matrix (Fin m) (Fin n) ℝ} (hu : u ≠ 0) :
    0 < ⟪gradNormalOp m n u, u⟫_ℝ := by
  rw [inner_gradNormalOp_self]
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : 0 ≤ gradNormSq (gradLin m n u) := gradNormSq_nonneg _
  have h2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hnorm_pos
  linarith

/-- Injectivity (and hence invertibility in finite dimensions) of $\nabla^\top \nabla + I$
(`\eqref{u_update}`). -/
theorem injective_gradNormalOp (m n : ℕ) :
    Function.Injective (gradNormalOp m n) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hne
  have hpos := strict_pos_gradNormalOp hne
  rw [hu, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Surjectivity of $\nabla^\top \nabla + I$, guaranteeing existence of a unique solution to
`\eqref{u_update}`. -/
theorem surjective_gradNormalOp (m n : ℕ) :
    Function.Surjective (gradNormalOp m n) :=
  LinearMap.injective_iff_surjective.mp (injective_gradNormalOp m n)

/-- First-order optimality characterization of the $u$-subproblem (`\eqref{u_update}`,
lines 308–315): for $\beta > 0$ and $s > 0$, $u$ globally minimizes
$w \mapsto \frac{\beta}{2s}\left(\|\nabla w - r_1\|^2 + \|w - r_2\|^2\right)$ if and only if
$(\nabla^\top \nabla + I)u = \nabla^\top r_1 + r_2$. -/
theorem isMin_uSubproblem_iff_gradNormalOp {m n : ℕ} {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (r₁ : GradField m n) (r₂ u : Matrix (Fin m) (Fin n) ℝ) :
    (∀ w : Matrix (Fin m) (Fin n) ℝ,
      (β / (2 * s)) * (gradNormSq (gradLin m n u - r₁) + ‖u - r₂‖ ^ 2) ≤
        (β / (2 * s)) * (gradNormSq (gradLin m n w - r₁) + ‖w - r₂‖ ^ 2)) ↔
      gradNormalOp m n u = gradAdjLin m n r₁ + r₂ := by
  have hcoeff : 0 < β / (2 * s) := by positivity
  have hquad : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      (gradNormSq (gradLin m n w - r₁) + ‖w - r₂‖ ^ 2) -
        (gradNormSq (gradLin m n u - r₁) + ‖u - r₂‖ ^ 2) =
      2 * ⟪gradNormalOp m n u - (gradAdjLin m n r₁ + r₂), w - u⟫_ℝ +
        (gradNormSq (gradLin m n (w - u)) + ‖w - u‖ ^ 2) := by
    intro w
    have h1 : gradNormSq (gradLin m n w - r₁) =
        gradNormSq (gradLin m n (w - u)) +
          2 * gradInner (gradLin m n u - r₁) (gradLin m n (w - u)) +
          gradNormSq (gradLin m n u - r₁) := by
      have heq1 : (gradLin m n w - r₁).1 = (gradLin m n (w - u)).1 + (gradLin m n u - r₁).1 := by
        simp only [map_sub, Prod.fst_sub]; abel
      have heq2 : (gradLin m n w - r₁).2 = (gradLin m n (w - u)).2 + (gradLin m n u - r₁).2 := by
        simp only [map_sub, Prod.snd_sub]; abel
      simp only [gradNormSq_def, gradInner_def, real_inner_self_eq_norm_sq, heq1, heq2,
        norm_add_sq_real, real_inner_comm]
      ring
    have h2 : ‖w - r₂‖ ^ 2 =
        ‖w - u‖ ^ 2 + 2 * ⟪u - r₂, w - u⟫_ℝ + ‖u - r₂‖ ^ 2 := by
      have heq : w - r₂ = (w - u) + (u - r₂) := by abel
      rw [heq, norm_add_sq_real, real_inner_comm]
    have hadj : gradInner (gradLin m n u - r₁) (gradLin m n (w - u)) =
        ⟪gradAdjLin m n (gradLin m n u - r₁), w - u⟫_ℝ := by
      rw [gradInner_symm, inner_gradLin_eq_inner_gradAdjLin, real_inner_comm]
    have hlin : gradAdjLin m n (gradLin m n u - r₁) + (u - r₂) =
        gradNormalOp m n u - (gradAdjLin m n r₁ + r₂) := by
      simp only [gradNormalOp, map_sub, LinearMap.add_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.id_apply]
      abel
    rw [h1, h2, hadj]
    have hsum_inner :
        2 * ⟪gradAdjLin m n (gradLin m n u - r₁), w - u⟫_ℝ + 2 * ⟪u - r₂, w - u⟫_ℝ =
        2 * ⟪gradNormalOp m n u - (gradAdjLin m n r₁ + r₂), w - u⟫_ℝ := by
      rw [← mul_add, ← inner_add_left, hlin]
    linarith
  constructor
  · intro hmin
    by_contra hne
    set d : Matrix (Fin m) (Fin n) ℝ := gradNormalOp m n u - (gradAdjLin m n r₁ + r₂)
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
    have hd_norm_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    set t : ℝ := ‖d‖ ^ 2 / (gradNormSq (gradLin m n d) + ‖d‖ ^ 2)
    have hden_pos : 0 < gradNormSq (gradLin m n d) + ‖d‖ ^ 2 := by
      have : 0 ≤ gradNormSq (gradLin m n d) := gradNormSq_nonneg _
      linarith
    have hle := hmin (u - t • d)
    have hle' := le_of_mul_le_mul_left hle hcoeff
    have hq := hquad (u - t • d)
    have hsub : (u - t • d) - u = -(t • d) := by abel
    have hsmul : ∀ (a : ℝ) (M : Matrix (Fin m) (Fin n) ℝ),
        ⟪a • M, a • M⟫_ℝ = a ^ 2 * ⟪M, M⟫_ℝ := fun a M ↦ by
      rw [Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm,
        Matrix.frobenius_inner_smul_left, conj_trivial]
      ring
    have hgrad_sub : gradNormSq (gradLin m n (-(t • d))) = t ^ 2 * gradNormSq (gradLin m n d) := by
      rw [map_neg, map_smul]
      simp only [gradNormSq_def, gradInner_def, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst,
        Prod.smul_snd, inner_neg_left, inner_neg_right, neg_neg, hsmul]
      ring
    have hd_inner : ⟪d, t • d⟫_ℝ = t * ‖d‖ ^ 2 := by
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq]
    rw [hsub, hgrad_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_neg_right, hd_inner] at hq
    have hcancel : t ^ 2 * (gradNormSq (gradLin m n d) + ‖d‖ ^ 2) = t * ‖d‖ ^ 2 := by
      dsimp [t]
      field_simp [hden_pos.ne']
    have ht_pos : 0 < t := div_pos hd_norm_pos hden_pos
    linarith [mul_pos ht_pos hd_norm_pos]
  · rintro heq w
    refine mul_le_mul_of_nonneg_left ?_ hcoeff.le
    have hq := hquad w
    rw [heq, sub_self, inner_zero_left, mul_zero, zero_add] at hq
    have hnonneg : 0 ≤ gradNormSq (gradLin m n (w - u)) + ‖w - u‖ ^ 2 :=
      add_nonneg (gradNormSq_nonneg _) (sq_nonneg _)
    linarith

/-- Closed-form singular value thresholding optimality for the $v$-subproblem (`\eqref{v_update}`,
line 353, and `\eqref{primal_update-2}`, line 548): for $\mu > 0$ and $\rho > 0$, $v$ minimizes
$w \mapsto \mu \|w\|_* + \frac{\rho}{2} \|w - a\|_F^2$ if and only if
$v = \mathcal{S}(a, \mu / \rho)$. -/
theorem isMin_vSubproblem_iff_svt {m n : ℕ} {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ)
    (a v : Matrix (Fin m) (Fin n) ℝ) :
    (∀ w : Matrix (Fin m) (Fin n) ℝ,
      μ * Matrix.nuclearNorm v + (ρ / 2) * ‖v - a‖ ^ 2 ≤
        μ * Matrix.nuclearNorm w + (ρ / 2) * ‖w - a‖ ^ 2) ↔
      v = Matrix.singularValueThreshold (μ / ρ) a := by
  have hscale : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      μ * Matrix.nuclearNorm w + (ρ / 2) * ‖w - a‖ ^ 2 =
        ρ * Matrix.nuclearProxObj (μ / ρ) a w := by
    intro w
    rw [Matrix.nuclearProxObj_def]
    field_simp [hρ.ne']
  simp_rw [hscale]
  rw [← Matrix.isMin_nuclearProxObj_iff_eq_singularValueThreshold (div_nonneg hμ.le hρ.le) a v]
  exact ⟨fun h w ↦ le_of_mul_le_mul_left (h w) hρ,
    fun h w ↦ mul_le_mul_of_nonneg_left (h w) hρ.le⟩

/-- Closed-form proximal optimality for the $z$-subproblem (`\eqref{z_update}`, lines 381–383):
for $c > 0$ and $\rho > 0$, $z$ minimizes
$w \mapsto \rho_c(w - b_0) + \frac{\rho}{2} \|w + a_z\|_F^2$ if and only if
$z_{ij} = \mathrm{prox}_{\frac{1}{\rho}\rho_c}(-(b_0)_{ij} - (a_z)_{ij}) + (b_0)_{ij}$. -/
theorem isMin_zSubproblem_iff_proxHuber {m n : ℕ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (b₀ a_z z : Matrix (Fin m) (Fin n) ℝ) :
    (∀ w : Matrix (Fin m) (Fin n) ℝ,
      huberMatrix c (z - b₀) + (ρ / 2) * ‖z + a_z‖ ^ 2 ≤
        huberMatrix c (w - b₀) + (ρ / 2) * ‖w + a_z‖ ^ 2) ↔
      ∀ i j, z i j = proxHuberScalar (1 / ρ) c (-b₀ i j - a_z i j) + b₀ i j := by
  have hinv_pos : 0 < 1 / ρ := one_div_pos.mpr hρ
  have hdecomp : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      huberMatrix c (w - b₀) + (ρ / 2) * ‖w + a_z‖ ^ 2 =
        ∑ i : Fin m, ∑ j : Fin n,
          (huberFn c (w i j - b₀ i j) +
            ((w i j - b₀ i j) - (-b₀ i j - a_z i j)) ^ 2 / (2 * (1 / ρ))) := by
    intro w
    rw [huberMatrix_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, RCLike.inner_apply, conj_trivial]
    have hshift : (w i j - b₀ i j) - (-b₀ i j - a_z i j) = w i j + a_z i j := by ring
    rw [hshift]
    field_simp [hρ.ne']
  simp_rw [hdecomp]
  constructor
  · intro hmin i₀ j₀
    have hpt := (isProxMin_proxHuberScalar_iff hinv_pos hc (-b₀ i₀ j₀ - a_z i₀ j₀)
      (z i₀ j₀ - b₀ i₀ j₀)).mp fun t ↦ ?_
    · linarith
    · let w : Matrix (Fin m) (Fin n) ℝ :=
        fun i j ↦ if i = i₀ ∧ j = j₀ then t + b₀ i₀ j₀ else z i j
      have hle := hmin w
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hle
      have hrest_i : ∑ i ∈ Finset.univ.erase i₀,
          ∑ j : Fin n, (huberFn c (w i j - b₀ i j) +
            ((w i j - b₀ i j) - (-b₀ i j - a_z i j)) ^ 2 / (2 * (1 / ρ))) =
          ∑ i ∈ Finset.univ.erase i₀,
          ∑ j : Fin n, (huberFn c (z i j - b₀ i j) +
            ((z i j - b₀ i j) - (-b₀ i j - a_z i j)) ^ 2 / (2 * (1 / ρ))) :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp [w, Finset.ne_of_mem_erase hi]
      rw [hrest_i] at hle
      have hrow0 : ∑ j : Fin n, (huberFn c (z i₀ j - b₀ i₀ j) +
            ((z i₀ j - b₀ i₀ j) - (-b₀ i₀ j - a_z i₀ j)) ^ 2 / (2 * (1 / ρ))) ≤
          ∑ j : Fin n, (huberFn c (w i₀ j - b₀ i₀ j) +
            ((w i₀ j - b₀ i₀ j) - (-b₀ i₀ j - a_z i₀ j)) ^ 2 / (2 * (1 / ρ))) := by linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hrow0
      have hrest_j : ∑ j ∈ Finset.univ.erase j₀, (huberFn c (w i₀ j - b₀ i₀ j) +
            ((w i₀ j - b₀ i₀ j) - (-b₀ i₀ j - a_z i₀ j)) ^ 2 / (2 * (1 / ρ))) =
          ∑ j ∈ Finset.univ.erase j₀, (huberFn c (z i₀ j - b₀ i₀ j) +
            ((z i₀ j - b₀ i₀ j) - (-b₀ i₀ j - a_z i₀ j)) ^ 2 / (2 * (1 / ρ))) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [w, Finset.ne_of_mem_erase hj]
      rw [hrest_j] at hrow0
      have hw00 : w i₀ j₀ = t + b₀ i₀ j₀ := by simp [w]
      rw [hw00, add_sub_cancel_right] at hrow0
      linarith
  · intro hz w
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hpt := (isProxMin_proxHuberScalar_iff hinv_pos hc (-b₀ i j - a_z i j)
      (z i j - b₀ i j)).mpr (by linarith [hz i j])
    exact hpt (w i j - b₀ i j)

/-- Matrix Fenchel conjugate $\rho_c^*(\Lambda) = \sum_{i,j} \rho_c^*(\Lambda_{ij})$
(`\eqref{huber_con}`), equal to $\frac{1}{2}\|\Lambda\|_F^2$ when $\|\Lambda\|_\infty \le c$ and
$+\infty$ otherwise. -/
noncomputable def huberConjMatrix {m n : ℕ} (c : ℝ) (lam : Matrix (Fin m) (Fin n) ℝ) : EReal :=
  if ∀ i j, |lam i j| ≤ c then ((∑ i : Fin m, ∑ j : Fin n, lam i j ^ 2 / 2 : ℝ) : EReal) else ⊤

private lemma huberConjMatrix_of_forall_abs_le {m n : ℕ} {c : ℝ} {lam : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ i j, |lam i j| ≤ c) :
    huberConjMatrix c lam = ((∑ i : Fin m, ∑ j : Fin n, lam i j ^ 2 / 2 : ℝ) : EReal) :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

private lemma huberConjMatrix_of_not_forall_abs_le {m n : ℕ} {c : ℝ}
    {lam : Matrix (Fin m) (Fin n) ℝ} (h : ¬ ∀ i j, |lam i j| ≤ c) :
    huberConjMatrix c lam = ⊤ :=
  ite_eq_right_iff.mpr fun hyes ↦ (h hyes).elim

/-- Closed-form proximal optimality for the dual $\lambda_2$-subproblem (`\eqref{dual_update-2}`,
lines 533–535): for $\sigma > 0$ and $c > 0$, $\lambda_2$ minimizes
$\lambda \mapsto \rho_c^*(\lambda) + \langle \lambda, b_0 \rangle +
\frac{1}{2\sigma}\|\lambda - w_2\|_F^2$ if and only if
$(\lambda_2)_{ij} = \mathrm{prox}_{\sigma \rho_c^*}((w_2)_{ij} - \sigma (b_0)_{ij})$. -/
theorem isMin_lambda2Subproblem_iff_proxHuberConj {m n : ℕ} {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (b₀ w₂ lam₂ : Matrix (Fin m) (Fin n) ℝ) :
    (∀ lam : Matrix (Fin m) (Fin n) ℝ,
      huberConjMatrix c lam₂ +
        ((⟪lam₂, b₀⟫_ℝ + (1 / (2 * σ)) * ‖lam₂ - w₂‖ ^ 2 : ℝ) : EReal) ≤
      huberConjMatrix c lam +
        ((⟪lam, b₀⟫_ℝ + (1 / (2 * σ)) * ‖lam - w₂‖ ^ 2 : ℝ) : EReal)) ↔
      ∀ i j, lam₂ i j = proxHuberConjScalar σ c (w₂ i j - σ * b₀ i j) := by
  have hquad : ∀ x : Matrix (Fin m) (Fin n) ℝ,
      (∑ i : Fin m, ∑ j : Fin n, x i j ^ 2 / 2) +
        (⟪x, b₀⟫_ℝ + (1 / (2 * σ)) * ‖x - w₂‖ ^ 2) =
      (∑ i : Fin m, ∑ j : Fin n,
        (x i j ^ 2 / 2 + (x i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ))) +
        ∑ i : Fin m, ∑ j : Fin n, (w₂ i j * b₀ i j - σ * b₀ i j ^ 2 / 2) := by
    intro x
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def, Matrix.frobenius_inner_def,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, RCLike.inner_apply, conj_trivial]
    field_simp [hσ.ne']
    ring
  constructor
  · intro hmin i₀ j₀
    by_cases hbound : ∀ i j, |lam₂ i j| ≤ c
    · refine (isProxMin_proxHuberConjScalar_iff hσ hc.le (w₂ i₀ j₀ - σ * b₀ i₀ j₀)
        (lam₂ i₀ j₀)).mp ⟨hbound i₀ j₀, fun t ht ↦ ?_⟩
      let lam : Matrix (Fin m) (Fin n) ℝ :=
        fun i j ↦ if i = i₀ ∧ j = j₀ then t else lam₂ i j
      have hbound_lam : ∀ i j, |lam i j| ≤ c := fun i j ↦ by
        dsimp [lam]; split_ifs
        · exact ht
        · exact hbound i j
      have hle := hmin lam
      rw [huberConjMatrix_of_forall_abs_le hbound, huberConjMatrix_of_forall_abs_le hbound_lam,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hquad, hquad] at hle
      have hsum_le : ∑ i : Fin m, ∑ j : Fin n,
            (lam₂ i j ^ 2 / 2 + (lam₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) ≤
          ∑ i : Fin m, ∑ j : Fin n,
            (lam i j ^ 2 / 2 + (lam i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) := by linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_le
      have hrest_i : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin n,
            (lam i j ^ 2 / 2 + (lam i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) =
          ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin n,
            (lam₂ i j ^ 2 / 2 + (lam₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp [lam, Finset.ne_of_mem_erase hi]
      rw [hrest_i] at hsum_le
      have hrow0 : ∑ j : Fin n,
            (lam₂ i₀ j ^ 2 / 2 + (lam₂ i₀ j - (w₂ i₀ j - σ * b₀ i₀ j)) ^ 2 / (2 * σ)) ≤
          ∑ j : Fin n,
            (lam i₀ j ^ 2 / 2 + (lam i₀ j - (w₂ i₀ j - σ * b₀ i₀ j)) ^ 2 / (2 * σ)) := by linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hrow0
      have hrest_j : ∑ j ∈ Finset.univ.erase j₀,
            (lam i₀ j ^ 2 / 2 + (lam i₀ j - (w₂ i₀ j - σ * b₀ i₀ j)) ^ 2 / (2 * σ)) =
          ∑ j ∈ Finset.univ.erase j₀,
            (lam₂ i₀ j ^ 2 / 2 + (lam₂ i₀ j - (w₂ i₀ j - σ * b₀ i₀ j)) ^ 2 / (2 * σ)) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [lam, Finset.ne_of_mem_erase hj]
      rw [hrest_j] at hrow0
      have hlam00 : lam i₀ j₀ = t := by simp [lam]
      rw [hlam00] at hrow0
      linarith
    · exfalso
      have hle := hmin 0
      have h0_bound : ∀ i j, |(0 : Matrix (Fin m) (Fin n) ℝ) i j| ≤ c := fun _ _ ↦ by
        simpa using hc.le
      rw [huberConjMatrix_of_not_forall_abs_le hbound,
        huberConjMatrix_of_forall_abs_le h0_bound, EReal.top_add_coe, ← EReal.coe_add,
        top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
  · intro hlam lam
    by_cases hbound : ∀ i j, |lam i j| ≤ c
    · have hbound₂ : ∀ i j, |lam₂ i j| ≤ c := fun i j ↦ by
        rw [hlam i j, proxHuberConjScalar_eq_clipScalar hσ hc.le]
        exact abs_clipScalar_le hc.le _
      rw [huberConjMatrix_of_forall_abs_le hbound₂, huberConjMatrix_of_forall_abs_le hbound,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hquad, hquad]
      have hsum_le : ∑ i : Fin m, ∑ j : Fin n,
            (lam₂ i j ^ 2 / 2 + (lam₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) ≤
          ∑ i : Fin m, ∑ j : Fin n,
            (lam i j ^ 2 / 2 + (lam i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          ((isProxMin_proxHuberConjScalar_iff hσ hc.le (w₂ i j - σ * b₀ i j)
            (lam₂ i j)).mpr (hlam i j)).2 (lam i j) (hbound i j)
      linarith
    · rw [huberConjMatrix_of_not_forall_abs_le hbound, EReal.top_add_coe]
      exact le_top

end SubproblemOptimality

/-! ### 2. Saddle-Point Reformulation (`\eqref{c-p_problem}`) and RLRP Optimality -/

section SaddlePointReformulation

/-- Dual-feasible set $\{\lambda_1 \in \mathrm{GradField}(m, n) : \forall i,j,
\sqrt{\lambda_{1,1,ij}^2 + \lambda_{1,2,ij}^2} \le \tau\}$ for the isotropic TV dual norm. -/
def IsIsotropicDualFeasible {m n : ℕ} (τ : ℝ) (lam₁ : GradField m n) : Prop :=
  ∀ i j, Real.sqrt (lam₁.1 i j ^ 2 + lam₁.2 i j ^ 2) ≤ τ

theorem isIsotropicDualFeasible_def {m n : ℕ} (τ : ℝ) (lam₁ : GradField m n) :
    IsIsotropicDualFeasible τ lam₁ ↔ ∀ i j, Real.sqrt (lam₁.1 i j ^ 2 + lam₁.2 i j ^ 2) ≤ τ :=
  Iff.rfl

/-- Dual-feasible set $\{\lambda_2 \in \mathbb{R}^{p \times q} : \|\lambda_2\|_\infty \le c\}$ for
the Huber conjugate $\rho_c^*$. -/
def IsHuberDualFeasible {p q : ℕ} (c : ℝ) (lam₂ : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ i j, |lam₂ i j| ≤ c

theorem isHuberDualFeasible_def {p q : ℕ} (c : ℝ) (lam₂ : Matrix (Fin p) (Fin q) ℝ) :
    IsHuberDualFeasible c lam₂ ↔ ∀ i j, |lam₂ i j| ≤ c :=
  Iff.rfl

/-- Finite-valued Chambolle–Pock saddle-point Lagrangian (`\eqref{c-p_problem}`, line 516) on the
effective domain of $F^*$:
$L_{\mathrm{CP}}((u, v), (\lambda_1, \lambda_2)) = \langle \nabla u, \lambda_1 \rangle +
\langle \Phi(u + v), \lambda_2 \rangle + \mu \|v\|_* -
\left(\frac{1}{2}\|\lambda_2\|_F^2 + \langle \lambda_2, b_0 \rangle\right)$. -/
noncomputable def rlrpSaddleObj {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) (μ : ℝ)
    (uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)
    (lam : GradField m n × Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  gradInner (gradLin m n uv.1) lam.1 + ⟪Φ (uv.1 + uv.2), lam.2⟫_ℝ + μ * Matrix.nuclearNorm uv.2 -
    ((1 / 2) * ‖lam.2‖ ^ 2 + ⟪lam.2, b₀⟫_ℝ)

theorem rlrpSaddleObj_def {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) (μ : ℝ)
    (uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)
    (lam : GradField m n × Matrix (Fin p) (Fin q) ℝ) :
    rlrpSaddleObj Φ b₀ μ uv lam =
      gradInner (gradLin m n uv.1) lam.1 + ⟪Φ (uv.1 + uv.2), lam.2⟫_ℝ +
        μ * Matrix.nuclearNorm uv.2 - ((1 / 2) * ‖lam.2‖ ^ 2 + ⟪lam.2, b₀⟫_ℝ) :=
  rfl

/-- Saddle-point predicate for `\eqref{c-p_problem}` on the effective dual domain. -/
def IsRLRPSaddlePoint {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) (τ μ c : ℝ)
    (uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)
    (lam : GradField m n × Matrix (Fin p) (Fin q) ℝ) : Prop :=
  IsIsotropicDualFeasible τ lam.1 ∧ IsHuberDualFeasible c lam.2 ∧
    (∀ lam' : GradField m n × Matrix (Fin p) (Fin q) ℝ,
      IsIsotropicDualFeasible τ lam'.1 → IsHuberDualFeasible c lam'.2 →
      rlrpSaddleObj Φ b₀ μ uv lam' ≤ rlrpSaddleObj Φ b₀ μ uv lam) ∧
    (∀ uv' : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ,
      rlrpSaddleObj Φ b₀ μ uv lam ≤ rlrpSaddleObj Φ b₀ μ uv' lam)

theorem isRLRPSaddlePoint_def {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) (τ μ c : ℝ)
    (uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)
    (lam : GradField m n × Matrix (Fin p) (Fin q) ℝ) :
    IsRLRPSaddlePoint Φ b₀ τ μ c uv lam ↔
      IsIsotropicDualFeasible τ lam.1 ∧ IsHuberDualFeasible c lam.2 ∧
        (∀ lam' : GradField m n × Matrix (Fin p) (Fin q) ℝ,
          IsIsotropicDualFeasible τ lam'.1 → IsHuberDualFeasible c lam'.2 →
          rlrpSaddleObj Φ b₀ μ uv lam' ≤ rlrpSaddleObj Φ b₀ μ uv lam) ∧
        (∀ uv' : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ,
          rlrpSaddleObj Φ b₀ μ uv lam ≤ rlrpSaddleObj Φ b₀ μ uv' lam) :=
  Iff.rfl

/-- Weak-duality lower bound: for any dual-feasible $(\lambda_1, \lambda_2)$,
$L_{\mathrm{CP}}((u, v), (\lambda_1, \lambda_2)) \le J_{\mathrm{RLRP}}(u, v)$. -/
theorem rlrpSaddleObj_le_rlrpObjective {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) {τ μ c : ℝ} (hc : 0 < c)
    (uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)
    {lam : GradField m n × Matrix (Fin p) (Fin q) ℝ}
    (hlam₁ : IsIsotropicDualFeasible τ lam.1) (hlam₂ : IsHuberDualFeasible c lam.2) :
    rlrpSaddleObj Φ b₀ μ uv lam ≤ rlrpObjective Φ b₀ τ μ c uv := by
  rw [rlrpSaddleObj_def, rlrpObjective_def]
  have h1 : gradInner (gradLin m n uv.1) lam.1 ≤ τ * tvIsotropic uv.1 := by
    simp only [gradInner_def, Matrix.frobenius_inner_def, RCLike.inner_apply,
      conj_trivial, tvIsotropic_def, isotropicNormField_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    set a₁ : ℝ := (gradLin m n uv.1).1 i j
    set a₂ : ℝ := (gradLin m n uv.1).2 i j
    set b₁ : ℝ := lam.1.1 i j
    set b₂ : ℝ := lam.1.2 i j
    have hcs : (b₁ * a₁ + b₂ * a₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    have hcs' : b₁ * a₁ + b₂ * a₂ ≤
        Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
      have hsq : (b₁ * a₁ + b₂ * a₂) ^ 2 ≤
          (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        exact hcs
      nlinarith [mul_nonneg (Real.sqrt_nonneg (a₁ ^ 2 + a₂ ^ 2))
        (Real.sqrt_nonneg (b₁ ^ 2 + b₂ ^ 2))]
    have hbound := mul_le_mul_of_nonneg_left (hlam₁ i j) (Real.sqrt_nonneg (a₁ ^ 2 + a₂ ^ 2))
    linarith
  have h2 : ⟪Φ (uv.1 + uv.2), lam.2⟫_ℝ - ((1 / 2) * ‖lam.2‖ ^ 2 + ⟪lam.2, b₀⟫_ℝ) ≤
      huberMatrix c (Φ (uv.1 + uv.2) - b₀) := by
    have hrew : ⟪Φ (uv.1 + uv.2), lam.2⟫_ℝ - ⟪lam.2, b₀⟫_ℝ =
        ⟪lam.2, Φ (uv.1 + uv.2) - b₀⟫_ℝ := by
      rw [real_inner_comm lam.2 (Φ (uv.1 + uv.2)), inner_sub_right]
    rw [sub_add_eq_sub_sub, sub_right_comm, hrew, huberMatrix_def]
    simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial,
      ← real_inner_self_eq_norm_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hconj := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun x : ℝ ↦ (huberFn c x : EReal)) ((Φ (uv.1 + uv.2) - b₀) i j) (lam.2 i j)
    rw [fenchelConjugate_huberFn hc, huberConj_of_abs_le (hlam₂ i j)] at hconj
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hconj
    linarith
  linarith

/-- Any primal-dual saddle point of `\eqref{c-p_problem}` yields a global minimizer of the RLRP
objective `\eqref{RLRP}` (`\label{sec:GPhi}`, lines 476–517). -/
theorem isMinOn_rlrpObjective_of_isSaddlePoint {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) {τ μ c : ℝ} (hτ : 0 ≤ τ) (hc : 0 < c)
    {uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ}
    {lam : GradField m n × Matrix (Fin p) (Fin q) ℝ}
    (hsaddle : IsRLRPSaddlePoint Φ b₀ τ μ c uv lam) :
    IsMinOn (rlrpObjective Φ b₀ τ μ c) Set.univ uv := by
  obtain ⟨hlam₁, hlam₂, hmax, hmin⟩ := hsaddle
  have htight : rlrpObjective Φ b₀ τ μ c uv ≤ rlrpSaddleObj Φ b₀ μ uv lam := by
    let g := gradLin m n uv.1
    let lam₁' : GradField m n :=
      (fun i j ↦ if h : Real.sqrt (g.1 i j ^ 2 + g.2 i j ^ 2) = 0 then 0
          else τ * g.1 i j / Real.sqrt (g.1 i j ^ 2 + g.2 i j ^ 2),
       fun i j ↦ if h : Real.sqrt (g.1 i j ^ 2 + g.2 i j ^ 2) = 0 then 0
          else τ * g.2 i j / Real.sqrt (g.1 i j ^ 2 + g.2 i j ^ 2))
    let w := Φ (uv.1 + uv.2) - b₀
    let lam₂' : Matrix (Fin p) (Fin q) ℝ := fun i j ↦ clipScalar c (w i j)
    have hfeas₁ : IsIsotropicDualFeasible τ lam₁' := fun i j ↦ by
      dsimp [lam₁']
      split_ifs with h0
      · simpa using hτ
      · set s := Real.sqrt (g.1 i j ^ 2 + g.2 i j ^ 2)
        have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        have hsq_s : g.1 i j ^ 2 + g.2 i j ^ 2 = s ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        have hfrac : (τ * g.1 i j / s) ^ 2 + (τ * g.2 i j / s) ^ 2 = τ ^ 2 := by
          calc (τ * g.1 i j / s) ^ 2 + (τ * g.2 i j / s) ^ 2
              = τ ^ 2 * (g.1 i j ^ 2 + g.2 i j ^ 2) / s ^ 2 := by ring
            _ = τ ^ 2 * s ^ 2 / s ^ 2 := by rw [hsq_s]
            _ = τ ^ 2 := by field_simp [hs_pos.ne']
        rw [hfrac, Real.sqrt_sq hτ]
    have hfeas₂ : IsHuberDualFeasible c lam₂' := fun i j ↦ abs_clipScalar_le hc.le _
    have heq_obj : rlrpSaddleObj Φ b₀ μ uv (lam₁', lam₂') = rlrpObjective Φ b₀ τ μ c uv := by
      rw [rlrpSaddleObj_def, rlrpObjective_def]
      have h1 : gradInner (gradLin m n uv.1) lam₁' = τ * tvIsotropic uv.1 := by
        simp only [gradInner_def, Matrix.frobenius_inner_def, RCLike.inner_apply,
          conj_trivial, tvIsotropic_def, isotropicNormField_def, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [lam₁', g]
        split_ifs with h0
        · rw [h0, mul_zero]; ring
        · set s := Real.sqrt ((gradLin m n uv.1).1 i j ^ 2 + (gradLin m n uv.1).2 i j ^ 2)
          have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          have hsq_s : (gradLin m n uv.1).1 i j ^ 2 + (gradLin m n uv.1).2 i j ^ 2 =
              s ^ 2 := (Real.sq_sqrt (by positivity)).symm
          calc (τ * (gradLin m n uv.1).1 i j / s) * (gradLin m n uv.1).1 i j +
                (τ * (gradLin m n uv.1).2 i j / s) * (gradLin m n uv.1).2 i j
              = τ * ((gradLin m n uv.1).1 i j ^ 2 + (gradLin m n uv.1).2 i j ^ 2) / s := by ring
            _ = τ * s ^ 2 / s := by rw [hsq_s]
            _ = τ * s := by field_simp [hs_pos.ne']
      have h2 : ⟪Φ (uv.1 + uv.2), lam₂'⟫_ℝ - ((1 / 2) * ‖lam₂'‖ ^ 2 + ⟪lam₂', b₀⟫_ℝ) =
          huberMatrix c (Φ (uv.1 + uv.2) - b₀) := by
        have hrew : ⟪Φ (uv.1 + uv.2), lam₂'⟫_ℝ - ⟪lam₂', b₀⟫_ℝ = ⟪lam₂', w⟫_ℝ := by
          dsimp [w]
          rw [real_inner_comm lam₂' (Φ (uv.1 + uv.2)), inner_sub_right]
        rw [sub_add_eq_sub_sub, sub_right_comm, hrew, huberMatrix_def]
        simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial,
          ← real_inner_self_eq_norm_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [lam₂', w]
        set x := Φ (uv.1 + uv.2) i j - b₀ i j
        by_cases hx : |x| ≤ c
        · rw [clipScalar_eq_self_of_abs_le hx, huberFn_of_abs_le hc.ne' hx]
          ring
        · have hgt : c < |x| := lt_of_not_ge hx
          rw [huberFn_of_lt_abs hgt]
          rcases lt_or_ge x 0 with hx0 | hx0
          · have hlt_neg : x < -c := by linarith [abs_of_neg hx0]
            rw [clipScalar_eq_of_lt_neg hc.le hlt_neg, abs_of_neg hx0]
            ring
          · have hgt_pos : c < x := by linarith [abs_of_nonneg hx0]
            rw [clipScalar_eq_of_lt hc.le hgt_pos, abs_of_nonneg hx0]
            ring
      linarith [h1, h2]
    linarith [hmax (lam₁', lam₂') hfeas₁ hfeas₂]
  refine isMinOn_univ_iff.mpr fun uv' ↦ ?_
  calc rlrpObjective Φ b₀ τ μ c uv
      ≤ rlrpSaddleObj Φ b₀ μ uv lam := htight
    _ ≤ rlrpSaddleObj Φ b₀ μ uv' lam := hmin uv'
    _ ≤ rlrpObjective Φ b₀ τ μ c uv' := rlrpSaddleObj_le_rlrpObjective Φ b₀ hc uv' hlam₁ hlam₂

end SaddlePointReformulation

/-! ### 3. PDHG $u$-Update, Isotropic vs. Anisotropic TV Updates, and Errata Witnesses -/

section PDHGAndTVSubproblems

/-- Optimality characterization of the PDHG $u$-update (`\eqref{primal_update-1}`, line 547):
for $\eta > 0$ and any adjoint pair $(\Phi, \Phi^\top)$, $u$ minimizes
$w \mapsto \langle \nabla w, \lambda_1 \rangle + \langle \Phi w, \lambda_2 \rangle +
\frac{1}{2\eta}\|w - u_0\|_F^2$ if and only if
$u = u_0 - \eta(\nabla^\top \lambda_1 + \Phi^\top \lambda_2)$. -/
theorem isMin_uPDHGSubproblem_iff {m n p q : ℕ}
    {Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ}
    {ΦAdj : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hΦ : ∀ u z, ⟪Φ u, z⟫_ℝ = ⟪u, ΦAdj z⟫_ℝ)
    {η : ℝ} (hη : 0 < η) (u₀ u : Matrix (Fin m) (Fin n) ℝ)
    (lam₁ : GradField m n) (lam₂ : Matrix (Fin p) (Fin q) ℝ) :
    (∀ w : Matrix (Fin m) (Fin n) ℝ,
      gradInner (gradLin m n u) lam₁ + ⟪Φ u, lam₂⟫_ℝ + (1 / (2 * η)) * ‖u - u₀‖ ^ 2 ≤
        gradInner (gradLin m n w) lam₁ + ⟪Φ w, lam₂⟫_ℝ + (1 / (2 * η)) * ‖w - u₀‖ ^ 2) ↔
      u = u₀ - η • (gradAdjLin m n lam₁ + ΦAdj lam₂) := by
  let g : Matrix (Fin m) (Fin n) ℝ := gradAdjLin m n lam₁ + ΦAdj lam₂
  let uStar : Matrix (Fin m) (Fin n) ℝ := u₀ - η • g
  have hlin : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      gradInner (gradLin m n w) lam₁ + ⟪Φ w, lam₂⟫_ℝ = ⟪g, w⟫_ℝ := fun w ↦ by
    rw [inner_gradLin_eq_inner_gradAdjLin, hΦ w lam₂, real_inner_comm (gradAdjLin m n lam₁) w,
      real_inner_comm (ΦAdj lam₂) w, ← inner_add_left]
  have hsmul_sq : ‖η • g‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_smul_left, conj_trivial,
      real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    ring
  have hsmul_inner : ∀ x : Matrix (Fin m) (Fin n) ℝ, ⟪x, η • g⟫_ℝ = η * ⟪x, g⟫_ℝ := fun x ↦ by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
  have hquad : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      ⟪g, w⟫_ℝ + (1 / (2 * η)) * ‖w - u₀‖ ^ 2 =
        (1 / (2 * η)) * ‖w - uStar‖ ^ 2 + (⟪g, u₀⟫_ℝ - (η / 2) * ‖g‖ ^ 2) := fun w ↦ by
    have heq : w - u₀ = (w - uStar) - η • g := by dsimp [uStar]; abel
    rw [heq, norm_sub_sq_real, hsmul_inner, hsmul_sq]
    have hgw : ⟪g, w⟫_ℝ = ⟪g, w - uStar⟫_ℝ + ⟪g, u₀⟫_ℝ - η * ‖g‖ ^ 2 := by
      have hw : w = (w - uStar) + u₀ - η • g := by dsimp [uStar]; abel
      conv_lhs => rw [hw]
      rw [inner_sub_right, inner_add_right, hsmul_inner, real_inner_self_eq_norm_sq]
    have hcomm : ⟪w - uStar, g⟫_ℝ = ⟪g, w - uStar⟫_ℝ := real_inner_comm _ _
    rw [hgw, hcomm]
    field_simp [hη.ne']
    ring
  simp_rw [hlin, hquad]
  have hcoeff : (0 : ℝ) < 1 / (2 * η) := by positivity
  constructor
  · intro hmin
    have hle := hmin uStar
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hle
    have hle' : (1 / (2 * η)) * ‖u - uStar‖ ^ 2 ≤ 0 := by linarith
    have hsq0 : ‖u - uStar‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle' hcoeff) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro rfl w
    have hnn : 0 ≤ (1 / (2 * η)) * ‖w - uStar‖ ^ 2 := by positivity
    simp only [uStar, g, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add]
    linarith

/-- Pixelwise 2D vector soft-thresholding (group shrinkage) operator solving the isotropic
$\ell_{2,1}$ proximal subproblem (`\eqref{y_update}` with `\label{sec_pre}` line 168):
$\mathrm{shrink}_2((x_1, x_2), \theta) =
\max\left(1 - \frac{\theta}{\sqrt{x_1^2 + x_2^2}},\, 0\right)(x_1, x_2)$. -/
noncomputable def vectorSoftThreshold2D (θ x₁ x₂ : ℝ) : ℝ × ℝ :=
  let n := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  if n ≤ θ then (0, 0) else ((1 - θ / n) * x₁, (1 - θ / n) * x₂)

theorem vectorSoftThreshold2D_def (θ x₁ x₂ : ℝ) :
    vectorSoftThreshold2D θ x₁ x₂ =
      let n := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
      if n ≤ θ then (0, 0) else ((1 - θ / n) * x₁, (1 - θ / n) * x₂) := rfl

private lemma vectorSoftThreshold2D_gap {θ : ℝ} (hθ : 0 ≤ θ) (x₁ x₂ z₁ z₂ : ℝ) :
    let v := vectorSoftThreshold2D θ x₁ x₂
    θ * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) + ((v.1 - x₁) ^ 2 + (v.2 - x₂) ^ 2) / 2 +
        ((z₁ - v.1) ^ 2 + (z₂ - v.2) ^ 2) / 2 ≤
      θ * Real.sqrt (z₁ ^ 2 + z₂ ^ 2) + ((z₁ - x₁) ^ 2 + (z₂ - x₂) ^ 2) / 2 := by
  dsimp only
  set n := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  set m := Real.sqrt (z₁ ^ 2 + z₂ ^ 2)
  have hcs : x₁ * z₁ + x₂ * z₂ ≤ n * m := by
    have h1 : (x₁ * z₁ + x₂ * z₂) ^ 2 ≤ (x₁ ^ 2 + x₂ ^ 2) * (z₁ ^ 2 + z₂ ^ 2) := by
      nlinarith [sq_nonneg (x₁ * z₂ - x₂ * z₁)]
    have h2 : (x₁ * z₁ + x₂ * z₂) ^ 2 ≤ (n * m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      exact h1
    nlinarith [mul_nonneg (Real.sqrt_nonneg (x₁ ^ 2 + x₂ ^ 2)) (Real.sqrt_nonneg (z₁ ^ 2 + z₂ ^ 2))]
  by_cases hn : n ≤ θ
  · have hv : vectorSoftThreshold2D θ x₁ x₂ = (0, 0) := by simp [vectorSoftThreshold2D_def, n, hn]
    rw [hv]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero,
      mul_zero, zero_sub, neg_sq, sub_zero, zero_add]
    have hnm : n * m ≤ θ * m := mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)
    linarith
  · have hlt : θ < n := lt_of_not_ge hn
    have hv : vectorSoftThreshold2D θ x₁ x₂ = ((1 - θ / n) * x₁, (1 - θ / n) * x₂) := by
      simp [vectorSoftThreshold2D_def, n, hn]
    rw [hv]
    have hn_pos : 0 < n := lt_of_le_of_lt hθ hlt
    have hn_sq : x₁ ^ 2 + x₂ ^ 2 = n ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hcoeff_nn : 0 ≤ 1 - θ / n := sub_nonneg.mpr ((div_le_one hn_pos).mpr hlt.le)
    have hv_norm : Real.sqrt (((1 - θ / n) * x₁) ^ 2 + ((1 - θ / n) * x₂) ^ 2) = n - θ := by
      have hsq : ((1 - θ / n) * x₁) ^ 2 + ((1 - θ / n) * x₂) ^ 2 =
          ((1 - θ / n) * n) ^ 2 := by
        calc ((1 - θ / n) * x₁) ^ 2 + ((1 - θ / n) * x₂) ^ 2
            = (1 - θ / n) ^ 2 * (x₁ ^ 2 + x₂ ^ 2) := by ring
          _ = (1 - θ / n) ^ 2 * n ^ 2 := by rw [hn_sq]
          _ = ((1 - θ / n) * n) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_nonneg hcoeff_nn hn_pos.le)]
      field_simp [hn_pos.ne']
    rw [hv_norm]
    have hdiff : θ * m + ((z₁ - x₁) ^ 2 + (z₂ - x₂) ^ 2) / 2 -
        (θ * (n - θ) +
          (((1 - θ / n) * x₁ - x₁) ^ 2 + ((1 - θ / n) * x₂ - x₂) ^ 2) / 2 +
          ((z₁ - (1 - θ / n) * x₁) ^ 2 + (z₂ - (1 - θ / n) * x₂) ^ 2) / 2) =
        (θ / n) * (n * m - (x₁ * z₁ + x₂ * z₂)) := by
      calc θ * m + ((z₁ - x₁) ^ 2 + (z₂ - x₂) ^ 2) / 2 -
            (θ * (n - θ) +
              (((1 - θ / n) * x₁ - x₁) ^ 2 + ((1 - θ / n) * x₂ - x₂) ^ 2) / 2 +
              ((z₁ - (1 - θ / n) * x₁) ^ 2 + (z₂ - (1 - θ / n) * x₂) ^ 2) / 2)
          = θ * m - θ * (n - θ) - (θ / n) * (x₁ * z₁ + x₂ * z₂) +
              ((θ / n) - (θ / n) ^ 2) * (x₁ ^ 2 + x₂ ^ 2) := by ring
        _ = θ * m - θ * (n - θ) - (θ / n) * (x₁ * z₁ + x₂ * z₂) +
              ((θ / n) - (θ / n) ^ 2) * n ^ 2 := by rw [hn_sq]
        _ = (θ / n) * (n * m - (x₁ * z₁ + x₂ * z₂)) := by
              field_simp [hn_pos.ne']
              ring
    have hnn : 0 ≤ (θ / n) * (n * m - (x₁ * z₁ + x₂ * z₂)) :=
      mul_nonneg (div_nonneg hθ hn_pos.le) (sub_nonneg.mpr hcs)
    linarith

/-- Exact optimality characterization for the isotropic TV $y$-subproblem (`\eqref{y_update}`
paired with isotropic TV from `\label{sec_pre}` line 168): for $\tau \ge 0$ and $r, \beta > 0$,
$y$ minimizes $\tau \||y|\|_1 + \frac{r\beta}{2}\|y + a_y\|^2$ if and only if
$(y_{1,ij}, y_{2,ij}) = \mathrm{vectorSoftThreshold2D}(\tau / (r\beta), -(a_y)_{1,ij},
-(a_y)_{2,ij})$. -/
theorem isMin_ySubproblem_isotropic_iff {m n : ℕ} {τ r β : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hβ : 0 < β) (a_y y : GradField m n) :
    (∀ w : GradField m n,
      τ * isotropicNormField y + (r * β / 2) * gradNormSq (y + a_y) ≤
        τ * isotropicNormField w + (r * β / 2) * gradNormSq (w + a_y)) ↔
      ∀ i j, (y.1 i j, y.2 i j) =
        vectorSoftThreshold2D (τ / (r * β)) (-a_y.1 i j) (-a_y.2 i j) := by
  have hrβ : 0 < r * β := mul_pos hr hβ
  set θ : ℝ := τ / (r * β)
  have hθ : 0 ≤ θ := div_nonneg hτ hrβ.le
  have hdecomp : ∀ w : GradField m n,
      τ * isotropicNormField w + (r * β / 2) * gradNormSq (w + a_y) =
        (r * β) * ∑ i : Fin m, ∑ j : Fin n,
          (θ * Real.sqrt (w.1 i j ^ 2 + w.2 i j ^ 2) +
            ((w.1 i j - (-a_y.1 i j)) ^ 2 + (w.2 i j - (-a_y.2 i j)) ^ 2) / 2) := by
    intro w
    simp only [isotropicNormField_def, gradNormSq_def, gradInner_def,
      Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial,
      Prod.fst_add, Prod.snd_add, Matrix.add_apply]
    have hL : τ * ∑ i : Fin m, ∑ j : Fin n, Real.sqrt (w.1 i j ^ 2 + w.2 i j ^ 2) +
        r * β / 2 * (∑ i : Fin m, ∑ j : Fin n, (w.1 i j + a_y.1 i j) * (w.1 i j + a_y.1 i j) +
          ∑ i : Fin m, ∑ j : Fin n, (w.2 i j + a_y.2 i j) * (w.2 i j + a_y.2 i j)) =
        ∑ i : Fin m, ∑ j : Fin n, (τ * Real.sqrt (w.1 i j ^ 2 + w.2 i j ^ 2) +
          (r * β / 2) * ((w.1 i j + a_y.1 i j) ^ 2 + (w.2 i j + a_y.2 i j) ^ 2)) := by
      simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq1 : w.1 i j - -a_y.1 i j = w.1 i j + a_y.1 i j := by ring
    have heq2 : w.2 i j - -a_y.2 i j = w.2 i j + a_y.2 i j := by ring
    rw [heq1, heq2]
    dsimp [θ]
    field_simp [hrβ.ne']
  simp_rw [hdecomp]
  let yStar : GradField m n :=
    (fun i j ↦ (vectorSoftThreshold2D θ (-a_y.1 i j) (-a_y.2 i j)).1,
     fun i j ↦ (vectorSoftThreshold2D θ (-a_y.1 i j) (-a_y.2 i j)).2)
  have hpt : ∀ (w : GradField m n) i j,
      (θ * Real.sqrt (yStar.1 i j ^ 2 + yStar.2 i j ^ 2) +
        ((yStar.1 i j - (-a_y.1 i j)) ^ 2 + (yStar.2 i j - (-a_y.2 i j)) ^ 2) / 2) +
        ((w.1 i j - yStar.1 i j) ^ 2 + (w.2 i j - yStar.2 i j) ^ 2) / 2 ≤
      θ * Real.sqrt (w.1 i j ^ 2 + w.2 i j ^ 2) +
        ((w.1 i j - (-a_y.1 i j)) ^ 2 + (w.2 i j - (-a_y.2 i j)) ^ 2) / 2 :=
    fun w i j ↦ vectorSoftThreshold2D_gap hθ (-a_y.1 i j) (-a_y.2 i j) (w.1 i j) (w.2 i j)
  constructor
  · intro hmin
    have h1 := le_of_mul_le_mul_left (hmin yStar) hrβ
    have hsum_gap : ∑ i : Fin m, ∑ j : Fin n,
        ((y.1 i j - yStar.1 i j) ^ 2 + (y.2 i j - yStar.2 i j) ^ 2) / 2 ≤ 0 := by
      have h2 : ∑ i : Fin m, ∑ j : Fin n,
            (θ * Real.sqrt (yStar.1 i j ^ 2 + yStar.2 i j ^ 2) +
              ((yStar.1 i j - -a_y.1 i j) ^ 2 + (yStar.2 i j - -a_y.2 i j) ^ 2) / 2) +
          ∑ i : Fin m, ∑ j : Fin n,
            ((y.1 i j - yStar.1 i j) ^ 2 + (y.2 i j - yStar.2 i j) ^ 2) / 2 ≤
          ∑ i : Fin m, ∑ j : Fin n,
            (θ * Real.sqrt (y.1 i j ^ 2 + y.2 i j ^ 2) +
              ((y.1 i j - -a_y.1 i j) ^ 2 + (y.2 i j - -a_y.2 i j) ^ 2) / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hpt y i j
      linarith
    have hzero : ∑ i : Fin m, ∑ j : Fin n,
        ((y.1 i j - yStar.1 i j) ^ 2 + (y.2 i j - yStar.2 i j) ^ 2) / 2 = 0 :=
      le_antisymm hsum_gap
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
      at hzero
    intro i j
    have hij := hzero i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at hij
    have hij' := hij j (Finset.mem_univ j)
    have h10 : y.1 i j = yStar.1 i j := by
      nlinarith [sq_nonneg (y.1 i j - yStar.1 i j), sq_nonneg (y.2 i j - yStar.2 i j)]
    have h20 : y.2 i j = yStar.2 i j := by
      nlinarith [sq_nonneg (y.1 i j - yStar.1 i j), sq_nonneg (y.2 i j - yStar.2 i j)]
    exact Prod.ext h10 h20
  · intro hy w
    refine mul_le_mul_of_nonneg_left ?_ hrβ.le
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hpair : y.1 i j = yStar.1 i j ∧ y.2 i j = yStar.2 i j := by
      have h := hy i j
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [hpair.1, hpair.2]
    have hnn : 0 ≤ ((w.1 i j - yStar.1 i j) ^ 2 + (w.2 i j - yStar.2 i j) ^ 2) / 2 := by
      positivity
    linarith [hpt w i j]

/-- Exact optimality characterization for the anisotropic $\ell_1$ TV $y$-subproblem
(`\eqref{y_update}`, lines 374–376): coordinatewise `Real.softThreshold` minimizes the
anisotropic TV proximal objective `τ * anisotropicNormField w + (r * β / 2) * gradNormSq (w + a_y)`.
-/
theorem isMin_ySubproblem_anisotropic_iff {m n : ℕ} {τ r β : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 < r) (hβ : 0 < β) (a_y y : GradField m n) :
    (∀ w : GradField m n,
      τ * anisotropicNormField y + (r * β / 2) * gradNormSq (y + a_y) ≤
        τ * anisotropicNormField w + (r * β / 2) * gradNormSq (w + a_y)) ↔
      (∀ i j, y.1 i j = Real.softThreshold (τ / (r * β)) (-a_y.1 i j)) ∧
      (∀ i j, y.2 i j = Real.softThreshold (τ / (r * β)) (-a_y.2 i j)) := by
  have hrβ : 0 < r * β := mul_pos hr hβ
  have hinv : 0 < 1 / (r * β) := one_div_pos.mpr hrβ
  have hsplit : ∀ w : GradField m n,
      τ * anisotropicNormField w + (r * β / 2) * gradNormSq (w + a_y) =
        (τ * ∑ p : Fin m × Fin n, |w.1 p.1 p.2| +
          ∑ p : Fin m × Fin n, (w.1 p.1 p.2 - (-a_y.1 p.1 p.2)) ^ 2 / (2 * (1 / (r * β)))) +
        (τ * ∑ p : Fin m × Fin n, |w.2 p.1 p.2| +
          ∑ p : Fin m × Fin n, (w.2 p.1 p.2 - (-a_y.2 p.1 p.2)) ^ 2 / (2 * (1 / (r * β)))) := by
    intro w
    rw [anisotropicNormField_def, gradNormSq_def, gradInner_def,
      Matrix.frobenius_inner_def, Matrix.frobenius_inner_def]
    simp only [RCLike.inner_apply, conj_trivial, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
    have hL : τ * ∑ i : Fin m, ∑ j : Fin n, (|w.1 i j| + |w.2 i j|) +
        r * β / 2 * (∑ i : Fin m, ∑ j : Fin n, (w.1 i j + a_y.1 i j) * (w.1 i j + a_y.1 i j) +
          ∑ i : Fin m, ∑ j : Fin n, (w.2 i j + a_y.2 i j) * (w.2 i j + a_y.2 i j)) =
        (∑ i : Fin m, ∑ j : Fin n, τ * |w.1 i j| +
          ∑ i : Fin m, ∑ j : Fin n, (w.1 i j - -a_y.1 i j) ^ 2 / (2 * (1 / (r * β)))) +
        (∑ i : Fin m, ∑ j : Fin n, τ * |w.2 i j| +
          ∑ i : Fin m, ∑ j : Fin n, (w.2 i j - -a_y.2 i j) ^ 2 / (2 * (1 / (r * β)))) := by
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      rw [add_add_add_comm]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) (congrArg₂ (· + ·) rfl ?_) <;>
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hs : ∀ x a : ℝ, x - -a = x + a := fun x a ↦ by ring
        rw [hs]; field_simp [hrβ.ne']
    rw [hL, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
  simp_rw [hsplit]
  have hp1 := isProxMin_softThreshold_iff (ι := Fin m × Fin n) hτ hinv
    (fun p ↦ -a_y.1 p.1 p.2) (fun p ↦ y.1 p.1 p.2)
  have hp2 := isProxMin_softThreshold_iff (ι := Fin m × Fin n) hτ hinv
    (fun p ↦ -a_y.2 p.1 p.2) (fun p ↦ y.2 p.1 p.2)
  have hth : (1 / (r * β)) * τ = τ / (r * β) := by ring
  rw [hth] at hp1 hp2
  constructor
  · intro hmin
    have hmin1 : ∀ z : Fin m × Fin n → ℝ,
        τ * ∑ p : Fin m × Fin n, |y.1 p.1 p.2| +
          ∑ p : Fin m × Fin n, (y.1 p.1 p.2 - -a_y.1 p.1 p.2) ^ 2 / (2 * (1 / (r * β))) ≤
        τ * ∑ p : Fin m × Fin n, |z p| +
          ∑ p : Fin m × Fin n, (z p - -a_y.1 p.1 p.2) ^ 2 / (2 * (1 / (r * β))) := fun z ↦ by
      have h := hmin (fun i j ↦ z (i, j), y.2)
      dsimp only at h
      linarith
    have hmin2 : ∀ z : Fin m × Fin n → ℝ,
        τ * ∑ p : Fin m × Fin n, |y.2 p.1 p.2| +
          ∑ p : Fin m × Fin n, (y.2 p.1 p.2 - -a_y.2 p.1 p.2) ^ 2 / (2 * (1 / (r * β))) ≤
        τ * ∑ p : Fin m × Fin n, |z p| +
          ∑ p : Fin m × Fin n, (z p - -a_y.2 p.1 p.2) ^ 2 / (2 * (1 / (r * β))) := fun z ↦ by
      have h := hmin (y.1, fun i j ↦ z (i, j))
      dsimp only at h
      linarith
    have eq1 := hp1.mp hmin1
    have eq2 := hp2.mp hmin2
    exact ⟨fun i j ↦ congrFun eq1 (i, j), fun i j ↦ congrFun eq2 (i, j)⟩
  · rintro ⟨hy1, hy2⟩ w
    have h1 := (hp1.mpr (funext fun p ↦ hy1 p.1 p.2)) (fun p ↦ w.1 p.1 p.2)
    have h2 := (hp2.mpr (funext fun p ↦ hy2 p.1 p.2)) (fun p ↦ w.2 p.1 p.2)
    linarith

/-- Errata counterexample for `\eqref{y_update}` (lines 374–376 of `RLRP_0329.tex`): for
isotropic TV (`\label{sec_pre}`, line 168), at $1 \times 1$, $\tau = r = \beta = 1$, and
$a_y = (-1, -1)$, the printed scalar shrinkage $\mathrm{shrink}(-a_y, 1) = (0, 0)$ yields objective
$1$, strictly above the isotropic minimizer $(1 - 1/\sqrt{2})(1, 1)$ achieving $\sqrt{2} - 1/2$. -/
theorem printed_yUpdate_not_isotropic_minimizer_witness :
    let a_y : GradField 1 1 := (Matrix.of fun _ _ ↦ (-1 : ℝ), Matrix.of fun _ _ ↦ (-1 : ℝ))
    let y_printed : GradField 1 1 :=
      (fun i j ↦ Real.softThreshold 1 (-a_y.1 i j),
       fun i j ↦ Real.softThreshold 1 (-a_y.2 i j))
    let y_iso : GradField 1 1 :=
      (fun i j ↦ (vectorSoftThreshold2D 1 (-a_y.1 i j) (-a_y.2 i j)).1,
       fun i j ↦ (vectorSoftThreshold2D 1 (-a_y.1 i j) (-a_y.2 i j)).2)
    y_printed = (0, 0) ∧
      1 * isotropicNormField y_iso + (1 * 1 / 2) * gradNormSq (y_iso + a_y) <
        1 * isotropicNormField y_printed + (1 * 1 / 2) * gradNormSq (y_printed + a_y) := by
  intro a_y y_printed y_iso
  have hp : y_printed = (0, 0) := by
    ext i j <;>
    · simp only [y_printed, a_y, Matrix.of_apply, neg_neg, Matrix.zero_apply]
      exact Real.softThreshold_of_abs_le (by norm_num)
  have hiso_eq : y_iso.1 0 0 = 1 - 1 / Real.sqrt 2 ∧ y_iso.2 0 0 = 1 - 1 / Real.sqrt 2 := by
    have h1 : -a_y.1 0 0 = 1 := by simp [a_y]
    have h2 : -a_y.2 0 0 = 1 := by simp [a_y]
    have hgt : ¬ Real.sqrt 2 ≤ 1 := by
      intro h
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) h
      rw [Real.sq_sqrt (by positivity)] at hsq
      norm_num at hsq
    have hsq2 : (1 : ℝ) ^ 2 + 1 ^ 2 = 2 := by norm_num
    constructor <;>
      simp only [y_iso, h1, h2, vectorSoftThreshold2D_def, hsq2, hgt, ↓reduceIte, mul_one]
  have hobj_p : 1 * isotropicNormField y_printed + (1 * 1 / 2) * gradNormSq (y_printed + a_y) =
      1 := by
    rw [hp]
    simp only [isotropicNormField_def, gradNormSq_def, gradInner_def, Matrix.frobenius_inner_def,
      RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Prod.fst_add, Prod.snd_add, Matrix.zero_apply,
      zero_add, a_y, Matrix.of_apply]
    norm_num
  have hobj_iso : 1 * isotropicNormField y_iso + (1 * 1 / 2) * gradNormSq (y_iso + a_y) =
      Real.sqrt 2 - 1 / 2 := by
    simp only [isotropicNormField_def, gradNormSq_def, gradInner_def, Matrix.frobenius_inner_def,
      RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Prod.fst_add, Prod.snd_add, Matrix.add_apply, hiso_eq.1, hiso_eq.2,
      a_y, Matrix.of_apply]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hrad : (1 - 1 / Real.sqrt 2) ^ 2 + (1 - 1 / Real.sqrt 2) ^ 2 =
        (Real.sqrt 2 - 1) ^ 2 := by
      field_simp [hs2_ne]
      nlinarith [hs2]
    have hnn : 0 ≤ Real.sqrt 2 - 1 := by
      have : 1 ≤ Real.sqrt 2 := by nlinarith [hs2, Real.sqrt_nonneg 2]
      linarith
    rw [hrad, Real.sqrt_sq hnn]
    field_simp [hs2_ne]
    nlinarith [hs2]
  refine ⟨hp, ?_⟩
  rw [hobj_p, hobj_iso]
  have hlt : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

/-- Dual-feasible set $\{\lambda_1 : \|\lambda_{1,1}\|_\infty \le \tau \text{ and }
\|\lambda_{1,2}\|_\infty \le \tau\}$ for the anisotropic $\ell_1$ TV norm. -/
def IsAnisotropicDualFeasible {m n : ℕ} (τ : ℝ) (lam₁ : GradField m n) : Prop :=
  (∀ i j, |lam₁.1 i j| ≤ τ) ∧ (∀ i j, |lam₁.2 i j| ≤ τ)

theorem isAnisotropicDualFeasible_def {m n : ℕ} (τ : ℝ) (lam₁ : GradField m n) :
    IsAnisotropicDualFeasible τ lam₁ ↔ (∀ i j, |lam₁.1 i j| ≤ τ) ∧ (∀ i j, |lam₁.2 i j| ≤ τ) :=
  Iff.rfl

/-- Pixelwise Euclidean projection onto the closed 2D $\ell_2$-ball of radius $\tau \ge 0$, solving
the isotropic TV dual update (`\eqref{dual_update-1}` paired with `\label{sec_pre}` line 168). -/
noncomputable def projBall2D (τ x₁ x₂ : ℝ) : ℝ × ℝ :=
  let n := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  if n ≤ τ then (x₁, x₂) else ((τ / n) * x₁, (τ / n) * x₂)

theorem projBall2D_def (τ x₁ x₂ : ℝ) :
    projBall2D τ x₁ x₂ =
      let n := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
      if n ≤ τ then (x₁, x₂) else ((τ / n) * x₁, (τ / n) * x₂) := rfl

private lemma projBall2D_norm_le {τ : ℝ} (hτ : 0 ≤ τ) (x₁ x₂ : ℝ) :
    let p := projBall2D τ x₁ x₂
    Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ τ := by
  dsimp only
  set n := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  by_cases hn : n ≤ τ
  · simp [projBall2D_def, n, hn]
  · have hlt : τ < n := lt_of_not_ge hn
    have hn_pos : 0 < n := lt_of_le_of_lt hτ hlt
    have hn_sq : x₁ ^ 2 + x₂ ^ 2 = n ^ 2 := (Real.sq_sqrt (by positivity)).symm
    simp only [projBall2D_def, n, hn, ↓reduceIte]
    have hsq : ((τ / n) * x₁) ^ 2 + ((τ / n) * x₂) ^ 2 = τ ^ 2 := by
      calc ((τ / n) * x₁) ^ 2 + ((τ / n) * x₂) ^ 2
          = (τ / n) ^ 2 * (x₁ ^ 2 + x₂ ^ 2) := by ring
        _ = (τ / n) ^ 2 * n ^ 2 := by rw [hn_sq]
        _ = τ ^ 2 := by field_simp [hn_pos.ne']
    rw [hsq, Real.sqrt_sq hτ]

private lemma projBall2D_sq_le {τ : ℝ} (hτ : 0 ≤ τ) (x₁ x₂ z₁ z₂ : ℝ)
    (hz : Real.sqrt (z₁ ^ 2 + z₂ ^ 2) ≤ τ) :
    let p := projBall2D τ x₁ x₂
    ((p.1 - x₁) ^ 2 + (p.2 - x₂) ^ 2) + ((z₁ - p.1) ^ 2 + (z₂ - p.2) ^ 2) ≤
      (z₁ - x₁) ^ 2 + (z₂ - x₂) ^ 2 := by
  dsimp only
  set n := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  set m := Real.sqrt (z₁ ^ 2 + z₂ ^ 2)
  by_cases hn : n ≤ τ
  · simp [projBall2D_def, n, hn]
  · have hlt : τ < n := lt_of_not_ge hn
    have hn_pos : 0 < n := lt_of_le_of_lt hτ hlt
    have hn_sq : x₁ ^ 2 + x₂ ^ 2 = n ^ 2 := (Real.sq_sqrt (by positivity)).symm
    simp only [projBall2D_def, n, hn, ↓reduceIte]
    have hcs : x₁ * z₁ + x₂ * z₂ ≤ n * m := by
      have h1 : (x₁ * z₁ + x₂ * z₂) ^ 2 ≤ (x₁ ^ 2 + x₂ ^ 2) * (z₁ ^ 2 + z₂ ^ 2) := by
        nlinarith [sq_nonneg (x₁ * z₂ - x₂ * z₁)]
      have h2 : (x₁ * z₁ + x₂ * z₂) ^ 2 ≤ (n * m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        exact h1
      nlinarith [mul_nonneg (Real.sqrt_nonneg (x₁ ^ 2 + x₂ ^ 2))
        (Real.sqrt_nonneg (z₁ ^ 2 + z₂ ^ 2))]
    have hnm : x₁ * z₁ + x₂ * z₂ ≤ n * τ :=
      hcs.trans (mul_le_mul_of_nonneg_left hz hn_pos.le)
    have hdiff : (z₁ - x₁) ^ 2 + (z₂ - x₂) ^ 2 -
        ((((τ / n) * x₁ - x₁) ^ 2 + ((τ / n) * x₂ - x₂) ^ 2) +
          ((z₁ - (τ / n) * x₁) ^ 2 + (z₂ - (τ / n) * x₂) ^ 2)) =
        2 * (1 - τ / n) * (n * τ - (x₁ * z₁ + x₂ * z₂)) := by
      calc (z₁ - x₁) ^ 2 + (z₂ - x₂) ^ 2 -
            ((((τ / n) * x₁ - x₁) ^ 2 + ((τ / n) * x₂ - x₂) ^ 2) +
              ((z₁ - (τ / n) * x₁) ^ 2 + (z₂ - (τ / n) * x₂) ^ 2))
          = 2 * (1 - τ / n) * ((τ / n) * (x₁ ^ 2 + x₂ ^ 2) - (x₁ * z₁ + x₂ * z₂)) := by ring
        _ = 2 * (1 - τ / n) * ((τ / n) * n ^ 2 - (x₁ * z₁ + x₂ * z₂)) := by rw [hn_sq]
        _ = 2 * (1 - τ / n) * (n * τ - (x₁ * z₁ + x₂ * z₂)) := by
              field_simp [hn_pos.ne']
    have hcoeff_nn : 0 ≤ 1 - τ / n := sub_nonneg.mpr ((div_le_one hn_pos).mpr hlt.le)
    have hnn : 0 ≤ 2 * (1 - τ / n) * (n * τ - (x₁ * z₁ + x₂ * z₂)) :=
      mul_nonneg (mul_nonneg (by positivity) hcoeff_nn) (sub_nonneg.mpr hnm)
    linarith

/-- Exact optimality characterization for the isotropic TV dual $\lambda_1$-subproblem
(`\eqref{dual_update-1}` paired with isotropic TV from `\label{sec_pre}` line 168): for
$\tau \ge 0$ and $\sigma > 0$, $\lambda_1$ minimizes $\frac{1}{2\sigma}\|\lambda_1 - w_1\|^2$
over `IsIsotropicDualFeasible τ` iff each pixel $(\lambda_{1,1,ij}, \lambda_{1,2,ij})$ equals
`projBall2D τ (w₁.1 i j) (w₁.2 i j)`. -/
theorem isMin_lambda1Subproblem_isotropic_iff {m n : ℕ} {τ σ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 < σ) (w₁ lam₁ : GradField m n) :
    (IsIsotropicDualFeasible τ lam₁ ∧
      ∀ lam : GradField m n, IsIsotropicDualFeasible τ lam →
        (1 / (2 * σ)) * gradNormSq (lam₁ - w₁) ≤ (1 / (2 * σ)) * gradNormSq (lam - w₁)) ↔
      ∀ i j, (lam₁.1 i j, lam₁.2 i j) = projBall2D τ (w₁.1 i j) (w₁.2 i j) := by
  have h2σ : 0 < 1 / (2 * σ) := by positivity
  have hnorm_eq : ∀ lam : GradField m n,
      gradNormSq (lam - w₁) =
        ∑ i : Fin m, ∑ j : Fin n, ((lam.1 i j - w₁.1 i j) ^ 2 + (lam.2 i j - w₁.2 i j) ^ 2) :=
    fun lam ↦ by
      simp only [gradNormSq_def, gradInner_def, Matrix.frobenius_inner_def,
        RCLike.inner_apply, conj_trivial, Prod.fst_sub, Prod.snd_sub, Matrix.sub_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  let lamStar : GradField m n :=
    (fun i j ↦ (projBall2D τ (w₁.1 i j) (w₁.2 i j)).1,
     fun i j ↦ (projBall2D τ (w₁.1 i j) (w₁.2 i j)).2)
  have hfeas_star : IsIsotropicDualFeasible τ lamStar := fun i j ↦
    projBall2D_norm_le hτ (w₁.1 i j) (w₁.2 i j)
  constructor
  · rintro ⟨hfeas, hmin⟩
    have h1 := le_of_mul_le_mul_left (hmin lamStar hfeas_star) h2σ
    rw [hnorm_eq, hnorm_eq] at h1
    have hpt : ∀ i j,
        ((lamStar.1 i j - w₁.1 i j) ^ 2 + (lamStar.2 i j - w₁.2 i j) ^ 2) +
          ((lam₁.1 i j - lamStar.1 i j) ^ 2 + (lam₁.2 i j - lamStar.2 i j) ^ 2) ≤
        (lam₁.1 i j - w₁.1 i j) ^ 2 + (lam₁.2 i j - w₁.2 i j) ^ 2 :=
      fun i j ↦ projBall2D_sq_le hτ (w₁.1 i j) (w₁.2 i j) (lam₁.1 i j) (lam₁.2 i j) (hfeas i j)
    have hsum : ∑ i : Fin m, ∑ j : Fin n,
        ((lam₁.1 i j - lamStar.1 i j) ^ 2 + (lam₁.2 i j - lamStar.2 i j) ^ 2) ≤ 0 := by
      have h2 : ∑ i : Fin m, ∑ j : Fin n,
            ((lamStar.1 i j - w₁.1 i j) ^ 2 + (lamStar.2 i j - w₁.2 i j) ^ 2) +
          ∑ i : Fin m, ∑ j : Fin n,
            ((lam₁.1 i j - lamStar.1 i j) ^ 2 + (lam₁.2 i j - lamStar.2 i j) ^ 2) ≤
          ∑ i : Fin m, ∑ j : Fin n,
            ((lam₁.1 i j - w₁.1 i j) ^ 2 + (lam₁.2 i j - w₁.2 i j) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hpt i j
      linarith
    have hzero : ∑ i : Fin m, ∑ j : Fin n,
        ((lam₁.1 i j - lamStar.1 i j) ^ 2 + (lam₁.2 i j - lamStar.2 i j) ^ 2) = 0 :=
      le_antisymm hsum (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity]
      at hzero
    intro i j
    have hij := hzero i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at hij
    have hij' := hij j (Finset.mem_univ j)
    have h10 : lam₁.1 i j = lamStar.1 i j := by
      nlinarith [sq_nonneg (lam₁.1 i j - lamStar.1 i j), sq_nonneg (lam₁.2 i j - lamStar.2 i j)]
    have h20 : lam₁.2 i j = lamStar.2 i j := by
      nlinarith [sq_nonneg (lam₁.1 i j - lamStar.1 i j), sq_nonneg (lam₁.2 i j - lamStar.2 i j)]
    exact Prod.ext h10 h20
  · intro hlam
    have heq : lam₁ = lamStar := by
      ext i j <;> [exact congrArg Prod.fst (hlam i j); exact congrArg Prod.snd (hlam i j)]
    subst heq
    refine ⟨hfeas_star, fun lam hfeas ↦ mul_le_mul_of_nonneg_left ?_ h2σ.le⟩
    rw [hnorm_eq, hnorm_eq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ (lam.1 i j - lamStar.1 i j) ^ 2 + (lam.2 i j - lamStar.2 i j) ^ 2 := by
      positivity
    linarith [projBall2D_sq_le hτ (w₁.1 i j) (w₁.2 i j) (lam.1 i j) (lam.2 i j) (hfeas i j)]

/-- Exact optimality characterization for the anisotropic $\ell_1$ TV dual $\lambda_1$-subproblem
(`\eqref{dual_update-1}`, lines 531–532): coordinatewise `clipScalar` minimizes
$\frac{1}{2\sigma}\|\lambda_1 - w_1\|^2$ over `IsAnisotropicDualFeasible τ`. -/
theorem isMin_lambda1Subproblem_anisotropic_iff {m n : ℕ} {τ σ : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 < σ) (w₁ lam₁ : GradField m n) :
    (IsAnisotropicDualFeasible τ lam₁ ∧
      ∀ lam : GradField m n, IsAnisotropicDualFeasible τ lam →
        (1 / (2 * σ)) * gradNormSq (lam₁ - w₁) ≤ (1 / (2 * σ)) * gradNormSq (lam - w₁)) ↔
      (∀ i j, lam₁.1 i j = clipScalar τ (w₁.1 i j)) ∧
      (∀ i j, lam₁.2 i j = clipScalar τ (w₁.2 i j)) := by
  have hsplit : ∀ lam : GradField m n,
      (1 / (2 * σ)) * gradNormSq (lam - w₁) =
        (∑ p : Fin m × Fin n, (lam.1 p.1 p.2 - w₁.1 p.1 p.2) ^ 2 / (2 * σ)) +
        (∑ p : Fin m × Fin n, (lam.2 p.1 p.2 - w₁.2 p.1 p.2) ^ 2 / (2 * σ)) := fun lam ↦ by
    simp only [gradNormSq_def, gradInner_def, Matrix.frobenius_inner_def,
      RCLike.inner_apply, conj_trivial, Prod.fst_sub, Prod.snd_sub, Matrix.sub_apply]
    rw [mul_add, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hσ.ne']
  simp_rw [hsplit]
  have hp1 := isProxMin_clipPi_iff (ι := Fin m × Fin n) hτ hσ
    (fun p ↦ w₁.1 p.1 p.2) (fun p ↦ lam₁.1 p.1 p.2)
  have hp2 := isProxMin_clipPi_iff (ι := Fin m × Fin n) hτ hσ
    (fun p ↦ w₁.2 p.1 p.2) (fun p ↦ lam₁.2 p.1 p.2)
  constructor
  · rintro ⟨⟨hf1, hf2⟩, hmin⟩
    have hm1 : (∀ p : Fin m × Fin n, |lam₁.1 p.1 p.2| ≤ τ) ∧
        ∀ z : Fin m × Fin n → ℝ, (∀ p : Fin m × Fin n, |z p| ≤ τ) →
          ∑ p : Fin m × Fin n, (lam₁.1 p.1 p.2 - w₁.1 p.1 p.2) ^ 2 / (2 * σ) ≤
            ∑ p : Fin m × Fin n, (z p - w₁.1 p.1 p.2) ^ 2 / (2 * σ) :=
      ⟨fun p ↦ hf1 p.1 p.2, fun z hz ↦ by
        have h := hmin (fun i j ↦ z (i, j), lam₁.2) ⟨fun i j ↦ hz (i, j), hf2⟩
        dsimp only at h
        linarith⟩
    have hm2 : (∀ p : Fin m × Fin n, |lam₁.2 p.1 p.2| ≤ τ) ∧
        ∀ z : Fin m × Fin n → ℝ, (∀ p : Fin m × Fin n, |z p| ≤ τ) →
          ∑ p : Fin m × Fin n, (lam₁.2 p.1 p.2 - w₁.2 p.1 p.2) ^ 2 / (2 * σ) ≤
            ∑ p : Fin m × Fin n, (z p - w₁.2 p.1 p.2) ^ 2 / (2 * σ) :=
      ⟨fun p ↦ hf2 p.1 p.2, fun z hz ↦ by
        have h := hmin (lam₁.1, fun i j ↦ z (i, j)) ⟨hf1, fun i j ↦ hz (i, j)⟩
        dsimp only at h
        linarith⟩
    have eq1 := hp1.mp hm1
    have eq2 := hp2.mp hm2
    exact ⟨fun i j ↦ congrFun eq1 (i, j), fun i j ↦ congrFun eq2 (i, j)⟩
  · rintro ⟨hl1, hl2⟩
    have hm1 := hp1.mpr (funext fun p ↦ hl1 p.1 p.2)
    have hm2 := hp2.mpr (funext fun p ↦ hl2 p.1 p.2)
    refine ⟨⟨fun i j ↦ hm1.1 (i, j), fun i j ↦ hm2.1 (i, j)⟩, fun lam ⟨h1, h2⟩ ↦ ?_⟩
    have l1 := hm1.2 (fun p ↦ lam.1 p.1 p.2) fun p ↦ h1 p.1 p.2
    have l2 := hm2.2 (fun p ↦ lam.2 p.1 p.2) fun p ↦ h2 p.1 p.2
    linarith

/-- Errata counterexample for `\eqref{dual_update-1}` (lines 531–532 of `RLRP_0329.tex`): for
isotropic TV (`\label{sec_pre}`, line 168), on a $2 \times 2$ image $u$ with $\nabla u(0,0) = (1,1)$
and $\lambda_1^0 = (0,0)$, $\tau = \sigma = 1$, the printed update $\mathrm{Clip}_1(\nabla u)$ is
anisotropically feasible but violates `IsIsotropicDualFeasible 1`. -/
theorem printed_dualUpdate1_not_isotropic_feasible_witness :
    let u : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
    let g := gradLin 2 2 u
    let lam₁ : GradField 2 2 :=
      (fun i j ↦ clipScalar 1 (g.1 i j), fun i j ↦ clipScalar 1 (g.2 i j))
    IsAnisotropicDualFeasible 1 lam₁ ∧ ¬ IsIsotropicDualFeasible 1 lam₁ := by
  intro u g lam₁
  refine ⟨⟨fun i j ↦ abs_clipScalar_le zero_le_one _,
    fun i j ↦ abs_clipScalar_le zero_le_one _⟩, fun hiso ↦ ?_⟩
  have hg1 : g.1 0 0 = 1 := by
    change gradX u 0 0 = 1
    rw [gradX_def]
    simp [u]
  have hg2 : g.2 0 0 = 1 := by
    change gradY u 0 0 = 1
    rw [gradY_def]
    simp [u]
  have h1 : lam₁.1 0 0 = 1 := by simp [lam₁, hg1, clipScalar_eq_self_of_abs_le]
  have h2 : lam₁.2 0 0 = 1 := by simp [lam₁, hg2, clipScalar_eq_self_of_abs_le]
  have h00 := hiso 0 0
  rw [h1, h2] at h00
  have hsq : Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2) = Real.sqrt 2 := by norm_num
  rw [hsq] at h00
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Errata counterexample for `\eqref{clip_op}` (lines 175–177 of `RLRP_0329.tex`): when
$\mathbb{B}_\tau^\infty = \{x : \max_i |x_i| < \tau\}$ is taken with strict inequality $< \tau$
at $\tau = 1$ and $a = 2$, no point in $\mathbb{B}_1^\infty$ attains the proximal infimum. -/
theorem openBall_prox_not_attained_witness :
    let B : Set (Fin 1 → ℝ) := {x | ∀ i, |x i| < 1}
    let a : Fin 1 → ℝ := fun _ ↦ 2
    ¬ ∃ x ∈ B, ∀ z ∈ B, (∑ i, (x i - a i) ^ 2 / 2) ≤ ∑ i, (z i - a i) ^ 2 / 2 := by
  intro B a ⟨x, hxB, hmin⟩
  have hx0 : |x 0| < 1 := hxB 0
  let z : Fin 1 → ℝ := fun _ ↦ (x 0 + 1) / 2
  have hzB : z ∈ B := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    dsimp [z]
    rw [abs_lt] at hx0 ⊢
    constructor <;> linarith
  have hle := hmin z hzB
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, a, z] at hle
  have hlt1 : x 0 < 1 := (abs_lt.mp hx0).2
  nlinarith [sq_nonneg (1 - x 0)]

end PDHGAndTVSubproblems

/-! ### 4. Frobenius Inner-Product `Module`/`SMul` Compatibility Bridges -/

section FrobeniusModuleBridge

/-- Scalar multiplication induced by `Matrix.frobeniusInnerProductSpace` agrees propositionally
with entrywise `Matrix.instSMul`. -/
theorem frob_smul_eq {m n : ℕ} (c : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    @HSMul.hSMul ℝ (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      (@instHSMul ℝ _ Matrix.frobeniusInnerProductSpace.toModule.toSMul) c x = c • x := by
  refine @ext_inner_right ℝ (Matrix (Fin m) (Fin n) ℝ) _
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace _ _ fun y ↦ ?_
  have h1 := @InnerProductSpace.smul_left ℝ (Matrix (Fin m) (Fin n) ℝ) _
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace x y c
  exact h1.trans (Matrix.frobenius_inner_smul_left c x y).symm

/-- `Module.Finite ℝ (Matrix (Fin m) (Fin n) ℝ)` for the `Module` instance carried by
`Matrix.frobeniusInnerProductSpace`. -/
theorem frob_module_finite (m n : ℕ) :
    @Module.Finite ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
      Matrix.frobeniusInnerProductSpace.toModule := by
  let f : @LinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      Matrix.addCommMonoid Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.module Matrix.frobeniusInnerProductSpace.toModule :=
    @LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ)
      (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
      Matrix.addCommMonoid Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.module Matrix.frobeniusInnerProductSpace.toModule
      ⟨id, fun _ _ ↦ rfl⟩ (fun c x ↦ (frob_smul_eq c x).symm)
  exact @Module.Finite.of_surjective ℝ (Matrix (Fin m) (Fin n) ℝ) _
    Matrix.addCommMonoid Matrix.module ℝ (Matrix (Fin m) (Fin n) ℝ) _
    Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
    Matrix.frobeniusInnerProductSpace.toModule (RingHom.id ℝ)
    (@Module.Finite.matrix ℝ (Fin m) (Fin n) ℝ _ _ _ _ _ inferInstance inferInstance)
    f fun x ↦ ⟨x, rfl⟩

/-- Transport `ConvexOn ℝ s f` across propositionally equal `SMul ℝ E` instances. -/
theorem convexOn_of_smul_eq {E : Type*} [AddCommMonoid E]
    (s₁ s₂ : SMul ℝ E) {D : Set E} {f : E → ℝ}
    (hsmul : ∀ (c : ℝ) (x : E),
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E s₁) c x =
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E s₂) c x)
    (hf : @ConvexOn ℝ E ℝ _ _ _ _ _ s₁ _ D f) :
    @ConvexOn ℝ E ℝ _ _ _ _ _ s₂ _ D f :=
  ⟨fun x hx y hy a b ha hb hab ↦ by
    have hc := hf.1 hx hy ha hb hab
    simpa only [← hsmul] using hc,
   fun x hx y hy a b ha hb hab ↦ by
    have h := hf.2 hx hy ha hb hab
    simpa only [← hsmul] using h⟩

end FrobeniusModuleBridge

end Papers.arxiv_2603_27579

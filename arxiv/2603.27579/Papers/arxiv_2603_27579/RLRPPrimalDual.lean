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

public import Papers.arxiv_2603_27579.PrimalDualHybridGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# RLRP (General $\Phi$) Specialization of PDHG and Joint Witness

Specializes the Chambolle–Pock primal–dual hybrid gradient method (`PrimalDualHybridGradient`) to
the general-$\Phi$ RLRP model (`\eqref{RLRP}`, `\eqref{dual_pro}`, `\eqref{c-p_problem}`) for
arbitrary linear degradation operators $\Phi : \mathbb{R}^{m \times n} \to \mathbb{R}^{p \times q}$,
connects PDHG trajectories to the closed-form updates
`\eqref{dual_update-1}`–`\eqref{middel_update-2}` of Algorithm `\ref{alg_II}`, proves global
convergence to a minimizer of `rlrpObjective` (`rlrp_pdhg_convergence_and_rate`), and exhibits a
concrete $2 \times 2$ non-identity ($\Phi \neq I$) joint-hypothesis witness
(`rlrp_pdhg_twoByTwo_joint_witness`) from Section 3.3 of Tang and He (`arXiv:2603.27579v1`).

## Main declarations

- **RLRP primal–dual spaces, $K$, and objectives (`\eqref{c-p_problem}`)**: `RLRPPrimalSpace`,
  `RLRPDualGradL2`, `RLRPDualSpace`, `rlrpPDHGK`, `rlrpPDHGK_adjoint_apply`,
  `norm_rlrpPDHGK_sq_le`, `rlrpPDHGD`, `rlrpPDHGG`, `rlrpPDHGFStar`.
- **Saddle-point & Algorithm 2 bridges**: `pdhgLag_rlrp_eq`, `isPDHGSaddlePoint_rlrp_iff`,
  `isMinOn_rlrpObjective_of_pdhgSaddlePoint`, `isPDHGTrajectory_rlrp_iff`.
- **Specialized Theorem 2, joint witness & counterexample**: `rlrp_pdhg_convergence_and_rate`,
  `rlrp_pdhg_twoByTwo_joint_witness`, `rlrp_pdhg_bar_x0_ne_x0_counterexample`.

## Source correspondence

Corresponds to `RLRP_0329.tex` (`arXiv:2603.27579v1`), Section 3.3:
- `\eqref{dual_pro}`–`\eqref{c-p_problem}`: `rlrpPDHGK`, `rlrpPDHGD`, `rlrpPDHGG`, `rlrpPDHGFStar`,
  `isPDHGSaddlePoint_rlrp_iff`, `isMinOn_rlrpObjective_of_pdhgSaddlePoint`.
- `\eqref{dual_update-1}`–`\eqref{middel_update-2}`, Algorithm `\ref{alg_II}`:
  `isPDHGTrajectory_rlrp_iff`.
- **Theorem 2** RLRP specialization: `rlrp_pdhg_convergence_and_rate`.

## Formalization Notes

- Without $\bar{\bm{x}}^0 = \bm{x}^0$ (left unconstrained in Algorithm `\ref{alg_II}` at line 565),
  **Theorem 2(b)**'s bound with $C = (1 - \eta\sigma\|K\|^2)^{-1}$ fails on an RLRP PDHG
  trajectory (`rlrp_pdhg_bar_x0_ne_x0_counterexample`).
-/

public section

namespace Papers.arxiv_2603_27579

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open Filter Topology

/-! ### 1. Primal–Dual Spaces, Operator $K$, Adjoint, and Norm Bound -/

section RLRPPDHGSetup

/-- $\ell_2$-normed primal product space for $(u, v) \in \mathbb{R}^{m \times n} \times
\mathbb{R}^{m \times n}$ in `\eqref{c-p_problem}` (lines 480–513). -/
abbrev RLRPPrimalSpace (m n : ℕ) :=
  WithLp 2 (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)

/-- $\ell_2$-normed product space for the dual gradient multiplier $\lambda_1 \in
\mathrm{GradField}(m, n)$. -/
abbrev RLRPDualGradL2 (m n : ℕ) :=
  WithLp 2 (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)

/-- $\ell_2$-normed dual product space for $\bm{\lambda} = (\lambda_1, \lambda_2) \in
\mathrm{GradField}(m, n) \times \mathbb{R}^{p \times q}$ in `\eqref{c-p_problem}`
(lines 480–513). -/
abbrev RLRPDualSpace (m n p q : ℕ) :=
  WithLp 2 (RLRPDualGradL2 m n × Matrix (Fin p) (Fin q) ℝ)

private lemma rprimal_ext {m n : ℕ} {x y : RLRPPrimalSpace m n}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma rdualGrad_ext {m n : ℕ} {x y : RLRPDualGradL2 m n}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma rdual_ext {m n p q : ℕ} {x y : RLRPDualSpace m n p q}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma rlrpPrimal_inner_eq {m n : ℕ} (x y : RLRPPrimalSpace m n) :
    ⟪x, y⟫_ℝ = ⟪x.ofLp.1, y.ofLp.1⟫_ℝ + ⟪x.ofLp.2, y.ofLp.2⟫_ℝ := rfl

private lemma rlrpDual_inner_eq {m n p q : ℕ} (x y : RLRPDualSpace m n p q) :
    ⟪x, y⟫_ℝ = gradInner x.ofLp.1.ofLp y.ofLp.1.ofLp + ⟪x.ofLp.2, y.ofLp.2⟫_ℝ := rfl

private lemma rlrpPrimal_norm_sq {m n : ℕ} (x : RLRPPrimalSpace m n) :
    ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, rlrpPrimal_inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private lemma rlrpDual_norm_sq {m n p q : ℕ} (y : RLRPDualSpace m n p q) :
    ‖y‖ ^ 2 = gradNormSq y.ofLp.1.ofLp + ‖y.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, rlrpDual_inner_eq, gradNormSq_def, real_inner_self_eq_norm_sq]

private lemma rlrpPrimal_smul_eq {m n : ℕ} (c : ℝ) (x : RLRPPrimalSpace m n) :
    @HSMul.hSMul ℝ (RLRPPrimalSpace m n) (RLRPPrimalSpace m n)
      (@instHSMul ℝ _
        (inferInstance : InnerProductSpace ℝ (RLRPPrimalSpace m n)).toModule.toSMul)
      c x = c • x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  have h1 := @InnerProductSpace.smul_left ℝ (RLRPPrimalSpace m n) _ _ _ x y c
  simp only [conj_trivial] at h1
  rw [h1, rlrpPrimal_inner_eq, rlrpPrimal_inner_eq]
  have hs1 : (c • x).ofLp.1 = c • x.ofLp.1 := rfl
  have hs2 : (c • x).ofLp.2 = c • x.ofLp.2 := rfl
  rw [hs1, hs2, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, conj_trivial]
  ring

private lemma rlrpDual_smul_eq {m n p q : ℕ} (c : ℝ) (y : RLRPDualSpace m n p q) :
    @HSMul.hSMul ℝ (RLRPDualSpace m n p q) (RLRPDualSpace m n p q)
      (@instHSMul ℝ _
        (inferInstance : InnerProductSpace ℝ (RLRPDualSpace m n p q)).toModule.toSMul)
      c y = c • y := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have h1 := @InnerProductSpace.smul_left ℝ (RLRPDualSpace m n p q) _ _ _ y z c
  simp only [conj_trivial] at h1
  rw [h1, rlrpDual_inner_eq, rlrpDual_inner_eq, gradInner_def, gradInner_def]
  have hs1 : (c • y).ofLp.1.ofLp.1 = c • y.ofLp.1.ofLp.1 := rfl
  have hs2 : (c • y).ofLp.1.ofLp.2 = c • y.ofLp.1.ofLp.2 := rfl
  have hs3 : (c • y).ofLp.2 = c • y.ofLp.2 := rfl
  rw [hs1, hs2, hs3]
  simp only [Matrix.frobenius_inner_smul_left, conj_trivial]
  ring

private lemma rlrpPrimal_module_finite (m n : ℕ) :
    @Module.Finite ℝ (RLRPPrimalSpace m n) _ _
      (inferInstance : InnerProductSpace ℝ (RLRPPrimalSpace m n)).toModule := by
  let S := Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ
  let instM : Module ℝ (RLRPPrimalSpace m n) :=
    (inferInstance : InnerProductSpace ℝ (RLRPPrimalSpace m n)).toModule
  let f : S →ₗ[ℝ] RLRPPrimalSpace m n :=
    @LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) S (RLRPPrimalSpace m n) _ _ _ instM
      ⟨fun u ↦ WithLp.toLp 2 u, fun _ _ ↦ rfl⟩
      (fun c u ↦ (rlrpPrimal_smul_eq c (WithLp.toLp 2 u)).symm)
  have hfinM : Module.Finite ℝ (Matrix (Fin m) (Fin n) ℝ) :=
    @Module.Finite.matrix ℝ (Fin m) (Fin n) ℝ _ _ _ _ _ inferInstance inferInstance
  have hfinS : Module.Finite ℝ S := inferInstance
  exact @Module.Finite.of_surjective ℝ S _ _ _ ℝ (RLRPPrimalSpace m n) _ _ instM
    (RingHom.id ℝ) hfinS f fun w ↦ ⟨w.ofLp, rfl⟩

private lemma rlrpDual_module_finite (m n p q : ℕ) :
    @Module.Finite ℝ (RLRPDualSpace m n p q) _ _
      (inferInstance : InnerProductSpace ℝ (RLRPDualSpace m n p q)).toModule := by
  let S := Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin p) (Fin q) ℝ
  let instM : Module ℝ (RLRPDualSpace m n p q) :=
    (inferInstance : InnerProductSpace ℝ (RLRPDualSpace m n p q)).toModule
  let f : S →ₗ[ℝ] RLRPDualSpace m n p q :=
    @LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) S (RLRPDualSpace m n p q) _ _ _ instM
      ⟨fun u ↦ WithLp.toLp 2 (WithLp.toLp 2 (u.1, u.2.1), u.2.2), fun _ _ ↦ rfl⟩
      (fun c u ↦ (rlrpDual_smul_eq c
        (WithLp.toLp 2 (WithLp.toLp 2 (u.1, u.2.1), u.2.2))).symm)
  have hfinM1 : Module.Finite ℝ (Matrix (Fin m) (Fin n) ℝ) :=
    @Module.Finite.matrix ℝ (Fin m) (Fin n) ℝ _ _ _ _ _ inferInstance inferInstance
  have hfinM2 : Module.Finite ℝ (Matrix (Fin p) (Fin q) ℝ) :=
    @Module.Finite.matrix ℝ (Fin p) (Fin q) ℝ _ _ _ _ _ inferInstance inferInstance
  have hfinS : Module.Finite ℝ S := inferInstance
  exact @Module.Finite.of_surjective ℝ S _ _ _ ℝ (RLRPDualSpace m n p q) _ _ instM
    (RingHom.id ℝ) hfinS f
    fun w ↦ ⟨(w.ofLp.1.ofLp.1, w.ofLp.1.ofLp.2, w.ofLp.2), rfl⟩

/-- Continuous linear map `E →L[ℝ] F` using the `TopologicalSpace`, `AddCommMonoid`, and
`Module ℝ` instances induced by `[NormedAddCommGroup]` and `[InnerProductSpace ℝ]`. -/
abbrev InnerContinuousLinearMap (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  E →L[ℝ] F

/-- Operator norm `‖K‖` of an `InnerContinuousLinearMap E F` under the `NormedSpace` instances
induced by `[InnerProductSpace ℝ E]` and `[InnerProductSpace ℝ F]`. -/
def innerOpNorm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : InnerContinuousLinearMap E F) : ℝ :=
  ‖K‖

private lemma innerOpNorm_nonneg {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : InnerContinuousLinearMap E F) : 0 ≤ innerOpNorm K :=
  norm_nonneg K

private lemma innerOpNorm_le_bound {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : InnerContinuousLinearMap E F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : E, ‖K x‖ ≤ C * ‖x‖) : innerOpNorm K ≤ C :=
  ContinuousLinearMap.opNorm_le_bound K hC h

private lemma gradInner_smul_left {m n : ℕ} (c : ℝ) (a b : GradField m n) :
    gradInner (c • a) b = c * gradInner a b := by
  rw [gradInner_def, gradInner_def]
  have h1 : (c • a).1 = c • a.1 := rfl
  have h2 : (c • a).2 = c • a.2 := rfl
  rw [h1, h2, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, conj_trivial]
  ring

private def mkInnerCLM {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (toFun : E → F)
    (map_add' : ∀ x y : E, toFun (x + y) = toFun x + toFun y)
    (map_smul' : ∀ (c : ℝ) (x : E), toFun (c • x) = c • toFun x) :
    InnerContinuousLinearMap E F :=
  LinearMap.toContinuousLinearMap
    { toFun := toFun, map_add' := map_add', map_smul' := map_smul' }

/-- The primal–dual linear operator
$K(u, v) = (\nabla u,\, \Phi(u + v)) = \begin{pmatrix} \nabla & O \\ \Phi & \Phi \end{pmatrix}
\binom{u}{v}$ from `\eqref{K_operator}` (lines 503–513). -/
def rlrpPDHGK {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ) :
    InnerContinuousLinearMap (RLRPPrimalSpace m n) (RLRPDualSpace m n p q) :=
  @mkInnerCLM (RLRPPrimalSpace m n) (RLRPDualSpace m n p q)
    inferInstance inferInstance (rlrpPrimal_module_finite m n) inferInstance inferInstance
    (fun x ↦ WithLp.toLp 2 (WithLp.toLp 2 (gradLin m n x.ofLp.1), Φ (x.ofLp.1 + x.ofLp.2)))
    (fun x y ↦ by
      have h12 : x.ofLp.1 + y.ofLp.1 + (x.ofLp.2 + y.ofLp.2) =
          x.ofLp.1 + x.ofLp.2 + (y.ofLp.1 + y.ofLp.2) := by abel
      refine rdual_ext (rdualGrad_ext ?_ ?_) ?_
      · exact congrArg Prod.fst (map_add (gradLin m n) x.ofLp.1 y.ofLp.1)
      · exact congrArg Prod.snd (map_add (gradLin m n) x.ofLp.1 y.ofLp.1)
      · change Φ ((x + y).ofLp.1 + (x + y).ofLp.2) =
          Φ (x.ofLp.1 + x.ofLp.2) + Φ (y.ofLp.1 + y.ofLp.2)
        have hx1 : (x + y).ofLp.1 = x.ofLp.1 + y.ofLp.1 := rfl
        have hx2 : (x + y).ofLp.2 = x.ofLp.2 + y.ofLp.2 := rfl
        rw [hx1, hx2, h12, map_add])
    (fun c x ↦ by
      refine ext_inner_right ℝ fun z ↦ ?_
      conv_rhs => rw [real_inner_smul_left]
      rw [rlrpPrimal_smul_eq c x, rlrpDual_inner_eq, rlrpDual_inner_eq]
      dsimp only
      have hs1 : (c • x).ofLp.1 = c • x.ofLp.1 := rfl
      have hs2 : (c • x).ofLp.2 = c • x.ofLp.2 := rfl
      rw [hs1, hs2, ← smul_add, map_smul, map_smul, gradInner_smul_left,
        inner_gradLin_eq_inner_gradAdjLin, Matrix.frobenius_inner_smul_left, conj_trivial]
      ring)

@[simp]
theorem rlrpPDHGK_apply {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (x : RLRPPrimalSpace m n) :
    rlrpPDHGK Φ x =
      WithLp.toLp 2 (WithLp.toLp 2 (gradLin m n x.ofLp.1), Φ (x.ofLp.1 + x.ofLp.2)) := by
  rfl

/-- Explicit Hilbert-space adjoint formula
$K^\top(\lambda_1, \lambda_2) = (\nabla^\top \lambda_1 + \Phi^\top \lambda_2,\,
\Phi^\top \lambda_2)$ for `\eqref{primal_update-1}` and `\eqref{primal_update-2}`
(lines 547–549). -/
theorem rlrpPDHGK_adjoint_apply {m n p q : ℕ}
    {Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ}
    {ΦAdj : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hΦ : ∀ u z, ⟪Φ u, z⟫_ℝ = ⟪u, ΦAdj z⟫_ℝ)
    (lam : RLRPDualSpace m n p q) :
    (rlrpPDHGK Φ).adjoint lam =
      WithLp.toLp 2 (gradAdjLin m n lam.ofLp.1.ofLp + ΦAdj lam.ofLp.2, ΦAdj lam.ofLp.2) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, rlrpPDHGK_apply, rlrpDual_inner_eq,
    rlrpPrimal_inner_eq]
  dsimp only
  rw [gradInner_symm, inner_gradLin_eq_inner_gradAdjLin,
    real_inner_comm (Φ (x.ofLp.1 + x.ofLp.2)) lam.ofLp.2,
    hΦ (x.ofLp.1 + x.ofLp.2) lam.ofLp.2,
    real_inner_comm (gradAdjLin m n lam.ofLp.1.ofLp) x.ofLp.1,
    real_inner_comm (ΦAdj lam.ofLp.2) (x.ofLp.1 + x.ofLp.2), inner_add_right,
    inner_add_left]
  ring

/-- Operator-norm bound `innerOpNorm (rlrpPDHGK Φ) ^ 2 ≤ 8 + 2 C_Φ²` whenever `‖Φ u‖ ≤ C_Φ ‖u‖`
(`\label{alg_II}`, line 565). -/
theorem norm_rlrpPDHGK_sq_le {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    {CΦ : ℝ} (hΦ : ∀ u : Matrix (Fin m) (Fin n) ℝ, ‖Φ u‖ ≤ CΦ * ‖u‖) :
    innerOpNorm (rlrpPDHGK Φ) ^ 2 ≤ 8 + 2 * CΦ ^ 2 := by
  have hbound : innerOpNorm (rlrpPDHGK Φ) ≤ Real.sqrt (8 + 2 * CΦ ^ 2) := by
    refine innerOpNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (by positivity), rlrpDual_norm_sq, rlrpPDHGK_apply,
      rlrpPrimal_norm_sq]
    dsimp only [WithLp.ofLp_toLp]
    have hg : gradNormSq (gradLin m n x.ofLp.1) ≤ 8 * ‖x.ofLp.1‖ ^ 2 :=
      gradNormSq_gradLin_le_eight x.ofLp.1
    have hphi : ‖Φ (x.ofLp.1 + x.ofLp.2)‖ ^ 2 ≤
        2 * CΦ ^ 2 * (‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2) := by
      have h1 : ‖Φ (x.ofLp.1 + x.ofLp.2)‖ ≤ CΦ * ‖x.ofLp.1 + x.ofLp.2‖ := hΦ _
      have h2 : ‖Φ (x.ofLp.1 + x.ofLp.2)‖ ^ 2 ≤ (CΦ * ‖x.ofLp.1 + x.ofLp.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : ‖x.ofLp.1 + x.ofLp.2‖ ^ 2 ≤ 2 * (‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2) := by
        have htri : ‖x.ofLp.1 + x.ofLp.2‖ ≤ ‖x.ofLp.1‖ + ‖x.ofLp.2‖ := norm_add_le _ _
        have hsq : ‖x.ofLp.1 + x.ofLp.2‖ ^ 2 ≤ (‖x.ofLp.1‖ + ‖x.ofLp.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖x.ofLp.1‖ - ‖x.ofLp.2‖)]
      calc ‖Φ (x.ofLp.1 + x.ofLp.2)‖ ^ 2
          ≤ CΦ ^ 2 * ‖x.ofLp.1 + x.ofLp.2‖ ^ 2 := by simpa [mul_pow] using h2
        _ ≤ CΦ ^ 2 * (2 * (‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = 2 * CΦ ^ 2 * (‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2) := by ring
    nlinarith [sq_nonneg ‖x.ofLp.2‖]
  have hsq := pow_le_pow_left₀ (innerOpNorm_nonneg _) hbound 2
  rwa [Real.sq_sqrt (by positivity)] at hsq

end RLRPPDHGSetup

/-! ### 2. RLRP Effective Dual Domain, Objectives, and Saddle-Point Bridges -/

section RLRPPDHGModel

/-- Effective dual domain $D = \{(\lambda_1, \lambda_2) : \||\lambda_1|\|_\infty \le \tau,\;
\|\lambda_2\|_\infty \le c\}$ for `F^*` in `\eqref{c-p_problem}` (lines 488–499). -/
def rlrpPDHGD {m n p q : ℕ} (τ c : ℝ) : Set (RLRPDualSpace m n p q) :=
  {lam | IsIsotropicDualFeasible τ lam.ofLp.1.ofLp ∧ IsHuberDualFeasible c lam.ofLp.2}

theorem rlrpPDHGD_def {m n p q : ℕ} (τ c : ℝ) (lam : RLRPDualSpace m n p q) :
    lam ∈ rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c ↔
      IsIsotropicDualFeasible τ lam.ofLp.1.ofLp ∧ IsHuberDualFeasible c lam.ofLp.2 := by
  rfl

theorem isClosed_rlrpPDHGD (m n p q : ℕ) (τ c : ℝ) :
    IsClosed (rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c) := by
  have heq : rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c =
      (⋂ i : Fin m, ⋂ j : Fin n,
        {lam : RLRPDualSpace m n p q |
          Real.sqrt (lam.ofLp.1.ofLp.1 i j ^ 2 + lam.ofLp.1.ofLp.2 i j ^ 2) ≤ τ}) ∩
      (⋂ i : Fin p, ⋂ j : Fin q,
        {lam : RLRPDualSpace m n p q | |lam.ofLp.2 i j| ≤ c}) := by
    ext lam
    simp [rlrpPDHGD_def, isIsotropicDualFeasible_def, isHuberDualFeasible_def]
  rw [heq]
  have hc_ofLp : Continuous (WithLp.ofLp : RLRPDualSpace m n p q → _) :=
    WithLp.prod_continuous_ofLp 2 _ _
  have hc_g : Continuous (fun lam : RLRPDualSpace m n p q ↦ lam.ofLp.1.ofLp) :=
    (WithLp.prod_continuous_ofLp 2 _ _).comp (continuous_fst.comp hc_ofLp)
  have hc_2 : Continuous (fun lam : RLRPDualSpace m n p q ↦ lam.ofLp.2) :=
    continuous_snd.comp hc_ofLp
  refine IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
  · have hc1 : Continuous (fun lam : RLRPDualSpace m n p q ↦
        Real.sqrt (lam.ofLp.1.ofLp.1 i j ^ 2 + lam.ofLp.1.ofLp.2 i j ^ 2)) :=
      (((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp hc_g))).pow 2 |>.add
        (((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_snd.comp hc_g))).pow 2)).sqrt
    exact isClosed_Iic.preimage hc1
  · have hc2 : Continuous (fun lam : RLRPDualSpace m n p q ↦ |lam.ofLp.2 i j|) :=
      continuous_abs.comp ((continuous_apply j).comp ((continuous_apply i).comp hc_2))
    exact isClosed_Iic.preimage hc2

theorem convex_rlrpPDHGD {m n p q : ℕ} (τ c : ℝ) :
    Convex ℝ (rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c) := by
  rintro x hx y hy a b ha hb hab
  rw [rlrpPDHGD_def, isIsotropicDualFeasible_def, isHuberDualFeasible_def] at hx hy ⊢
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hs : Real.sqrt ((a * x.ofLp.1.ofLp.1 i j + b * y.ofLp.1.ofLp.1 i j) ^ 2 +
        (a * x.ofLp.1.ofLp.2 i j + b * y.ofLp.1.ofLp.2 i j) ^ 2) ≤
        a * Real.sqrt (x.ofLp.1.ofLp.1 i j ^ 2 + x.ofLp.1.ofLp.2 i j ^ 2) +
        b * Real.sqrt (y.ofLp.1.ofLp.1 i j ^ 2 + y.ofLp.1.ofLp.2 i j ^ 2) := by
      have htri : Real.sqrt ((a * x.ofLp.1.ofLp.1 i j + b * y.ofLp.1.ofLp.1 i j) ^ 2 +
            (a * x.ofLp.1.ofLp.2 i j + b * y.ofLp.1.ofLp.2 i j) ^ 2) ≤
          Real.sqrt ((a * x.ofLp.1.ofLp.1 i j) ^ 2 + (a * x.ofLp.1.ofLp.2 i j) ^ 2) +
          Real.sqrt ((b * y.ofLp.1.ofLp.1 i j) ^ 2 + (b * y.ofLp.1.ofLp.2 i j) ^ 2) := by
        rw [Real.sqrt_le_left (by positivity)]
        set x1 := a * x.ofLp.1.ofLp.1 i j
        set x2 := a * x.ofLp.1.ofLp.2 i j
        set y1 := b * y.ofLp.1.ofLp.1 i j
        set y2 := b * y.ofLp.1.ofLp.2 i j
        have hcs : (x1 * y1 + x2 * y2) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) := by
          nlinarith [sq_nonneg (x1 * y2 - x2 * y1)]
        have hprod_sq : (x1 * y1 + x2 * y2) ^ 2 ≤
            (Real.sqrt (x1 ^ 2 + x2 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          exact hcs
        have hprod : x1 * y1 + x2 * y2 ≤
            Real.sqrt (x1 ^ 2 + x2 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2) := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg (x1 ^ 2 + x2 ^ 2))
            (Real.sqrt_nonneg (y1 ^ 2 + y2 ^ 2))]
        calc (x1 + y1) ^ 2 + (x2 + y2) ^ 2
            = (x1 ^ 2 + x2 ^ 2) + (y1 ^ 2 + y2 ^ 2) + 2 * (x1 * y1 + x2 * y2) := by ring
          _ ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2) ^ 2 + Real.sqrt (y1 ^ 2 + y2 ^ 2) ^ 2 +
                2 * (Real.sqrt (x1 ^ 2 + x2 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2)) := by
              rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith
          _ = (Real.sqrt (x1 ^ 2 + x2 ^ 2) + Real.sqrt (y1 ^ 2 + y2 ^ 2)) ^ 2 := by ring
      have ha_sq : Real.sqrt ((a * x.ofLp.1.ofLp.1 i j) ^ 2 + (a * x.ofLp.1.ofLp.2 i j) ^ 2) =
          a * Real.sqrt (x.ofLp.1.ofLp.1 i j ^ 2 + x.ofLp.1.ofLp.2 i j ^ 2) := by
        rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
      have hb_sq : Real.sqrt ((b * y.ofLp.1.ofLp.1 i j) ^ 2 + (b * y.ofLp.1.ofLp.2 i j) ^ 2) =
          b * Real.sqrt (y.ofLp.1.ofLp.1 i j ^ 2 + y.ofLp.1.ofLp.2 i j ^ 2) := by
        rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
      linarith
    have h1 : (a • x + b • y).ofLp.1.ofLp.1 i j =
        a * x.ofLp.1.ofLp.1 i j + b * y.ofLp.1.ofLp.1 i j := rfl
    have h2 : (a • x + b • y).ofLp.1.ofLp.2 i j =
        a * x.ofLp.1.ofLp.2 i j + b * y.ofLp.1.ofLp.2 i j := rfl
    rw [h1, h2]
    have hax := mul_le_mul_of_nonneg_left (hx.1 i j) ha
    have hby := mul_le_mul_of_nonneg_left (hy.1 i j) hb
    calc Real.sqrt _ ≤ a * τ + b * τ := by linarith
      _ = τ := by rw [← add_mul, hab, one_mul]
  · have h3 : (a • x + b • y).ofLp.2 i j = a * x.ofLp.2 i j + b * y.ofLp.2 i j := rfl
    rw [h3]
    calc |a * x.ofLp.2 i j + b * y.ofLp.2 i j|
        ≤ |a * x.ofLp.2 i j| + |b * y.ofLp.2 i j| := abs_add_le _ _
      _ = a * |x.ofLp.2 i j| + b * |y.ofLp.2 i j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 i j) ha)
            (mul_le_mul_of_nonneg_left (hy.2 i j) hb)
      _ = c := by rw [← add_mul, hab, one_mul]

/-- Primal objective $G(u, v) = \mu \|v\|_*$ in `\eqref{c-p_problem}` (line 496). -/
def rlrpPDHGG (m n : ℕ) (μ : ℝ) : RLRPPrimalSpace m n → ℝ :=
  fun x ↦ μ * Matrix.nuclearNorm x.ofLp.2

theorem rlrpPDHGG_def (m n : ℕ) (μ : ℝ) (x : RLRPPrimalSpace m n) :
    rlrpPDHGG m n μ x = μ * Matrix.nuclearNorm x.ofLp.2 := by
  rfl

theorem convexOn_rlrpPDHGG (m n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ (rlrpPDHGG m n μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [rlrpPDHGG_def, smul_eq_mul]
  have hs : (a • x + b • y).ofLp.2 = a • x.ofLp.2 + b • y.ofLp.2 := rfl
  rw [hs]
  have hn := (Matrix.convexOn_nuclearNorm (m := Fin m) (n := Fin n)).2
    (Set.mem_univ x.ofLp.2) (Set.mem_univ y.ofLp.2) ha hb hab
  simp only [smul_eq_mul] at hn
  nlinarith

theorem continuous_rlrpPDHGG (m n : ℕ) (μ : ℝ) :
    Continuous (rlrpPDHGG m n μ) := by
  have hc : Continuous (fun x : RLRPPrimalSpace m n ↦ Matrix.nuclearNorm x.ofLp.2) :=
    Matrix.continuous_nuclearNorm.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))
  have heq : rlrpPDHGG m n μ = fun x ↦ μ * Matrix.nuclearNorm x.ofLp.2 :=
    funext (rlrpPDHGG_def m n μ)
  rw [heq]
  exact continuous_const.mul hc

/-- Dual conjugate objective $F^*(\lambda_1, \lambda_2) = \frac{1}{2}\|\lambda_2\|_F^2 +
\langle \lambda_2, b_0 \rangle$ on the effective dual domain `rlrpPDHGD τ c` in
`\eqref{c-p_problem}` (lines 488–499). -/
def rlrpPDHGFStar {m n p q : ℕ} (b₀ : Matrix (Fin p) (Fin q) ℝ) :
    RLRPDualSpace m n p q → ℝ :=
  fun lam ↦ (1 / 2) * ‖lam.ofLp.2‖ ^ 2 + ⟪lam.ofLp.2, b₀⟫_ℝ

theorem rlrpPDHGFStar_def {m n p q : ℕ} (b₀ : Matrix (Fin p) (Fin q) ℝ)
    (lam : RLRPDualSpace m n p q) :
    rlrpPDHGFStar (m := m) (n := n) b₀ lam =
      (1 / 2) * ‖lam.ofLp.2‖ ^ 2 + ⟪lam.ofLp.2, b₀⟫_ℝ := by
  rfl

theorem convexOn_rlrpPDHGFStar {m n p q : ℕ} (b₀ : Matrix (Fin p) (Fin q) ℝ) (τ c : ℝ) :
    ConvexOn ℝ (rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c)
      (rlrpPDHGFStar b₀) := by
  refine ⟨convex_rlrpPDHGD τ c, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [rlrpPDHGFStar_def, smul_eq_mul]
  have hs : (a • x + b • y).ofLp.2 = a • x.ofLp.2 + b • y.ofLp.2 := rfl
  have h1 : ⟪a • x.ofLp.2, b₀⟫_ℝ = a * ⟪x.ofLp.2, b₀⟫_ℝ := by
    rw [Matrix.frobenius_inner_smul_left, conj_trivial]
  have h2 : ⟪b • y.ofLp.2, b₀⟫_ℝ = b * ⟪y.ofLp.2, b₀⟫_ℝ := by
    rw [Matrix.frobenius_inner_smul_left, conj_trivial]
  have hnorm_a : ‖a • x.ofLp.2‖ = a * ‖x.ofLp.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have hnorm_b : ‖b • y.ofLp.2‖ = b * ‖y.ofLp.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  have hinn : ⟪a • x.ofLp.2, b • y.ofLp.2⟫_ℝ = a * b * ⟪x.ofLp.2, y.ofLp.2⟫_ℝ := by
    rw [Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm,
      Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
    ring
  rw [hs, norm_add_sq_real, inner_add_left, h1, h2, hnorm_a, hnorm_b, hinn]
  have hdiff : (a * (1 / 2 * ‖x.ofLp.2‖ ^ 2 + ⟪x.ofLp.2, b₀⟫_ℝ) +
        b * (1 / 2 * ‖y.ofLp.2‖ ^ 2 + ⟪y.ofLp.2, b₀⟫_ℝ)) -
      (1 / 2 * ((a * ‖x.ofLp.2‖) ^ 2 + (b * ‖y.ofLp.2‖) ^ 2 +
        2 * (a * b * ⟪x.ofLp.2, y.ofLp.2⟫_ℝ)) +
        (a * ⟪x.ofLp.2, b₀⟫_ℝ + b * ⟪y.ofLp.2, b₀⟫_ℝ)) =
      (a * b / 2) * ‖x.ofLp.2 - y.ofLp.2‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have hab1 : a * (1 - a) = a * b := by
      have : 1 - a = b := by linarith
      rw [this]
    have hab2 : b * (1 - b) = a * b := by
      have : 1 - b = a := by linarith
      rw [this, mul_comm]
    calc (a * (1 / 2 * ‖x.ofLp.2‖ ^ 2 + ⟪x.ofLp.2, b₀⟫_ℝ) +
            b * (1 / 2 * ‖y.ofLp.2‖ ^ 2 + ⟪y.ofLp.2, b₀⟫_ℝ)) -
          (1 / 2 * ((a * ‖x.ofLp.2‖) ^ 2 + (b * ‖y.ofLp.2‖) ^ 2 +
            2 * (a * b * ⟪x.ofLp.2, y.ofLp.2⟫_ℝ)) +
            (a * ⟪x.ofLp.2, b₀⟫_ℝ + b * ⟪y.ofLp.2, b₀⟫_ℝ))
        = (a * (1 - a) / 2) * ‖x.ofLp.2‖ ^ 2 + (b * (1 - b) / 2) * ‖y.ofLp.2‖ ^ 2 -
            a * b * ⟪x.ofLp.2, y.ofLp.2⟫_ℝ := by ring
      _ = (a * b / 2) * (‖x.ofLp.2‖ ^ 2 - 2 * ⟪x.ofLp.2, y.ofLp.2⟫_ℝ + ‖y.ofLp.2‖ ^ 2) := by
            rw [hab1, hab2]; ring
  have hnn : 0 ≤ (a * b / 2) * ‖x.ofLp.2 - y.ofLp.2‖ ^ 2 := by positivity
  linarith

theorem continuous_rlrpPDHGFStar {m n p q : ℕ} (b₀ : Matrix (Fin p) (Fin q) ℝ) :
    Continuous (rlrpPDHGFStar (m := m) (n := n) b₀) := by
  have hc2 : Continuous (fun lam : RLRPDualSpace m n p q ↦ lam.ofLp.2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hnorm : Continuous (fun lam : RLRPDualSpace m n p q ↦ (1 / 2 : ℝ) * ‖lam.ofLp.2‖ ^ 2) :=
    continuous_const.mul ((hc2.norm).pow 2)
  have hinn : Continuous (fun lam : RLRPDualSpace m n p q ↦ ⟪lam.ofLp.2, b₀⟫_ℝ) :=
    hc2.inner continuous_const
  have heq : rlrpPDHGFStar (m := m) (n := n) b₀ =
      fun lam ↦ (1 / 2 : ℝ) * ‖lam.ofLp.2‖ ^ 2 + ⟪lam.ofLp.2, b₀⟫_ℝ :=
    funext (rlrpPDHGFStar_def b₀)
  rw [heq]
  exact hnorm.add hinn

/-- Identification of the abstract PDHG Lagrangian `pdhgLag` with `rlrpSaddleObj`
(`\eqref{c-p_problem}`). -/
theorem pdhgLag_rlrp_eq {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) (μ : ℝ)
    (x : RLRPPrimalSpace m n) (lam : RLRPDualSpace m n p q) :
    pdhgLag (rlrpPDHGK Φ) (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) x lam =
      rlrpSaddleObj Φ b₀ μ x.ofLp (lam.ofLp.1.ofLp, lam.ofLp.2) := by
  rw [pdhgLag_def, rlrpPDHGK_apply, rlrpDual_inner_eq, rlrpPDHGG_def, rlrpPDHGFStar_def,
    rlrpSaddleObj_def]

/-- Equivalence between `IsPDHGSaddlePoint` and `IsRLRPSaddlePoint` (`\eqref{c-p_problem}`). -/
theorem isPDHGSaddlePoint_rlrp_iff {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) (τ μ c : ℝ)
    (x : RLRPPrimalSpace m n) (lam : RLRPDualSpace m n p q) :
    IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
        (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) x lam ↔
      IsRLRPSaddlePoint Φ b₀ τ μ c x.ofLp (lam.ofLp.1.ofLp, lam.ofLp.2) := by
  rw [isPDHGSaddlePoint_def, isRLRPSaddlePoint_def, rlrpPDHGD_def]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, hmax, hmin⟩
    refine ⟨h1, h2, fun lam' h1' h2' ↦ ?_, fun uv' ↦ ?_⟩
    · let l' : RLRPDualSpace m n p q := WithLp.toLp 2 (WithLp.toLp 2 lam'.1, lam'.2)
      have hl' : l' ∈ rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c := ⟨h1', h2'⟩
      have h := hmax l' hl'
      simpa only [pdhgLag_rlrp_eq, l', WithLp.ofLp_toLp] using h
    · let x' : RLRPPrimalSpace m n := WithLp.toLp 2 uv'
      have h := hmin x' (Set.mem_univ x')
      simpa only [pdhgLag_rlrp_eq, x', WithLp.ofLp_toLp] using h
  · rintro ⟨h1, h2, hmax, hmin⟩
    refine ⟨Set.mem_univ _, ⟨h1, h2⟩, fun lam' hlam' ↦ ?_, fun x' _ ↦ ?_⟩
    · rw [rlrpPDHGD_def] at hlam'
      have h := hmax (lam'.ofLp.1.ofLp, lam'.ofLp.2) hlam'.1 hlam'.2
      simpa only [pdhgLag_rlrp_eq] using h
    · have h := hmin x'.ofLp
      simpa only [pdhgLag_rlrp_eq] using h

/-- Every PDHG saddle point yields a global minimizer of `rlrpObjective Φ b₀ τ μ c`. -/
theorem isMinOn_rlrpObjective_of_pdhgSaddlePoint {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) {τ μ c : ℝ} (hτ : 0 ≤ τ) (hc : 0 < c)
    {x : RLRPPrimalSpace m n} {lam : RLRPDualSpace m n p q}
    (hsad : IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
      (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) x lam) :
    IsMinOn (rlrpObjective Φ b₀ τ μ c) Set.univ x.ofLp :=
  isMinOn_rlrpObjective_of_isSaddlePoint Φ b₀ hτ hc
    ((isPDHGSaddlePoint_rlrp_iff Φ b₀ τ μ c x lam).mp hsad)

private lemma isPDHGTrajectory_rlrp_eq_std {m n p q : ℕ}
    (K : InnerContinuousLinearMap (RLRPPrimalSpace m n) (RLRPDualSpace m n p q))
    (C : Set (RLRPPrimalSpace m n)) (D : Set (RLRPDualSpace m n p q))
    (G : RLRPPrimalSpace m n → ℝ) (fStar : RLRPDualSpace m n p q → ℝ)
    (η σ : ℝ) (x xBar : ℕ → RLRPPrimalSpace m n) (lam : ℕ → RLRPDualSpace m n p q) :
    IsPDHGTrajectory K C D G fStar η σ x xBar lam ↔
      ∀ k : ℕ,
        lam (k + 1) ∈ D ∧
        (∀ lam' ∈ D,
          fStar (lam (k + 1)) +
              (1 / (2 * σ)) * ‖lam (k + 1) - (lam k + σ • K (xBar k))‖ ^ 2 ≤
            fStar lam' + (1 / (2 * σ)) * ‖lam' - (lam k + σ • K (xBar k))‖ ^ 2) ∧
        x (k + 1) ∈ C ∧
        (∀ x' ∈ C,
          G (x (k + 1)) +
              (1 / (2 * η)) * ‖x (k + 1) - (x k - η • K.adjoint (lam (k + 1)))‖ ^ 2 ≤
            G x' + (1 / (2 * η)) * ‖x' - (x k - η • K.adjoint (lam (k + 1)))‖ ^ 2) ∧
        xBar (k + 1) = (2 : ℝ) • x (k + 1) - x k := by
  rw [isPDHGTrajectory_def]
  refine forall_congr' fun k ↦ ?_
  conv_lhs =>
    rw [rlrpDual_smul_eq σ (K (xBar k)),
      rlrpPrimal_smul_eq η (K.adjoint (lam (k + 1))),
      rlrpPrimal_smul_eq (2 : ℝ) (x (k + 1))]

private lemma isMin_lambda2PDHG_iff {p q : ℕ} {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (b₀ w₂ lam₂ : Matrix (Fin p) (Fin q) ℝ) :
    (IsHuberDualFeasible c lam₂ ∧
      ∀ l₂ : Matrix (Fin p) (Fin q) ℝ, IsHuberDualFeasible c l₂ →
        (1 / 2) * ‖lam₂‖ ^ 2 + ⟪lam₂, b₀⟫_ℝ + (1 / (2 * σ)) * ‖lam₂ - w₂‖ ^ 2 ≤
          (1 / 2) * ‖l₂‖ ^ 2 + ⟪l₂, b₀⟫_ℝ + (1 / (2 * σ)) * ‖l₂ - w₂‖ ^ 2) ↔
      ∀ i j, lam₂ i j = proxHuberConjScalar σ c (w₂ i j - σ * b₀ i j) := by
  have hquad : ∀ x : Matrix (Fin p) (Fin q) ℝ,
      (1 / 2) * ‖x‖ ^ 2 + ⟪x, b₀⟫_ℝ + (1 / (2 * σ)) * ‖x - w₂‖ ^ 2 =
      (∑ i : Fin p, ∑ j : Fin q,
        (x i j ^ 2 / 2 + (x i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ))) +
        ∑ i : Fin p, ∑ j : Fin q, (w₂ i j * b₀ i j - σ * b₀ i j ^ 2 / 2) := by
    intro x
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def, Matrix.frobenius_inner_def,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, RCLike.inner_apply, conj_trivial]
    field_simp [hσ.ne']
    ring
  constructor
  · rintro ⟨hbound, hmin⟩ i₀ j₀
    refine (isProxMin_proxHuberConjScalar_iff hσ hc.le (w₂ i₀ j₀ - σ * b₀ i₀ j₀)
      (lam₂ i₀ j₀)).mp ⟨(isHuberDualFeasible_def c lam₂).mp hbound i₀ j₀, fun t ht ↦ ?_⟩
    let l₂ : Matrix (Fin p) (Fin q) ℝ :=
      fun i j ↦ if i = i₀ ∧ j = j₀ then t else lam₂ i j
    have hl₂ : IsHuberDualFeasible c l₂ := fun i j ↦ by
      dsimp [l₂]
      split_ifs
      · exact ht
      · exact (isHuberDualFeasible_def c lam₂).mp hbound i j
    have hle := hmin l₂ hl₂
    rw [hquad, hquad] at hle
    have hsum_le : ∑ i : Fin p, ∑ j : Fin q,
          (lam₂ i j ^ 2 / 2 + (lam₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) ≤
        ∑ i : Fin p, ∑ j : Fin q,
          (l₂ i j ^ 2 / 2 + (l₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) := by linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_le
    have hrest_i : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin q,
          (l₂ i j ^ 2 / 2 + (l₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) =
        ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin q,
          (lam₂ i j ^ 2 / 2 + (lam₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [l₂, Finset.ne_of_mem_erase hi]
    rw [hrest_i] at hsum_le
    have hrow0 : ∑ j : Fin q,
          (lam₂ i₀ j ^ 2 / 2 + (lam₂ i₀ j - (w₂ i₀ j - σ * b₀ i₀ j)) ^ 2 / (2 * σ)) ≤
        ∑ j : Fin q,
          (l₂ i₀ j ^ 2 / 2 + (l₂ i₀ j - (w₂ i₀ j - σ * b₀ i₀ j)) ^ 2 / (2 * σ)) := by linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hrow0
    have hrest_j : ∑ j ∈ Finset.univ.erase j₀,
          (l₂ i₀ j ^ 2 / 2 + (l₂ i₀ j - (w₂ i₀ j - σ * b₀ i₀ j)) ^ 2 / (2 * σ)) =
        ∑ j ∈ Finset.univ.erase j₀,
          (lam₂ i₀ j ^ 2 / 2 + (lam₂ i₀ j - (w₂ i₀ j - σ * b₀ i₀ j)) ^ 2 / (2 * σ)) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [l₂, Finset.ne_of_mem_erase hj]
    rw [hrest_j] at hrow0
    have hl00 : l₂ i₀ j₀ = t := by simp [l₂]
    rw [hl00] at hrow0
    linarith
  · intro hlam
    have hbound : IsHuberDualFeasible c lam₂ := fun i j ↦ by
      rw [hlam i j, proxHuberConjScalar_eq_clipScalar hσ hc.le]
      exact abs_clipScalar_le hc.le _
    refine ⟨hbound, fun l₂ hl₂ ↦ ?_⟩
    rw [hquad, hquad]
    have hsum_le : ∑ i : Fin p, ∑ j : Fin q,
          (lam₂ i j ^ 2 / 2 + (lam₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) ≤
        ∑ i : Fin p, ∑ j : Fin q,
          (l₂ i j ^ 2 / 2 + (l₂ i j - (w₂ i j - σ * b₀ i j)) ^ 2 / (2 * σ)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        ((isProxMin_proxHuberConjScalar_iff hσ hc.le (w₂ i j - σ * b₀ i j)
          (lam₂ i j)).mpr (hlam i j)).2 (l₂ i j) ((isHuberDualFeasible_def c l₂).mp hl₂ i j)
    linarith

private lemma rlrp_pdhg_dual_split {m n p q : ℕ}
    (b₀ : Matrix (Fin p) (Fin q) ℝ) {τ c σ : ℝ}
    (hτ : 0 ≤ τ) (hc : 0 < c) (hσ : 0 < σ)
    (w₁ : GradField m n) (w₂ : Matrix (Fin p) (Fin q) ℝ) (lamNext : RLRPDualSpace m n p q) :
    (lamNext ∈ rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c ∧
      ∀ lam' ∈ rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c,
        rlrpPDHGFStar b₀ lamNext +
            (1 / (2 * σ)) * ‖lamNext - WithLp.toLp 2 (WithLp.toLp 2 w₁, w₂)‖ ^ 2 ≤
          rlrpPDHGFStar b₀ lam' +
            (1 / (2 * σ)) * ‖lam' - WithLp.toLp 2 (WithLp.toLp 2 w₁, w₂)‖ ^ 2) ↔
      (∀ i j, (lamNext.ofLp.1.ofLp.1 i j, lamNext.ofLp.1.ofLp.2 i j) =
        projBall2D τ (w₁.1 i j) (w₁.2 i j)) ∧
      (∀ i j, lamNext.ofLp.2 i j = proxHuberConjScalar σ c (w₂ i j - σ * b₀ i j)) := by
  have hnorm_lam : ∀ z : RLRPDualSpace m n p q,
      ‖z - WithLp.toLp 2 (WithLp.toLp 2 w₁, w₂)‖ ^ 2 =
        gradNormSq (z.ofLp.1.ofLp - w₁) + ‖z.ofLp.2 - w₂‖ ^ 2 := fun z ↦ by
    rw [rlrpDual_norm_sq]
    rfl
  have hsplit :
      (lamNext ∈ rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c ∧
        ∀ lam' ∈ rlrpPDHGD (m := m) (n := n) (p := p) (q := q) τ c,
          rlrpPDHGFStar b₀ lamNext +
              (1 / (2 * σ)) * ‖lamNext - WithLp.toLp 2 (WithLp.toLp 2 w₁, w₂)‖ ^ 2 ≤
            rlrpPDHGFStar b₀ lam' +
              (1 / (2 * σ)) * ‖lam' - WithLp.toLp 2 (WithLp.toLp 2 w₁, w₂)‖ ^ 2) ↔
      (IsIsotropicDualFeasible τ lamNext.ofLp.1.ofLp ∧
        ∀ l₁ : GradField m n, IsIsotropicDualFeasible τ l₁ →
          (1 / (2 * σ)) * gradNormSq (lamNext.ofLp.1.ofLp - w₁) ≤
            (1 / (2 * σ)) * gradNormSq (l₁ - w₁)) ∧
      (IsHuberDualFeasible c lamNext.ofLp.2 ∧
        ∀ l₂ : Matrix (Fin p) (Fin q) ℝ, IsHuberDualFeasible c l₂ →
          (1 / 2) * ‖lamNext.ofLp.2‖ ^ 2 + ⟪lamNext.ofLp.2, b₀⟫_ℝ +
              (1 / (2 * σ)) * ‖lamNext.ofLp.2 - w₂‖ ^ 2 ≤
            (1 / 2) * ‖l₂‖ ^ 2 + ⟪l₂, b₀⟫_ℝ + (1 / (2 * σ)) * ‖l₂ - w₂‖ ^ 2) := by
    simp_rw [rlrpPDHGD_def, hnorm_lam, rlrpPDHGFStar_def]
    constructor
    · rintro ⟨⟨hf1, hf2⟩, hmin⟩
      refine ⟨⟨hf1, fun l₁ hl₁ ↦ ?_⟩, ⟨hf2, fun l₂ hl₂ ↦ ?_⟩⟩
      · have hz := hmin (WithLp.toLp 2 (WithLp.toLp 2 l₁, lamNext.ofLp.2)) ⟨hl₁, hf2⟩
        dsimp only [WithLp.ofLp_toLp] at hz
        linarith
      · have hz := hmin (WithLp.toLp 2 (lamNext.ofLp.1, l₂)) ⟨hf1, hl₂⟩
        dsimp only [WithLp.ofLp_toLp] at hz
        linarith
    · rintro ⟨⟨hf1, hm1⟩, ⟨hf2, hm2⟩⟩
      refine ⟨⟨hf1, hf2⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
      have h1 := hm1 z.ofLp.1.ofLp hz1
      have h2 := hm2 z.ofLp.2 hz2
      linarith
  exact hsplit.trans (and_congr
    (isMin_lambda1Subproblem_isotropic_iff hτ hσ w₁ lamNext.ofLp.1.ofLp)
    (isMin_lambda2PDHG_iff hσ hc b₀ w₂ lamNext.ofLp.2))

private lemma rlrp_pdhg_primal_split {m n : ℕ} {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (g₁ g₂ : Matrix (Fin m) (Fin n) ℝ) (xNext : RLRPPrimalSpace m n) :
    (xNext ∈ (Set.univ : Set (RLRPPrimalSpace m n)) ∧
      ∀ x' ∈ (Set.univ : Set (RLRPPrimalSpace m n)),
        rlrpPDHGG m n μ xNext +
            (1 / (2 * η)) * ‖xNext - WithLp.toLp 2 (g₁, g₂)‖ ^ 2 ≤
          rlrpPDHGG m n μ x' +
            (1 / (2 * η)) * ‖x' - WithLp.toLp 2 (g₁, g₂)‖ ^ 2) ↔
      xNext.ofLp.1 = g₁ ∧ xNext.ofLp.2 = Matrix.singularValueThreshold (η * μ) g₂ := by
  have hnorm_x : ∀ z : RLRPPrimalSpace m n,
      ‖z - WithLp.toLp 2 (g₁, g₂)‖ ^ 2 =
        ‖z.ofLp.1 - g₁‖ ^ 2 + ‖z.ofLp.2 - g₂‖ ^ 2 := fun z ↦ by
    rw [rlrpPrimal_norm_sq]
    rfl
  simp_rw [rlrpPDHGG_def, hnorm_x, Set.mem_univ, true_and, true_implies]
  have hv_iff := isMin_vSubproblem_iff_svt hμ (one_div_pos.mpr hη) g₂ xNext.ofLp.2
  have hcoeff : (1 / η) / 2 = 1 / (2 * η) := by ring
  have hdiv : μ / (1 / η) = η * μ := by field_simp [hη.ne']
  rw [hcoeff, hdiv] at hv_iff
  constructor
  · intro hmin
    have hu_eq : xNext.ofLp.1 = g₁ := by
      have h := hmin (WithLp.toLp 2 (g₁, xNext.ofLp.2))
      dsimp only [WithLp.ofLp_toLp] at h
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h
      rw [mul_add] at h
      have hsq : (1 / (2 * η)) * ‖xNext.ofLp.1 - g₁‖ ^ 2 ≤ 0 := by linarith
      have h2η : (0 : ℝ) < 1 / (2 * η) := by positivity
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hsq h2η) (sq_nonneg _))))
    have hv_eq : xNext.ofLp.2 = Matrix.singularValueThreshold (η * μ) g₂ := by
      refine hv_iff.mp fun w₂ ↦ ?_
      have h := hmin (WithLp.toLp 2 (xNext.ofLp.1, w₂))
      dsimp only [WithLp.ofLp_toLp] at h
      rw [mul_add, mul_add] at h
      linarith
    exact ⟨hu_eq, hv_eq⟩
  · rintro ⟨hu_eq, hv_eq⟩ z
    have hv := hv_iff.mpr hv_eq z.ofLp.2
    have hnn : 0 ≤ (1 / (2 * η)) * ‖z.ofLp.1 - g₁‖ ^ 2 := by positivity
    rw [hu_eq, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, mul_add]
    linarith

/-- Exact equivalence between the abstract PDHG trajectory `IsPDHGTrajectory` (`\eqref{c-p_iter}`)
and the explicit closed-form componentwise updates `\eqref{dual_update-1}` (with isotropic 2D ball
projection `projBall2D`), `\eqref{dual_update-2}`, `\eqref{primal_update-1}`,
`\eqref{primal_update-2}`, and `\eqref{middel_update-1}`–`\eqref{middel_update-2}` of Algorithm
`\ref{alg_II}`. -/
theorem isPDHGTrajectory_rlrp_iff {m n p q : ℕ}
    {Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ}
    {ΦAdj : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hΦ : ∀ u z, ⟪Φ u, z⟫_ℝ = ⟪u, ΦAdj z⟫_ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) {τ μ c η σ : ℝ}
    (hτ : 0 ≤ τ) (hμ : 0 < μ) (hc : 0 < c) (hη : 0 < η) (hσ : 0 < σ)
    (x xBar : ℕ → RLRPPrimalSpace m n) (lam : ℕ → RLRPDualSpace m n p q) :
    IsPDHGTrajectory (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
        (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) η σ x xBar lam ↔
      ∀ k : ℕ,
        (∀ i j,
          ((lam (k + 1)).ofLp.1.ofLp.1 i j, (lam (k + 1)).ofLp.1.ofLp.2 i j) =
            projBall2D τ
              ((lam k).ofLp.1.ofLp.1 i j + σ * (gradLin m n (xBar k).ofLp.1).1 i j)
              ((lam k).ofLp.1.ofLp.2 i j + σ * (gradLin m n (xBar k).ofLp.1).2 i j)) ∧
        (∀ i j, (lam (k + 1)).ofLp.2 i j =
          proxHuberConjScalar σ c
            ((lam k).ofLp.2 i j + σ * (Φ ((xBar k).ofLp.1 + (xBar k).ofLp.2)) i j -
              σ * b₀ i j)) ∧
        (x (k + 1)).ofLp.1 = (x k).ofLp.1 -
          η • (gradAdjLin m n (lam (k + 1)).ofLp.1.ofLp + ΦAdj (lam (k + 1)).ofLp.2) ∧
        (x (k + 1)).ofLp.2 = Matrix.singularValueThreshold (η * μ)
          ((x k).ofLp.2 - η • ΦAdj (lam (k + 1)).ofLp.2) ∧
        (xBar (k + 1)).ofLp.1 = (2 : ℝ) • (x (k + 1)).ofLp.1 - (x k).ofLp.1 ∧
        (xBar (k + 1)).ofLp.2 = (2 : ℝ) • (x (k + 1)).ofLp.2 - (x k).ofLp.2 := by
  rw [isPDHGTrajectory_rlrp_eq_std]
  refine forall_congr' fun k ↦ ?_
  set w₁ : GradField m n :=
    ((lam k).ofLp.1.ofLp.1 + σ • (gradLin m n (xBar k).ofLp.1).1,
     (lam k).ofLp.1.ofLp.2 + σ • (gradLin m n (xBar k).ofLp.1).2)
  set w₂ : Matrix (Fin p) (Fin q) ℝ :=
    (lam k).ofLp.2 + σ • Φ ((xBar k).ofLp.1 + (xBar k).ofLp.2)
  set g₁ : Matrix (Fin m) (Fin n) ℝ :=
    (x k).ofLp.1 - η • (gradAdjLin m n (lam (k + 1)).ofLp.1.ofLp + ΦAdj (lam (k + 1)).ofLp.2)
  set g₂ : Matrix (Fin m) (Fin n) ℝ :=
    (x k).ofLp.2 - η • ΦAdj (lam (k + 1)).ofLp.2
  have hw_eq : lam k + σ • rlrpPDHGK Φ (xBar k) =
      WithLp.toLp 2 (WithLp.toLp 2 w₁, w₂) := by
    refine rdual_ext (rdualGrad_ext ?_ ?_) ?_ <;> rfl
  have hadj_eq : x k - η • (rlrpPDHGK Φ).adjoint (lam (k + 1)) =
      WithLp.toLp 2 (g₁, g₂) := by
    rw [rlrpPDHGK_adjoint_apply hΦ]
    refine rprimal_ext ?_ ?_ <;> rfl
  have hextr :
      xBar (k + 1) = (2 : ℝ) • x (k + 1) - x k ↔
        (xBar (k + 1)).ofLp.1 = (2 : ℝ) • (x (k + 1)).ofLp.1 - (x k).ofLp.1 ∧
        (xBar (k + 1)).ofLp.2 = (2 : ℝ) • (x (k + 1)).ofLp.2 - (x k).ofLp.2 :=
    ⟨fun h ↦ ⟨congrArg (fun z : RLRPPrimalSpace m n ↦ z.ofLp.1) h,
        congrArg (fun z : RLRPPrimalSpace m n ↦ z.ofLp.2) h⟩,
     fun ⟨h1, h2⟩ ↦ rprimal_ext h1 h2⟩
  conv_lhs => rw [hw_eq, hadj_eq]
  have hdual := rlrp_pdhg_dual_split b₀ hτ hc hσ w₁ w₂ (lam (k + 1))
  have hprimal := rlrp_pdhg_primal_split hμ hη g₁ g₂ (x (k + 1))
  constructor
  · rintro ⟨hd1, hd2, hp1, hp2, hex⟩
    have ⟨hl1, hl2⟩ := hdual.mp ⟨hd1, hd2⟩
    have ⟨hu, hv⟩ := hprimal.mp ⟨hp1, hp2⟩
    have ⟨he1, he2⟩ := hextr.mp hex
    exact ⟨hl1, hl2, hu, hv, he1, he2⟩
  · rintro ⟨hl1, hl2, hu, hv, he1, he2⟩
    have ⟨hd1, hd2⟩ := hdual.mpr ⟨hl1, hl2⟩
    have ⟨hp1, hp2⟩ := hprimal.mpr ⟨hu, hv⟩
    exact ⟨hd1, hd2, hp1, hp2, hextr.mpr ⟨he1, he2⟩⟩

end RLRPPDHGModel

/-! ### 3. Specialized Theorem 2 for General-$\Phi$ RLRP and Joint $2 \times 2$ Witness -/

section RLRPTheorem2

private theorem theorem_2_pdhg_innerOpNorm {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
    {K : InnerContinuousLinearMap X Y} {C : Set X} {D : Set Y}
    (hC_closed : IsClosed C) (hD_closed : IsClosed D)
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hG_lsc : LowerSemicontinuousOn G C)
    (hfStar_conv : ConvexOn ℝ D fStar) (hfStar_lsc : LowerSemicontinuousOn fStar D)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * innerOpNorm K ^ 2 < 1)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {xHat : X} {lamHat : Y} (hsad : IsPDHGSaddlePoint K C D G fStar xHat lamHat) :
    (∃ xStar : X, ∃ lamStar : Y,
      IsPDHGSaddlePoint K C D G fStar xStar lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar)) ∧
    (∀ k : ℕ, ‖lam k - lamHat‖ ^ 2 / (2 * σ) + ‖x k - xHat‖ ^ 2 / (2 * η) ≤
      (1 - η * σ * innerOpNorm K ^ 2)⁻¹ *
        (‖lam 0 - lamHat‖ ^ 2 / (2 * σ) + ‖x 0 - xHat‖ ^ 2 / (2 * η))) ∧
    ((∀ {B₁ : Set X} {B₂ : Set Y},
        Bornology.IsBounded B₁ → Bornology.IsBounded B₂ →
        (B₁ ∩ C).Nonempty → (B₂ ∩ D).Nonempty → ∀ {N : ℕ}, 0 < N →
        pdhgGap K C D G fStar B₁ B₂ (pdhgAvg x N) (pdhgAvg lam N) ≤
          pdhgDiamBound η σ (x 0) (lam 0) B₁ B₂ / N) ∧
      (∀ {xInf : X} {lamInf : Y},
        MapClusterPt (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) atTop
          (fun N ↦ (toWeakSpace ℝ X (pdhgAvg x N), toWeakSpace ℝ Y (pdhgAvg lam N))) →
        IsPDHGSaddlePoint K C D G fStar xInf lamInf)) :=
  theorem_2_pdhg hC_closed hD_closed hG_conv hG_lsc hfStar_conv hfStar_lsc
    hη hσ hstep hxBar0 htraj hsad

private lemma pdhgAvg_of_smul_eq {E : Type*} [AddCommGroup E]
    (m₁ m₂ : Module ℝ E)
    (hsmul : ∀ (c : ℝ) (x : E),
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E m₁.toSMul) c x =
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E m₂.toSMul) c x)
    (z : ℕ → E) (N : ℕ) :
    @pdhgAvg E _ m₁ z N = @pdhgAvg E _ m₂ z N := by
  simp only [pdhgAvg_def]
  exact hsmul _ _

private def dualMapOfSmulEq {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (m₁ m₂ : Module ℝ E)
    (hsmul : ∀ (c : ℝ) (x : E),
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E m₁.toSMul) c x =
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E m₂.toSMul) c x)
    (ℓ : @StrongDual ℝ _ _ E _ _ m₂) : @StrongDual ℝ _ _ E _ _ m₁ :=
  @ContinuousLinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) E _ _ ℝ _ _ m₁ _
    (@LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) E ℝ _ _ m₁ _
      ⟨fun x ↦ ℓ x, ℓ.map_add'⟩
      fun c x ↦ by
        change ℓ (@HSMul.hSMul ℝ E E (@instHSMul ℝ E m₁.toSMul) c x) = c • ℓ x
        rw [hsmul c x]
        exact ℓ.map_smul' c x)
    ℓ.cont

private lemma dualMapOfSmulEq_apply {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (m₁ m₂ : Module ℝ E)
    (hsmul : ∀ (c : ℝ) (x : E),
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E m₁.toSMul) c x =
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E m₂.toSMul) c x)
    (ℓ : @StrongDual ℝ _ _ E _ _ m₂) (x : E) :
    dualMapOfSmulEq m₁ m₂ hsmul ℓ x = ℓ x := rfl

private lemma continuous_weakSpace_eval {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] (ℓ : StrongDual ℝ E) :
    Continuous (fun w : WeakSpace ℝ E ↦ ℓ ((toWeakSpace ℝ E).symm w)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ E).flip ℓ

private lemma continuous_toWeakSpace_of_eval {α E : Type*}
    [TopologicalSpace α] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {g : α → WeakSpace ℝ E}
    (h : ∀ ℓ : StrongDual ℝ E, Continuous (fun a ↦ ℓ ((toWeakSpace ℝ E).symm (g a)))) :
    Continuous g :=
  WeakBilin.continuous_of_continuous_eval _ h

private lemma continuous_toWeakSpace_of_smul_eq {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (m₁ m₂ : Module ℝ E)
    (hsmul : ∀ (c : ℝ) (x : E),
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E m₁.toSMul) c x =
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E m₂.toSMul) c x) :
    Continuous (fun w : @WeakSpace ℝ E _ _ _ _ _ m₁ _ ↦
      @toWeakSpace ℝ E _ _ _ _ _ m₂ _ ((@toWeakSpace ℝ E _ _ _ _ _ m₁ _).symm w)) :=
  @continuous_toWeakSpace_of_eval (@WeakSpace ℝ E _ _ _ _ _ m₁ _) E _ _ m₂ _ _ fun ℓ ↦ by
    simpa only [LinearEquiv.symm_apply_apply, dualMapOfSmulEq_apply] using
      @continuous_weakSpace_eval E _ _ m₁ (dualMapOfSmulEq m₁ m₂ hsmul ℓ)

private lemma mapClusterPt_weakSpace_prod_of_smul_eq
    {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [AddCommGroup Y] [TopologicalSpace Y]
    (mX₁ mX₂ : Module ℝ X) (mY₁ mY₂ : Module ℝ Y)
    (hX : ∀ (c : ℝ) (x : X),
      @HSMul.hSMul ℝ X X (@instHSMul ℝ X mX₁.toSMul) c x =
      @HSMul.hSMul ℝ X X (@instHSMul ℝ X mX₂.toSMul) c x)
    (hY : ∀ (c : ℝ) (y : Y),
      @HSMul.hSMul ℝ Y Y (@instHSMul ℝ Y mY₁.toSMul) c y =
      @HSMul.hSMul ℝ Y Y (@instHSMul ℝ Y mY₂.toSMul) c y)
    {xInf : X} {lamInf : Y} {ux : ℕ → X} {ulam : ℕ → Y}
    (hclus : MapClusterPt
      (@toWeakSpace ℝ X _ _ _ _ _ mX₁ _ xInf, @toWeakSpace ℝ Y _ _ _ _ _ mY₁ _ lamInf)
      atTop
      (fun N ↦
        (@toWeakSpace ℝ X _ _ _ _ _ mX₁ _ (ux N),
         @toWeakSpace ℝ Y _ _ _ _ _ mY₁ _ (ulam N)))) :
    MapClusterPt
      (@toWeakSpace ℝ X _ _ _ _ _ mX₂ _ xInf, @toWeakSpace ℝ Y _ _ _ _ _ mY₂ _ lamInf)
      atTop
      (fun N ↦
        (@toWeakSpace ℝ X _ _ _ _ _ mX₂ _ (ux N),
         @toWeakSpace ℝ Y _ _ _ _ _ mY₂ _ (ulam N))) := by
  let ψ : (@WeakSpace ℝ X _ _ _ _ _ mX₁ _ × @WeakSpace ℝ Y _ _ _ _ _ mY₁ _) →
      (@WeakSpace ℝ X _ _ _ _ _ mX₂ _ × @WeakSpace ℝ Y _ _ _ _ _ mY₂ _) :=
    Prod.map
      (fun w ↦ @toWeakSpace ℝ X _ _ _ _ _ mX₂ _ ((@toWeakSpace ℝ X _ _ _ _ _ mX₁ _).symm w))
      (fun w ↦ @toWeakSpace ℝ Y _ _ _ _ _ mY₂ _ ((@toWeakSpace ℝ Y _ _ _ _ _ mY₁ _).symm w))
  have hψ_cont : Continuous ψ :=
    (continuous_toWeakSpace_of_smul_eq mX₁ mX₂ hX).prodMap
      (continuous_toWeakSpace_of_smul_eq mY₁ mY₂ hY)
  rw [mapClusterPt_iff_frequently] at hclus ⊢
  intro s hs
  have hpt : ψ (@toWeakSpace ℝ X _ _ _ _ _ mX₁ _ xInf,
      @toWeakSpace ℝ Y _ _ _ _ _ mY₁ _ lamInf) =
      (@toWeakSpace ℝ X _ _ _ _ _ mX₂ _ xInf,
       @toWeakSpace ℝ Y _ _ _ _ _ mY₂ _ lamInf) := by
    simp only [ψ, Prod.map_apply, LinearEquiv.symm_apply_apply]
  rw [← hpt] at hs
  have hpre := hclus (ψ ⁻¹' s) (hψ_cont.continuousAt.preimage_mem_nhds hs)
  simpa only [Set.mem_preimage, ψ, Prod.map_apply, LinearEquiv.symm_apply_apply] using hpre

/-- Direct specialization of **Theorem 2** (`\label{theorem_2}`, lines 578–601) to the
general-$\Phi$ RLRP model `\eqref{RLRP}` (`\eqref{c-p_problem}`, Algorithm `\ref{alg_II}`),
showing that the primal limit `(uStar, vStar) = xStar.ofLp` is a global minimizer of
`rlrpObjective Φ b₀ τ μ c`. -/
theorem rlrp_pdhg_convergence_and_rate {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) {τ μ c η σ : ℝ}
    (hτ : 0 ≤ τ) (hμ : 0 ≤ μ) (hc : 0 < c)
    (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * innerOpNorm (rlrpPDHGK Φ) ^ 2 < 1)
    {x xBar : ℕ → RLRPPrimalSpace m n} {lam : ℕ → RLRPDualSpace m n p q}
    (hxBar0 : xBar 0 = x 0)
    (htraj : IsPDHGTrajectory (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
      (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) η σ x xBar lam)
    {xHat : RLRPPrimalSpace m n} {lamHat : RLRPDualSpace m n p q}
    (hsad : IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
      (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) xHat lamHat) :
    (∃ xStar : RLRPPrimalSpace m n, ∃ lamStar : RLRPDualSpace m n p q,
      IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
        (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) xStar lamStar ∧
      IsMinOn (rlrpObjective Φ b₀ τ μ c) Set.univ xStar.ofLp ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar)) ∧
    (∀ k : ℕ, ‖lam k - lamHat‖ ^ 2 / (2 * σ) + ‖x k - xHat‖ ^ 2 / (2 * η) ≤
      (1 - η * σ * innerOpNorm (rlrpPDHGK Φ) ^ 2)⁻¹ *
        (‖lam 0 - lamHat‖ ^ 2 / (2 * σ) + ‖x 0 - xHat‖ ^ 2 / (2 * η))) ∧
    ((∀ {B₁ : Set (RLRPPrimalSpace m n)} {B₂ : Set (RLRPDualSpace m n p q)},
        Bornology.IsBounded B₁ → Bornology.IsBounded B₂ →
        (B₁ ∩ Set.univ).Nonempty → (B₂ ∩ rlrpPDHGD τ c).Nonempty →
        ∀ {N : ℕ}, 0 < N →
        pdhgGap (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
            (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) B₁ B₂ (pdhgAvg x N) (pdhgAvg lam N) ≤
          pdhgDiamBound η σ (x 0) (lam 0) B₁ B₂ / N) ∧
      (∀ {xInf : RLRPPrimalSpace m n} {lamInf : RLRPDualSpace m n p q},
        MapClusterPt (toWeakSpace ℝ (RLRPPrimalSpace m n) xInf,
            toWeakSpace ℝ (RLRPDualSpace m n p q) lamInf) atTop
          (fun N ↦ (toWeakSpace ℝ (RLRPPrimalSpace m n) (pdhgAvg x N),
            toWeakSpace ℝ (RLRPDualSpace m n p q) (pdhgAvg lam N))) →
        IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
          (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀) xInf lamInf)) := by
  let mP_ips : Module ℝ (RLRPPrimalSpace m n) :=
    (inferInstance : InnerProductSpace ℝ (RLRPPrimalSpace m n)).toModule
  let mD_ips : Module ℝ (RLRPDualSpace m n p q) :=
    (inferInstance : InnerProductSpace ℝ (RLRPDualSpace m n p q)).toModule
  let mP_wl : Module ℝ (RLRPPrimalSpace m n) := @WithLp.instModule 2 ℝ _ _ _ _
  let mD_wl : Module ℝ (RLRPDualSpace m n p q) := @WithLp.instModule 2 ℝ _ _ _ _
  have hG_conv := convexOn_of_smul_eq inferInstance mP_ips.toSMul
    (fun a z ↦ (rlrpPrimal_smul_eq a z).symm) (convexOn_rlrpPDHGG m n hμ)
  have hf_conv := convexOn_of_smul_eq inferInstance mD_ips.toSMul
    (fun a z ↦ (rlrpDual_smul_eq a z).symm) (convexOn_rlrpPDHGFStar (m := m) (n := n) b₀ τ c)
  have hmain := @theorem_2_pdhg_innerOpNorm (RLRPPrimalSpace m n) (RLRPDualSpace m n p q)
    inferInstance inferInstance inferInstance (rlrpPrimal_module_finite m n)
    inferInstance inferInstance inferInstance (rlrpDual_module_finite m n p q)
    (rlrpPDHGK Φ) Set.univ (rlrpPDHGD τ c)
    isClosed_univ (isClosed_rlrpPDHGD m n p q τ c)
    (rlrpPDHGG m n μ) (rlrpPDHGFStar b₀)
    hG_conv (continuous_rlrpPDHGG m n μ).continuousOn.lowerSemicontinuousOn
    hf_conv (continuous_rlrpPDHGFStar b₀).continuousOn.lowerSemicontinuousOn
    η σ hη hσ hstep x xBar lam hxBar0 htraj xHat lamHat hsad
  obtain ⟨⟨xStar, lamStar, hsadStar, hx_lim, hlam_lim⟩, hbdd, hgap, hclus⟩ := hmain
  have havg_x : ∀ N : ℕ, @pdhgAvg _ _ mP_ips x N = @pdhgAvg _ _ mP_wl x N := fun N ↦
    pdhgAvg_of_smul_eq mP_ips mP_wl rlrpPrimal_smul_eq x N
  have havg_l : ∀ N : ℕ, @pdhgAvg _ _ mD_ips lam N = @pdhgAvg _ _ mD_wl lam N := fun N ↦
    pdhgAvg_of_smul_eq mD_ips mD_wl rlrpDual_smul_eq lam N
  refine ⟨⟨xStar, lamStar, hsadStar,
      isMinOn_rlrpObjective_of_pdhgSaddlePoint Φ b₀ hτ hc hsadStar, hx_lim, hlam_lim⟩,
    hbdd, ?_, ?_⟩
  · intro B₁ B₂ hB₁ hB₂ h1 h2 N hN
    have hg := hgap hB₁ hB₂ h1 h2 hN
    rwa [havg_x N, havg_l N] at hg
  · intro xInf lamInf hmc
    have hmc' : MapClusterPt
        (@toWeakSpace ℝ (RLRPPrimalSpace m n) _ _ _ _ _ mP_wl _ xInf,
         @toWeakSpace ℝ (RLRPDualSpace m n p q) _ _ _ _ _ mD_wl _ lamInf)
        atTop
        (fun N ↦
          (@toWeakSpace ℝ (RLRPPrimalSpace m n) _ _ _ _ _ mP_wl _ (@pdhgAvg _ _ mP_ips x N),
           @toWeakSpace ℝ (RLRPDualSpace m n p q) _ _ _ _ _ mD_wl _
             (@pdhgAvg _ _ mD_ips lam N))) := by
      simpa only [havg_x, havg_l] using hmc
    exact hclus (mapClusterPt_weakSpace_prod_of_smul_eq mP_wl mP_ips mD_wl mD_ips
      (fun a z ↦ (rlrpPrimal_smul_eq a z).symm)
      (fun a z ↦ (rlrpDual_smul_eq a z).symm) hmc')

/-- Non-vacuous joint-hypothesis witness for `rlrp_pdhg_convergence_and_rate` and
`isMinOn_rlrpObjective_of_pdhgSaddlePoint` on a $2 \times 2$ image with a nontrivial diagonal
downsampling mask $\Phi \neq I$, nonzero observation $b_0$, nonzero dual multiplier $\lambda^*$,
step sizes $\eta = \sigma = 1/4$ satisfying $\eta \sigma \|K\|^2 < 1$, and $\bar{x}^0 = x^0$. -/
theorem rlrp_pdhg_twoByTwo_joint_witness :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := fun M i j ↦ if i = j then M i j else 0
        map_add' := fun M N ↦ by
          ext i j
          change (if i = j then M i j + N i j else 0) =
            (if i = j then M i j else 0) + (if i = j then N i j else 0)
          split_ifs <;> ring
        map_smul' := fun r M ↦ by
          ext i j
          change (if i = j then r * M i j else 0) =
            r * (if i = j then M i j else 0)
          split_ifs <;> ring }
    let b₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
    let lam₁ : GradField 2 2 :=
      (fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0,
       fun i j ↦ if i = 1 ∧ j = 0 then -1 else 0)
    let lamStar : RLRPDualSpace 2 2 2 2 := WithLp.toLp 2 (WithLp.toLp 2 lam₁, -b₀)
    let η : ℝ := 1 / 4
    let σ : ℝ := 1 / 4
    Φ ≠ LinearMap.id ∧ b₀ ≠ 0 ∧ lamStar ≠ 0 ∧
      0 < η ∧ 0 < σ ∧ η * σ * innerOpNorm (rlrpPDHGK Φ) ^ 2 < 1 ∧
      IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD 1 1)
        (rlrpPDHGG 2 2 2) (rlrpPDHGFStar b₀) 0 lamStar ∧
      IsPDHGTrajectory (rlrpPDHGK Φ) Set.univ (rlrpPDHGD 1 1)
        (rlrpPDHGG 2 2 2) (rlrpPDHGFStar b₀) η σ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ lamStar) ∧
      IsMinOn (rlrpObjective Φ b₀ 1 2 1) Set.univ (0, 0) := by
  intro Φ b₀ lam₁ lamStar η σ
  have hPhi_ne : Φ ≠ LinearMap.id := by
    intro h
    let E : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    have h01 := congrFun (congrFun (congrArg (fun f ↦ f E) h) 0) 1
    change (if (0 : Fin 2) = 1 then E 0 1 else 0) = E 0 1 at h01
    simp [E] at h01
  have hb0_ne : b₀ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [b₀] at h00
  have hlam_ne : lamStar ≠ 0 := by
    intro h
    have h2 : lamStar.ofLp.2 = 0 := congrArg (fun z : RLRPDualSpace 2 2 2 2 ↦ z.ofLp.2) h
    have h00 := congrFun (congrFun h2 0) 0
    change -(b₀ 0 0) = 0 at h00
    simp [b₀] at h00
  have hPhi_adj : ∀ u z : Matrix (Fin 2) (Fin 2) ℝ, ⟪Φ u, z⟫_ℝ = ⟪u, Φ z⟫_ℝ := fun u z ↦ by
    simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change z i j * (if i = j then u i j else 0) = (if i = j then z i j else 0) * u i j
    split_ifs <;> ring
  have hPhi_b0 : Φ b₀ = b₀ := by
    ext i j
    change (if i = j then b₀ i j else 0) = b₀ i j
    split_ifs with hij
    · rfl
    · simp [b₀, hij]
  have hb0_neg : ∀ i j : Fin 2, (-b₀) i j = -(b₀ i j) := fun _ _ ↦ rfl
  have hsum0 : gradAdjLin 2 2 lam₁ + Φ (-b₀) = 0 := by
    rw [map_neg, hPhi_b0]
    ext i j
    change (gradXAdj lam₁.1 i j + gradYAdj lam₁.2 i j) + (-b₀) i j = 0
    rw [gradXAdj_def, gradYAdj_def]
    fin_cases i <;> fin_cases j <;> simp [lam₁, b₀, hb0_neg]
  have hK_adj_lam : (rlrpPDHGK Φ).adjoint lamStar = WithLp.toLp 2 (0, -b₀) := by
    rw [rlrpPDHGK_adjoint_apply hPhi_adj]
    refine rprimal_ext ?_ ?_
    · change gradAdjLin 2 2 lam₁ + Φ (-b₀) = 0
      exact hsum0
    · change Φ (-b₀) = -b₀
      rw [map_neg, hPhi_b0]
  have hnorm_b0_sq : ‖b₀‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, b₀]
    norm_num
  have hnorm_b0 : ‖b₀‖ ≤ 2 := by nlinarith [norm_nonneg b₀]
  have hb_pos : ∀ v' : Matrix (Fin 2) (Fin 2) ℝ, ⟪b₀, v'⟫_ℝ ≤ 2 * Matrix.nuclearNorm v' := by
    intro v'
    have hcs : ⟪b₀, v'⟫_ℝ ≤ ‖b₀‖ * ‖v'‖ := real_inner_le_norm b₀ v'
    have hnuc : ‖v'‖ ≤ Matrix.nuclearNorm v' := Matrix.frobenius_norm_le_nuclearNorm v'
    calc ⟪b₀, v'⟫_ℝ ≤ ‖b₀‖ * ‖v'‖ := hcs
      _ ≤ 2 * Matrix.nuclearNorm v' := mul_le_mul hnorm_b0 hnuc (norm_nonneg _) (by positivity)
  have hF_min : ∀ lam' : RLRPDualSpace 2 2 2 2,
      rlrpPDHGFStar b₀ lamStar ≤ rlrpPDHGFStar b₀ lam' := fun lam' ↦ by
    rw [rlrpPDHGFStar_def, rlrpPDHGFStar_def]
    have hlam2 : lamStar.ofLp.2 = -b₀ := rfl
    rw [hlam2, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖lam'.ofLp.2 + b₀‖ ^ 2 := by positivity
    rw [norm_add_sq_real] at hsq
    linarith
  have hstep : η * σ * innerOpNorm (rlrpPDHGK Φ) ^ 2 < 1 := by
    have hPhi_norm : ∀ u : Matrix (Fin 2) (Fin 2) ℝ, ‖Φ u‖ ≤ 1 * ‖u‖ := fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def, Matrix.frobenius_inner_def]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      change (if i = j then u i j else 0) * (if i = j then u i j else 0) ≤ u i j * u i j
      split_ifs
      · exact le_rfl
      · rw [zero_mul]
        exact mul_self_nonneg _
    have hK_norm := norm_rlrpPDHGK_sq_le Φ hPhi_norm
    have hK_le : innerOpNorm (rlrpPDHGK Φ) ^ 2 ≤ 10 := by linarith
    dsimp only [η, σ]
    linarith
  have hD_mem : lamStar ∈ rlrpPDHGD (m := 2) (n := 2) (p := 2) (q := 2) 1 1 := by
    rw [rlrpPDHGD_def, isIsotropicDualFeasible_def, isHuberDualFeasible_def]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change Real.sqrt (lam₁.1 i j ^ 2 + lam₁.2 i j ^ 2) ≤ 1
      have hsq : lam₁.1 i j ^ 2 + lam₁.2 i j ^ 2 ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp [lam₁]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hsq
    · change |(-b₀) i j| ≤ 1
      fin_cases i <;> fin_cases j <;> simp [b₀, hb0_neg]
  have hsad : IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD 1 1)
      (rlrpPDHGG 2 2 2) (rlrpPDHGFStar b₀) 0 lamStar := by
    rw [isPDHGSaddlePoint_def]
    refine ⟨Set.mem_univ _, hD_mem, fun lam' _ ↦ ?_, fun x' _ ↦ ?_⟩
    · simp only [pdhgLag_def, map_zero, inner_zero_left, zero_add]
      linarith [hF_min lam']
    · have h0 : pdhgLag (rlrpPDHGK Φ) (rlrpPDHGG 2 2 2) (rlrpPDHGFStar b₀) 0 lamStar =
          -rlrpPDHGFStar b₀ lamStar := by
        simp [pdhgLag_def, rlrpPDHGG_def]
      have hx' : pdhgLag (rlrpPDHGK Φ) (rlrpPDHGG 2 2 2) (rlrpPDHGFStar b₀) x' lamStar =
          ⟪x', (rlrpPDHGK Φ).adjoint lamStar⟫_ℝ +
            2 * Matrix.nuclearNorm x'.ofLp.2 - rlrpPDHGFStar b₀ lamStar := by
        rw [pdhgLag_def, ContinuousLinearMap.adjoint_inner_right, rlrpPDHGG_def]
      rw [h0, hx', hK_adj_lam, rlrpPrimal_inner_eq]
      dsimp only [WithLp.ofLp_toLp]
      rw [inner_zero_right, zero_add, inner_neg_right, real_inner_comm]
      linarith [hb_pos x'.ofLp.2]
  have htraj : IsPDHGTrajectory (rlrpPDHGK Φ) Set.univ (rlrpPDHGD 1 1)
      (rlrpPDHGG 2 2 2) (rlrpPDHGFStar b₀) η σ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ lamStar) := by
    rw [isPDHGTrajectory_rlrp_eq_std]
    intro k
    refine ⟨hD_mem, fun lam' _ ↦ ?_, Set.mem_univ _, fun x' _ ↦ ?_, by simp⟩
    · simp only [map_zero, smul_zero, add_zero, sub_self, norm_zero, zero_pow two_ne_zero,
        mul_zero]
      have hnn : 0 ≤ (1 / (2 * σ)) * ‖lam' - lamStar‖ ^ 2 := by positivity
      linarith [hF_min lam']
    · have h0_eq : ‖(0 : RLRPPrimalSpace 2 2) - (0 - η • (rlrpPDHGK Φ).adjoint lamStar)‖ ^ 2 =
          η ^ 2 * ‖b₀‖ ^ 2 := by
        rw [zero_sub, zero_sub, neg_neg, hK_adj_lam, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, rlrpPrimal_norm_sq]
        dsimp only [WithLp.ofLp_toLp]
        simp only [norm_zero, zero_pow two_ne_zero, zero_add, norm_neg]
      have hx'_eq :
          ‖x' - (0 - η • (rlrpPDHGK Φ).adjoint lamStar)‖ ^ 2 =
            ‖x'.ofLp.1‖ ^ 2 + ‖x'.ofLp.2‖ ^ 2 + 2 * η * ⟪x'.ofLp.2, -b₀⟫_ℝ +
              η ^ 2 * ‖b₀‖ ^ 2 := by
        have hdiff : x' - (0 - η • (rlrpPDHGK Φ).adjoint lamStar) =
            x' + η • WithLp.toLp 2 (0, -b₀) := by
          rw [zero_sub, sub_neg_eq_add, hK_adj_lam]
        have hinner : ⟪x', η • WithLp.toLp 2 (0, -b₀)⟫_ℝ = η * ⟪x'.ofLp.2, -b₀⟫_ℝ := by
          rw [← rlrpPrimal_smul_eq, real_inner_smul_right, rlrpPrimal_inner_eq]
          dsimp only [WithLp.ofLp_toLp]
          rw [inner_zero_right, zero_add]
        rw [hdiff, norm_add_sq_real, rlrpPrimal_norm_sq, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs, rlrpPrimal_norm_sq, hinner]
        dsimp only [WithLp.ofLp_toLp]
        simp only [norm_zero, zero_pow two_ne_zero, zero_add, norm_neg]
        ring
      have h0_G : rlrpPDHGG 2 2 2 0 = 0 := by simp [rlrpPDHGG_def]
      rw [h0_G, h0_eq, hx'_eq, rlrpPDHGG_def]
      have hη_pos : (0 : ℝ) < η := by dsimp only [η]; norm_num
      have hcancel : (1 / (2 * η)) * (2 * η * ⟪x'.ofLp.2, -b₀⟫_ℝ) = -⟪b₀, x'.ofLp.2⟫_ℝ := by
        rw [real_inner_comm, inner_neg_left]
        field_simp [hη_pos.ne']
      have hmul_add : (1 / (2 * η)) *
            (‖x'.ofLp.1‖ ^ 2 + ‖x'.ofLp.2‖ ^ 2 + 2 * η * ⟪x'.ofLp.2, -b₀⟫_ℝ +
              η ^ 2 * ‖b₀‖ ^ 2) =
          (1 / (2 * η)) * (‖x'.ofLp.1‖ ^ 2 + ‖x'.ofLp.2‖ ^ 2) - ⟪b₀, x'.ofLp.2⟫_ℝ +
            (1 / (2 * η)) * (η ^ 2 * ‖b₀‖ ^ 2) := by
        rw [mul_add, mul_add, mul_add, hcancel]
        ring
      rw [hmul_add]
      have hnn1 : 0 ≤ (1 / (2 * η)) * (‖x'.ofLp.1‖ ^ 2 + ‖x'.ofLp.2‖ ^ 2) := by positivity
      linarith [hb_pos x'.ofLp.2]
  have hmin := isMinOn_rlrpObjective_of_pdhgSaddlePoint Φ b₀ zero_le_one one_pos hsad
  exact ⟨hPhi_ne, hb0_ne, hlam_ne, by dsimp [η]; norm_num, by dsimp [σ]; norm_num, hstep,
    hsad, htraj, hmin⟩

/-- RLRP counterexample on $2 \times 2$ matrices with nontrivial downsampling operator $\Phi \neq I$
and positive regularization parameters $\tau = \mu = c = 1$ ($b_0 = 0$) showing that when
$\bar{\bm{x}}^0 \neq \bm{x}^0$ (left unconstrained in Algorithm `\ref{alg_II}` line 565), the
**Theorem 2(b)** energy bound of `rlrp_pdhg_convergence_and_rate` with constant
$(1 - \eta\sigma\|K\|^2)^{-1}$ strictly fails at $k = 1$ along a genuine infinite PDHG trajectory
satisfying `IsPDHGTrajectory`. -/
theorem rlrp_pdhg_bar_x0_ne_x0_counterexample :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := fun M i j ↦ if i = j then M i j else 0
        map_add' := fun M N ↦ by
          ext i j
          change (if i = j then M i j + N i j else 0) =
            (if i = j then M i j else 0) + (if i = j then N i j else 0)
          split_ifs <;> ring
        map_smul' := fun r M ↦ by
          ext i j
          change (if i = j then r * M i j else 0) = r * (if i = j then M i j else 0)
          split_ifs <;> ring }
    let η : ℝ := 1 / 4
    let σ : ℝ := 1 / 4
    let vBar0 : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let xBar0 : RLRPPrimalSpace 2 2 := WithLp.toLp 2 (0, vBar0)
    let rlrpStep :
        RLRPPrimalSpace 2 2 × RLRPPrimalSpace 2 2 × RLRPDualSpace 2 2 2 2 →
        RLRPPrimalSpace 2 2 × RLRPPrimalSpace 2 2 × RLRPDualSpace 2 2 2 2 := fun s ↦
      let xCurr := s.1
      let xBarCurr := s.2.1
      let lamCurr := s.2.2
      let lam11 : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
        (projBall2D 1
          (lamCurr.ofLp.1.ofLp.1 i j + σ * (gradLin 2 2 xBarCurr.ofLp.1).1 i j)
          (lamCurr.ofLp.1.ofLp.2 i j + σ * (gradLin 2 2 xBarCurr.ofLp.1).2 i j)).1
      let lam12 : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
        (projBall2D 1
          (lamCurr.ofLp.1.ofLp.1 i j + σ * (gradLin 2 2 xBarCurr.ofLp.1).1 i j)
          (lamCurr.ofLp.1.ofLp.2 i j + σ * (gradLin 2 2 xBarCurr.ofLp.1).2 i j)).2
      let lam2 : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦
        proxHuberConjScalar σ 1
          (lamCurr.ofLp.2 i j + σ * (Φ (xBarCurr.ofLp.1 + xBarCurr.ofLp.2)) i j -
            σ * (0 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      let lamNext : RLRPDualSpace 2 2 2 2 := WithLp.toLp 2 (WithLp.toLp 2 (lam11, lam12), lam2)
      let uNext : Matrix (Fin 2) (Fin 2) ℝ :=
        xCurr.ofLp.1 - η • (gradAdjLin 2 2 lamNext.ofLp.1.ofLp + Φ lamNext.ofLp.2)
      let vNext : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.singularValueThreshold (η * 1) (xCurr.ofLp.2 - η • Φ lamNext.ofLp.2)
      let xNext : RLRPPrimalSpace 2 2 := WithLp.toLp 2 (uNext, vNext)
      let xBarNext : RLRPPrimalSpace 2 2 :=
        WithLp.toLp 2 ((2 : ℝ) • uNext - xCurr.ofLp.1, (2 : ℝ) • vNext - xCurr.ofLp.2)
      (xNext, xBarNext, lamNext)
    let traj : ℕ → RLRPPrimalSpace 2 2 × RLRPPrimalSpace 2 2 × RLRPDualSpace 2 2 2 2 :=
      fun k ↦ rlrpStep^[k] (0, xBar0, 0)
    let x : ℕ → RLRPPrimalSpace 2 2 := fun k ↦ (traj k).1
    let xBar : ℕ → RLRPPrimalSpace 2 2 := fun k ↦ (traj k).2.1
    let lam : ℕ → RLRPDualSpace 2 2 2 2 := fun k ↦ (traj k).2.2
    Φ ≠ LinearMap.id ∧ 0 < η ∧ 0 < σ ∧
      η * σ * innerOpNorm (rlrpPDHGK Φ) ^ 2 < 1 ∧
      IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD 1 1)
        (rlrpPDHGG 2 2 1) (rlrpPDHGFStar 0) 0 0 ∧
      IsMinOn (rlrpObjective Φ 0 1 1 1) Set.univ (0, 0) ∧
      IsPDHGTrajectory (rlrpPDHGK Φ) Set.univ (rlrpPDHGD 1 1)
        (rlrpPDHGG 2 2 1) (rlrpPDHGFStar 0) η σ x xBar lam ∧
      xBar 0 ≠ x 0 ∧
      (1 - η * σ * innerOpNorm (rlrpPDHGK Φ) ^ 2)⁻¹ *
          (‖lam 0 - 0‖ ^ 2 / (2 * σ) + ‖x 0 - 0‖ ^ 2 / (2 * η)) <
        ‖lam 1 - 0‖ ^ 2 / (2 * σ) + ‖x 1 - 0‖ ^ 2 / (2 * η) := by
  intro Φ η σ vBar0 xBar0 rlrpStep traj x xBar lam
  have hPhi_ne : Φ ≠ LinearMap.id := by
    intro h
    let E : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    have h01 := congrFun (congrFun (congrArg (fun f ↦ f E) h) 0) 1
    change (if (0 : Fin 2) = 1 then E 0 1 else 0) = E 0 1 at h01
    simp [E] at h01
  have hPhi_adj : ∀ u z : Matrix (Fin 2) (Fin 2) ℝ, ⟪Φ u, z⟫_ℝ = ⟪u, Φ z⟫_ℝ := fun u z ↦ by
    simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change z i j * (if i = j then u i j else 0) = (if i = j then z i j else 0) * u i j
    split_ifs <;> ring
  have hstep : η * σ * innerOpNorm (rlrpPDHGK Φ) ^ 2 < 1 := by
    have hPhi_norm : ∀ u : Matrix (Fin 2) (Fin 2) ℝ, ‖Φ u‖ ≤ 1 * ‖u‖ := fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def, Matrix.frobenius_inner_def]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      change (if i = j then u i j else 0) * (if i = j then u i j else 0) ≤ u i j * u i j
      split_ifs
      · exact le_rfl
      · rw [zero_mul]
        exact mul_self_nonneg _
    have hK_norm := norm_rlrpPDHGK_sq_le Φ hPhi_norm
    have hK_le : innerOpNorm (rlrpPDHGK Φ) ^ 2 ≤ 10 := by linarith
    dsimp only [η, σ]
    linarith
  have hD0 : (0 : RLRPDualSpace 2 2 2 2) ∈ rlrpPDHGD (m := 2) (n := 2) (p := 2) (q := 2) 1 1 := by
    rw [rlrpPDHGD_def, isIsotropicDualFeasible_def, isHuberDualFeasible_def]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> simp
  have hsad : IsPDHGSaddlePoint (rlrpPDHGK Φ) Set.univ (rlrpPDHGD 1 1)
      (rlrpPDHGG 2 2 1) (rlrpPDHGFStar 0) 0 0 := by
    have h02 : (0 : RLRPDualSpace 2 2 2 2).ofLp.2 = 0 := rfl
    have h0p2 : (0 : RLRPPrimalSpace 2 2).ofLp.2 = 0 := rfl
    have hnz : Matrix.nuclearNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := Matrix.nuclearNorm_zero
    rw [isPDHGSaddlePoint_def]
    refine ⟨Set.mem_univ _, hD0, fun lam' _ ↦ ?_, fun x' _ ↦ ?_⟩
    · rw [pdhgLag_def, pdhgLag_def, map_zero, inner_zero_left, inner_zero_left, zero_add,
        rlrpPDHGFStar_def, rlrpPDHGFStar_def, h02, norm_zero, zero_pow (by norm_num), mul_zero,
        inner_zero_right, inner_zero_right, add_zero, add_zero, sub_zero]
      linarith [show (0 : ℝ) ≤ 1 / 2 * ‖lam'.ofLp.2‖ ^ 2 from by positivity]
    · rw [pdhgLag_def, pdhgLag_def, map_zero, inner_zero_right, inner_zero_right, zero_add,
        zero_add, rlrpPDHGG_def, rlrpPDHGG_def, h0p2, hnz, mul_zero, one_mul]
      exact sub_le_sub_right (Matrix.nuclearNorm_nonneg x'.ofLp.2) _
  have hmin : IsMinOn (rlrpObjective Φ 0 1 1 1) Set.univ (0, 0) :=
    isMinOn_rlrpObjective_of_pdhgSaddlePoint Φ 0 zero_le_one one_pos hsad
  have htraj : IsPDHGTrajectory (rlrpPDHGK Φ) Set.univ (rlrpPDHGD 1 1)
      (rlrpPDHGG 2 2 1) (rlrpPDHGFStar 0) η σ x xBar lam := by
    refine (isPDHGTrajectory_rlrp_iff hPhi_adj 0 zero_le_one one_pos one_pos
      (by dsimp [η]; norm_num) (by dsimp [σ]; norm_num) x xBar lam).mpr fun k ↦ ?_
    have hk : traj (k + 1) = rlrpStep (traj k) :=
      Function.iterate_succ_apply' rlrpStep k (0, xBar0, 0)
    rw [show x (k + 1) = (traj (k + 1)).1 from rfl,
      show xBar (k + 1) = (traj (k + 1)).2.1 from rfl,
      show lam (k + 1) = (traj (k + 1)).2.2 from rfl, hk]
    exact ⟨fun _ _ ↦ Prod.ext rfl rfl, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl⟩
  have hxBar_ne : xBar 0 ≠ x 0 := by
    intro h
    have h2 := congrFun (congrFun (congrArg (fun z : RLRPPrimalSpace 2 2 ↦ z.ofLp.2) h) 0) 0
    change vBar0 0 0 = 0 at h2
    simp [vBar0] at h2
  have hviol :
      (1 - η * σ * innerOpNorm (rlrpPDHGK Φ) ^ 2)⁻¹ *
          (‖lam 0 - 0‖ ^ 2 / (2 * σ) + ‖x 0 - 0‖ ^ 2 / (2 * η)) <
        ‖lam 1 - 0‖ ^ 2 / (2 * σ) + ‖x 1 - 0‖ ^ 2 / (2 * η) := by
    have hl0 : lam 0 = 0 := rfl
    have hx0 : x 0 = 0 := rfl
    have h1 : traj 1 = rlrpStep (0, xBar0, 0) :=
      Function.iterate_succ_apply' rlrpStep 0 (0, xBar0, 0)
    have hlam1_00 : (lam 1).ofLp.2 0 0 = 1 / 5 := by
      have hlam1_def : (lam 1).ofLp.2 0 0 =
          proxHuberConjScalar σ 1
            ((0 : RLRPDualSpace 2 2 2 2).ofLp.2 0 0 +
              σ * (Φ ((xBar0).ofLp.1 + (xBar0).ofLp.2)) 0 0 -
              σ * (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) := by
        rw [show lam 1 = (traj 1).2.2 from rfl, h1]
      have harg : (0 : RLRPDualSpace 2 2 2 2).ofLp.2 0 0 +
            σ * (Φ ((xBar0).ofLp.1 + (xBar0).ofLp.2)) 0 0 -
            σ * (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 / 4 := by
        have hx1 : (xBar0).ofLp.1 = 0 := rfl
        have hx2 : (xBar0).ofLp.2 = vBar0 := rfl
        rw [hx1, hx2, zero_add]
        have hl00 : (0 : RLRPDualSpace 2 2 2 2).ofLp.2 0 0 = 0 := rfl
        have hphi : (Φ vBar0) 0 0 = 1 := by
          change (if (0 : Fin 2) = 0 then vBar0 0 0 else 0) = 1
          simp [vBar0]
        rw [hl00, hphi]
        simp only [Matrix.zero_apply, mul_zero, sub_zero, zero_add, mul_one, σ]
      rw [hlam1_def, harg, proxHuberConjScalar_def]
      dsimp only [σ]
      norm_num
    have hlam1_pos : 0 < ‖lam 1‖ ^ 2 := by
      rw [rlrpDual_norm_sq]
      have hgnn : 0 ≤ gradNormSq (lam 1).ofLp.1.ofLp := gradNormSq_nonneg _
      have h2_pos : 0 < ‖(lam 1).ofLp.2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def]
        simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
        have h00_pos : 0 < (lam 1).ofLp.2 0 0 * (lam 1).ofLp.2 0 0 := by
          rw [hlam1_00]; norm_num
        nlinarith [mul_self_nonneg ((lam 1).ofLp.2 0 1),
          mul_self_nonneg ((lam 1).ofLp.2 1 0), mul_self_nonneg ((lam 1).ofLp.2 1 1)]
      linarith
    rw [hl0, hx0]
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, mul_zero]
    have hσ_pos : 0 < 2 * σ := by dsimp only [σ]; norm_num
    have hη_pos : 0 < 2 * η := by dsimp only [η]; norm_num
    have ht1 : 0 < ‖lam 1‖ ^ 2 / (2 * σ) := div_pos hlam1_pos hσ_pos
    have ht2 : 0 ≤ ‖x 1‖ ^ 2 / (2 * η) := div_nonneg (sq_nonneg _) hη_pos.le
    linarith
  exact ⟨hPhi_ne, by dsimp [η]; norm_num, by dsimp [σ]; norm_num, hstep, hsad, hmin, htraj,
    hxBar_ne, hviol⟩

end RLRPTheorem2

end

end Papers.arxiv_2603_27579

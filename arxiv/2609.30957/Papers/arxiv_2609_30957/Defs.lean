module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.FirstOrder.HeavyBall

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Core Definitions for River-Valley Loss Landscapes and Heavy-Ball Momentum

This module defines the Euclidean ambient carriers, Hessian operators and sorted eigenvalues,
flat/sharp orthogonal projections, the literal and repaired river-valley landscape assumptions,
GD / GD-momentum iterates, Lyapunov/Schur stability matrices, parameter constants, and step-size
intervals for arXiv:2609.30957v1.

## Main declarations

- `Papers.arxiv_2609_30957.hessianOp`, `Papers.arxiv_2609_30957.hessianEigenvalue`:
  second-derivative symmetric operator $\nabla^2 L(w)$ and decreasingly ordered eigenvalues
  $\lambda_1 \ge \cdots \ge \lambda_d$.
- `Papers.arxiv_2609_30957.flatProj`, `Papers.arxiv_2609_30957.sharpProj`,
  `Papers.arxiv_2609_30957.riverTangentProj`: orthogonal projections $\mathbf{P}_{\mathrm{f}}$,
  $\mathbf{P}_{\mathrm{s}}$, and $\mathbf{P}_{\mathcal{M}}$.
- `Papers.arxiv_2609_30957.AssumptionsLiteral`,
  `Papers.arxiv_2609_30957.RiverValleyLandscape`: literal Assumptions 1–2 and the adjusted
  formulation bounding the flat gradient component
  $\Vert \mathbf{P}_{\mathrm{f}}(u)\nabla L(u) \Vert_2 \le g_{\max}/3$ on $\mathcal{U}$.
- `Papers.arxiv_2609_30957.gdIter`, `Papers.arxiv_2609_30957.gdmPair`,
  `Papers.arxiv_2609_30957.gdmInterp`: vanilla GD, normalized heavy-ball momentum, and linear
  interpolation.
- `Papers.arxiv_2609_30957.stepTMatrix`, `Papers.arxiv_2609_30957.lyapPMatrix`: $2 \times 2$
  momentum companion matrix and explicit discrete Lyapunov matrix.
- `Papers.arxiv_2609_30957.paramA`, `Papers.arxiv_2609_30957.paramB`,
  `Papers.arxiv_2609_30957.paramC`, `Papers.arxiv_2609_30957.paramD1`,
  `Papers.arxiv_2609_30957.paramD2`, `Papers.arxiv_2609_30957.paramS`,
  `Papers.arxiv_2609_30957.intervalI`, `Papers.arxiv_2609_30957.postTransientKStar`.

## Source correspondence

- `tex/preliminaries.tex:24-69` (`ass: existence`, `ass: regularity`, river-valley definition)
- `tex/preliminaries.tex:111-128` (`eq: gd`, `eq: gd momentum`)
- `tex/proof.tex:10-39` (`flatProj`, `sharpProj`, `eq: interpolation`)
- `tex/appendix/technical.tex:8-63, 321-333` (`stepTMatrix`, `lyapPMatrix`, `lyapD`, `lyapC`)
- `tex/appendix/momentum_lemmas.tex:7-57, 265-271, 321-326, 2506-2523`
-/

public section

namespace Papers.arxiv_2609_30957

open scoped ContDiff Manifold RealInnerProductSpace

/-! ### Hessian Operators, Eigenvalues, and Projections -/

/-- The Hessian operator $\nabla^2 L(w)$ as a continuous linear endomorphism on Euclidean space
`EuclideanSpace ℝ (Fin d)`, defined as the Fréchet derivative of `gradient L` at `w`. -/
noncomputable def hessianOp {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (gradient L) w

theorem hessianOp_def {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp L w = fderiv ℝ (gradient L) w := by
  rfl

@[simp]
theorem hessianOp_apply {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (w u : EuclideanSpace ℝ (Fin d)) :
    hessianOp L w u = fderiv ℝ (gradient L) w u := by
  rfl

/-- The Hessian operator of a $C^2$ scalar function on Euclidean space is symmetric. -/
theorem hessianOp_isSymmetric {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : ContDiff ℝ 2 L) (w : EuclideanSpace ℝ (Fin d)) :
    (hessianOp L w : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := by
  intro u v
  have hd : Differentiable ℝ (fderiv ℝ L) :=
    ((contDiff_succ_iff_fderiv.mp (hL : ContDiff ℝ ((1 : ℕ) + 1) L)).2.2).differentiable
      one_ne_zero
  let toDualSymm : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun c x ↦ by simp
      cont := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous }
  have hg : gradient L = fun y ↦ toDualSymm (fderiv ℝ L y) := rfl
  have hfg : fderiv ℝ (gradient L) w = toDualSymm.comp (fderiv ℝ (fderiv ℝ L) w) := by
    rw [hg]
    exact (toDualSymm.hasFDerivAt.comp w (hd w).hasFDerivAt).fderiv
  have h1 : ⟪hessianOp L w u, v⟫ = fderiv ℝ (fderiv ℝ L) w u v := by
    rw [hessianOp_def, hfg, ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ (fderiv ℝ L) w u), v⟫ = _
    exact InnerProductSpace.toDual_symm_apply
  have h2 : ⟪u, hessianOp L w v⟫ = fderiv ℝ (fderiv ℝ L) w v u := by
    rw [hessianOp_def, hfg, ContinuousLinearMap.comp_apply, real_inner_comm]
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ (fderiv ℝ L) w v), u⟫ = _
    exact InnerProductSpace.toDual_symm_apply
  change ⟪hessianOp L w u, v⟫ = ⟪u, hessianOp L w v⟫
  rw [h1, h2]
  exact (hL.contDiffAt (x := w)).isSymmSndFDerivAt (by simp) u v

/-- Decreasingly sorted eigenvalues
$\lambda_1(\nabla^2 L(w)) \ge \cdots \ge \lambda_d(\nabla^2 L(w))$
indexed by `Fin d` (so `0` is $\lambda_1$ and `⟨d - 1, _⟩` is $\lambda_d$). -/
noncomputable def hessianEigenvalue {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (hL : ContDiff ℝ 2 L) (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  (hessianOp_isSymmetric hL w).eigenvalues finrank_euclideanSpace_fin i

theorem hessianEigenvalue_def {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (hL : ContDiff ℝ 2 L) (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hessianEigenvalue L hL w i =
      (hessianOp_isSymmetric hL w).eigenvalues finrank_euclideanSpace_fin i := by
  rfl

theorem hessianEigenvalue_antitone {d : ℕ} (L : EuclideanSpace ℝ (Fin d) → ℝ)
    (hL : ContDiff ℝ 2 L) (w : EuclideanSpace ℝ (Fin d)) :
    Antitone (hessianEigenvalue L hL w) := by
  intro i j hij
  exact (hessianOp_isSymmetric hL w).eigenvalues_antitone finrank_euclideanSpace_fin hij

/-- Orthogonal projection $\mathbf{P}_{\mathrm{f}}(w)$ onto $\mathrm{span}\{v_d(w)\}$. -/
noncomputable def flatProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Submodule.span ℝ {v_d w}).starProjection

/-- Orthogonal projection $\mathbf{P}_{\mathrm{s}}(w)$ onto $\mathrm{span}\{v_d(w)\}^\perp$. -/
noncomputable def sharpProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Submodule.span ℝ {v_d w})ᗮ.starProjection

/-- Orthogonal projection $\mathbf{P}_{\mathcal{M}}(w)$ onto the intrinsic tangent subspace of
$\mathcal{M}$ at $w$. -/
noncomputable def riverTangentProj {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M w).map
    (NormedSpace.fromTangentSpace w).toLinearMap).starProjection

theorem flatProj_def {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    flatProj v_d w = (Submodule.span ℝ {v_d w}).starProjection := by
  rfl

theorem sharpProj_def {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    sharpProj v_d w = (Submodule.span ℝ {v_d w})ᗮ.starProjection := by
  rfl

theorem riverTangentProj_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    riverTangentProj M w =
      ((Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M w).map
        (NormedSpace.fromTangentSpace w).toLinearMap).starProjection := by
  rfl

theorem flatProj_add_sharpProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w u : EuclideanSpace ℝ (Fin d)) :
    flatProj v_d w u + sharpProj v_d w u = u := by
  rw [flatProj_def, sharpProj_def]
  exact (Submodule.span ℝ {v_d w}).starProjection_add_starProjection_orthogonal u

theorem sharpProj_eq_id_sub {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    sharpProj v_d w = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - flatProj v_d w := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.id_apply]
  exact eq_sub_of_add_eq' (flatProj_add_sharpProj v_d w u)

@[simp]
theorem sharpProj_apply {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w u : EuclideanSpace ℝ (Fin d)) :
    sharpProj v_d w u = u - flatProj v_d w u := by
  rw [sharpProj_eq_id_sub, sub_apply, ContinuousLinearMap.id_apply]

theorem flatProj_apply_of_norm_eq_one {d : ℕ}
    {v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d)} (hv : ‖v_d w‖ = 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    flatProj v_d w u = ⟪v_d w, u⟫ • v_d w := by
  simp [flatProj_def, Submodule.starProjection_singleton, hv]

theorem sharpProj_apply_of_norm_eq_one {d : ℕ}
    {v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d)} (hv : ‖v_d w‖ = 1)
    (u : EuclideanSpace ℝ (Fin d)) :
    sharpProj v_d w u = u - ⟪v_d w, u⟫ • v_d w := by
  rw [sharpProj_apply, flatProj_apply_of_norm_eq_one hv u]

@[simp]
theorem flatProj_comp_sharpProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (flatProj v_d w).comp (sharpProj v_d w) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, zero_apply, flatProj_def, sharpProj_def,
    Submodule.starProjection_apply_eq_zero_iff]
  exact Submodule.starProjection_apply_mem _ _

@[simp]
theorem sharpProj_comp_flatProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (sharpProj v_d w).comp (flatProj v_d w) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, zero_apply, flatProj_def, sharpProj_def]
  exact Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.starProjection_apply_mem _ _)

@[simp]
theorem flatProj_comp_flatProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (flatProj v_d w).comp (flatProj v_d w) = flatProj v_d w := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, flatProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ u)

@[simp]
theorem sharpProj_comp_sharpProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (sharpProj v_d w).comp (sharpProj v_d w) = sharpProj v_d w := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, sharpProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ u)

theorem norm_flatProj_apply_le {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w u : EuclideanSpace ℝ (Fin d)) :
    ‖flatProj v_d w u‖ ≤ ‖u‖ := by
  rw [flatProj_def]
  exact Submodule.norm_starProjection_apply_le _ u

theorem norm_sharpProj_apply_le {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w u : EuclideanSpace ℝ (Fin d)) :
    ‖sharpProj v_d w u‖ ≤ ‖u‖ := by
  rw [sharpProj_def]
  exact Submodule.norm_starProjection_apply_le _ u

theorem norm_flatProj_le_one {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖flatProj v_d w‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_flatProj_apply_le v_d w u

theorem norm_sharpProj_le_one {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖sharpProj v_d w‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_sharpProj_apply_le v_d w u

theorem inner_flatProj_sharpProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w u v : EuclideanSpace ℝ (Fin d)) :
    ⟪flatProj v_d w u, sharpProj v_d w v⟫ = 0 := by
  rw [flatProj_def, sharpProj_def, Submodule.starProjection_orthogonal_val, real_inner_comm]
  exact (Submodule.span ℝ {v_d w}).starProjection_inner_eq_zero v _
    ((Submodule.span ℝ {v_d w}).starProjection_apply_mem u)

theorem norm_sq_eq_flatProj_add_sharpProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ‖flatProj v_d w u‖ ^ 2 + ‖sharpProj v_d w u‖ ^ 2 := by
  rw [flatProj_def, sharpProj_def]
  exact (Submodule.span ℝ {v_d w}).norm_sq_eq_add_norm_sq_starProjection u

theorem norm_le_flatProj_add_sharpProj {d : ℕ}
    (v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ≤ ‖flatProj v_d w u‖ + ‖sharpProj v_d w u‖ := by
  calc ‖u‖ = ‖flatProj v_d w u + sharpProj v_d w u‖ := by rw [flatProj_add_sharpProj]
    _ ≤ ‖flatProj v_d w u‖ + ‖sharpProj v_d w u‖ := norm_add_le _ _

/-! ### Literal and Repaired River-Valley Assumptions -/

/-- Literal statement of Assumptions 1 and 2 from `tex/preliminaries.tex:24-51`.
Item 1 simultaneously requires $B(w, 6 g_{\max}/\gamma) \subset \mathcal{U}$ and
$\Vert \nabla L(u) \Vert_2 \le g_{\max}$ for all $u \in \mathcal{U}$, which is unsatisfiable
whenever $d \ge 2$ and $\mathcal{M}$ is nonempty (`Papers/arxiv_2609_30957/Errata.lean`). -/
structure AssumptionsLiteral (d : ℕ) where
  hd : 2 ≤ d
  /-- Loss function $L : \mathbb{R}^d \to \mathbb{R}$. -/
  L : EuclideanSpace ℝ (Fin d) → ℝ
  L_smooth : ContDiff ℝ ∞ L
  /-- One-dimensional river submanifold $\mathcal{M} \subset \mathbb{R}^d$. -/
  M : Set (EuclideanSpace ℝ (Fin d))
  M_submanifold :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ 1 M
  /-- Open neighborhood $\mathcal{U}$ containing $\mathcal{M}$. -/
  U : Set (EuclideanSpace ℝ (Fin d))
  U_open : IsOpen U
  M_subset_U : M ⊆ U
  /-- Smooth unit bottom-eigenvector field $v_d(w)$ on $\mathcal{U}$. -/
  v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  v_d_smooth : ContDiffOn ℝ 1 v_d U
  v_d_unit : ∀ w ∈ U, ‖v_d w‖ = 1
  v_d_eig : ∀ w ∈ U,
    hessianOp L w (v_d w) =
      hessianEigenvalue L (L_smooth.of_le (by simp)) w ⟨d - 1, by omega⟩ • v_d w
  exists_align : ∀ w ∈ M,
    gradient L w ≠ 0 ∧ (‖gradient L w‖⁻¹ • gradient L w) = v_d w
  /-- Flatness bound $\gamma_{\mathrm{flat}}$ on $|\lambda_d|$. -/
  γ_flat : ℝ
  /-- Eigenvalue separation parameter $\gamma$. -/
  γ : ℝ
  /-- Upper curvature bound $\gamma_{\max}$ on $\lambda_1$. -/
  γ_max : ℝ
  /-- Literal uniform gradient bound parameter $g_{\max}$. -/
  g_max : ℝ
  /-- River spinning / third-derivative smallness parameter $\kappa$. -/
  κ : ℝ
  γ_flat_nonneg : 0 ≤ γ_flat
  γ_pos : 0 < γ
  γ_max_nonneg : 0 ≤ γ_max
  g_max_pos : 0 < g_max
  κ_nonneg : 0 ≤ κ
  item1_ball : ∀ w ∈ M, Metric.ball w (6 * g_max / γ) ⊆ U
  item1_grad : ∀ u ∈ U, ‖gradient L u‖ ≤ g_max
  item2_scales :
    κ * γ ≤ γ_flat ∧ γ_flat ≤ κ ^ (1 / 2 : ℝ) * γ_max ∧
      κ ^ (1 / 32 : ℝ) * γ_max ≤ γ ∧ γ ≤ γ_max / 200
  item2_eigs : ∀ w ∈ U,
    hessianEigenvalue L (L_smooth.of_le (by simp)) w ⟨0, by omega⟩ ≤ γ_max ∧
      γ + 4 * γ_flat <
        hessianEigenvalue L (L_smooth.of_le (by simp)) w ⟨d - 2, by omega⟩ ∧
      |hessianEigenvalue L (L_smooth.of_le (by simp)) w ⟨d - 1, by omega⟩| < γ_flat
  item3_spin : ∀ w ∈ U,
    ‖fderiv ℝ v_d w‖ ≤ κ * γ / (2 * g_max) ∧
      ‖iteratedFDeriv ℝ 3 L w‖ ≤ κ * γ ^ 2 / (2 * g_max)
  item4_unique : ∀ w ∈ U \ M, ¬ ∃ c : ℝ, gradient L w = c • v_d w

/-- Repaired river-valley loss landscape (Assumptions 1 and 2 of `tex/preliminaries.tex:24-69`),
replacing the impossible uniform full-gradient bound $\Vert \nabla L(u) \Vert_2 \le g_{\max}$ on
$\mathcal{U}$ with the flat-direction bound
$\Vert \mathbf{P}_{\mathrm{f}}(u)\nabla L(u) \Vert_2 \le g_{\max}/3$ for all $u \in \mathcal{U}$. -/
structure RiverValleyLandscape (d : ℕ) where
  hd : 2 ≤ d
  /-- Loss function $L : \mathbb{R}^d \to \mathbb{R}$. -/
  L : EuclideanSpace ℝ (Fin d) → ℝ
  L_smooth : ContDiff ℝ ∞ L
  /-- One-dimensional river submanifold $\mathcal{M} \subset \mathbb{R}^d$. -/
  M : Set (EuclideanSpace ℝ (Fin d))
  M_submanifold :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ 1 M
  /-- Open neighborhood $\mathcal{U}$ containing $\mathcal{M}$. -/
  U : Set (EuclideanSpace ℝ (Fin d))
  U_open : IsOpen U
  M_subset_U : M ⊆ U
  /-- Smooth unit bottom-eigenvector field $v_d(w)$ on $\mathcal{U}$. -/
  v_d : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  v_d_smooth : ContDiffOn ℝ 1 v_d U
  v_d_unit : ∀ w ∈ U, ‖v_d w‖ = 1
  v_d_eig : ∀ w ∈ U,
    hessianOp L w (v_d w) =
      hessianEigenvalue L (L_smooth.of_le (by simp)) w ⟨d - 1, by omega⟩ • v_d w
  exists_align : ∀ w ∈ M,
    gradient L w ≠ 0 ∧ (‖gradient L w‖⁻¹ • gradient L w) = v_d w
  /-- Flatness bound $\gamma_{\mathrm{flat}}$ on $|\lambda_d|$. -/
  γ_flat : ℝ
  /-- Eigenvalue separation parameter $\gamma$. -/
  γ : ℝ
  /-- Upper curvature bound $\gamma_{\max}$ on $\lambda_1$. -/
  γ_max : ℝ
  /-- Flat-direction gradient scale parameter $g_{\max}$. -/
  g_max : ℝ
  /-- River spinning / third-derivative smallness parameter $\kappa$. -/
  κ : ℝ
  γ_flat_nonneg : 0 ≤ γ_flat
  γ_pos : 0 < γ
  γ_max_nonneg : 0 ≤ γ_max
  g_max_pos : 0 < g_max
  κ_nonneg : 0 ≤ κ
  item1_ball : ∀ w ∈ M, Metric.ball w (6 * g_max / γ) ⊆ U
  item1_flatGrad : ∀ u ∈ U, ‖flatProj v_d u (gradient L u)‖ ≤ g_max / 3
  item2_scales :
    κ * γ ≤ γ_flat ∧ γ_flat ≤ κ ^ (1 / 2 : ℝ) * γ_max ∧
      κ ^ (1 / 32 : ℝ) * γ_max ≤ γ ∧ γ ≤ γ_max / 200
  item2_eigs : ∀ w ∈ U,
    hessianEigenvalue L (L_smooth.of_le (by simp)) w ⟨0, by omega⟩ ≤ γ_max ∧
      γ + 4 * γ_flat <
        hessianEigenvalue L (L_smooth.of_le (by simp)) w ⟨d - 2, by omega⟩ ∧
      |hessianEigenvalue L (L_smooth.of_le (by simp)) w ⟨d - 1, by omega⟩| < γ_flat
  item3_spin : ∀ w ∈ U,
    ‖fderiv ℝ v_d w‖ ≤ κ * γ / (2 * g_max) ∧
      ‖iteratedFDeriv ℝ 3 L w‖ ≤ κ * γ ^ 2 / (2 * g_max)
  item4_unique : ∀ w ∈ U \ M, ¬ ∃ c : ℝ, gradient L w = c • v_d w

theorem RiverValleyLandscape.L_contDiff_two {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ 2 R.L :=
  R.L_smooth.of_le (by simp)

theorem RiverValleyLandscape.L_contDiff_three {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ 3 R.L :=
  R.L_smooth.of_le (by simp)

/-- On any nonempty open set `U`, the eigen-gap bounds force `0 < γ_flat`, `0 < γ_max`,
and `0 < κ`. -/
theorem RiverValleyLandscape.pos_of_mem_U {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    0 < R.γ_flat ∧ 0 < R.γ_max ∧ 0 < R.κ := by
  have heig := (R.item2_eigs w hw).2.2
  have hgf : 0 < R.γ_flat := lt_of_le_of_lt (abs_nonneg _) heig
  have hgmax : 0 < R.γ_max := by
    by_contra hle
    have h0 : R.γ_max = 0 := le_antisymm (not_lt.mp hle) R.γ_max_nonneg
    have hle0 := R.item2_scales.2.1
    rw [h0, mul_zero] at hle0
    linarith
  have hκ : 0 < R.κ := by
    by_contra hle
    have h0 : R.κ = 0 := le_antisymm (not_lt.mp hle) R.κ_nonneg
    have hle0 := R.item2_scales.2.1
    rw [h0, Real.zero_rpow (by norm_num), zero_mul] at hle0
    linarith
  exact ⟨hgf, hgmax, hκ⟩

theorem RiverValleyLandscape.κ_le_one {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    R.κ ≤ 1 := by
  obtain ⟨_, hgmax, _⟩ := R.pos_of_mem_U hw
  have h1 : R.κ ^ (1 / 32 : ℝ) * R.γ_max ≤ R.γ := R.item2_scales.2.2.1
  have h2 : R.γ ≤ R.γ_max / 200 := R.item2_scales.2.2.2
  have hrpow : R.κ ^ (1 / 32 : ℝ) ≤ 1 / 200 := by nlinarith
  have hle1 : R.κ ^ (1 / 32 : ℝ) ≤ 1 := by linarith
  by_contra hgt
  have hk1 : 1 < R.κ := not_le.mp hgt
  have hpow : 1 < R.κ ^ (1 / 32 : ℝ) := Real.one_lt_rpow hk1 (by norm_num)
  linarith

theorem RiverValleyLandscape.sharpProj_gradient_eq_zero_of_mem {d : ℕ}
    (R : RiverValleyLandscape d) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.M) :
    sharpProj R.v_d w (gradient R.L w) = 0 := by
  obtain ⟨_, halign⟩ := R.exists_align w hw
  have hvu := R.v_d_unit w (R.M_subset_U hw)
  rw [sharpProj_apply_of_norm_eq_one hvu]
  have hgrad : gradient R.L w = ‖gradient R.L w‖ • R.v_d w := by
    have h0 : gradient R.L w ≠ 0 := (R.exists_align w hw).1
    have hnorm : ‖gradient R.L w‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    calc gradient R.L w
        = ‖gradient R.L w‖ • (‖gradient R.L w‖⁻¹ • gradient R.L w) := by
            rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
      _ = ‖gradient R.L w‖ • R.v_d w := by rw [halign]
  rw [hgrad, inner_smul_right, real_inner_self_eq_norm_sq, hvu, one_pow, mul_one, sub_self]

theorem RiverValleyLandscape.hessianOp_flatProj_comm {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) (u : EuclideanSpace ℝ (Fin d)) :
    hessianOp R.L w (flatProj R.v_d w u) = flatProj R.v_d w (hessianOp R.L w u) := by
  have hvu := R.v_d_unit w hw
  have heig := R.v_d_eig w hw
  have hsymm := hessianOp_isSymmetric R.L_contDiff_two w
  rw [flatProj_apply_of_norm_eq_one hvu u, flatProj_apply_of_norm_eq_one hvu (hessianOp R.L w u),
    ContinuousLinearMap.map_smul, heig]
  change ⟪R.v_d w, u⟫ • (hessianEigenvalue R.L _ w ⟨d - 1, _⟩ • R.v_d w) =
    ⟪R.v_d w, hessianOp R.L w u⟫ • R.v_d w
  have hinner : ⟪R.v_d w, hessianOp R.L w u⟫ = ⟪hessianOp R.L w (R.v_d w), u⟫ :=
    (hsymm (R.v_d w) u).symm
  rw [smul_smul, hinner, heig, inner_smul_left, RCLike.conj_to_real, mul_comm]

theorem RiverValleyLandscape.hessianOp_sharpProj_comm {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) (u : EuclideanSpace ℝ (Fin d)) :
    hessianOp R.L w (sharpProj R.v_d w u) = sharpProj R.v_d w (hessianOp R.L w u) := by
  rw [sharpProj_apply, sharpProj_apply, map_sub, R.hessianOp_flatProj_comm hw u]

@[simp]
theorem RiverValleyLandscape.sharpProj_comp_hessianOp_comp_flatProj {d : ℕ}
    (R : RiverValleyLandscape d) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    (sharpProj R.v_d w).comp ((hessianOp R.L w).comp (flatProj R.v_d w)) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ← R.hessianOp_sharpProj_comm hw]
  have hz : sharpProj R.v_d w (flatProj R.v_d w u) = 0 :=
    DFunLike.congr_fun (sharpProj_comp_flatProj R.v_d w) u
  rw [hz, map_zero]

@[simp]
theorem RiverValleyLandscape.flatProj_comp_hessianOp_comp_sharpProj {d : ℕ}
    (R : RiverValleyLandscape d) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U) :
    (flatProj R.v_d w).comp ((hessianOp R.L w).comp (sharpProj R.v_d w)) = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ← R.hessianOp_flatProj_comm hw]
  have hz : flatProj R.v_d w (sharpProj R.v_d w u) = 0 :=
    DFunLike.congr_fun (flatProj_comp_sharpProj R.v_d w) u
  rw [hz, map_zero]

theorem RiverValleyLandscape.grad_norm_le_of_mem_M {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.M) :
    ‖gradient R.L w‖ ≤ R.g_max / 3 := by
  have hs := R.sharpProj_gradient_eq_zero_of_mem hw
  have hf : flatProj R.v_d w (gradient R.L w) = gradient R.L w := by
    have hadd := flatProj_add_sharpProj R.v_d w (gradient R.L w)
    rw [hs, add_zero] at hadd
    exact hadd
  rw [← hf]
  exact R.item1_flatGrad w (R.M_subset_U hw)

/-! ### GD and GD-Momentum Iterations and Linear Interpolation -/

section GDDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One step of vanilla gradient descent with step size $\eta$. -/
noncomputable def gdStep (L : E → ℝ) (η : ℝ) (w : E) : E :=
  w - η • gradient L w

theorem gdStep_def (L : E → ℝ) (η : ℝ) (w : E) :
    gdStep L η w = w - η • gradient L w := by
  rfl

/-- Vanilla gradient descent trajectory `eq: gd` (`tex/preliminaries.tex:116`). -/
noncomputable def gdIter (L : E → ℝ) (η : ℝ) (w₀ : E) (k : ℕ) : E :=
  (gdStep L η)^[k] w₀

theorem gdIter_def (L : E → ℝ) (η : ℝ) (w₀ : E) (k : ℕ) :
    gdIter L η w₀ k = (gdStep L η)^[k] w₀ := by
  rfl

@[simp]
theorem gdIter_zero (L : E → ℝ) (η : ℝ) (w₀ : E) :
    gdIter L η w₀ 0 = w₀ := by
  rw [gdIter_def, Function.iterate_zero, id_eq]

@[simp]
theorem gdIter_succ (L : E → ℝ) (η : ℝ) (w₀ : E) (k : ℕ) :
    gdIter L η w₀ (k + 1) = gdIter L η w₀ k - η • gradient L (gdIter L η w₀ k) := by
  rw [gdIter_def, Function.iterate_succ_apply', ← gdIter_def, gdStep_def]

/-- Vanilla GD coincides with `Optimization.heavyBallIter` at momentum parameter `β = 0`. -/
theorem gdIter_eq_heavyBallIter (L : E → ℝ) (η : ℝ) (w₀ : E) (k : ℕ) :
    gdIter L η w₀ k = Optimization.heavyBallIter (gradient L) η 0 w₀ w₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gdIter_succ, Optimization.heavyBallIter_eq_sub_grad_of_beta_zero, ih]

/-- State pair $(w_k, m_k)$ of GD with normalized heavy-ball momentum `eq: gd momentum`
(`tex/preliminaries.tex:121`). -/
noncomputable def gdmPair (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) : ℕ → E × E
  | 0 => (w₀, m₀)
  | k + 1 =>
    let p := gdmPair L η β w₀ m₀ k
    let m' := β • p.2 + (1 - β) • gradient L p.1
    (p.1 - η • m', m')

/-- Position iterate $w_k$ of GD-M. -/
noncomputable def gdmW (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) : E :=
  (gdmPair L η β w₀ m₀ k).1

/-- Momentum iterate $m_k$ of GD-M. -/
noncomputable def gdmM (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) : E :=
  (gdmPair L η β w₀ m₀ k).2

theorem gdmPair_def (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) :
    gdmPair L η β w₀ m₀ k =
      Nat.rec (w₀, m₀) (fun _ p ↦
        let m' := β • p.2 + (1 - β) • gradient L p.1
        (p.1 - η • m', m')) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gdmPair, ih]

theorem gdmW_def (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) :
    gdmW L η β w₀ m₀ k = (gdmPair L η β w₀ m₀ k).1 := by
  rfl

theorem gdmM_def (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) :
    gdmM L η β w₀ m₀ k = (gdmPair L η β w₀ m₀ k).2 := by
  rfl

@[simp]
theorem gdmW_zero (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) :
    gdmW L η β w₀ m₀ 0 = w₀ := by
  rw [gdmW_def, gdmPair]

@[simp]
theorem gdmM_zero (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) :
    gdmM L η β w₀ m₀ 0 = m₀ := by
  rw [gdmM_def, gdmPair]

@[simp]
theorem gdmM_succ (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) :
    gdmM L η β w₀ m₀ (k + 1) =
      β • gdmM L η β w₀ m₀ k + (1 - β) • gradient L (gdmW L η β w₀ m₀ k) := by
  simp only [gdmM_def, gdmW_def, gdmPair]

@[simp]
theorem gdmW_succ (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) :
    gdmW L η β w₀ m₀ (k + 1) =
      gdmW L η β w₀ m₀ k - η • gdmM L η β w₀ m₀ (k + 1) := by
  simp only [gdmW_def, gdmM_def, gdmPair]

/-- When initialized with $m_0 = 0$, GD-M agrees with `Optimization.heavyBallIter` under the
reparametrization $\alpha = \eta(1 - \beta)$ with `xNeg1 = w₀`. -/
theorem gdmW_eq_heavyBallIter (L : E → ℝ) (η β : ℝ) (w₀ : E) (k : ℕ) :
    gdmW L η β w₀ 0 k =
      Optimization.heavyBallIter (gradient L) (η * (1 - β)) β w₀ w₀ k := by
  suffices h : ∀ n : ℕ,
      gdmW L η β w₀ 0 n =
        Optimization.heavyBallIter (gradient L) (η * (1 - β)) β w₀ w₀ n ∧
      (n = 0 ∨ ∃ k', n = k' + 1 ∧
        -η • gdmM L η β w₀ 0 n =
          Optimization.heavyBallIter (gradient L) (η * (1 - β)) β w₀ w₀ (k' + 1) -
            Optimization.heavyBallIter (gradient L) (η * (1 - β)) β w₀ w₀ k') from
    (h k).1
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihW, ihM⟩ := ih
    have hdiff : -η • gdmM L η β w₀ 0 (k + 1) =
        Optimization.heavyBallIter (gradient L) (η * (1 - β)) β w₀ w₀ (k + 1) -
          Optimization.heavyBallIter (gradient L) (η * (1 - β)) β w₀ w₀ k := by
      rcases ihM with rfl | ⟨k', rfl, hk'⟩
      · simp only [gdmM_succ, gdmM_zero, gdmW_zero, smul_zero, zero_add,
          Optimization.heavyBallIter_one, Optimization.heavyBallIter_zero, sub_self,
          add_zero, sub_sub_cancel_left]
        rw [smul_smul, neg_mul, neg_smul]
      · have hm : -η • (β • gdmM L η β w₀ 0 (k' + 1)) =
            β • (Optimization.heavyBallIter (gradient L) (η * (1 - β)) β w₀ w₀ (k' + 1) -
              Optimization.heavyBallIter (gradient L) (η * (1 - β)) β w₀ w₀ k') := by
          rw [← hk', smul_smul, smul_smul]
          congr 1
          ring
        rw [gdmM_succ, Optimization.heavyBallIter_succ_succ, ihW, smul_add, hm, sub_eq_add_neg,
          sub_eq_add_neg, neg_smul, smul_smul]
        abel
    refine ⟨?_, Or.inr ⟨k, rfl, hdiff⟩⟩
    rw [gdmW_succ, sub_eq_add_neg, ← neg_smul, hdiff, ihW]
    abel

/-- Continuous linear interpolation $w_{k, \tau} = (1 - \tau) w_k + \tau w_{k+1}$
(`eq: interpolation`, `tex/proof.tex:31`). -/
noncomputable def gdmInterp (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) (τ : ℝ) : E :=
  gdmW L η β w₀ m₀ k - (τ * η) • gdmM L η β w₀ m₀ (k + 1)

/-- Linear interpolation for vanilla GD ($\beta = 0$). -/
noncomputable def gdInterp (L : E → ℝ) (η : ℝ) (w₀ : E) (k : ℕ) (τ : ℝ) : E :=
  gdIter L η w₀ k - (τ * η) • gradient L (gdIter L η w₀ k)

theorem gdmInterp_def (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) (τ : ℝ) :
    gdmInterp L η β w₀ m₀ k τ =
      gdmW L η β w₀ m₀ k - (τ * η) • gdmM L η β w₀ m₀ (k + 1) := by
  rfl

theorem gdInterp_def (L : E → ℝ) (η : ℝ) (w₀ : E) (k : ℕ) (τ : ℝ) :
    gdInterp L η w₀ k τ =
      gdIter L η w₀ k - (τ * η) • gradient L (gdIter L η w₀ k) := by
  rfl

@[simp]
theorem gdmInterp_zero (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) :
    gdmInterp L η β w₀ m₀ k 0 = gdmW L η β w₀ m₀ k := by
  simp [gdmInterp_def]

@[simp]
theorem gdmInterp_one (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (k : ℕ) :
    gdmInterp L η β w₀ m₀ k 1 = gdmW L η β w₀ m₀ (k + 1) := by
  simp [gdmInterp_def]

@[simp]
theorem gdInterp_zero (L : E → ℝ) (η : ℝ) (w₀ : E) (k : ℕ) :
    gdInterp L η w₀ k 0 = gdIter L η w₀ k := by
  simp [gdInterp_def]

@[simp]
theorem gdInterp_one (L : E → ℝ) (η : ℝ) (w₀ : E) (k : ℕ) :
    gdInterp L η w₀ k 1 = gdIter L η w₀ (k + 1) := by
  simp [gdInterp_def]

/-- Continuous-time piecewise linear curve $t \mapsto w_{\lfloor t \rfloor, t - \lfloor t \rfloor}$
for $t \ge 0$. -/
noncomputable def gdmCurve (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (t : ℝ) : E :=
  gdmInterp L η β w₀ m₀ ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))

/-- Continuous-time piecewise linear curve for vanilla GD. -/
noncomputable def gdCurve (L : E → ℝ) (η : ℝ) (w₀ : E) (t : ℝ) : E :=
  gdInterp L η w₀ ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))

theorem gdmCurve_def (L : E → ℝ) (η β : ℝ) (w₀ m₀ : E) (t : ℝ) :
    gdmCurve L η β w₀ m₀ t = gdmInterp L η β w₀ m₀ ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ)) := by
  rfl

theorem gdCurve_def (L : E → ℝ) (η : ℝ) (w₀ : E) (t : ℝ) :
    gdCurve L η w₀ t = gdInterp L η w₀ ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ)) := by
  rfl

end GDDefs

/-! ### Companion Matrices, Lyapunov Solution, and Parameter Regimes -/

/-- $2 \times 2$ momentum transition matrix $\boldsymbol{T}(\beta, \eta, \lambda)$ from
`tex/appendix/technical.tex:10-14`. -/
noncomputable def stepTMatrix (β η lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => β
    | 0, 1 => 1 - β
    | 1, 0 => -β * η * lam
    | 1, 1 => 1 - (1 - β) * η * lam

theorem stepTMatrix_def (β η lam : ℝ) :
    stepTMatrix β η lam =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => β
        | 0, 1 => 1 - β
        | 1, 0 => -β * η * lam
        | 1, 1 => 1 - (1 - β) * η * lam := by
  rfl

@[simp]
theorem stepTMatrix_00 (β η lam : ℝ) : stepTMatrix β η lam 0 0 = β := by
  rw [stepTMatrix_def]; rfl

@[simp]
theorem stepTMatrix_01 (β η lam : ℝ) : stepTMatrix β η lam 0 1 = 1 - β := by
  rw [stepTMatrix_def]; rfl

@[simp]
theorem stepTMatrix_10 (β η lam : ℝ) : stepTMatrix β η lam 1 0 = -β * η * lam := by
  rw [stepTMatrix_def]; rfl

@[simp]
theorem stepTMatrix_11 (β η lam : ℝ) : stepTMatrix β η lam 1 1 = 1 - (1 - β) * η * lam := by
  rw [stepTMatrix_def]; rfl

/-- Denominator $D(x) = 2(1+\beta) - (1-\beta)x$ used in the Lyapunov solution and
`prop: sensitivity of P` (`tex/appendix/technical.tex:325` and `momentum_lemmas.tex:1005`). -/
noncomputable def lyapD (β x : ℝ) : ℝ :=
  2 * (1 + β) - (1 - β) * x

theorem lyapD_def (β x : ℝ) : lyapD β x = 2 * (1 + β) - (1 - β) * x := by
  rfl

/-- Sensitivity entry $C(\lambda_1, \lambda_2)$ in `prop: sensitivity of P`
(`tex/appendix/technical.tex:326`). -/
noncomputable def lyapC (β η l1 l2 : ℝ) : ℝ :=
  -(2 / (l1 * l2 * η ^ 2)) *
    (2 * (1 + β) ^ 2 + (β ^ 2 - 1) * (l1 + l2) * η - β * l1 * l2 * η ^ 2)

theorem lyapC_def (β η l1 l2 : ℝ) :
    lyapC β η l1 l2 =
      -(2 / (l1 * l2 * η ^ 2)) *
        (2 * (1 + β) ^ 2 + (β ^ 2 - 1) * (l1 + l2) * η - β * l1 * l2 * η ^ 2) := by
  rfl

/-- Explicit positive-definite solution $\boldsymbol{P}$ of
$\boldsymbol{T}^\top \boldsymbol{P} \boldsymbol{T} - \boldsymbol{P} = -\boldsymbol{I}_2$
(`tex/appendix/momentum_lemmas.tex:896-899`). -/
noncomputable def lyapPMatrix (β η lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let x := η * lam
  let D := lyapD β x
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (2 * (1 - β) + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x) / ((1 - β) ^ 2 * D)
    | 0, 1 => -(β * (2 * β - x)) / ((1 - β) * D)
    | 1, 0 => -(β * (2 * β - x)) / ((1 - β) * D)
    | 1, 1 => -(2 * (-1 + β ^ 2 - β * x)) / (x * (1 - β) * D)

theorem lyapPMatrix_def (β η lam : ℝ) :
    lyapPMatrix β η lam =
      let x := η * lam
      let D := lyapD β x
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (2 * (1 - β) + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x) / ((1 - β) ^ 2 * D)
        | 0, 1 => -(β * (2 * β - x)) / ((1 - β) * D)
        | 1, 0 => -(β * (2 * β - x)) / ((1 - β) * D)
        | 1, 1 => -(2 * (-1 + β ^ 2 - β * x)) / (x * (1 - β) * D) := by
  rfl

@[simp]
theorem lyapPMatrix_00 (β η lam : ℝ) :
    lyapPMatrix β η lam 0 0 =
      (2 * (1 - β) + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * (η * lam)) /
        ((1 - β) ^ 2 * lyapD β (η * lam)) := by
  rw [lyapPMatrix_def]; rfl

@[simp]
theorem lyapPMatrix_01 (β η lam : ℝ) :
    lyapPMatrix β η lam 0 1 =
      -(β * (2 * β - η * lam)) / ((1 - β) * lyapD β (η * lam)) := by
  rw [lyapPMatrix_def]; rfl

@[simp]
theorem lyapPMatrix_10 (β η lam : ℝ) :
    lyapPMatrix β η lam 1 0 =
      -(β * (2 * β - η * lam)) / ((1 - β) * lyapD β (η * lam)) := by
  rw [lyapPMatrix_def]; rfl

@[simp]
theorem lyapPMatrix_11 (β η lam : ℝ) :
    lyapPMatrix β η lam 1 1 =
      -(2 * (-1 + β ^ 2 - β * (η * lam))) /
        ((η * lam) * (1 - β) * lyapD β (η * lam)) := by
  rw [lyapPMatrix_def]; rfl

/-- Polynomial multiplier $\mathsf{A}(\beta)$ in `thm: main formal`
(`tex/appendix/momentum_lemmas.tex:11`). -/
noncomputable def paramA (β : ℝ) : ℝ :=
  16 * (1 + β) / (1 - β) * (2 + 5 * (1 + β) / (1 - β)) *
    (8 / (1 - β) ^ 3 + 3) ^ 2 *
    (2 + 4 * (1 + β) / (1 - β) + 5 * (1 + β) ^ 2 / (1 - β) ^ 2)

/-- Polynomial multiplier $\mathsf{B}(\beta)$ in `thm: main formal`
(`tex/appendix/momentum_lemmas.tex:12`). -/
noncomputable def paramB (β : ℝ) : ℝ :=
  2 * Real.sqrt (16 / (1 - β) ^ 3 + 6) * (10 / (1 - β) + 1) * (2 / (1 - β))

/-- Polynomial multiplier $\mathsf{C}(\beta)$ in `thm: main formal`
(`tex/appendix/momentum_lemmas.tex:12`). -/
noncomputable def paramC (β : ℝ) : ℝ :=
  1 + 5 * (1 + β) / (1 - β)

/-- Constant $\mathsf{D}_1(\beta)$ in `thm: main formal`
(`tex/appendix/momentum_lemmas.tex:13`). -/
noncomputable def paramD1 (β : ℝ) : ℝ :=
  2 * (1 + paramA β + paramB β)

/-- Constant $\mathsf{D}_2(\beta)$ in `thm: main formal`
(`tex/appendix/momentum_lemmas.tex:13`). -/
noncomputable def paramD2 (β : ℝ) : ℝ :=
  8 * (1 + 6 * paramC β) * (1 + β) / (1 - β)

/-- Small perturbation scale $\varsigma(\beta)$ in `eq: varsigma`
(`tex/appendix/momentum_lemmas.tex:17`). -/
noncomputable def paramS (β κ γ_flat γ_max : ℝ) : ℝ :=
  paramD1 β * κ ^ (3 / 16 : ℝ) + paramD2 β * (γ_flat / γ_max)

/-- Discriminant cubic $R(\beta)$ in `tex/appendix/momentum_lemmas.tex:2508-2509`. -/
noncomputable def polyR (a β : ℝ) : ℝ :=
  (a ^ 2 + 2 * a - 4) * β ^ 3 - (a ^ 2 + 4 * a - 4) * β ^ 2 +
    (-a ^ 2 + 6 * a - 5) * β + (a ^ 2 - 4 * a + 3)

theorem paramA_def (β : ℝ) :
    paramA β =
      16 * (1 + β) / (1 - β) * (2 + 5 * (1 + β) / (1 - β)) *
        (8 / (1 - β) ^ 3 + 3) ^ 2 *
        (2 + 4 * (1 + β) / (1 - β) + 5 * (1 + β) ^ 2 / (1 - β) ^ 2) := by
  rfl

theorem paramB_def (β : ℝ) :
    paramB β =
      2 * Real.sqrt (16 / (1 - β) ^ 3 + 6) * (10 / (1 - β) + 1) * (2 / (1 - β)) := by
  rfl

theorem paramC_def (β : ℝ) :
    paramC β = 1 + 5 * (1 + β) / (1 - β) := by
  rfl

theorem paramD1_def (β : ℝ) :
    paramD1 β = 2 * (1 + paramA β + paramB β) := by
  rfl

theorem paramD2_def (β : ℝ) :
    paramD2 β = 8 * (1 + 6 * paramC β) * (1 + β) / (1 - β) := by
  rfl

theorem paramS_def (β κ γ_flat γ_max : ℝ) :
    paramS β κ γ_flat γ_max =
      paramD1 β * κ ^ (3 / 16 : ℝ) + paramD2 β * (γ_flat / γ_max) := by
  rfl

theorem polyR_def (a β : ℝ) :
    polyR a β =
      (a ^ 2 + 2 * a - 4) * β ^ 3 - (a ^ 2 + 4 * a - 4) * β ^ 2 +
        (-a ^ 2 + 6 * a - 5) * β + (a ^ 2 - 4 * a + 3) := by
  rfl

/-- Step-size interval $\mathcal{I}_1(\beta)$ (`tex/appendix/momentum_lemmas.tex:26`). -/
noncomputable def intervalI1 (β γ_max κ : ℝ) : Set ℝ :=
  Set.Ioo (κ ^ (1 / 32 : ℝ) / γ_max) ((2 * (1 + β) - κ ^ (1 / 16 : ℝ)) / ((1 - β) * γ_max))

/-- Step-size interval $\mathcal{I}_2(\beta)$ (`tex/appendix/momentum_lemmas.tex:27`). -/
noncomputable def intervalI2 (β γ_flat : ℝ) : Set ℝ :=
  Set.Ioo 0 (1 / (16 * (1 + 6 * paramC β) * γ_flat))

/-- Step-size interval $\mathcal{I}_3(\beta)$ (`tex/appendix/momentum_lemmas.tex:28`). -/
noncomputable def intervalI3 (β γ_flat : ℝ) : Set ℝ :=
  Set.Ioo 0 ((1 - β) / ((8 * β * paramC β + 2 * β * (1 + 6 * paramC β)) * γ_flat))

/-- Exact upper endpoint multiplier of $\mathcal{I}_4(\beta)$ from `eq: cI 4 upper`
(`tex/appendix/momentum_lemmas.tex:2520-2521` and footnote 1 on line 24). -/
noncomputable def i4UpperFactor (β s : ℝ) : ℝ :=
  let a := 1 / s
  (1 - β) * ((1 + β) * (a * (1 - β) - 1) + Real.sqrt ((1 + β) * polyR a β)) /
    (a * (1 - β) ^ 3 + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1))

/-- Step-size interval $\mathcal{I}_4(\beta)$ (`tex/appendix/momentum_lemmas.tex:29-37, 2520`). -/
noncomputable def intervalI4 (β γ_max γ_flat κ : ℝ) : Set ℝ :=
  Set.Ioo
    ((paramD1 β * κ ^ (5 / 32 : ℝ) + paramD2 β * κ ^ (15 / 32 : ℝ)) * (2 / γ_max))
    (i4UpperFactor β (paramS β κ γ_flat γ_max) / γ_max)

/-- Admissible learning-rate interval $\mathcal{I}(\beta) = \mathcal{I}_1 \cap \mathcal{I}_2 \cap
\mathcal{I}_3 \cap \mathcal{I}_4$ (`tex/appendix/momentum_lemmas.tex:24`). -/
noncomputable def intervalI (β γ_max γ_flat κ : ℝ) : Set ℝ :=
  intervalI1 β γ_max κ ∩ intervalI2 β γ_flat ∩
    intervalI3 β γ_flat ∩ intervalI4 β γ_max γ_flat κ

theorem intervalI1_def (β γ_max κ : ℝ) :
    intervalI1 β γ_max κ =
      Set.Ioo (κ ^ (1 / 32 : ℝ) / γ_max)
        ((2 * (1 + β) - κ ^ (1 / 16 : ℝ)) / ((1 - β) * γ_max)) := by
  rfl

theorem intervalI2_def (β γ_flat : ℝ) :
    intervalI2 β γ_flat = Set.Ioo 0 (1 / (16 * (1 + 6 * paramC β) * γ_flat)) := by
  rfl

theorem intervalI3_def (β γ_flat : ℝ) :
    intervalI3 β γ_flat =
      Set.Ioo 0 ((1 - β) / ((8 * β * paramC β + 2 * β * (1 + 6 * paramC β)) * γ_flat)) := by
  rfl

theorem i4UpperFactor_def (β s : ℝ) :
    i4UpperFactor β s =
      let a := 1 / s
      (1 - β) * ((1 + β) * (a * (1 - β) - 1) + Real.sqrt ((1 + β) * polyR a β)) /
        (a * (1 - β) ^ 3 + (2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1)) := by
  rfl

theorem intervalI4_def (β γ_max γ_flat κ : ℝ) :
    intervalI4 β γ_max γ_flat κ =
      Set.Ioo
        ((paramD1 β * κ ^ (5 / 32 : ℝ) + paramD2 β * κ ^ (15 / 32 : ℝ)) * (2 / γ_max))
        (i4UpperFactor β (paramS β κ γ_flat γ_max) / γ_max) := by
  rfl

theorem intervalI_def (β γ_max γ_flat κ : ℝ) :
    intervalI β γ_max γ_flat κ =
      intervalI1 β γ_max κ ∩ intervalI2 β γ_flat ∩
        intervalI3 β γ_flat ∩ intervalI4 β γ_max γ_flat κ := by
  rfl

/-- Post-transient iteration index $k_\star$ (`tex/appendix/momentum_lemmas.tex:41`). -/
noncomputable def postTransientKStar (β η γ_flat : ℝ) : ℕ :=
  Int.toNat (max 0 ⌈Real.log (β * η * γ_flat / (1 - β)) / Real.log β⌉)

theorem postTransientKStar_def (β η γ_flat : ℝ) :
    postTransientKStar β η γ_flat =
      Int.toNat (max 0 ⌈Real.log (β * η * γ_flat / (1 - β)) / Real.log β⌉) := by
  rfl

/-- Leading explicit term of $\epsilon(\beta)$ in `thm: main formal`
(`tex/appendix/momentum_lemmas.tex:48`). -/
noncomputable def gdmEpsLeading (β η γ_flat κ : ℝ) : ℝ :=
  9 * κ + (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)) * (η * γ_flat)

/-- Auxiliary contraction sequence $\underline{q}_k$ (`tex/appendix/momentum_lemmas.tex:269`). -/
noncomputable def qUnderSeq (β η γ_flat : ℝ) (k : ℕ) : ℝ :=
  2 * η * γ_flat *
    (1 + 2 * paramC β * (1 + 4 * η * γ_flat * (1 + 6 * paramC β))) *
    (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j

/-- Auxiliary moving-average error sequence $b_k$ (`tex/appendix/momentum_lemmas.tex:268`). -/
noncomputable def bSeq (β η γ_flat : ℝ) (k : ℕ) : ℝ :=
  8 * β * paramC β * η * γ_flat *
    ∑ j ∈ Finset.range (k + 1),
      β ^ j * (1 + 2 * η * γ_flat * (1 + 6 * paramC β)) ^ j

/-- Endpoint dominance constant $c_{\mathrm{end}} = 3\mathsf{B}(\beta)\kappa^{3/4}$
(`tex/appendix/momentum_lemmas.tex:322, 544`). -/
noncomputable def cEnd (β κ : ℝ) : ℝ :=
  3 * paramB β * κ ^ (3 / 4 : ℝ)

/-- Interpolated dominance constant $c_{\mathrm{int}} = 6\mathsf{B}(\beta)\kappa^{3/4}$
(`tex/appendix/momentum_lemmas.tex:267`). -/
noncomputable def cInt (β κ : ℝ) : ℝ :=
  6 * paramB β * κ ^ (3 / 4 : ℝ)

/-- Sharp-direction contraction factor $\overline{q}_k$ (`tex/appendix/momentum_lemmas.tex:325`). -/
noncomputable def qBarTerm (β η lam : ℝ) : ℝ :=
  ((2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * (η * lam) ^ 2 +
    2 * (1 - β ^ 2) * (η * lam) + 2 * (1 - β) ^ 2 * (1 + β)) /
    (η * lam * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * (η * lam)))

/-- Sharp-direction contraction factor $\overline{q}_k$ across all $d - 1$ sharp eigenvalues
(`tex/appendix/momentum_lemmas.tex:325`). -/
noncomputable def qBar {d : ℕ} (hd : 2 ≤ d) (β η : ℝ) (lam : Fin (d - 1) → ℝ) : ℝ :=
  (Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    (fun i ↦ qBarTerm β η (lam i)))⁻¹

theorem gdmEpsLeading_def (β η γ_flat κ : ℝ) :
    gdmEpsLeading β η γ_flat κ =
      9 * κ + (6 * (1 + 6 * paramC β) + 4 + 100 * β * paramC β / (1 - β)) *
        (η * γ_flat) := by
  rfl

theorem qUnderSeq_def (β η γ_flat : ℝ) (k : ℕ) :
    qUnderSeq β η γ_flat k =
      2 * η * γ_flat *
        (1 + 2 * paramC β * (1 + 4 * η * γ_flat * (1 + 6 * paramC β))) *
        (1 - β) * ∑ j ∈ Finset.range (k + 1), β ^ j := by
  rfl

theorem bSeq_def (β η γ_flat : ℝ) (k : ℕ) :
    bSeq β η γ_flat k =
      8 * β * paramC β * η * γ_flat *
        ∑ j ∈ Finset.range (k + 1),
          β ^ j * (1 + 2 * η * γ_flat * (1 + 6 * paramC β)) ^ j := by
  rfl

theorem cEnd_def (β κ : ℝ) :
    cEnd β κ = 3 * paramB β * κ ^ (3 / 4 : ℝ) := by
  rfl

theorem cInt_def (β κ : ℝ) :
    cInt β κ = 6 * paramB β * κ ^ (3 / 4 : ℝ) := by
  rfl

theorem qBarTerm_def (β η lam : ℝ) :
    qBarTerm β η lam =
      ((2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * (η * lam) ^ 2 +
        2 * (1 - β ^ 2) * (η * lam) + 2 * (1 - β) ^ 2 * (1 + β)) /
        (η * lam * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * (η * lam))) := by
  rfl

theorem qBar_def {d : ℕ} (hd : 2 ≤ d) (β η : ℝ) (lam : Fin (d - 1) → ℝ) :
    qBar hd β η lam =
      (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i ↦ qBarTerm β η (lam i)))⁻¹ := by
  rfl

end Papers.arxiv_2609_30957

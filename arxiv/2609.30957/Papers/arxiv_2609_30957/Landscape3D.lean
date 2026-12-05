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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2609_30957.Defs

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Explicit 3D River-Valley Loss Landscape

This module constructs an explicit 3-dimensional non-degenerate `RiverValleyLandscape 3`
inhabitant for arXiv:2609.30957v1:
$$L_\mu(x, y, z) = 2 x^2 + y^2 - z + \mu x y \sin z \qquad (|\mu| \le 200^{-40})$$
on `EuclideanSpace ℝ (Fin 3)` with river $\mathcal{M} = \{w : w_0 = w_1 = 0\}$ and neighborhood
$\mathcal{U} = \{w : w_0^2 + w_1^2 < 25^2\}$.

## Main declarations

- `Papers.arxiv_2609_30957.loss3D`, `Papers.arxiv_2609_30957.loss3D_contDiff`,
  `Papers.arxiv_2609_30957.gradient_loss3D`, `Papers.arxiv_2609_30957.hessMat3D`,
  `Papers.arxiv_2609_30957.hessianOp_loss3D`: explicit 3D loss function and its derivatives.
- `Papers.arxiv_2609_30957.river3D`, `Papers.arxiv_2609_30957.isEmbeddedSubmanifold_river3D`,
  `Papers.arxiv_2609_30957.valley3D`, `Papers.arxiv_2609_30957.isOpen_valley3D`,
  `Papers.arxiv_2609_30957.ball_subset_valley3D`: 1-dimensional river submanifold and open
  neighborhood.
- `Papers.arxiv_2609_30957.vd3D`, `Papers.arxiv_2609_30957.norm_vd3D`,
  `Papers.arxiv_2609_30957.vd3D_eq_of_mem_river3D`,
  `Papers.arxiv_2609_30957.vd3D_contDiffOn`: smooth unit bottom-eigenvector field on
  `valley3D`.
- `Papers.arxiv_2609_30957.landscape3D`: concrete `RiverValleyLandscape 3` bundle and its
  `@[simp]` accessors.

## Source correspondence

- `tex/preliminaries.tex:24-69` (`ass: existence`, `ass: regularity`, river-valley definition)
- `tex/appendix/technical.tex:494-499` (`lem: change of projection to the river`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30957

open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Explicit 3D Loss, Gradient, Hessian, and Third-Derivative Bound -/

/-- Explicit 3-dimensional river-valley loss function
$L_\mu(x, y, z) = 2x^2 + y^2 - z + \mu x y \sin z$. -/
noncomputable def loss3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * w 0 ^ 2 + w 1 ^ 2 - w 2 + μ * w 0 * w 1 * Real.sin (w 2)

theorem loss3D_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    loss3D μ w = 2 * w 0 ^ 2 + w 1 ^ 2 - w 2 + μ * w 0 * w 1 * Real.sin (w 2) := by rfl

private lemma contDiff_coord3D (i : Fin 3) :
    ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The explicit 3-dimensional loss `loss3D μ` is $C^\infty$-smooth on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem loss3D_contDiff (μ : ℝ) : ContDiff ℝ ∞ (loss3D μ) := by
  have h0 := contDiff_coord3D 0; have h1 := contDiff_coord3D 1; have h2 := contDiff_coord3D 2
  exact (((contDiff_const.mul (h0.pow 2)).add (h1.pow 2)).sub h2).add
    (((contDiff_const.mul h0).mul h1).mul (Real.contDiff_sin.comp h2))

/-- Explicit gradient vector field of `loss3D μ` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def gradient3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![4 * w 0 + μ * w 1 * Real.sin (w 2), 2 * w 1 + μ * w 0 * Real.sin (w 2),
    -1 + μ * w 0 * w 1 * Real.cos (w 2)]

theorem gradient3D_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    gradient3D μ w = WithLp.toLp 2 ![4 * w 0 + μ * w 1 * Real.sin (w 2),
      2 * w 1 + μ * w 0 * Real.sin (w 2), -1 + μ * w 0 * w 1 * Real.cos (w 2)] := by rfl

private lemma norm_proj3D_le_one (i : Fin 3) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; change ‖v i‖ ≤ ‖v‖; rw [Real.norm_eq_abs]
    refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma hasFDerivAt_loss3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (loss3D μ)
      ((4 * w 0 + μ * w 1 * Real.sin (w 2)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * w 1 + μ * w 0 * Real.sin (w 2)) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (-1 + μ * w 0 * w 1 * Real.cos (w 2)) • EuclideanSpace.proj (𝕜 := ℝ) 2) w := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have h0 := (p 0).hasFDerivAt (x := w); have h1 := (p 1).hasFDerivAt (x := w)
  have h2 := (p 2).hasFDerivAt (x := w)
  have h0sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * x 0 ^ 2) ((4 * w 0) • p 0) w :=
    ((h0.pow 2).const_mul 2).congr_fderiv (by ext v; simp [p]; ring)
  have h1sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 ^ 2) ((2 * w 1) • p 1) w :=
    (h1.pow 2).congr_fderiv (by ext v; simp [p])
  have h01 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ μ * x 0 * x 1)
      ((μ * w 1) • p 0 + (μ * w 0) • p 1) w :=
    ((h0.const_mul μ).mul h1).congr_fderiv (by ext v; simp [p]; ring)
  exact (((h0sq.add h1sq).sub h2).add (h01.mul h2.sin)).congr_fderiv (by ext v; simp [p]; ring)

private lemma hasGradientAt_loss3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (loss3D μ) (gradient3D μ w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasFDerivAt_loss3D μ w).congr_fderiv
    (by ext v; simp [gradient3D, PiLp.inner_apply, Fin.sum_univ_three]; ring)

/-- Explicit formula for `gradient (loss3D μ) w`. -/
theorem gradient_loss3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    gradient (loss3D μ) w = WithLp.toLp 2 ![4 * w 0 + μ * w 1 * Real.sin (w 2),
      2 * w 1 + μ * w 0 * Real.sin (w 2), -1 + μ * w 0 * w 1 * Real.cos (w 2)] :=
  (hasGradientAt_loss3D μ w).gradient

private lemma gradient_loss3D_eq_gradient3D (μ : ℝ) : gradient (loss3D μ) = gradient3D μ :=
  funext (hasGradientAt_loss3D μ · |>.gradient)

/-- Explicit $3 \times 3$ Hessian matrix of `loss3D μ` at `w`. -/
noncomputable def hessMat3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 | 0, 1 => μ * Real.sin (w 2) | 0, 2 => μ * w 1 * Real.cos (w 2)
    | 1, 0 => μ * Real.sin (w 2) | 1, 1 => 2 | 1, 2 => μ * w 0 * Real.cos (w 2)
    | 2, 0 => μ * w 1 * Real.cos (w 2) | 2, 1 => μ * w 0 * Real.cos (w 2)
    | 2, 2 => -μ * w 0 * w 1 * Real.sin (w 2)

theorem hessMat3D_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    hessMat3D μ w = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 4 | 0, 1 => μ * Real.sin (w 2) | 0, 2 => μ * w 1 * Real.cos (w 2)
      | 1, 0 => μ * Real.sin (w 2) | 1, 1 => 2 | 1, 2 => μ * w 0 * Real.cos (w 2)
      | 2, 0 => μ * w 1 * Real.cos (w 2) | 2, 1 => μ * w 0 * Real.cos (w 2)
      | 2, 2 => -μ * w 0 * w 1 * Real.sin (w 2) := by rfl

private lemma toEuclideanCLM_apply_coord {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) (i : n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A v i = ∑ j, A i j * v j := by
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

private noncomputable def basisOp3D (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i 1)

private lemma norm_basisOp3D_le_one (i j : Fin 3) : ‖basisOp3D i j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; change ‖v j • EuclideanSpace.single i 1‖ ≤ ‖v‖
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_proj3D_le_one j))

private noncomputable def diag420CLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![4, 2, 0])

private lemma hasFDerivAt_gradient3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (gradient3D μ) (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessMat3D μ w)) w := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have h0 := (p 0).hasFDerivAt (x := w); have h1 := (p 1).hasFDerivAt (x := w)
  have h2 := (p 2).hasFDerivAt (x := w)
  let dg0 := 4 • p 0 + (μ * Real.sin (w 2)) • p 1 + (μ * w 1 * Real.cos (w 2)) • p 2
  let dg1 := (μ * Real.sin (w 2)) • p 0 + 2 • p 1 + (μ * w 0 * Real.cos (w 2)) • p 2
  let dg2 := (μ * w 1 * Real.cos (w 2)) • p 0 + (μ * w 0 * Real.cos (w 2)) • p 1 +
    (-μ * w 0 * w 1 * Real.sin (w 2)) • p 2
  have hg0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 4 * x 0 + μ * x 1 * Real.sin (x 2))
      dg0 w := ((h0.const_mul 4).add ((h1.const_mul μ).mul h2.sin)).congr_fderiv
        (by ext v; simp [dg0, p]; ring)
  have hg1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * x 1 + μ * x 0 * Real.sin (x 2))
      dg1 w := ((h1.const_mul 2).add ((h0.const_mul μ).mul h2.sin)).congr_fderiv
        (by ext v; simp [dg1, p]; ring)
  have hg2 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ -1 + μ * x 0 * x 1 * Real.cos (x 2)) dg2 w := by
    have h01 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ μ * x 0 * x 1)
        ((μ * w 1) • p 0 + (μ * w 0) • p 1) w :=
      ((h0.const_mul μ).mul h1).congr_fderiv (by ext v; simp [p]; ring)
    exact ((hasFDerivAt_const (-1 : ℝ) w).add (h01.mul h2.cos)).congr_fderiv
      (by ext v; simp [dg2, p]; ring)
  have hgPi : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ![4 * x 0 + μ * x 1 * Real.sin (x 2),
        2 * x 1 + μ * x 0 * Real.sin (x 2), -1 + μ * x 0 * x 1 * Real.cos (x 2)])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with | 0 => dg0 | 1 => dg1 | 2 => dg2) w :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
  let e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  refine (e.hasFDerivAt.comp w hgPi).congr_fderiv ?_
  ext v i; change _ = (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessMat3D μ w) v) i
  rw [toEuclideanCLM_apply_coord, Fin.sum_univ_three]
  fin_cases i <;> simp [e, hessMat3D, dg0, dg1, dg2, p]

/-- Explicit matrix formula for `hessianOp (loss3D μ) w`. -/
theorem hessianOp_loss3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    hessianOp (loss3D μ) w = Matrix.toEuclideanCLM (𝕜 := ℝ) (hessMat3D μ w) := by
  rw [hessianOp_def, gradient_loss3D_eq_gradient3D]
  exact (hasFDerivAt_gradient3D μ w).fderiv

private lemma hessianOp_loss3D_decomp (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    hessianOp (loss3D μ) w =
      diag420CLM +
        (μ * Real.sin (w 2)) • (basisOp3D 0 1 + basisOp3D 1 0) +
        (μ * w 1 * Real.cos (w 2)) • (basisOp3D 0 2 + basisOp3D 2 0) +
        (μ * w 0 * Real.cos (w 2)) • (basisOp3D 1 2 + basisOp3D 2 1) +
        (-μ * w 0 * w 1 * Real.sin (w 2)) • basisOp3D 2 2 := by
  rw [hessianOp_loss3D]
  ext v i
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessMat3D μ w) v) i = _
  rw [toEuclideanCLM_apply_coord, Fin.sum_univ_three]
  (fin_cases i <;>
    simp [diag420CLM, basisOp3D, hessMat3D, toEuclideanCLM_apply_coord, Fin.sum_univ_three,
      EuclideanSpace.single]); ring

/-! ### River Submanifold and Open Neighborhood -/

/-- One-dimensional river submanifold $\mathcal{M} = \{w \in \mathbb{R}^3 : w_0 = 0, w_1 = 0\}$. -/
def river3D : Set (EuclideanSpace ℝ (Fin 3)) := {w | w 0 = 0 ∧ w 1 = 0}

theorem river3D_def : river3D = {w : EuclideanSpace ℝ (Fin 3) | w 0 = 0 ∧ w 1 = 0} := by rfl

@[simp]
theorem mem_river3D_iff (w : EuclideanSpace ℝ (Fin 3)) : w ∈ river3D ↔ w 0 = 0 ∧ w 1 = 0 := by rfl

/-- Open neighborhood $\mathcal{U} = \{w \in \mathbb{R}^3 : w_0^2 + w_1^2 < 25^2\}$ around
`river3D`. -/
def valley3D : Set (EuclideanSpace ℝ (Fin 3)) := {w | w 0 ^ 2 + w 1 ^ 2 < 25 ^ 2}

theorem valley3D_def :
    valley3D = {w : EuclideanSpace ℝ (Fin 3) | w 0 ^ 2 + w 1 ^ 2 < 25 ^ 2} := by rfl

@[simp]
theorem mem_valley3D_iff (w : EuclideanSpace ℝ (Fin 3)) :
    w ∈ valley3D ↔ w 0 ^ 2 + w 1 ^ 2 < 25 ^ 2 := by rfl

/-- The neighborhood `valley3D` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_valley3D : IsOpen valley3D :=
  isOpen_lt (((contDiff_coord3D 0).continuous.pow 2).add ((contDiff_coord3D 1).continuous.pow 2))
    continuous_const

/-- The river `river3D` is contained in `valley3D`. -/
theorem river3D_subset_valley3D : river3D ⊆ valley3D := fun _ hw ↦ by
  rw [mem_river3D_iff] at hw; rw [mem_valley3D_iff, hw.1, hw.2]; norm_num

/-- Every ball of radius `24 = 6 * 4 / 1` centered on `river3D` lies inside `valley3D`. -/
theorem ball_subset_valley3D {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ river3D) :
    Metric.ball w (6 * 4 / 1) ⊆ valley3D := fun u hu ↦ by
  rw [mem_river3D_iff] at hw; rw [Metric.mem_ball, dist_eq_norm] at hu
  have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ ‖u - w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, hw.1, hw.2, sub_zero]; nlinarith [sq_nonneg (u 2 - w 2)]
  have hlt : ‖u - w‖ ^ 2 < 24 ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (u - w)]) (by norm_num at hu; exact hu)
  rw [mem_valley3D_iff]; linarith [show (24 : ℝ) ^ 2 < 25 ^ 2 by norm_num]

private noncomputable def sliceCLE3D :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  { toFun := fun w ↦ (fun _ ↦ w 2, fun i ↦ if i = 0 then w 0 else w 1)
    invFun := fun p ↦ WithLp.toLp 2 ![p.2 0, p.2 1, p.1 0]
    map_add' := fun _ _ ↦ by ext i <;> fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i <;> fin_cases i <;> simp
    left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
    right_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i; simp)
      (funext fun i ↦ by fin_cases i <;> simp)
    continuous_toFun :=
      (continuous_pi fun _ ↦ (contDiff_coord3D 2).continuous).prodMk (continuous_pi fun i ↦ by
        fin_cases i; exacts [(contDiff_coord3D 0).continuous, (contDiff_coord3D 1).continuous])
    continuous_invFun := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop) }

/-- The river `river3D` is a 1-dimensional $C^\infty$ embedded submanifold of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isEmbeddedSubmanifold_river3D :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 1 river3D := by
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 1 → ℝ) (G := Fin 2 → ℝ)
    (by simp) (by simp) fun y _ ↦ ⟨sliceCLE3D.toHomeomorph.toOpenPartialHomeomorph,
      Set.mem_univ y, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_
    simp only [Homeomorph.toOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, mem_river3D_iff]
    exact ⟨fun ⟨hz0, hz1⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [sliceCLE3D, *],
      fun h ↦ ⟨by simpa [sliceCLE3D] using congrFun h 0,
        by simpa [sliceCLE3D] using congrFun h 1⟩⟩
  · exact (sliceCLE3D.contDiff.contMDiff.contMDiffOn :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) ∞ _ _)
  · exact (sliceCLE3D.symm.contDiff.contMDiff.contMDiffOn :
      ContMDiffOn 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ _ _)

/-! ### Numeric Scale Helpers and Block Bounds on `valley3D` -/

private lemma inv200_pow_le {k m : ℕ} (hkm : k ≤ m) :
    (200 : ℝ)⁻¹ ^ m ≤ (200 : ℝ)⁻¹ ^ k := by
  rw [← Nat.add_sub_cancel' hkm, pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))

private lemma abs_mu_le_inv_pow4 {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    |μ| ≤ 1 / 1600000000 := by
  have h1 := hμ.trans (inv200_pow_le (k := 4) (m := 40) (by norm_num))
  linarith [show (200 : ℝ)⁻¹ ^ 4 = 1 / 1600000000 by norm_num]

private lemma abs_coord_le_25_of_mem_valley3D {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ valley3D) : |w 0| ≤ 25 ∧ |w 1| ≤ 25 := by
  rw [mem_valley3D_iff] at hw
  have h0 : w 0 ^ 2 ≤ 25 ^ 2 := by nlinarith [sq_nonneg (w 1)]
  have h1 : w 1 ^ 2 ≤ 25 ^ 2 := by nlinarith [sq_nonneg (w 0)]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa [sq_abs] using h0),
    (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa [sq_abs] using h1)⟩

private noncomputable def blockA3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 | 0, 1 => μ * Real.sin (w 2) | 1, 0 => μ * Real.sin (w 2) | 1, 1 => 2

private noncomputable def blockB3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ * w 1 * Real.cos (w 2), μ * w 0 * Real.cos (w 2)]

private noncomputable def blockC3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -μ * w 0 * w 1 * Real.sin (w 2)

private noncomputable def detM3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 - blockC3D μ w) * (2 - blockC3D μ w) - (μ * Real.sin (w 2)) ^ 2

private noncomputable def invMat2 (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let d := detM3D μ w; let c := blockC3D μ w; let a := μ * Real.sin (w 2)
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (2 - c) / d | 0, 1 => -a / d | 1, 0 => -a / d | 1, 1 => (4 - c) / d

private lemma norm_blockB3D_le (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    ‖blockB3D μ w‖ ≤ |μ| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
  have hsq : ‖blockB3D μ w‖ ^ 2 ≤ (|μ| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [blockB3D, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [mul_pow (|μ|), sq_abs, Real.sq_sqrt (by positivity)]
    have hb : ∀ x : ℝ, (μ * x * Real.cos (w 2)) ^ 2 ≤ μ ^ 2 * x ^ 2 := fun x ↦ by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left (Real.cos_sq_le_one _)
        (sq_nonneg _)).trans_eq (by ring)
    linarith [hb (w 0), hb (w 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma norm_blockB3D_le_25 (μ : ℝ) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    ‖blockB3D μ w‖ ≤ 25 * |μ| := by
  rw [mem_valley3D_iff] at hw
  have hs : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ≤ 25 := Real.sqrt_le_iff.mpr ⟨by positivity, hw.le⟩
  exact (norm_blockB3D_le μ w).trans (by nlinarith [abs_nonneg μ])

private lemma abs_blockC3D_le (μ : ℝ) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    |blockC3D μ w| ≤ 625 * |μ| := by
  obtain ⟨hx, hy⟩ := abs_coord_le_25_of_mem_valley3D hw
  have hsin : |Real.sin (w 2)| ≤ 1 := Real.abs_sin_le_one (w 2)
  rw [blockC3D, abs_mul, abs_mul, abs_mul, abs_neg]
  exact (show |μ| * |w 0| * |w 1| * |Real.sin (w 2)| ≤ |μ| * 25 * 25 * 1 by gcongr).trans_eq
    (by ring)

private lemma block_bounds_valley3D {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    |μ * Real.sin (w 2)| ≤ 1 / 4 ∧ |blockC3D μ w| ≤ 1 / 4 ∧ 6 ≤ detM3D μ w := by
  have hmu4 := abs_mu_le_inv_pow4 hμ
  have ha : |μ * Real.sin (w 2)| ≤ 1 / 4 := by
    rw [abs_mul]
    linarith [mul_le_mul hmu4 (Real.abs_sin_le_one (w 2)) (abs_nonneg _) (by norm_num)]
  have hc : |blockC3D μ w| ≤ 1 / 4 := (abs_blockC3D_le μ hw).trans (by linarith)
  have hc_abs := abs_le.mp hc; have ha_abs := abs_le.mp ha
  exact ⟨ha, hc, by rw [detM3D]; nlinarith [hc_abs.1, hc_abs.2, ha_abs.1, ha_abs.2]⟩

private lemma norm_invMat2_le_two {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (invMat2 μ w)‖ ≤ 2 := by
  obtain ⟨ha, hc, hdet⟩ := block_bounds_valley3D hμ hw
  have ha_abs := abs_le.mp ha; have hc_abs := abs_le.mp hc
  have hdet_pos : 0 < detM3D μ w := by linarith
  have hsq : ∀ i j : Fin 2, invMat2 μ w i j ^ 2 ≤ 1 := fun i j ↦ by
    rw [← sq_abs, ← one_pow 2]
    refine (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr ?_
    fin_cases i <;> fin_cases j <;>
      simp only [invMat2, Matrix.of_apply, abs_div, abs_of_pos hdet_pos, abs_neg] <;>
      exact (div_le_one hdet_pos).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hrow : ∀ a b x y : ℝ, a ^ 2 ≤ 1 → b ^ 2 ≤ 1 →
      (a * x + b * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun a b x y ha1 hb1 ↦ by
    nlinarith [sq_nonneg (a * x - b * y), mul_le_mul_of_nonneg_right ha1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right hb1 (sq_nonneg y)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [toEuclideanCLM_apply_coord, Fin.sum_univ_two]
  linarith [hrow _ _ (v 0) (v 1) (hsq 0 0) (hsq 0 1), hrow _ _ (v 0) (v 1) (hsq 1 0) (hsq 1 1)]

private lemma invMat2_mulVec_cancel {μ : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hd : detM3D μ w ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (invMat2 μ w)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ w - blockC3D μ w • 1) v) = v := by
  ext i; simp only [toEuclideanCLM_apply_coord, Fin.sum_univ_two]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals
    simp only [invMat2, blockA3D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    field_simp; rw [detM3D]; ring

private lemma mulVec_invMat2_cancel {μ : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hd : detM3D μ w ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ w - blockC3D μ w • 1)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (invMat2 μ w) v) = v := by
  ext i; simp only [toEuclideanCLM_apply_coord, Fin.sum_univ_two]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals
    simp only [invMat2, blockA3D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    field_simp; rw [detM3D]; ring

private lemma inner_blockM_ge {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) (h : EuclideanSpace ℝ (Fin 2)) :
    (3 / 2 : ℝ) * ‖h‖ ^ 2 ≤
      ⟪h, Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ w - blockC3D μ w • 1) h⟫ := by
  obtain ⟨ha, hc, _⟩ := block_bounds_valley3D hμ hw; have hc_abs := abs_le.mp hc
  rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [toEuclideanCLM_apply_coord, Fin.sum_univ_two, blockA3D, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq,
    ite_true, ite_false, RCLike.inner_apply, conj_trivial]
  have h2 : 2 * |h 0 * h 1| ≤ h 0 ^ 2 + h 1 ^ 2 := by
    rw [← sq_abs (h 0), ← sq_abs (h 1), abs_mul]; nlinarith [sq_nonneg (|h 0| - |h 1|)]
  have hcross : |2 * (μ * Real.sin (w 2) * h 0 * h 1)| ≤ (1 / 4 : ℝ) * (h 0 ^ 2 + h 1 ^ 2) := by
    rw [show 2 * (μ * Real.sin (w 2) * h 0 * h 1) = (μ * Real.sin (w 2)) * (2 * (h 0 * h 1)) by
        ring,
      abs_mul, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul ha h2 (by positivity) (by norm_num)
  have hcross' := abs_le.mp hcross
  nlinarith [hc_abs.1, hc_abs.2, hcross'.1, hcross'.2, sq_nonneg (h 0), sq_nonneg (h 1)]

/-! ### Fixed-Point Construction and Smoothness of `vd3D` -/

private noncomputable def lift3D (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 0, u 1, -Real.sqrt (1 - ‖u‖ ^ 2)]

private lemma norm_lift3D {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1 / 2) : ‖lift3D u‖ = 1 := by
  have hsq : ‖lift3D u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change u 0 ^ 2 + u 1 ^ 2 + (-Real.sqrt (1 - ‖u‖ ^ 2)) ^ 2 = 1
    have hsq_u : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [neg_sq, Real.sq_sqrt (by nlinarith [norm_nonneg u]), hsq_u]; ring
  nlinarith [norm_nonneg (lift3D u)]

private noncomputable def fpMap (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let s := Real.sqrt (1 - ‖u‖ ^ 2); let b := blockB3D μ w
  Matrix.toEuclideanCLM (𝕜 := ℝ) (invMat2 μ w) (s • b - (⟪b, u⟫ / s) • u)

private lemma sqrt_one_sub_norm_sq_bounds {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖u‖ ^ 2) ∧ Real.sqrt (1 - ‖u‖ ^ 2) ≤ 1 :=
  ⟨Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg u]),
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg ‖u‖]⟩⟩

private lemma abs_inner_div_sqrt_le (b : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1 / 2) :
    |⟪b, u⟫| / Real.sqrt (1 - ‖u‖ ^ 2) ≤ ‖b‖ := by
  have hs := (sqrt_one_sub_norm_sq_bounds hu).1; rw [div_le_iff₀ (by linarith)]
  exact (abs_real_inner_le_norm b u).trans
    (mul_le_mul_of_nonneg_left (hu.trans hs) (norm_nonneg _))

private lemma norm_fpMap_le {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1 / 2) :
    ‖fpMap μ w u‖ ≤ 3 * ‖blockB3D μ w‖ := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_one_sub_norm_sq_bounds hu
  set s := Real.sqrt (1 - ‖u‖ ^ 2); set b := blockB3D μ w; have hs_pos : 0 < s := by linarith
  have hinner := abs_inner_div_sqrt_le b hu
  have hterm : ‖s • b - (⟪b, u⟫ / s) • u‖ ≤ (3 / 2 : ℝ) * ‖b‖ := by
    have h1 := norm_sub_le (s • b) ((⟪b, u⟫ / s) • u)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs_pos,
      abs_div, abs_of_pos hs_pos] at h1
    nlinarith [norm_nonneg b, norm_nonneg u]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (invMat2 μ w)).le_opNorm _).trans
    ((mul_le_mul (norm_invMat2_le_two hμ hw) hterm (norm_nonneg _)
      (by norm_num)).trans_eq (by ring))

private lemma fpMap_lipschitz {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖fpMap μ w u - fpMap μ w v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
  obtain ⟨hsu_lo, _⟩ := sqrt_one_sub_norm_sq_bounds hu
  obtain ⟨hsv_lo, hsv_hi⟩ := sqrt_one_sub_norm_sq_bounds hv
  set su := Real.sqrt (1 - ‖u‖ ^ 2); set sv := Real.sqrt (1 - ‖v‖ ^ 2); set b := blockB3D μ w
  have hsu_pos : 0 < su := by linarith
  have hsv_pos : 0 < sv := by linarith
  have hs_diff : |su - sv| ≤ ‖u - v‖ := by
    have hsq : su ^ 2 - sv ^ 2 = ‖v‖ ^ 2 - ‖u‖ ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith [norm_nonneg u]), Real.sq_sqrt (by nlinarith [norm_nonneg v])]
      ring
    have hfac : |su - sv| * (su + sv) = |‖v‖ - ‖u‖| * (‖v‖ + ‖u‖) := by
      rw [← abs_of_pos (show 0 < su + sv by linarith), ← abs_mul,
        ← abs_of_nonneg (show 0 ≤ ‖v‖ + ‖u‖ by positivity), ← abs_mul]
      congr 1; linarith
    have hnorm : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
    nlinarith [abs_nonneg (su - sv), norm_nonneg (u - v),
      mul_le_mul_of_nonneg_right hnorm (show 0 ≤ ‖v‖ + ‖u‖ by positivity)]
  have hratio_diff : |⟪b, u⟫ / su - ⟪b, v⟫ / sv| ≤ 6 * ‖b‖ * ‖u - v‖ := by
    have h1 : |⟪b, u - v⟫| * sv ≤ ‖b‖ * ‖u - v‖ :=
      (mul_le_mul (abs_real_inner_le_norm b (u - v)) hsv_hi hsv_pos.le
        (by positivity)).trans_eq (mul_one _)
    have hbv : |⟪b, v⟫| ≤ ‖b‖ * (1 / 2) :=
      (abs_real_inner_le_norm b v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    have h2 : |⟪b, v⟫| * |sv - su| ≤ (1 / 2 : ℝ) * ‖b‖ * ‖u - v‖ := by
      rw [abs_sub_comm sv su]
      exact (mul_le_mul hbv hs_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnum : |⟪b, u⟫ * sv - ⟪b, v⟫ * su| ≤ (3 / 2 : ℝ) * ‖b‖ * ‖u - v‖ := by
      rw [show ⟪b, u⟫ * sv - ⟪b, v⟫ * su = ⟪b, u - v⟫ * sv + ⟪b, v⟫ * (sv - su) by
        rw [inner_sub_right]; ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hsv_pos, abs_mul]; linarith
    rw [show ⟪b, u⟫ / su - ⟪b, v⟫ / sv = (⟪b, u⟫ * sv - ⟪b, v⟫ * su) / (su * sv) by field_simp,
      abs_div, abs_of_pos (mul_pos hsu_pos hsv_pos), div_le_iff₀ (by positivity)]
    nlinarith [show (1 / 4 : ℝ) ≤ su * sv by nlinarith,
      show 0 ≤ ‖b‖ * ‖u - v‖ by positivity]
  have hdiff : ‖(su • b - (⟪b, u⟫ / su) • u) - (sv • b - (⟪b, v⟫ / sv) • v)‖ ≤
      5 * ‖b‖ * ‖u - v‖ := by
    rw [show (su • b - (⟪b, u⟫ / su) • u) - (sv • b - (⟪b, v⟫ / sv) • v) =
      (su - sv) • b - ((⟪b, u⟫ / su - ⟪b, v⟫ / sv) • u + (⟪b, v⟫ / sv) • (u - v)) by module]
    have h1 : ‖(su - sv) • b‖ ≤ ‖b‖ * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]; gcongr
    have h2 : ‖(⟪b, u⟫ / su - ⟪b, v⟫ / sv) • u‖ ≤ 3 * ‖b‖ * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hratio_diff hu (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : ‖(⟪b, v⟫ / sv) • (u - v)‖ ≤ ‖b‖ * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hsv_pos]
      exact mul_le_mul_of_nonneg_right (abs_inner_div_sqrt_le b hv) (norm_nonneg _)
    have htri := (norm_sub_le ((su - sv) • b)
      ((⟪b, u⟫ / su - ⟪b, v⟫ / sv) • u + (⟪b, v⟫ / sv) • (u - v))).trans
        (add_le_add le_rfl (norm_add_le _ _))
    linarith
  have hb := norm_blockB3D_le_25 μ hw; have hmu4 := abs_mu_le_inv_pow4 hμ
  dsimp only [fpMap]; rw [← map_sub]
  have h2 := ((Matrix.toEuclideanCLM (𝕜 := ℝ) (invMat2 μ w)).le_opNorm
    ((su • b - (⟪b, u⟫ / su) • u) - (sv • b - (⟪b, v⟫ / sv) • v))).trans
      (mul_le_mul (norm_invMat2_le_two hμ hw) hdiff (norm_nonneg _) (by norm_num))
  exact h2.trans (by
    rw [show 2 * (5 * ‖b‖ * ‖u - v‖) = (10 * ‖b‖) * ‖u - v‖ by ring]; gcongr; linarith)

private lemma exists_fp_closedBall {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), fpMap μ w u = u := by
  set S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  let _ : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let _ : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have hmaps : ∀ u ∈ S, fpMap μ w u ∈ S := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    linarith [norm_fpMap_le hμ hw hu, norm_blockB3D_le_25 μ hw, abs_mu_le_inv_pow4 hμ]
  let fpSub : S → S := fun u ↦ ⟨fpMap μ w u.1, hmaps u.1 u.2⟩
  have hcont : ContractingWith (1 / 2 : NNReal) fpSub :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Subtype.dist_eq, dist_eq_norm, fpSub] using fpMap_lipschitz hμ hw
        (by simpa [S, Metric.mem_closedBall, dist_zero_right] using u.2)
        (by simpa [S, Metric.mem_closedBall, dist_zero_right] using v.2)⟩
  exact ⟨(hcont.fixedPoint fpSub).1, (hcont.fixedPoint fpSub).2,
    congrArg Subtype.val hcont.fixedPoint_isFixedPt⟩

private noncomputable def u3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  @dite _ (|μ| ≤ (200 : ℝ)⁻¹ ^ 40 ∧ w ∈ valley3D) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_fp_closedBall h.1 h.2)) (fun _ ↦ 0)

private lemma norm_u3D_le_half (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ‖u3D μ w‖ ≤ 1 / 2 := by
  dsimp only [u3D]; split_ifs with h
  · simpa [Metric.mem_closedBall, dist_zero_right] using
      (Classical.choose_spec (exists_fp_closedBall h.1 h.2)).1
  · norm_num

private lemma u3D_fixedPt {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    fpMap μ w (u3D μ w) = u3D μ w := by
  have hu : u3D μ w = Classical.choose (exists_fp_closedBall hμ hw) := by
    dsimp only [u3D]; exact dite_eq_left ⟨hμ, hw⟩
  rw [hu]; exact (Classical.choose_spec (exists_fp_closedBall hμ hw)).2

private lemma u3D_eq_zero_of_mem_river3D (μ : ℝ) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ river3D) : u3D μ w = 0 := by
  by_cases hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40
  · have hwU := river3D_subset_valley3D hw
    have hwR := (mem_river3D_iff w).mp hw
    have hb0 : blockB3D μ w = 0 := by ext i; fin_cases i <;> simp [blockB3D, hwR.1, hwR.2]
    have hfp0 : fpMap μ w 0 = 0 := by ext i; simp [fpMap, hb0]
    have hlip := fpMap_lipschitz hμ hwU (norm_u3D_le_half μ w)
      (by norm_num : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2)
    rw [u3D_fixedPt hμ hwU, hfp0, sub_zero] at hlip
    exact norm_eq_zero.mp (by linarith [norm_nonneg (u3D μ w)])
  · dsimp only [u3D]; exact dite_eq_right (fun h ↦ hμ h.1)

/-- Smooth unit bottom-eigenvector field $v_d(w)$ of `loss3D μ` on `valley3D`. -/
noncomputable def vd3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  lift3D (u3D μ w)

/-- The vector `vd3D μ w` has unit Euclidean norm everywhere. -/
theorem norm_vd3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ‖vd3D μ w‖ = 1 :=
  norm_lift3D (norm_u3D_le_half μ w)

/-- Along the river `river3D`, `vd3D μ w` equals $(0, 0, -1)$. -/
theorem vd3D_eq_of_mem_river3D (μ : ℝ) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ river3D) :
    vd3D μ w = WithLp.toLp 2 ![0, 0, -1] := by
  simp only [vd3D, u3D_eq_zero_of_mem_river3D μ hw, lift3D, PiLp.zero_apply, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one]

private lemma norm_u3D_le_three_mul_norm_xy {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    ‖u3D μ w‖ ≤ 3 * |μ| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
  rw [← u3D_fixedPt hμ hw]
  exact (norm_fpMap_le hμ hw (norm_u3D_le_half μ w)).trans
    ((mul_le_mul_of_nonneg_left (norm_blockB3D_le μ w) (by norm_num)).trans_eq (by ring))

private lemma contDiff_blockC3D (μ : ℝ) : ContDiff ℝ ∞ (blockC3D μ) := by
  change ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ -μ * w 0 * w 1 * Real.sin (w 2))
  exact ((contDiff_const.mul (contDiff_coord3D 0)).mul (contDiff_coord3D 1)).mul
    (Real.contDiff_sin.comp (contDiff_coord3D 2))

private lemma contDiff_blockB3D (μ : ℝ) : ContDiff ℝ ∞ (blockB3D μ) := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · change ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ μ * w 1 * Real.cos (w 2))
    exact (contDiff_const.mul (contDiff_coord3D 1)).mul
      (Real.contDiff_cos.comp (contDiff_coord3D 2))
  · change ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) ↦ μ * w 0 * Real.cos (w 2))
    exact (contDiff_const.mul (contDiff_coord3D 0)).mul
      (Real.contDiff_cos.comp (contDiff_coord3D 2))

private lemma continuousOn_fpMap {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    (u : EuclideanSpace ℝ (Fin 2)) : ContinuousOn (fun w ↦ fpMap μ w u) valley3D := by
  have hc2 := (contDiff_coord3D 2).continuous
  have hcC := (contDiff_blockC3D μ).continuous; have hcB := (contDiff_blockB3D μ).continuous
  have hcDet : Continuous (detM3D μ) := by
    change Continuous fun w ↦ (4 - blockC3D μ w) * (2 - blockC3D μ w) - (μ * Real.sin (w 2)) ^ 2
    fun_prop
  let vec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun w ↦
    Real.sqrt (1 - ‖u‖ ^ 2) • blockB3D μ w - (⟪blockB3D μ w, u⟫ / Real.sqrt (1 - ‖u‖ ^ 2)) • u
  have hvec : Continuous vec := by
    dsimp only [vec]
    have hcu : Continuous (fun _ : EuclideanSpace ℝ (Fin 3) ↦ u) := continuous_const
    exact (hcB.const_smul (Real.sqrt (1 - ‖u‖ ^ 2))).sub
      (((hcB.inner hcu).div_const (Real.sqrt (1 - ‖u‖ ^ 2))).smul hcu)
  intro w₀ hw₀
  have hdet_ne : detM3D μ w₀ ≠ 0 := by linarith [(block_bounds_valley3D hμ hw₀).2.2]
  have hdiv : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, Continuous f →
      ContinuousWithinAt (fun w ↦ f w / detM3D μ w) valley3D w₀ :=
    fun hf ↦ (hf.continuousAt.div hcDet.continuousAt hdet_ne).continuousWithinAt
  have hinv : ∀ i j : Fin 2, ContinuousWithinAt (fun w ↦ invMat2 μ w i j) valley3D w₀ := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp only [invMat2] <;>
      first | exact hdiv (continuous_const.sub hcC)
            | exact hdiv (continuous_const.mul (Real.continuous_sin.comp hc2)).neg
  have hv : ∀ j : Fin 2, ContinuousWithinAt (fun w ↦ vec w j) valley3D w₀ := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hvec).continuousWithinAt
  change ContinuousWithinAt
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun w i ↦ fpMap μ w u i) valley3D w₀
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.mpr fun i ↦ ?_)
  rw [show (fun w ↦ fpMap μ w u i) = fun w ↦
      invMat2 μ w i 0 * vec w 0 + invMat2 μ w i 1 * vec w 1 from funext fun w ↦ by
    simp only [fpMap, vec]; rw [toEuclideanCLM_apply_coord, Fin.sum_univ_two]]
  exact ((hinv i 0).mul (hv 0)).add ((hinv i 1).mul (hv 1))

private lemma continuousOn_u3D {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    ContinuousOn (u3D μ) valley3D := fun w₀ hw₀ ↦ by
  have hcont_fp := continuousOn_fpMap hμ (u3D μ w₀) w₀ hw₀
  rw [Metric.continuousWithinAt_iff] at hcont_fp ⊢; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hcont_fp (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun w hwU hdw ↦ ?_⟩
  have hlip := fpMap_lipschitz hμ hwU (norm_u3D_le_half μ w) (norm_u3D_le_half μ w₀)
  rw [u3D_fixedPt hμ hwU] at hlip
  have hsub : ‖u3D μ w - u3D μ w₀‖ ≤ ‖u3D μ w - fpMap μ w (u3D μ w₀)‖ +
      ‖fpMap μ w (u3D μ w₀) - fpMap μ w₀ (u3D μ w₀)‖ := by
    calc ‖u3D μ w - u3D μ w₀‖
        = ‖u3D μ w - fpMap μ w₀ (u3D μ w₀)‖ := by rw [u3D_fixedPt hμ hw₀]
      _ ≤ ‖u3D μ w - fpMap μ w (u3D μ w₀)‖ +
          ‖fpMap μ w (u3D μ w₀) - fpMap μ w₀ (u3D μ w₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
  have htri : ‖u3D μ w - u3D μ w₀‖ ≤ (1 / 2 : ℝ) * ‖u3D μ w - u3D μ w₀‖ +
      ‖fpMap μ w (u3D μ w₀) - fpMap μ w₀ (u3D μ w₀)‖ :=
    hsub.trans (add_le_add hlip le_rfl)
  have hhalf : ‖u3D μ w - u3D μ w₀‖ ≤ 2 * ‖fpMap μ w (u3D μ w₀) - fpMap μ w₀ (u3D μ w₀)‖ := by
    linarith [htri]
  have hdist : ‖fpMap μ w (u3D μ w₀) - fpMap μ w₀ (u3D μ w₀)‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hball hwU hdw
  rw [dist_eq_norm]; exact hhalf.trans_lt (by linarith)

private noncomputable def implicitEq3D (μ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let s := Real.sqrt (1 - ‖p.2‖ ^ 2)
  Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ p.1 - blockC3D μ p.1 • 1) p.2 +
    (⟪blockB3D μ p.1, p.2⟫ / s) • p.2 - s • blockB3D μ p.1

private lemma implicitEq3D_eq_zero_iff {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D)
    {u : EuclideanSpace ℝ (Fin 2)} (_hu : ‖u‖ ≤ 1 / 2) :
    implicitEq3D μ (w, u) = 0 ↔ fpMap μ w u = u := by
  have hdet : detM3D μ w ≠ 0 := by linarith [(block_bounds_valley3D hμ hw).2.2]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ w - blockC3D μ w • 1) u =
        Real.sqrt (1 - ‖u‖ ^ 2) • blockB3D μ w -
          (⟪blockB3D μ w, u⟫ / Real.sqrt (1 - ‖u‖ ^ 2)) • u :=
      eq_sub_of_add_eq (sub_eq_zero.mp h)
    rw [fpMap, ← hM, invMat2_mulVec_cancel hdet]
  · have hM := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ w - blockC3D μ w • 1)) h
    rw [fpMap, mulVec_invMat2_cancel hdet] at hM; dsimp only [implicitEq3D]; rw [← hM]; abel

private lemma contDiffAt_implicitEq3D (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 3))
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ ≤ 1 / 2) :
    ContDiffAt ℝ ∞ (implicitEq3D μ) (w₀, u₀) := by
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))
  let P := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)
  have hz : ContDiffAt ℝ ∞ (fun p : P ↦ p.1 2) (w₀, u₀) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp fst).contDiff.contDiffAt
  have hu0 : ContDiffAt ℝ ∞ (fun p : P ↦ p.2 0) (w₀, u₀) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp snd).contDiff.contDiffAt
  have hu1 : ContDiffAt ℝ ∞ (fun p : P ↦ p.2 1) (w₀, u₀) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp snd).contDiff.contDiffAt
  have h1u_pos : 0 < 1 - ‖u₀‖ ^ 2 := by nlinarith [norm_nonneg u₀]
  have hs : ContDiffAt ℝ ∞ (fun p : P ↦ Real.sqrt (1 - ‖p.2‖ ^ 2)) (w₀, u₀) :=
    (contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).sqrt h1u_pos.ne'
  have hc := (contDiff_blockC3D μ).contDiffAt.comp (w₀, u₀) fst.contDiff.contDiffAt
  have hb := (contDiff_blockB3D μ).contDiffAt.comp (w₀, u₀) fst.contDiff.contDiffAt
  have hM : ContDiffAt ℝ ∞ (fun p : P ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ p.1 - blockC3D μ p.1 • 1) p.2) (w₀, u₀) := by
    rw [contDiffAt_euclidean]; intro i
    rw [show (fun p : P ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ p.1 - blockC3D μ p.1 • 1) p.2 i) =
        fun p ↦ (blockA3D μ p.1 i 0 - blockC3D μ p.1 * (if i = 0 then 1 else 0)) * p.2 0 +
          (blockA3D μ p.1 i 1 - blockC3D μ p.1 * (if i = 1 then 1 else 0)) * p.2 1 from
      funext fun p ↦ by rw [toEuclideanCLM_apply_coord, Fin.sum_univ_two]
                        fin_cases i <;> simp [Matrix.sub_apply, Matrix.smul_apply]]
    have hsinz := (contDiffAt_const (c := μ)).mul (Real.contDiff_sin.contDiffAt.comp _ hz)
    fin_cases i
    · exact (((contDiffAt_const (c := (4 : ℝ))).sub (hc.mul contDiffAt_const)).mul hu0).add
        ((hsinz.sub (hc.mul contDiffAt_const)).mul hu1)
    · exact ((hsinz.sub (hc.mul contDiffAt_const)).mul hu0).add
        (((contDiffAt_const (c := (2 : ℝ))).sub (hc.mul contDiffAt_const)).mul hu1)
  have hdiv := (contDiffAt_inner.comp _ (hb.prodMk contDiffAt_snd)).div hs
    (Real.sqrt_pos.mpr h1u_pos).ne'
  exact (hM.add (hdiv.smul contDiffAt_snd)).sub (hs.smul hb)

private lemma isInvertible_inr_fderiv_implicitEq3D {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w₀ : EuclideanSpace ℝ (Fin 3)} (hw₀ : w₀ ∈ valley3D)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ ≤ 1 / 2) :
    (fderiv ℝ (implicitEq3D μ) (w₀, u₀) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))).IsInvertible
    := by
  obtain ⟨hs_lo, _⟩ := sqrt_one_sub_norm_sq_bounds hu₀
  set s₀ := Real.sqrt (1 - ‖u₀‖ ^ 2); set b := blockB3D μ w₀
  set M₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) (blockA3D μ w₀ - blockC3D μ w₀ • 1)
  have hs0_pos : 0 < s₀ := by linarith
  have h1u_pos : 0 < 1 - ‖u₀‖ ^ 2 := by nlinarith [norm_nonneg u₀]
  set ds₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (-(1 / s₀)) • innerSL ℝ u₀
  have hs_fderiv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - ‖u‖ ^ 2))
      ds₀ u₀ :=
    (((hasStrictFDerivAt_norm_sq u₀).hasFDerivAt.const_sub 1).sqrt h1u_pos.ne').congr_fderiv
      (by ext h; simp only [ds₀, smul_apply, neg_apply, nsmul_eq_mul, Nat.cast_ofNat,
        innerSL_apply_apply]; field_simp; ring)
  set dphi₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (1 / s₀) • innerSL ℝ b - (⟪b, u₀⟫ / s₀ ^ 2) • ds₀
  have hphi_fderiv : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪b, u⟫ / Real.sqrt (1 - ‖u‖ ^ 2)) dphi₀ u₀ := by
    rw [show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪b, u⟫ / Real.sqrt (1 - ‖u‖ ^ 2)) =
      fun u ↦ ⟪b, u⟫ * (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
    refine ((innerSL ℝ b).hasFDerivAt.mul
      ((hasDerivAt_inv hs0_pos.ne').comp_hasFDerivAt u₀ hs_fderiv)).congr_fderiv ?_
    ext h; simp only [dphi₀, add_apply, smul_apply, sub_apply, smul_eq_mul, innerSL_apply_apply,
      Function.comp_apply]; field_simp; ring
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    M₀ + ((⟪b, u₀⟫ / s₀) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      dphi₀.smulRight u₀) - ds₀.smulRight b
  have hD : HasFDerivAt (fun u ↦ implicitEq3D μ (w₀, u)) D u₀ :=
    (M₀.hasFDerivAt.add (hphi_fderiv.smul (hasFDerivAt_id u₀))).sub (hs_fderiv.smul_const b)
  have hcomp : HasFDerivAt (fun u ↦ implicitEq3D μ (w₀, u)) (fderiv ℝ (implicitEq3D μ) (w₀, u₀) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))) u₀ :=
    ((contDiffAt_implicitEq3D μ w₀ hu₀).differentiableAt (by simp)).hasFDerivAt.comp u₀
      ((hasFDerivAt_const w₀ u₀).prodMk (hasFDerivAt_id u₀))
  rw [hcomp.unique hD]
  have hs0_inv : 1 / s₀ ≤ 2 := by rw [div_le_iff₀ hs0_pos]; linarith
  have hds_norm : ∀ h, |ds₀ h| ≤ ‖h‖ := fun h ↦ by
    simp only [ds₀, smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_div, abs_one,
      abs_of_pos hs0_pos, innerSL_apply_apply]
    have h1 := mul_le_mul hs0_inv (abs_real_inner_le_norm u₀ h) (abs_nonneg _) (by positivity)
    nlinarith [norm_nonneg h]
  have hdphi_norm : ∀ h, |dphi₀ h| ≤ 4 * ‖b‖ * ‖h‖ := fun h ↦ by
    have hbu := (abs_real_inner_le_norm b u₀).trans (mul_le_mul_of_nonneg_left hu₀ (norm_nonneg _))
    have h1 : |1 / s₀ * ⟪b, h⟫| ≤ 2 * ‖b‖ * ‖h‖ := by
      rw [abs_mul, abs_div, abs_one, abs_of_pos hs0_pos]
      exact (mul_le_mul hs0_inv (abs_real_inner_le_norm b h) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hs2 : (1 / 4 : ℝ) ≤ s₀ ^ 2 := by nlinarith
    have hdiv : |⟪b, u₀⟫| / s₀ ^ 2 ≤ 2 * ‖b‖ := by
      rw [div_le_iff₀ (sq_pos_of_pos hs0_pos)]; nlinarith [norm_nonneg b]
    have h2 : |⟪b, u₀⟫ / s₀ ^ 2 * ds₀ h| ≤ 2 * ‖b‖ * ‖h‖ := by
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hs0_pos)]
      exact (mul_le_mul hdiv (hds_norm h) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [show dphi₀ h = 1 / s₀ * ⟪b, h⟫ - ⟪b, u₀⟫ / s₀ ^ 2 * ds₀ h by simp [dphi₀]]
    exact (abs_sub _ _).trans (by linarith)
  have hDM : ∀ h, ‖(D - M₀) h‖ ≤ (1 / 4 : ℝ) * ‖h‖ := fun h ↦ by
    rw [show (D - M₀) h = (⟪b, u₀⟫ / s₀) • h + dphi₀ h • u₀ - ds₀ h • b by
      simp only [D, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply]; abel]
    have h1 : ‖(⟪b, u₀⟫ / s₀) • h‖ ≤ ‖b‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs0_pos]
      exact mul_le_mul_of_nonneg_right (abs_inner_div_sqrt_le b hu₀) (norm_nonneg _)
    have h2 : ‖dphi₀ h • u₀‖ ≤ 2 * ‖b‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hdphi_norm h) hu₀ (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : ‖ds₀ h • b‖ ≤ ‖b‖ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (hds_norm h) (norm_nonneg _)
    have h4b : 4 * ‖b‖ ≤ 1 / 4 := by linarith [norm_blockB3D_le_25 μ hw₀, abs_mu_le_inv_pow4 hμ]
    have htri := (norm_sub_le ((⟪b, u₀⟫ / s₀) • h + dphi₀ h • u₀) (ds₀ h • b)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith [norm_nonneg h]
  have hcoerc : ∀ h, ‖h‖ ^ 2 ≤ ⟪h, D h⟫ := fun h ↦ by
    have hrem : |⟪h, (D - M₀) h⟫| ≤ (1 / 4 : ℝ) * ‖h‖ ^ 2 :=
      (abs_real_inner_le_norm h _).trans
        ((mul_le_mul_of_nonneg_left (hDM h) (norm_nonneg _)).trans_eq (by ring))
    rw [show D h = M₀ h + (D - M₀) h by simp, inner_add_right]
    linarith [inner_blockM_ge hμ hw₀ h, (abs_le.mp hrem).1, sq_nonneg ‖h‖]
  have hD_inj :
      Function.Injective (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [injective_iff_map_eq_zero]; intro h hh
    have hc := hcoerc h; have hh' : D h = 0 := hh; rw [hh', inner_zero_right] at hc
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg h])
  exact ⟨(LinearEquiv.ofBijective (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    ⟨hD_inj, LinearMap.injective_iff_surjective.mp hD_inj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma contDiffOn_u3D {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    ContDiffOn ℝ ∞ (u3D μ) valley3D := by
  rw [isOpen_valley3D.contDiffOn_iff]; intro w₀ hw₀; let u₀ := u3D μ w₀
  have hu₀ : ‖u₀‖ ≤ 1 / 2 := norm_u3D_le_half μ w₀
  have hcdf := contDiffAt_implicitEq3D μ w₀ hu₀
  have hinv := isInvertible_inr_fderiv_implicitEq3D hμ hw₀ hu₀
  let φ := hcdf.implicitFunction (by simp) hinv
  have hF0 : implicitEq3D μ (w₀, u₀) = 0 :=
    (implicitEq3D_eq_zero_iff hμ hw₀ hu₀).mpr (u3D_fixedPt hμ hw₀)
  have hev_iff : ∀ᶠ p in 𝓝 (w₀, u₀), implicitEq3D μ p = 0 ↔ φ p.1 = p.2 := by
    simpa [hF0] using hcdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  have htend : Filter.Tendsto (fun w ↦ (w, u3D μ w)) (𝓝 w₀) (𝓝 (w₀, u₀)) :=
    continuousAt_id.prodMk
      ((continuousOn_u3D hμ w₀ hw₀).continuousAt (isOpen_valley3D.mem_nhds hw₀))
  refine (hcdf.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_valley3D.mem_nhds hw₀, htend.eventually hev_iff] with w hwU hiff
  exact (hiff.mp ((implicitEq3D_eq_zero_iff hμ hwU (norm_u3D_le_half μ w)).mpr
    (u3D_fixedPt hμ hwU))).symm

/-- The bottom-eigenvector field `vd3D μ` is $C^1$ (in fact $C^\infty$) on `valley3D`. -/
theorem vd3D_contDiffOn {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    ContDiffOn ℝ 1 (vd3D μ) valley3D := by
  have hu := contDiffOn_u3D hμ
  have hcomp : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun w ↦ vd3D μ w i) valley3D := by
    intro i; fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.comp_contDiffOn hu
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp_contDiffOn hu
    · have h1u : ContDiffOn ℝ ∞ (fun w ↦ 1 - ‖u3D μ w‖ ^ 2) valley3D :=
        contDiffOn_const.sub (hu.norm_sq ℝ)
      have hpos : ∀ w ∈ valley3D, 1 - ‖u3D μ w‖ ^ 2 ≠ 0 := fun w _ ↦ by
        nlinarith [norm_u3D_le_half μ w, norm_nonneg (u3D μ w)]
      exact (h1u.sqrt hpos).neg
  exact ((isOpen_valley3D.contDiffOn_iff.mpr fun w hw ↦ contDiffAt_euclidean.mpr fun i ↦
    (hcomp i w hw).contDiffAt (isOpen_valley3D.mem_nhds hw)) :
      ContDiffOn ℝ ∞ (vd3D μ) valley3D).of_le (by simp)

/-! ### Spectral Bounds, Third-Derivative Bound, Spin Bound, and `landscape3D` -/

private lemma diag420CLM_isSymmetric :
    (diag420CLM : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).IsSymmetric :=
  fun u v ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, ContinuousLinearMap.coe_coe, diag420CLM,
      toEuclideanCLM_apply_coord, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ite_true,
      ite_false, RCLike.inner_apply, conj_trivial]
    ring

private lemma diag420CLM_eigenvalues :
    diag420CLM_isSymmetric.eigenvalues finrank_euclideanSpace_fin = ![4, 2, 0] :=
  diag420CLM_isSymmetric.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
    (EuclideanSpace.basisFun (Fin 3) ℝ)
    (fun i j hij ↦ by (fin_cases i <;> fin_cases j <;> simp_all); norm_num) fun i ↦ by
    ext j; fin_cases i <;> fin_cases j <;>
      simp [diag420CLM, toEuclideanCLM_apply_coord, EuclideanSpace.basisFun_apply]

private lemma norm_hessianOp_sub_diag420_le {μ : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ valley3D) :
    ‖hessianOp (loss3D μ) w - diag420CLM‖ ≤ 727 * |μ| := by
  obtain ⟨hx, hy⟩ := abs_coord_le_25_of_mem_valley3D hw
  have hs : ∀ (a : ℝ) (i j : Fin 3), ‖a • (basisOp3D i j + basisOp3D j i)‖ ≤ 2 * |a| :=
    fun a i j ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (norm_basisOp3D_le_one i j) (norm_basisOp3D_le_one j i)))
        (abs_nonneg _)).trans_eq (by ring)
  have h1 : ‖(μ * Real.sin (w 2)) • (basisOp3D 0 1 + basisOp3D 1 0)‖ ≤ 2 * |μ| :=
    (hs _ 0 1).trans (by rw [abs_mul]; nlinarith [Real.abs_sin_le_one (w 2), abs_nonneg μ])
  have hcos_b : ∀ x : ℝ, |x| ≤ 25 → |μ * x * Real.cos (w 2)| ≤ 25 * |μ| := fun x hx' ↦ by
    rw [abs_mul, abs_mul]
    exact (show |μ| * |x| * |Real.cos (w 2)| ≤ |μ| * 25 * 1 by
      gcongr; exact Real.abs_cos_le_one _).trans_eq (by ring)
  have h2 : ‖(μ * w 1 * Real.cos (w 2)) • (basisOp3D 0 2 + basisOp3D 2 0)‖ ≤ 50 * |μ| :=
    (hs _ 0 2).trans ((mul_le_mul_of_nonneg_left (hcos_b _ hy) (by norm_num)).trans_eq (by ring))
  have h3 : ‖(μ * w 0 * Real.cos (w 2)) • (basisOp3D 1 2 + basisOp3D 2 1)‖ ≤ 50 * |μ| :=
    (hs _ 1 2).trans ((mul_le_mul_of_nonneg_left (hcos_b _ hx) (by norm_num)).trans_eq (by ring))
  have h4 : ‖(-μ * w 0 * w 1 * Real.sin (w 2)) • basisOp3D 2 2‖ ≤ 625 * |μ| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg]
    exact (mul_le_mul (show |μ| * |w 0| * |w 1| * |Real.sin (w 2)| ≤ |μ| * 25 * 25 * 1 by
      gcongr; exact Real.abs_sin_le_one _)
      (norm_basisOp3D_le_one 2 2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show hessianOp (loss3D μ) w - diag420CLM =
      (μ * Real.sin (w 2)) • (basisOp3D 0 1 + basisOp3D 1 0) +
        (μ * w 1 * Real.cos (w 2)) • (basisOp3D 0 2 + basisOp3D 2 0) +
        (μ * w 0 * Real.cos (w 2)) • (basisOp3D 1 2 + basisOp3D 2 1) +
        (-μ * w 0 * w 1 * Real.sin (w 2)) • basisOp3D 2 2 by rw [hessianOp_loss3D_decomp]; abel]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans (by linarith)

private lemma hessianEigenvalue_3D_bounds {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 0 ≤ 200 ∧
      1 + 4 * ((200 : ℝ)⁻¹ ^ 20) <
        hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 1 ∧
      |hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 2| <
        (200 : ℝ)⁻¹ ^ 20 := by
  have hweyl : ∀ k : Fin 3,
      |hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w k -
        ![4, 2, 0] k| ≤ 727 * |μ| := fun k ↦ by
    have h1 := LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm
      (hessianOp_isSymmetric ((loss3D_contDiff μ).of_le (by simp)) w)
      diag420CLM_isSymmetric finrank_euclideanSpace_fin k
    rw [hessianEigenvalue_def]; rw [diag420CLM_eigenvalues] at h1
    exact h1.trans (norm_hessianOp_sub_diag420_le hw)
  have h20 := inv200_pow_le (k := 2) (m := 20) (by norm_num)
  have hgf : 4 * (200 : ℝ)⁻¹ ^ 20 ≤ 1 / 10000 := by
    linarith [show (200 : ℝ)⁻¹ ^ 2 = 1 / 40000 by norm_num]
  have h727 : 727 * |μ| < (200 : ℝ)⁻¹ ^ 20 := by
    have h1 : 727 * |μ| ≤ 727 * ((200 : ℝ)⁻¹ ^ 20 * (200 : ℝ)⁻¹ ^ 20) := by
      gcongr; exact hμ.trans_eq (by ring)
    nlinarith [show 727 * (200 : ℝ)⁻¹ ^ 20 < 1 by
      linarith [show (200 : ℝ)⁻¹ ^ 2 = 1 / 40000 by norm_num],
      show (0 : ℝ) < (200 : ℝ)⁻¹ ^ 20 by positivity]
  have h0 := abs_le.mp (hweyl 0); have h1 := abs_le.mp (hweyl 1); have h2 := hweyl 2
  change -(727 * |μ|) ≤ _ - 4 ∧ _ - 4 ≤ 727 * |μ| at h0
  change -(727 * |μ|) ≤ _ - 2 ∧ _ - 2 ≤ 727 * |μ| at h1
  change |hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 2 - 0| ≤
    727 * |μ| at h2
  rw [sub_zero] at h2; exact ⟨by linarith, by linarith, h2.trans_lt h727⟩

private noncomputable def lam3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  blockC3D μ w - ⟪blockB3D μ w, u3D μ w⟫ / Real.sqrt (1 - ‖u3D μ w‖ ^ 2)

private lemma abs_lam3D_le {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) : |lam3D μ w| ≤ 1 / 4 := by
  have hs_pos : 0 < Real.sqrt (1 - ‖u3D μ w‖ ^ 2) := by
    linarith [(sqrt_one_sub_norm_sq_bounds (norm_u3D_le_half μ w)).1]
  have hdiv := (abs_inner_div_sqrt_le (blockB3D μ w) (norm_u3D_le_half μ w)).trans
    (norm_blockB3D_le_25 μ hw)
  have h1 := abs_sub (blockC3D μ w) (⟪blockB3D μ w, u3D μ w⟫ / Real.sqrt (1 - ‖u3D μ w‖ ^ 2))
  rw [abs_div, abs_of_pos hs_pos] at h1
  rw [lam3D]; linarith [abs_blockC3D_le μ hw, abs_mu_le_inv_pow4 hμ]

private lemma hessianOp_vd3D_eq_lam3D {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    hessianOp (loss3D μ) w (vd3D μ w) = lam3D μ w • vd3D μ w := by
  have hu := norm_u3D_le_half μ w
  have himp := (implicitEq3D_eq_zero_iff hμ hw hu).mpr (u3D_fixedPt hμ hw)
  set u := u3D μ w; set s := Real.sqrt (1 - ‖u‖ ^ 2)
  have hs_ne : s ≠ 0 := by linarith [(sqrt_one_sub_norm_sq_bounds hu).1]
  have himp0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) himp
  have himp1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) himp
  simp only [implicitEq3D, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    toEuclideanCLM_apply_coord, Fin.sum_univ_two, blockA3D, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    at himp0 himp1
  rw [hessianOp_loss3D]; ext i
  rw [toEuclideanCLM_apply_coord, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · change 4 * u 0 + μ * Real.sin (w 2) * u 1 + μ * w 1 * Real.cos (w 2) * (-s) = lam3D μ w * u 0
    have hb0 : blockB3D μ w 0 = μ * w 1 * Real.cos (w 2) := rfl; rw [lam3D, ← hb0]; linarith
  · change μ * Real.sin (w 2) * u 0 + 2 * u 1 + μ * w 0 * Real.cos (w 2) * (-s) = lam3D μ w * u 1
    have hb1 : blockB3D μ w 1 = μ * w 0 * Real.cos (w 2) := rfl; rw [lam3D, ← hb1]; linarith
  · change μ * w 1 * Real.cos (w 2) * u 0 + μ * w 0 * Real.cos (w 2) * u 1 +
        (-μ * w 0 * w 1 * Real.sin (w 2)) * (-s) = lam3D μ w * (-s)
    have hinner : ⟪blockB3D μ w, u⟫ =
        μ * w 1 * Real.cos (w 2) * u 0 + μ * w 0 * Real.cos (w 2) * u 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [blockB3D, RCLike.inner_apply]; ring
    have hc : blockC3D μ w = -μ * w 0 * w 1 * Real.sin (w 2) := rfl
    rw [lam3D, ← hinner, ← hc]
    change _ = (blockC3D μ w - ⟪blockB3D μ w, u⟫ / s) * (-s)
    field_simp [hs_ne]; ring

private lemma lam3D_eq_hessianEigenvalue {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    lam3D μ w = hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 2 := by
  have hsymm := hessianOp_isSymmetric ((loss3D_contDiff μ).of_le (by simp)) w
  set eb := hsymm.eigenvectorBasis finrank_euclideanSpace_fin
  set ev := hsymm.eigenvalues finrank_euclideanSpace_fin
  have hv_ne : vd3D μ w ≠ 0 := fun hz ↦ by have h1 := norm_vd3D μ w; simp [hz] at h1
  have hex : ∃ k : Fin 3, eb.repr (vd3D μ w) k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (eb.repr.injective (by ext k; simpa using hall k))
  obtain ⟨k, hk⟩ := hex
  have hcoord : lam3D μ w * eb.repr (vd3D μ w) k = ev k * eb.repr (vd3D μ w) k := by
    rw [show lam3D μ w * eb.repr (vd3D μ w) k = eb.repr (hessianOp (loss3D μ) w (vd3D μ w)) k by
      rw [hessianOp_vd3D_eq_lam3D hμ hw, map_smul, PiLp.smul_apply, smul_eq_mul],
      eb.repr_apply_apply]
    change ⟪eb k, (hessianOp (loss3D μ) w : _ →ₗ[ℝ] _) (vd3D μ w)⟫ = _
    rw [← hsymm (eb k) (vd3D μ w), hsymm.apply_eigenvectorBasis,
      inner_smul_left, RCLike.conj_to_real, eb.repr_apply_apply]; rfl
  have hlam_eq : lam3D μ w = ev k :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (lam3D μ w - ev k) * _ = 0)).resolve_right hk)
  have hlam_lt : lam3D μ w ≤ 1 / 4 := (abs_le.mp (abs_lam3D_le hμ hw)).2
  have hev1 : 1 < ev 1 := by
    have hb := (hessianEigenvalue_3D_bounds hμ hw).2.1; rw [hessianEigenvalue_def] at hb
    linarith [hb, show (0 : ℝ) < (200 : ℝ)⁻¹ ^ 20 by positivity]
  have hev0 : ev 1 ≤ ev 0 := by
    have ha := hessianEigenvalue_antitone (loss3D μ)
      ((loss3D_contDiff μ).of_le (by simp)) w (by decide : (0 : Fin 3) ≤ 1)
    rwa [hessianEigenvalue_def, hessianEigenvalue_def] at ha
  rw [hessianEigenvalue_def]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · exfalso; linarith
  · exfalso; linarith
  · exact hlam_eq

private lemma hasFDerivAt_hessianOp_loss3D {μ : ℝ} (w : EuclideanSpace ℝ (Fin 3)) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (hessianOp (loss3D μ)) D w ∧ (w ∈ valley3D → ‖D‖ ≤ 781 * |μ|) := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let dc1 := (μ * Real.cos (w 2)) • p 2
  let dc2 := (μ * Real.cos (w 2)) • p 1 + (-μ * w 1 * Real.sin (w 2)) • p 2
  let dc3 := (μ * Real.cos (w 2)) • p 0 + (-μ * w 0 * Real.sin (w 2)) • p 2
  let dc4 := (-μ * w 1 * Real.sin (w 2)) • p 0 + (-μ * w 0 * Real.sin (w 2)) • p 1 +
    (-μ * w 0 * w 1 * Real.cos (w 2)) • p 2
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ μ * Real.sin (x 2)) dc1 w :=
    ((p 2).hasFDerivAt.sin.const_mul μ).congr_fderiv (by ext v; simp [dc1, p]; ring)
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ μ * x 1 * Real.cos (x 2)) dc2 w :=
    (((p 1).hasFDerivAt.const_mul μ).mul (p 2).hasFDerivAt.cos).congr_fderiv
      (by ext v; simp [dc2, p]; ring)
  have h3 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ μ * x 0 * Real.cos (x 2)) dc3 w :=
    (((p 0).hasFDerivAt.const_mul μ).mul (p 2).hasFDerivAt.cos).congr_fderiv
      (by ext v; simp [dc3, p]; ring)
  have h4 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ -μ * x 0 * x 1 * Real.sin (x 2)) dc4 w := by
    have h01 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ -μ * x 0 * x 1)
        ((-μ * w 1) • p 0 + (-μ * w 0) • p 1) w :=
      (((p 0).hasFDerivAt.const_mul (-μ)).mul (p 1).hasFDerivAt).congr_fderiv
        (by ext v; simp [p]; ring)
    exact (h01.mul (p 2).hasFDerivAt.sin).congr_fderiv (by ext v; simp [dc4, p]; ring)
  let B1 := basisOp3D 0 1 + basisOp3D 1 0; let B2 := basisOp3D 0 2 + basisOp3D 2 0
  let B3 := basisOp3D 1 2 + basisOp3D 2 1; let B4 := basisOp3D 2 2
  let D := dc1.smulRight B1 + dc2.smulRight B2 + dc3.smulRight B3 + dc4.smulRight B4
  have hD : HasFDerivAt (hessianOp (loss3D μ)) D w := by
    rw [show hessianOp (loss3D μ) = fun x ↦ diag420CLM +
        (μ * Real.sin (x 2)) • B1 + (μ * x 1 * Real.cos (x 2)) • B2 +
        (μ * x 0 * Real.cos (x 2)) • B3 + (-μ * x 0 * x 1 * Real.sin (x 2)) • B4 from
      funext (hessianOp_loss3D_decomp μ)]
    refine (((((hasFDerivAt_const diag420CLM w).add (h1.smul_const B1)).add
      (h2.smul_const B2)).add (h3.smul_const B3)).add (h4.smul_const B4)).congr_fderiv ?_
    ext v; simp [D]
  refine ⟨D, hD, fun hw ↦ ?_⟩
  obtain ⟨hx, hy⟩ := abs_coord_le_25_of_mem_valley3D hw
  have hsc : ∀ (a : ℝ) (i : Fin 3), ‖a • p i‖ ≤ |a| := fun a i ↦ by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _)
      (norm_proj3D_le_one i)
  have hcos : |μ * Real.cos (w 2)| ≤ |μ| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin_c : ∀ x : ℝ, |x| ≤ 25 → |-μ * x * Real.sin (w 2)| ≤ 25 * |μ| := fun x hx' ↦ by
    rw [abs_mul, abs_mul, abs_neg]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
      (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hdc1 : ‖dc1‖ ≤ |μ| := (hsc _ 2).trans hcos
  have hdc2 : ‖dc2‖ ≤ 26 * |μ| :=
    (norm_add_le _ _).trans (by linarith [(hsc _ 1).trans hcos, (hsc _ 2).trans (hsin_c _ hy)])
  have hdc3 : ‖dc3‖ ≤ 26 * |μ| :=
    (norm_add_le _ _).trans (by linarith [(hsc _ 0).trans hcos, (hsc _ 2).trans (hsin_c _ hx)])
  have hdc4 : ‖dc4‖ ≤ 675 * |μ| := by
    have hc' : ‖(-μ * w 0 * w 1 * Real.cos (w 2)) • p 2‖ ≤ 625 * |μ| := (hsc _ 2).trans (by
      rw [abs_mul, abs_mul, abs_mul, abs_neg]
      exact (show |μ| * |w 0| * |w 1| * |Real.cos (w 2)| ≤ |μ| * 25 * 25 * 1 by
        gcongr; exact Real.abs_cos_le_one _).trans_eq (by ring))
    have htri : ‖dc4‖ ≤ ‖(-μ * w 1 * Real.sin (w 2)) • p 0‖ +
        ‖(-μ * w 0 * Real.sin (w 2)) • p 1‖ + ‖(-μ * w 0 * w 1 * Real.cos (w 2)) • p 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [(hsc _ 0).trans (hsin_c _ hy), (hsc _ 1).trans (hsin_c _ hx)]
  have hBa : ∀ i j : Fin 3, ‖basisOp3D i j + basisOp3D j i‖ ≤ 2 := fun i j ↦
    (norm_add_le _ _).trans (by linarith [norm_basisOp3D_le_one i j, norm_basisOp3D_le_one j i])
  have hB1 := hBa 0 1; have hB2 := hBa 0 2; have hB3 := hBa 1 2
  have hB4 : ‖B4‖ ≤ 1 := norm_basisOp3D_le_one 2 2
  have hsr : ∀ (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)), ‖f.smulRight B‖ ≤ ‖f‖ * ‖B‖ :=
    fun f B ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_right (f.le_opNorm v) (norm_nonneg B)).trans_eq (by ring)
  have hsum : ‖D‖ ≤ ‖dc1.smulRight B1‖ + ‖dc2.smulRight B2‖ +
      ‖dc3.smulRight B3‖ + ‖dc4.smulRight B4‖ := by
    dsimp only [D]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  linarith [(hsr dc1 B1).trans (mul_le_mul hdc1 hB1 (norm_nonneg _) (by positivity)),
    (hsr dc2 B2).trans (mul_le_mul hdc2 hB2 (norm_nonneg _) (by positivity)),
    (hsr dc3 B3).trans (mul_le_mul hdc3 hB3 (norm_nonneg _) (by positivity)),
    (hsr dc4 B4).trans (mul_le_mul hdc4 hB4 (norm_nonneg _) (by positivity))]

private lemma mul_781_le_kappa_div_eight {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    781 * |μ| ≤ ((200 : ℝ)⁻¹ ^ 32) / 8 := by
  have h1 : |μ| ≤ (200 : ℝ)⁻¹ ^ 8 * (200 : ℝ)⁻¹ ^ 32 := hμ.trans_eq (by ring)
  have h2 : (781 : ℝ) * ((200 : ℝ)⁻¹ ^ 8) ≤ 1 / 8 := by norm_num
  nlinarith [show (0 : ℝ) ≤ (200 : ℝ)⁻¹ ^ 32 by positivity]

private lemma norm_iteratedFDeriv_three_loss3D_le {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    ‖iteratedFDeriv ℝ 3 (loss3D μ) w‖ ≤ ((200 : ℝ)⁻¹ ^ 32) * 1 ^ 2 / (2 * 4) := by
  have h3 : ‖iteratedFDeriv ℝ 3 (loss3D μ) w‖ = ‖fderiv ℝ (hessianOp (loss3D μ)) w‖ := by
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (loss3D μ) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))) ∘ gradient (loss3D μ) from
        toDual_comp_gradient.symm,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).norm_iteratedFDeriv_comp_left,
      ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      show fderiv ℝ (gradient (loss3D μ)) = hessianOp (loss3D μ) from
        (funext (hessianOp_def (loss3D μ))).symm]
  obtain ⟨D, hD, hD_bound⟩ := hasFDerivAt_hessianOp_loss3D (μ := μ) w
  rw [h3, hD.fderiv]; exact ((hD_bound hw).trans (mul_781_le_kappa_div_eight hμ)).trans_eq (by ring)

private lemma norm_fderiv_vd3D_le {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D) :
    ‖fderiv ℝ (vd3D μ) w‖ ≤ ((200 : ℝ)⁻¹ ^ 32) * 1 / (2 * 4) := by
  have hvd_diff : DifferentiableAt ℝ (vd3D μ) w :=
    ((vd3D_contDiffOn hμ w hw).contDiffAt (isOpen_valley3D.mem_nhds hw)).differentiableAt
      one_ne_zero
  have hlam_cd : ContDiffAt ℝ ∞ (lam3D μ) w := by
    have hu_at := (contDiffOn_u3D hμ w hw).contDiffAt (isOpen_valley3D.mem_nhds hw)
    have h1u_pos : 1 - ‖u3D μ w‖ ^ 2 ≠ 0 := by
      nlinarith [norm_u3D_le_half μ w, norm_nonneg (u3D μ w)]
    have hs_at := (contDiffAt_const.sub (hu_at.norm_sq ℝ)).sqrt h1u_pos
    have hs_ne : Real.sqrt (1 - ‖u3D μ w‖ ^ 2) ≠ 0 := by
      linarith [(sqrt_one_sub_norm_sq_bounds (norm_u3D_le_half μ w)).1]
    exact (contDiff_blockC3D μ).contDiffAt.sub
      ((contDiffAt_inner.comp _ ((contDiff_blockB3D μ).contDiffAt.prodMk hu_at)).div hs_at hs_ne)
  have hlam_diff : DifferentiableAt ℝ (lam3D μ) w := hlam_cd.differentiableAt (by simp)
  obtain ⟨D, hD, hD_bound⟩ := hasFDerivAt_hessianOp_loss3D (μ := μ) w
  have h_orth : ∀ h : EuclideanSpace ℝ (Fin 3), ⟪vd3D μ w, fderiv ℝ (vd3D μ) w h⟫ = 0 := fun h ↦ by
    have hev : (fun x ↦ ‖vd3D μ x‖ ^ 2) =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) :=
      Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [norm_vd3D, one_pow]
    have h0 := hev.fderiv_eq (𝕜 := ℝ)
    rw [hvd_diff.hasFDerivAt.norm_sq.fderiv, (hasFDerivAt_const (1 : ℝ) w).fderiv] at h0
    have h0h := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ f h) h0
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat, zero_apply] at h0h; linarith
  have h_eq : ∀ h : EuclideanSpace ℝ (Fin 3),
      D h (vd3D μ w) + hessianOp (loss3D μ) w (fderiv ℝ (vd3D μ) w h) =
        fderiv ℝ (lam3D μ) w h • vd3D μ w + lam3D μ w • fderiv ℝ (vd3D μ) w h := by
    have hf_eq : (fun x ↦ hessianOp (loss3D μ) x (vd3D μ x)) =ᶠ[𝓝 w]
        (fun x ↦ lam3D μ x • vd3D μ x) :=
      Filter.eventually_of_mem (isOpen_valley3D.mem_nhds hw)
        fun x hx ↦ hessianOp_vd3D_eq_lam3D hμ hx
    have hf := hf_eq.fderiv_eq (𝕜 := ℝ)
    rw [(hD.clm_apply hvd_diff.hasFDerivAt).fderiv] at hf
    change _ = fderiv ℝ (lam3D μ • vd3D μ) w at hf
    rw [(hlam_diff.hasFDerivAt.smul hvd_diff.hasFDerivAt).fderiv] at hf
    intro h
    have hfh := congrArg
      (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ f h) hf
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply] at hfh
    rw [add_comm (D h (vd3D μ w)), add_comm (fderiv ℝ (lam3D μ) w h • vd3D μ w)]; exact hfh
  have h_coerc : ∀ y : EuclideanSpace ℝ (Fin 3), ⟪vd3D μ w, y⟫ = 0 →
      ‖y‖ ^ 2 ≤ ⟪y, hessianOp (loss3D μ) w y - lam3D μ w • y⟫ := fun y hy ↦ by
    set u := u3D μ w; set s := Real.sqrt (1 - ‖u‖ ^ 2)
    have hu_le : u 0 ^ 2 + u 1 ^ 2 ≤ 1 / 4 := by
      rw [show u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]]
      nlinarith [norm_u3D_le_half μ w, norm_nonneg u]
    have hs_sq : (3 / 4 : ℝ) ≤ s ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith [norm_u3D_le_half μ w, norm_nonneg u]),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith
    have hy_eq : u 0 * y 0 + u 1 * y 1 = s * y 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hy
      simp only [RCLike.inner_apply, conj_trivial] at hy
      change y 0 * u 0 + y 1 * u 1 + y 2 * (-s) = 0 at hy; linarith
    have hy2 : 3 * y 2 ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
      have hcs2 : (u 0 * y 0 + u 1 * y 1) ^ 2 ≤ (u 0 ^ 2 + u 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
        nlinarith [sq_nonneg (u 0 * y 1 - u 1 * y 0)]
      nlinarith [mul_le_mul_of_nonneg_right hs_sq (sq_nonneg (y 2)),
        mul_le_mul_of_nonneg_right hu_le (show 0 ≤ y 0 ^ 2 + y 1 ^ 2 by positivity),
        show s ^ 2 * y 2 ^ 2 = (u 0 * y 0 + u 1 * y 1) ^ 2 by rw [hy_eq]; ring]
    have hdiag : (3 / 2 : ℝ) * ‖y‖ ^ 2 ≤ ⟪y, diag420CLM y⟫ := by
      have hinner : ⟪y, diag420CLM y⟫ = 4 * y 0 ^ 2 + 2 * y 1 ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [diag420CLM, toEuclideanCLM_apply_coord, Fin.sum_univ_three,
          Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
          RCLike.inner_apply, conj_trivial]
        norm_num; ring
      rw [hinner, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; linarith [sq_nonneg (y 0)]
    have hdiff : |⟪y, (hessianOp (loss3D μ) w - diag420CLM) y⟫| ≤ (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
      have h727 := (norm_hessianOp_sub_diag420_le hw).trans
        (by linarith [abs_mu_le_inv_pow4 hμ] : 727 * |μ| ≤ 1 / 4)
      have hcs := (abs_real_inner_le_norm y _).trans (mul_le_mul_of_nonneg_left
        (((hessianOp (loss3D μ) w - diag420CLM).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right h727 (norm_nonneg _))) (norm_nonneg _))
      linarith [show ‖y‖ * ((1 / 4 : ℝ) * ‖y‖) = (1 / 4 : ℝ) * ‖y‖ ^ 2 by ring]
    have hlam : |⟪y, lam3D μ w • y⟫| ≤ (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)]
      exact mul_le_mul_of_nonneg_right (abs_lam3D_le hμ hw) (sq_nonneg _)
    rw [show hessianOp (loss3D μ) w y - lam3D μ w • y =
      diag420CLM y + (hessianOp (loss3D μ) w - diag420CLM) y - lam3D μ w • y by simp [sub_apply],
      inner_sub_right, inner_add_right]
    linarith [(abs_le.mp hdiff).1, (abs_le.mp hlam).2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  set dv := fderiv ℝ (vd3D μ) w h
  have hinner_eq : ⟪dv, hessianOp (loss3D μ) w dv - lam3D μ w • dv⟫ = -⟪dv, D h (vd3D μ w)⟫ := by
    have hsub : hessianOp (loss3D μ) w dv - lam3D μ w • dv =
        fderiv ℝ (lam3D μ) w h • vd3D μ w - D h (vd3D μ w) := by
      rw [sub_eq_iff_eq_add]
      have heq' := congrArg (· - D h (vd3D μ w)) (h_eq h)
      rw [add_sub_cancel_left] at heq'; rw [heq']; abel
    have h_orth_dv : ⟪dv, vd3D μ w⟫ = 0 := by rw [real_inner_comm]; exact h_orth h
    rw [hsub, inner_sub_right, inner_smul_right, h_orth_dv, mul_zero, zero_sub]
  have hDh : ‖D h (vd3D μ w)‖ ≤ 781 * |μ| * ‖h‖ := ((D h).le_opNorm _).trans (by
    rw [norm_vd3D, mul_one]; exact (D.le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (hD_bound hw) (norm_nonneg _)))
  have hcs : |⟪dv, D h (vd3D μ w)⟫| ≤ 781 * |μ| * ‖h‖ * ‖dv‖ :=
    ((abs_real_inner_le_norm dv _).trans
      (mul_le_mul_of_nonneg_left hDh (norm_nonneg _))).trans_eq (by ring)
  have hdv_le : ‖dv‖ ≤ 781 * |μ| * ‖h‖ := by
    have hsq_le : ‖dv‖ ^ 2 ≤ (781 * |μ| * ‖h‖) * ‖dv‖ := by
      linarith [h_coerc dv (h_orth h), hinner_eq, (abs_le.mp hcs).1]
    rcases eq_or_lt_of_le (norm_nonneg dv) with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith) hpos
  exact hdv_le.trans ((mul_le_mul_of_nonneg_right (mul_781_le_kappa_div_eight hμ)
    (norm_nonneg h)).trans_eq (by ring))

private lemma item1_flatGrad_3D {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ valley3D) :
    ‖flatProj (vd3D μ) u (gradient (loss3D μ) u)‖ ≤ (4 : ℝ) / 3 := by
  rw [flatProj_apply_of_norm_eq_one (norm_vd3D μ u), norm_smul, norm_vd3D, mul_one,
    Real.norm_eq_abs, gradient_loss3D_eq_gradient3D]
  obtain ⟨hx, hy⟩ := abs_coord_le_25_of_mem_valley3D hu; have hmu4 := abs_mu_le_inv_pow4 hμ
  have hs_u : Real.sqrt (u 0 ^ 2 + u 1 ^ 2) ≤ 25 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, ((mem_valley3D_iff u).mp hu).le⟩
  have hu3 : ‖u3D μ u‖ ≤ 1 / 1000 :=
    (norm_u3D_le_three_mul_norm_xy hμ hu).trans (by nlinarith [abs_nonneg μ])
  have hsq : u3D μ u 0 ^ 2 + u3D μ u 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    have hsum : u3D μ u 0 ^ 2 + u3D μ u 1 ^ 2 = ‖u3D μ u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hsum]; exact sq_le_sq' (by linarith [norm_nonneg (u3D μ u)]) hu3
  have hv0 : |vd3D μ u 0| ≤ 1 / 1000 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    change |u3D μ u 0| ^ 2 ≤ _; rw [sq_abs]; nlinarith [sq_nonneg (u3D μ u 1)])
  have hv1 : |vd3D μ u 1| ≤ 1 / 1000 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    change |u3D μ u 1| ^ 2 ≤ _; rw [sq_abs]; nlinarith [sq_nonneg (u3D μ u 0)])
  have hv2 : |vd3D μ u 2| ≤ 1 := by
    rw [show vd3D μ u 2 = -Real.sqrt (1 - ‖u3D μ u‖ ^ 2) from rfl,
      abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (sqrt_one_sub_norm_sq_bounds (norm_u3D_le_half μ u)).2
  have hg01 : ∀ c x y : ℝ, |y| ≤ 25 → |c * x + μ * y * Real.sin (u 2)| ≤ |c| * |x| + 25 * |μ| :=
    fun c x y hy' ↦ (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_mul]
      linarith [show |μ| * |y| * |Real.sin (u 2)| ≤ |μ| * 25 * 1 by
        gcongr; exact Real.abs_sin_le_one _])
  have hg0 : |gradient3D μ u 0| ≤ 101 := by
    change |4 * u 0 + μ * u 1 * Real.sin (u 2)| ≤ 101
    have := hg01 4 (u 0) (u 1) hy; rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this; linarith
  have hg1 : |gradient3D μ u 1| ≤ 51 := by
    change |2 * u 1 + μ * u 0 * Real.sin (u 2)| ≤ 51
    have := hg01 2 (u 1) (u 0) hx; rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith
  have hg2 : |gradient3D μ u 2| ≤ 101 / 100 := by
    change |-1 + μ * u 0 * u 1 * Real.cos (u 2)| ≤ 101 / 100
    have : |μ * u 0 * u 1 * Real.cos (u 2)| ≤ |μ| * 25 * 25 * 1 := by
      rw [abs_mul, abs_mul, abs_mul]; gcongr; exact Real.abs_cos_le_one _
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_one]; linarith)
  rw [PiLp.inner_apply]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial, abs_mul]
  nlinarith [mul_le_mul hg0 hv0 (abs_nonneg _) (by positivity),
    mul_le_mul hg1 hv1 (abs_nonneg _) (by positivity),
    mul_le_mul hg2 hv2 (abs_nonneg _) (by positivity)]

private lemma item4_unique_3D {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ valley3D \ river3D) :
    ¬ ∃ c : ℝ, gradient (loss3D μ) w = c • vd3D μ w := by
  rintro ⟨c, hc⟩
  have hr_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra hle; apply hw.2; rw [mem_river3D_iff]
    exact ⟨by nlinarith [sq_nonneg (w 1)], by nlinarith [sq_nonneg (w 0)]⟩
  obtain ⟨hx, hy⟩ := abs_coord_le_25_of_mem_valley3D hw.1; have hmu4 := abs_mu_le_inv_pow4 hμ
  have hc2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hc
  rw [gradient_loss3D_eq_gradient3D] at hc2; simp only [PiLp.smul_apply, smul_eq_mul] at hc2
  have hg2_abs : |gradient3D μ w 2| ≤ 5 / 4 := by
    change |-1 + μ * w 0 * w 1 * Real.cos (w 2)| ≤ 5 / 4
    have : |μ * w 0 * w 1 * Real.cos (w 2)| ≤ |μ| * 25 * 25 * 1 := by
      rw [abs_mul, abs_mul, abs_mul]; gcongr; exact Real.abs_cos_le_one _
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_one]; linarith)
  have hc_abs : |c| ≤ 5 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (sqrt_one_sub_norm_sq_bounds (norm_u3D_le_half μ w)).1 (abs_nonneg c)
    have heq : Real.sqrt (1 - ‖u3D μ w‖ ^ 2) * |c| = |gradient3D μ w 2| := by
      rw [hc2, show vd3D μ w 2 = -Real.sqrt (1 - ‖u3D μ w‖ ^ 2) from rfl,
        abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    linarith
  have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hc
  have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hc
  rw [gradient_loss3D_eq_gradient3D] at hc0 hc1; simp only [PiLp.smul_apply, smul_eq_mul] at hc0 hc1
  have hu_sq : vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2 ≤ 9 * μ ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by
    have h2 : ‖u3D μ w‖ ^ 2 ≤ (3 * |μ| * Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_u3D_le_three_mul_norm_xy hμ hw.1)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow, mul_pow, sq_abs,
      Real.sq_sqrt hr_pos.le] at h2
    change u3D μ w 0 ^ 2 + u3D μ w 1 ^ 2 ≤ _; linarith
  have hupper : (c * vd3D μ w 0) ^ 2 + (c * vd3D μ w 1) ^ 2 ≤
      (1 / 4 : ℝ) * (w 0 ^ 2 + w 1 ^ 2) := by
    have hc_sq : c ^ 2 ≤ 9 := by nlinarith [abs_le.mp hc_abs]
    have hmu_sq : μ ^ 2 ≤ 1 / 10000 := by nlinarith [abs_le.mp hmu4]
    nlinarith [mul_le_mul hc_sq hu_sq (by positivity) (by norm_num),
      show (c * vd3D μ w 0) ^ 2 + (c * vd3D μ w 1) ^ 2 =
        c ^ 2 * (vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2) by ring]
  have hlower : w 0 ^ 2 + w 1 ^ 2 ≤ gradient3D μ w 0 ^ 2 + gradient3D μ w 1 ^ 2 := by
    change w 0 ^ 2 + w 1 ^ 2 ≤
      (4 * w 0 + μ * w 1 * Real.sin (w 2)) ^ 2 + (2 * w 1 + μ * w 0 * Real.sin (w 2)) ^ 2
    have hsin2 := Real.sin_sq_le_one (w 2); have hmu2 : μ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hmu4]
    have hb : ∀ t : ℝ, (μ * t * Real.sin (w 2)) ^ 2 ≤ t ^ 2 := fun t ↦ by
      rw [mul_pow, mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hmu2 (sq_nonneg t),
        mul_le_mul_of_nonneg_left hsin2 (by positivity : 0 ≤ μ ^ 2 * t ^ 2)]
    nlinarith [sq_nonneg (2 * w 0 + μ * w 1 * Real.sin (w 2)),
      sq_nonneg (w 1 + μ * w 0 * Real.sin (w 2)), hb (w 0), hb (w 1)]
  rw [hc0, hc1] at hlower; linarith

/-- Concrete 3-dimensional `RiverValleyLandscape 3` inhabitant for `loss3D μ`
($|\mu| \le 200^{-40}$) with river `river3D`, open valley `valley3D`, bottom-eigenvector field
`vd3D μ`, and parameters $\gamma = 1$, $\gamma_{\max} = 200$, $g_{\max} = 4$,
$\gamma_{\mathrm{flat}} = 200^{-20}$, $\kappa = 200^{-32}$. -/
noncomputable def landscape3D (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    RiverValleyLandscape 3 where
  hd := by norm_num
  L := loss3D μ; L_smooth := loss3D_contDiff μ
  M := river3D; M_submanifold := isEmbeddedSubmanifold_river3D
  U := valley3D; U_open := isOpen_valley3D; M_subset_U := river3D_subset_valley3D
  v_d := vd3D μ; v_d_smooth := vd3D_contDiffOn hμ; v_d_unit := fun w _ ↦ norm_vd3D μ w
  v_d_eig := fun w hw ↦ by
    rw [hessianOp_vd3D_eq_lam3D hμ hw, lam3D_eq_hessianEigenvalue hμ hw]; rfl
  exists_align := fun w hw ↦ by
    have hwR := (mem_river3D_iff w).mp hw
    have hg : gradient (loss3D μ) w = vd3D μ w := by
      rw [gradient_loss3D, hwR.1, hwR.2, vd3D_eq_of_mem_river3D μ hw]; simp
    have hnorm : ‖gradient (loss3D μ) w‖ = 1 := by rw [hg, norm_vd3D]
    refine ⟨fun hz ↦ by rw [hz, norm_zero] at hnorm; norm_num at hnorm,
      by rw [hnorm, inv_one, one_smul, hg]⟩
  γ_flat := (200 : ℝ)⁻¹ ^ 20; γ := 1; γ_max := 200; g_max := 4; κ := (200 : ℝ)⁻¹ ^ 32
  γ_flat_nonneg := (by positivity); γ_pos := (by norm_num); γ_max_nonneg := (by norm_num)
  g_max_pos := (by norm_num); κ_nonneg := (by positivity)
  item1_ball := fun _ hw ↦ ball_subset_valley3D hw
  item1_flatGrad := fun _ hu ↦ item1_flatGrad_3D hμ hu
  item2_scales := by
    have hk12 : ((200 : ℝ)⁻¹ ^ 32) ^ (1 / 2 : ℝ) = (200 : ℝ)⁻¹ ^ 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hk132 : ((200 : ℝ)⁻¹ ^ 32) ^ (1 / 32 : ℝ) = (200 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h4 := inv200_pow_le (k := 16) (m := 20) (by norm_num)
    refine ⟨by rw [mul_one]; exact inv200_pow_le (by norm_num),
      by rw [hk12]; nlinarith, by rw [hk132]; norm_num, by norm_num⟩
  item2_eigs := fun _ hw ↦ let hb := hessianEigenvalue_3D_bounds hμ hw
    ⟨hb.1, by rw [show (⟨3 - 2, by omega⟩ : Fin 3) = 1 from rfl]; exact hb.2.1, hb.2.2⟩
  item3_spin := fun _ hw ↦ ⟨norm_fderiv_vd3D_le hμ hw, norm_iteratedFDeriv_three_loss3D_le hμ hw⟩
  item4_unique := fun _ hw ↦ item4_unique_3D hμ hw

@[simp] theorem landscape3D_L (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).L = loss3D μ := by rfl
@[simp] theorem landscape3D_M (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).M = river3D := by rfl
@[simp] theorem landscape3D_U (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).U = valley3D := by rfl
@[simp] theorem landscape3D_v_d (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).v_d = vd3D μ := by rfl
@[simp] theorem landscape3D_γ (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).γ = 1 := by rfl
@[simp] theorem landscape3D_γ_max (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).γ_max = 200 := by rfl
@[simp] theorem landscape3D_g_max (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).g_max = 4 := by rfl
@[simp] theorem landscape3D_γ_flat (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).γ_flat = (200 : ℝ)⁻¹ ^ 20 := by rfl
@[simp] theorem landscape3D_κ (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).κ = (200 : ℝ)⁻¹ ^ 32 := by rfl

end Papers.arxiv_2609_30957

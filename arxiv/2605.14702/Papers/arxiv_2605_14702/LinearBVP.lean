module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.CubicReduction
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear BVP Solvers, Duhamel Shooting Matrix, and Anisotropic Scaling Invariance

This module constructs exact $C^2$ solutions to the inhomogeneous linear boundary-value problem
$(\mu I - \mathcal{L}_T)(y, \theta) = (F_1, F_2)$ with `SatisfiesPrimalBC nu (mkProfile 0 y θ)`
via the $4 \times 4$ matrix exponential and Duhamel variation-of-parameters formula, handles both
the non-resonant case ($\det S(\mu) \neq 0$) and the resonant Fredholm-orthogonal case at
$\mu = i\omega_c$ ($S_{1,0}(i\omega_c) \neq 0$, $\Psi_Y(1) \neq 0$, $(\Psi, F)_\Gamma = 0$),
and establishes invariance of the shooting conditions under shear-stretch anisotropic rescaling
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.transverseMatrix`, `Papers.arxiv_2605_14702.forcingVec`,
  `Papers.arxiv_2605_14702.duhamelSol`, `Papers.arxiv_2605_14702.shootingMatrix`:
  first-order $4 \times 4$ companion matrix, forcing vector, Duhamel variation-of-parameters
  integrator, and $2 \times 2$ tip-BC shooting matrix.
* `Papers.arxiv_2605_14702.solveTransverseBVP_of_det_ne_zero`,
  `Papers.arxiv_2605_14702.solveTransverseBVP_resonant`: exact $C^2$ non-resonant and
  resonant Fredholm BVP solvers on all of $\mathbb{R}$.
* `Papers.arxiv_2605_14702.shootingMatrix_anisoScaling`: exact invariance of
  $\det S$ and $S_{1,0} \neq 0$ under shear-stretch anisotropic rescaling.

## Source correspondence

* Sections III–V (`eq:tiplinear`–`eq:cubic_transform`) and Appendix B.3–B.4 (`sec:weaklynonlinear`)
  of `manuscript.tex` (`v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

open scoped Matrix.Norms.Operator

/-! ### Section 1: Companion Matrix, Duhamel Integrator, and Shooting Matrix -/

/-- $4 \times 4$ companion matrix representing $(\mu I - \mathcal{L}_T)(y, \theta) = (F_1, F_2)$
for state vector $z = [y, y', \theta, \theta']^\top$. -/
noncomputable def transverseMatrix (kt2 gt3 nu Fc : ℝ) (μ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     μ / (kt2 : ℂ), 0, 0, (anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ);
     0, 0, 0, 1;
     0, -(anisoMu kt2 nu Fc : ℂ), (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + (gt3 : ℂ) * μ, 0]

theorem transverseMatrix_def (kt2 gt3 nu Fc : ℝ) (μ : ℂ) :
    transverseMatrix kt2 gt3 nu Fc μ =
      !![0, 1, 0, 0;
         μ / (kt2 : ℂ), 0, 0, (anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ);
         0, 0, 0, 1;
         0, -(anisoMu kt2 nu Fc : ℂ), (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + (gt3 : ℂ) * μ, 0] := by
  unfold transverseMatrix; rfl

/-- Inhomogeneous forcing column vector $[0, -F_1/\tilde{k}_2, 0, -\tilde{\gamma}_3 F_2]^\top$
for the $4 \times 4$ first-order ODE $z' = A z + \text{forcingVec}$. -/
noncomputable def forcingVec (kt2 gt3 : ℝ) (F₁ F₂ : ℝ → ℂ) (u : ℝ) : Fin 4 → ℂ :=
  ![0, -(F₁ u / (kt2 : ℂ)), 0, -((gt3 : ℂ) * F₂ u)]

theorem forcingVec_def (kt2 gt3 : ℝ) (F₁ F₂ : ℝ → ℂ) (u : ℝ) :
    forcingVec kt2 gt3 F₁ F₂ u = ![0, -(F₁ u / (kt2 : ℂ)), 0, -((gt3 : ℂ) * F₂ u)] := by
  unfold forcingVec; rfl

/-- Duhamel variation-of-parameters solution to $z'(u) = A z(u) + \text{rhs}(u)$,
$z(0) = z_0$. -/
noncomputable def duhamelSol (A : Matrix (Fin 4) (Fin 4) ℂ) (rhs : ℝ → (Fin 4 → ℂ))
    (z0 : Fin 4 → ℂ) (u : ℝ) : Fin 4 → ℂ :=
  Matrix.mulVec (NormedSpace.exp (u • A))
    (z0 + ∫ ζ in (0 : ℝ)..u, Matrix.mulVec (NormedSpace.exp ((-ζ) • A)) (rhs ζ))

theorem duhamelSol_def (A : Matrix (Fin 4) (Fin 4) ℂ) (rhs : ℝ → (Fin 4 → ℂ))
    (z0 : Fin 4 → ℂ) (u : ℝ) :
    duhamelSol A rhs z0 u =
      Matrix.mulVec (NormedSpace.exp (u • A))
        (z0 + ∫ ζ in (0 : ℝ)..u, Matrix.mulVec (NormedSpace.exp ((-ζ) • A)) (rhs ζ)) := by
  unfold duhamelSol; rfl

@[simp]
theorem duhamelSol_zero (A : Matrix (Fin 4) (Fin 4) ℂ) (rhs : ℝ → (Fin 4 → ℂ))
    (z0 : Fin 4 → ℂ) :
    duhamelSol A rhs z0 0 = z0 := by
  rw [duhamelSol_def, zero_smul, NormedSpace.exp_zero, intervalIntegral.integral_same,
    add_zero, Matrix.one_mulVec]

/-- $2 \times 2$ shooting matrix mapping tip-slope initial data $(y'(0), \theta'(0))$ (with
$y(0) = \theta(0) = 0$) to $(y'(1) - \nu \theta(1), \theta'(1))$. -/
noncomputable def shootingMatrix (kt2 gt3 nu Fc : ℝ) (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let E := NormedSpace.exp (transverseMatrix kt2 gt3 nu Fc μ)
  !![E 1 1 - (nu : ℂ) * E 2 1, E 1 3 - (nu : ℂ) * E 2 3;
     E 3 1, E 3 3]

theorem shootingMatrix_def (kt2 gt3 nu Fc : ℝ) (μ : ℂ) :
    shootingMatrix kt2 gt3 nu Fc μ =
      let E := NormedSpace.exp (transverseMatrix kt2 gt3 nu Fc μ)
      !![E 1 1 - (nu : ℂ) * E 2 1, E 1 3 - (nu : ℂ) * E 2 3;
         E 3 1, E 3 3] := by
  unfold shootingMatrix; rfl

private theorem matEntryCLM_bound (i j : Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖M i j‖ ≤ (1 : ℝ) * ‖M‖ := by
  simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j

private noncomputable def matEntryCLM (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (matEntryCLM_bound i j)

private theorem hasDerivAt_exp_smul_entry (A : Matrix (Fin 4) (Fin 4) ℂ) (u : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) ((A * NormedSpace.exp (u • A)) i j) u :=
  (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' A u)

private theorem continuous_exp_smul_entry (A : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_exp_smul_entry A u i j).continuousAt

private theorem continuous_exp_neg_smul_mulVec (A : Matrix (Fin 4) (Fin 4) ℂ)
    {rhs : ℝ → (Fin 4 → ℂ)} (hrhs : Continuous rhs) :
    Continuous (fun ζ : ℝ ↦ Matrix.mulVec (NormedSpace.exp ((-ζ) • A)) (rhs ζ)) := by
  rw [continuous_pi_iff]
  intro i
  simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hc (j : Fin 4) : Continuous (fun ζ : ℝ ↦ NormedSpace.exp ((-ζ) • A) i j * rhs ζ j) :=
    ((continuous_exp_smul_entry A i j).comp continuous_neg).mul ((continuous_apply j).comp hrhs)
  exact (((hc 0).fun_add (hc 1)).fun_add (hc 2)).fun_add (hc 3)

private theorem exp_smul_mul_exp_neg_smul (A : Matrix (Fin 4) (Fin 4) ℂ) (u : ℝ) :
    NormedSpace.exp (u • A) * NormedSpace.exp ((-u) • A) = 1 := by
  rw [neg_smul]
  exact Matrix.exp_mul_exp_neg (u • A)

private theorem hasDerivAt_duhamelSol (A : Matrix (Fin 4) (Fin 4) ℂ) {rhs : ℝ → (Fin 4 → ℂ)}
    (hrhs : Continuous rhs) (z0 : Fin 4 → ℂ) (u : ℝ) (i : Fin 4) :
    HasDerivAt (fun s ↦ duhamelSol A rhs z0 s i)
      ((Matrix.mulVec A (duhamelSol A rhs z0 u) + rhs u) i) u := by
  let I : ℝ → (Fin 4 → ℂ) := fun s ↦
    z0 + ∫ ζ in (0 : ℝ)..s, Matrix.mulVec (NormedSpace.exp ((-ζ) • A)) (rhs ζ)
  have hI_deriv : HasDerivAt I (Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u)) u := by
    have hint := (continuous_exp_neg_smul_mulVec A hrhs).integral_hasStrictDerivAt 0 u
    simpa [I] using hint.hasDerivAt.const_add z0
  have hI_comp (j : Fin 4) :
      HasDerivAt (fun s ↦ I s j) (Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u) j) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) j).hasFDerivAt.comp_hasDerivAt
      u hI_deriv
  have hterm (j : Fin 4) :
      HasDerivAt (fun s ↦ NormedSpace.exp (s • A) i j * I s j)
        ((A * NormedSpace.exp (u • A)) i j * I u j +
          NormedSpace.exp (u • A) i j *
            Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u) j) u :=
    (hasDerivAt_exp_smul_entry A u i j).mul (hI_comp j)
  have hsum :
      HasDerivAt (fun s ↦ ∑ j : Fin 4, NormedSpace.exp (s • A) i j * I s j)
        (∑ j : Fin 4, ((A * NormedSpace.exp (u • A)) i j * I u j +
          NormedSpace.exp (u • A) i j *
            Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u) j)) u :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hfun : (fun s ↦ duhamelSol A rhs z0 s i) =
      fun s ↦ ∑ j : Fin 4, NormedSpace.exp (s • A) i j * I s j := by
    ext s; simp only [duhamelSol_def, I, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin 4, (A * NormedSpace.exp (u • A)) i j * I u j) =
      Matrix.mulVec A (duhamelSol A rhs z0 u) i := by
    change Matrix.mulVec (A * NormedSpace.exp (u • A)) (I u) i = _
    rw [← Matrix.mulVec_mulVec]; rfl
  have hs2 : (∑ j : Fin 4, NormedSpace.exp (u • A) i j *
        Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u) j) =
      rhs u i := by
    change Matrix.mulVec (NormedSpace.exp (u • A))
      (Matrix.mulVec (NormedSpace.exp ((-u) • A)) (rhs u)) i = rhs u i
    rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_neg_smul, Matrix.one_mulVec]
  rw [hs1, hs2]; rfl

private theorem continuous_duhamelSol (A : Matrix (Fin 4) (Fin 4) ℂ) {rhs : ℝ → (Fin 4 → ℂ)}
    (hrhs : Continuous rhs) (z0 : Fin 4 → ℂ) :
    Continuous (duhamelSol A rhs z0) := by
  rw [continuous_pi_iff]
  intro i
  exact continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_duhamelSol A hrhs z0 u i).continuousAt

private theorem contDiff_two_of_hasDerivAt {f df ddf : ℝ → ℂ}
    (hdf : ∀ u, HasDerivAt f (df u) u) (hddf : ∀ u, HasDerivAt df (ddf u) u)
    (hc : Continuous ddf) :
    ContDiff ℝ 2 f := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hdf u).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv f = df from funext fun u ↦ (hdf u).deriv, contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hddf u).differentiableAt, ?_⟩
  simpa only [show deriv df = ddf from funext fun u ↦ (hddf u).deriv] using hc

private theorem transverseMatrix_ode_of_duhamel {kt2 gt3 nu Fc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) (μ : ℂ) {F₁ F₂ : ℝ → ℂ}
    (hF1 : Continuous F₁) (hF2 : Continuous F₂) (z0 : Fin 4 → ℂ) :
    let A := transverseMatrix kt2 gt3 nu Fc μ
    let rhs := forcingVec kt2 gt3 F₁ F₂
    let z := duhamelSol A rhs z0
    let y : ℝ → ℂ := fun u ↦ z u 0
    let θ : ℝ → ℂ := fun u ↦ z u 2
    ContDiff ℝ 2 y ∧ ContDiff ℝ 2 θ ∧
      y 0 = z0 0 ∧ deriv y 0 = z0 1 ∧ θ 0 = z0 2 ∧ deriv θ 0 = z0 3 ∧
      (∀ u : ℝ, deriv y u = z u 1 ∧ deriv θ u = z u 3) ∧
      (∀ u : ℝ, ∀ i : Fin 3,
        μ * mkProfile 0 y θ u i - linearOpL kt2 kt2 1 gt3 nu Fc (mkProfile 0 y θ) u i =
          mkProfile 0 F₁ F₂ u i) := by
  intro A rhs z y θ
  have hrhs_cont : Continuous rhs := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · simp only [rhs, forcingVec_def]; exact continuous_const
    · simp only [rhs, forcingVec_def]; exact (hF1.div_const _).neg
    · simp only [rhs, forcingVec_def]; exact continuous_const
    · simp only [rhs, forcingVec_def]; exact (continuous_const.mul hF2).neg
  have hz_cont : Continuous z := continuous_duhamelSol A hrhs_cont z0
  have hd (u : ℝ) (i : Fin 4) := hasDerivAt_duhamelSol A hrhs_cont z0 u i
  have hrow0 (u : ℝ) : (Matrix.mulVec A (z u) + rhs u) 0 = z u 1 := by
    simp only [Pi.add_apply, A, transverseMatrix_def, rhs, forcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
    simp
  have hrow1 (u : ℝ) : (Matrix.mulVec A (z u) + rhs u) 1 =
      (μ / (kt2 : ℂ)) * z u 0 + ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ)) * z u 3 -
        F₁ u / (kt2 : ℂ) := by
    simp only [Pi.add_apply, A, transverseMatrix_def, rhs, forcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
    simp; ring
  have hrow2 (u : ℝ) : (Matrix.mulVec A (z u) + rhs u) 2 = z u 3 := by
    simp only [Pi.add_apply, A, transverseMatrix_def, rhs, forcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
    simp
  have hrow3 (u : ℝ) : (Matrix.mulVec A (z u) + rhs u) 3 =
      -((anisoMu kt2 nu Fc : ℂ) * z u 1) +
        ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + (gt3 : ℂ) * μ) * z u 2 -
        (gt3 : ℂ) * F₂ u := by
    simp only [Pi.add_apply, A, transverseMatrix_def, rhs, forcingVec_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
    simp; ring
  have hdy : ∀ u, HasDerivAt y (z u 1) u := fun u ↦ by
    have h := hd u 0
    change HasDerivAt y ((Matrix.mulVec A (z u) + rhs u) 0) u at h
    rwa [hrow0 u] at h
  have hdθ : ∀ u, HasDerivAt θ (z u 3) u := fun u ↦ by
    have h := hd u 2
    change HasDerivAt θ ((Matrix.mulVec A (z u) + rhs u) 2) u at h
    rwa [hrow2 u] at h
  have hd2y : ∀ u, HasDerivAt (fun s ↦ z s 1) ((Matrix.mulVec A (z u) + rhs u) 1) u :=
    fun u ↦ hd u 1
  have hd2θ : ∀ u, HasDerivAt (fun s ↦ z s 3) ((Matrix.mulVec A (z u) + rhs u) 3) u :=
    fun u ↦ hd u 3
  have hc1 : Continuous (fun u ↦ (Matrix.mulVec A (z u) + rhs u) 1) := by
    simp_rw [hrow1]; fun_prop
  have hc3 : Continuous (fun u ↦ (Matrix.mulVec A (z u) + rhs u) 3) := by
    simp_rw [hrow3]; fun_prop
  have hy_cd : ContDiff ℝ 2 y := contDiff_two_of_hasDerivAt hdy hd2y hc1
  have hθ_cd : ContDiff ℝ 2 θ := contDiff_two_of_hasDerivAt hdθ hd2θ hc3
  have hdy_eq : deriv y = fun u ↦ z u 1 := funext fun u ↦ (hdy u).deriv
  have hdθ_eq : deriv θ = fun u ↦ z u 3 := funext fun u ↦ (hdθ u).deriv
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  have hgt3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  refine ⟨hy_cd, hθ_cd, by simp [y, z], by simp [hdy_eq, z], by simp [θ, z], by simp [hdθ_eq, z],
    fun u ↦ ⟨congrFun hdy_eq u, congrFun hdθ_eq u⟩, fun u i ↦ ?_⟩
  fin_cases i
  · simp [mkProfile_zero]
  · change μ * mkProfile 0 y θ u 1 - linearOpL kt2 kt2 1 gt3 nu Fc (mkProfile 0 y θ) u 1 =
      mkProfile 0 F₁ F₂ u 1
    simp only [mkProfile_one, mkProfile_two, linearOpL_one, iteratedDeriv_succ, iteratedDeriv_zero,
      hdy_eq, hdθ_eq, (hd2y u).deriv, hrow1 u]
    dsimp only [y]
    field_simp [hkt2_c]; ring
  · change μ * mkProfile 0 y θ u 2 - linearOpL kt2 kt2 1 gt3 nu Fc (mkProfile 0 y θ) u 2 =
      mkProfile 0 F₁ F₂ u 2
    simp only [mkProfile_one, mkProfile_two, linearOpL_two, iteratedDeriv_succ, iteratedDeriv_zero,
      hdθ_eq, hdy_eq, (hd2θ u).deriv, hrow3 u]
    dsimp only [y, θ]
    field_simp [hgt3_c]; ring

/-! ### Section 2: Non-Resonant and Resonant Fredholm BVP Solvers -/

/-- Whenever the $2 \times 2$ shooting matrix is nonsingular,
i.e. `(shootingMatrix kt2 gt3 nu Fc μ).det ≠ 0`, and $\tilde{k}_2, \tilde{\gamma}_3 \neq 0$,
every continuous transverse forcing $(F_1, F_2)$ admits a global $C^2$ solution $(y, \theta)$
satisfying `SatisfiesPrimalBC nu (mkProfile 0 y θ)` and
$(\mu I - \mathcal{L})(0, y, \theta) = (0, F_1, F_2)$ on all of $\mathbb{R}$. -/
theorem solveTransverseBVP_of_det_ne_zero {kt1 kt2 gt1 gt3 nu Fc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) {μ : ℂ} {F₁ F₂ : ℝ → ℂ}
    (hF1 : Continuous F₁) (hF2 : Continuous F₂)
    (hdet : (shootingMatrix kt2 gt3 nu Fc μ).det ≠ 0) :
    ∃ y θ : ℝ → ℂ,
      ContDiff ℝ 2 y ∧ ContDiff ℝ 2 θ ∧ SatisfiesPrimalBC nu (mkProfile 0 y θ) ∧
        ∀ u : ℝ, ∀ i : Fin 3,
          μ * mkProfile 0 y θ u i - linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 y θ) u i =
            mkProfile 0 F₁ F₂ u i := by
  let A := transverseMatrix kt2 gt3 nu Fc μ
  let rhs := forcingVec kt2 gt3 F₁ F₂
  let E := NormedSpace.exp A
  let S := shootingMatrix kt2 gt3 nu Fc μ
  let zp := duhamelSol A rhs 0
  have hdet' : S 0 0 * S 1 1 - S 0 1 * S 1 0 ≠ 0 := by
    simpa [S, Matrix.det_fin_two] using hdet
  let r0 := -(zp 1 1 - (nu : ℂ) * zp 1 2)
  let r1 := -(zp 1 3)
  let c1 := (S 1 1 * r0 - S 0 1 * r1) / (S 0 0 * S 1 1 - S 0 1 * S 1 0)
  let c2 := (-S 1 0 * r0 + S 0 0 * r1) / (S 0 0 * S 1 1 - S 0 1 * S 1 0)
  let z0 : Fin 4 → ℂ := ![0, c1, 0, c2]
  have hlin1 : S 0 0 * c1 + S 0 1 * c2 = r0 := by
    calc S 0 0 * c1 + S 0 1 * c2
      _ = (S 0 0 * (S 1 1 * r0 - S 0 1 * r1) + S 0 1 * (-S 1 0 * r0 + S 0 0 * r1)) /
            (S 0 0 * S 1 1 - S 0 1 * S 1 0) := by
          dsimp only [c1, c2]; ring
      _ = r0 * (S 0 0 * S 1 1 - S 0 1 * S 1 0) / (S 0 0 * S 1 1 - S 0 1 * S 1 0) := by
          congr 1; ring
      _ = r0 := mul_div_cancel_right₀ r0 hdet'
  have hlin2 : S 1 0 * c1 + S 1 1 * c2 = r1 := by
    calc S 1 0 * c1 + S 1 1 * c2
      _ = (S 1 0 * (S 1 1 * r0 - S 0 1 * r1) + S 1 1 * (-S 1 0 * r0 + S 0 0 * r1)) /
            (S 0 0 * S 1 1 - S 0 1 * S 1 0) := by
          dsimp only [c1, c2]; ring
      _ = r1 * (S 0 0 * S 1 1 - S 0 1 * S 1 0) / (S 0 0 * S 1 1 - S 0 1 * S 1 0) := by
          congr 1; ring
      _ = r1 := mul_div_cancel_right₀ r1 hdet'
  obtain ⟨hy_cd, hθ_cd, hy0, _, hθ0, _, hd_eq, hode⟩ :=
    transverseMatrix_ode_of_duhamel (nu := nu) (Fc := Fc) hkt2 hgt3 μ hF1 hF2 z0
  let z := duhamelSol A rhs z0
  have hz_split (u : ℝ) : z u = Matrix.mulVec (NormedSpace.exp (u • A)) z0 + zp u := by
    simp only [z, zp, duhamelSol_def, zero_add, Matrix.mulVec_add]
  have hz1 (j : Fin 4) : z 1 j = Matrix.mulVec E z0 j + zp 1 j := by
    have := congrFun (hz_split 1) j
    simpa [E, one_smul] using this
  have he_z0 (j : Fin 4) : Matrix.mulVec E z0 j = E j 1 * c1 + E j 3 * c2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, z0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add, Matrix.cons_val]
    ring
  have hS00 : S 0 0 = E 1 1 - (nu : ℂ) * E 2 1 := by simp [S, shootingMatrix_def, E, A]
  have hS01 : S 0 1 = E 1 3 - (nu : ℂ) * E 2 3 := by simp [S, shootingMatrix_def, E, A]
  have hS10 : S 1 0 = E 3 1 := by simp [S, shootingMatrix_def, E, A]
  have hS11 : S 1 1 = E 3 3 := by simp [S, shootingMatrix_def, E, A]
  have hbc_y1 : deriv (fun s ↦ mkProfile 0 (fun u ↦ z u 0) (fun u ↦ z u 2) s 1) 1 -
      (nu : ℂ) * mkProfile 0 (fun u ↦ z u 0) (fun u ↦ z u 2) 1 2 = 0 := by
    simp only [mkProfile_one, mkProfile_two]
    have hd1 : deriv (fun s ↦ z s 0) 1 = z 1 1 := (hd_eq 1).1
    have hlin1' := hlin1
    rw [hS00, hS01] at hlin1'
    rw [hd1, hz1 1, hz1 2, he_z0 1, he_z0 2]
    linear_combination hlin1'
  have hbc_θ1 : deriv (fun s ↦ mkProfile 0 (fun u ↦ z u 0) (fun u ↦ z u 2) s 2) 1 = 0 := by
    simp only [mkProfile_two]
    have hd2 : deriv (fun s ↦ z s 2) 1 = z 1 3 := (hd_eq 1).2
    have hlin2' := hlin2
    rw [hS10, hS11] at hlin2'
    rw [hd2, hz1 3, he_z0 3]
    linear_combination hlin2'
  refine ⟨fun u ↦ z u 0, fun u ↦ z u 2, hy_cd, hθ_cd, ?_, fun u i ↦ ?_⟩
  · rw [SatisfiesPrimalBC_def]
    exact ⟨by simp [mkProfile_zero], by simp [mkProfile_one, z, duhamelSol_zero, z0],
      by simp [mkProfile_two, z, duhamelSol_zero, z0], by simp [mkProfile_zero], hbc_y1, hbc_θ1⟩
  · have hode' := hode u i
    fin_cases i
    · simp [mkProfile_zero]
    · dsimp only; simpa [linearOpL_one] using hode'
    · dsimp only; simpa [linearOpL_two] using hode'

private theorem intervalIntegrable_gammaInner_cont (gt1 gt3 : ℝ) {Ψ Φ : RodProfile}
    (hΨ : ∀ i, Continuous (fun u ↦ Ψ u i)) (hΦ : ∀ i, Continuous (fun u ↦ Φ u i)) :
    IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ Φ) MeasureTheory.volume 0 1 := by
  change IntervalIntegrable (fun u ↦ gammaInnerIntegrand gt1 gt3 Ψ Φ u) MeasureTheory.volume 0 1
  simp_rw [gammaInnerIntegrand_def]
  exact ((((hΨ 0).star.mul continuous_const |>.mul (hΦ 0)).add ((hΨ 1).star.mul (hΦ 1))).add
    ((hΨ 2).star.mul continuous_const |>.mul (hΦ 2))).intervalIntegrable 0 1

/-- Resonant Fredholm BVP solver at $\mu = i\omega_c$: whenever
`IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ` holds with $\Psi_Y(1) \neq 0$,
$(S(i\omega_c))_{1,0} \neq 0$, and $(\Psi, (0, F_1, F_2))_\Gamma = 0$, any continuous forcing
$(F_1, F_2)$ admits a global $C^2$ solution $(y, \theta)$ satisfying `SatisfiesPrimalBC nu` and
$(i\omega_c I - \mathcal{L})(0, y, \theta) = (0, F_1, F_2)$ on all of $\mathbb{R}$. -/
theorem solveTransverseBVP_resonant {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hkt2 : kt2 ≠ 0) (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0)
    {ΨY ΨΘ F₁ F₂ : ℝ → ℂ} (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    (hΨY1 : ΨY 1 ≠ 0) (hS10 : shootingMatrix kt2 gt3 nu Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0)
    (hF1 : Continuous F₁) (hF2 : Continuous F₂)
    (horth : gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ) (mkProfile 0 F₁ F₂) = 0) :
    ∃ y θ : ℝ → ℂ,
      ContDiff ℝ 2 y ∧ ContDiff ℝ 2 θ ∧ SatisfiesPrimalBC nu (mkProfile 0 y θ) ∧
        ∀ u : ℝ, ∀ i : Fin 3,
          Complex.I * (ωc : ℂ) * mkProfile 0 y θ u i -
            linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 y θ) u i =
            mkProfile 0 F₁ F₂ u i := by
  let μ : ℂ := Complex.I * (ωc : ℂ)
  let A := transverseMatrix kt2 gt3 nu Fc μ
  let rhs := forcingVec kt2 gt3 F₁ F₂
  let E := NormedSpace.exp A
  let zp := duhamelSol A rhs 0
  have hE31 : E 3 1 ≠ 0 := by simpa [shootingMatrix_def, E, A, μ] using hS10
  let c1 : ℂ := -(zp 1 3) / E 3 1
  let z0 : Fin 4 → ℂ := ![0, c1, 0, 0]
  obtain ⟨hy_cd, hθ_cd, hy0, _, hθ0, _, hd_eq, hode⟩ :=
    transverseMatrix_ode_of_duhamel (nu := nu) (Fc := Fc) hkt2 hgt3 μ hF1 hF2 z0
  let z := duhamelSol A rhs z0
  let y : ℝ → ℂ := fun u ↦ z u 0
  let θ : ℝ → ℂ := fun u ↦ z u 2
  have hz_split (u : ℝ) : z u = Matrix.mulVec (NormedSpace.exp (u • A)) z0 + zp u := by
    simp only [z, zp, duhamelSol_def, zero_add, Matrix.mulVec_add]
  have hz1 (j : Fin 4) : z 1 j = Matrix.mulVec E z0 j + zp 1 j := by
    have := congrFun (hz_split 1) j
    simpa [E, one_smul] using this
  have hbc_θ1 : deriv θ 1 = 0 := by
    have hd1 : deriv θ 1 = z 1 3 := (hd_eq 1).2
    rw [hd1, hz1 3]
    have he3 : Matrix.mulVec E z0 3 = E 3 1 * c1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, z0]
    rw [he3]; dsimp only [c1]; field_simp [hE31]; ring
  have hode_L : ∀ u : ℝ, ∀ i : Fin 3,
      μ * mkProfile 0 y θ u i - linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 y θ) u i =
        mkProfile 0 F₁ F₂ u i := fun u i ↦ by
    have h := hode u i
    fin_cases i
    · simp [mkProfile_zero]
    · dsimp only; simpa [linearOpL_one] using h
    · dsimp only; simpa [linearOpL_two] using h
  let Φ : RodProfile := mkProfile 0 y θ
  let Ψ : RodProfile := mkProfile 0 ΨY ΨΘ
  rcases (IsAdjointEigenmode_def kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ).mp hadj with
    ⟨hΨY, hΨΘ, hbcΨ, hodeΨ⟩
  rcases (SatisfiesAdjointBC_def kt2 nu Fc (mkProfile 0 ΨY ΨΘ)).mp hbcΨ with
    ⟨_, hΨY0, hΨΘ0, _, hΨbc1, hΨbc2⟩
  have hΨ_cd (i : Fin 3) : ContDiff ℝ 2 (fun u ↦ Ψ u i) := by
    fin_cases i
    · simpa [Ψ, mkProfile_zero] using contDiff_const
    · simpa [Ψ, mkProfile_one] using hΨY
    · simpa [Ψ, mkProfile_two] using hΨΘ
  have hΦ_cd (i : Fin 3) : ContDiff ℝ 2 (fun u ↦ Φ u i) := by
    fin_cases i
    · simpa [Φ, mkProfile_zero] using contDiff_const
    · simpa [Φ, mkProfile_one] using hy_cd
    · simpa [Φ, mkProfile_two] using hθ_cd
  have hΨ_cont (i : Fin 3) : Continuous (fun u ↦ Ψ u i) := (hΨ_cd i).continuous
  have hΦ_cont (i : Fin 3) : Continuous (fun u ↦ Φ u i) := (hΦ_cd i).continuous
  have hibp := gammaInner_linearOpL_ibp (kt1 := kt1) (kt2 := kt2) (nu := nu) (Fc := Fc)
    hgt1 hgt3 hΨ_cd hΦ_cd
    ⟨by simp [Ψ, mkProfile_zero], by simpa [Ψ, mkProfile_one] using hΨY0,
      by simpa [Ψ, mkProfile_two] using hΨΘ0⟩
    ⟨by simp [Φ, mkProfile_zero], by simp [Φ, mkProfile_one, y, z, duhamelSol_zero, z0],
      by simp [Φ, mkProfile_two, θ, z, duhamelSol_zero, z0]⟩
  have hF_cont (i : Fin 3) : Continuous (fun u ↦ mkProfile 0 F₁ F₂ u i) := by
    fin_cases i
    · simpa [mkProfile_zero] using continuous_const
    · simpa [mkProfile_one] using hF1
    · simpa [mkProfile_two] using hF2
  have hLΦ_eq : linearOpL kt1 kt2 gt1 gt3 nu Fc Φ = fun u i ↦ μ * Φ u i - mkProfile 0 F₁ F₂ u i :=
    funext fun u ↦ funext fun i ↦ by linear_combination -(hode_L u i)
  have hinner_left : gammaInner gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) =
      μ * gammaInner gt1 gt3 Ψ Φ := by
    rw [hLΦ_eq]
    have h1 : IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ (μ • Φ))
        MeasureTheory.volume 0 1 :=
      intervalIntegrable_gammaInner_cont gt1 gt3 hΨ_cont fun i ↦ continuous_const.mul (hΦ_cont i)
    have h2 := intervalIntegrable_gammaInner_cont gt1 gt3 hΨ_cont hF_cont
    change gammaInner gt1 gt3 Ψ ((μ • Φ) - mkProfile 0 F₁ F₂) = μ * gammaInner gt1 gt3 Ψ Φ
    rw [gammaInner_sub_right gt1 gt3 Ψ _ _ h1 h2, gammaInner_smul_right, horth, sub_zero]
  have hinner_right : gammaInner gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ =
      μ * gammaInner gt1 gt3 Ψ Φ := by
    have heq : gammaInner gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ =
        gammaInner gt1 gt3 (fun u i ↦ -(Complex.I * (ωc : ℂ)) * Ψ u i) Φ := by
      rw [gammaInner_def, gammaInner_def]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h0 := hodeΨ u hu 0; have h1 := hodeΨ u hu 1; have h2 := hodeΨ u hu 2
      simp only [gammaInnerIntegrand_def]; rw [← adjointOpL_def]; rw [h0, h1, h2]
    rw [heq, gammaInner_smul_left]
    have hstar : star (-(Complex.I * (ωc : ℂ))) = μ := by
      simp only [star_neg, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, μ]
      ring
    rw [hstar]
  have hibp_lhs : gammaInner gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) -
      gammaInner gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ = 0 := by
    rw [hinner_left, hinner_right, sub_self]
  rw [hibp_lhs] at hibp
  have hΨbc1_s : (kt2 : ℂ) * star (deriv ΨY 1) = (anisoMu kt2 nu Fc : ℂ) * star (ΨΘ 1) := by
    have hs := congrArg star (sub_eq_zero.mp hΨbc1)
    simpa [Complex.star_def, mkProfile_one, mkProfile_two, mul_comm] using hs
  have hΨbc2_s : star (deriv ΨΘ 1) = -(Fc : ℂ) * star (ΨY 1) := by
    have hs := congrArg star (add_eq_zero_iff_eq_neg.mp hΨbc2)
    simpa [Complex.star_def, mkProfile_one, mkProfile_two, mul_comm] using hs
  have hterm : 0 = (kt2 : ℂ) * star (ΨY 1) * (deriv y 1 - (nu : ℂ) * θ 1) := by
    have h := hibp
    simp only [Φ, Ψ, mkProfile_zero, mkProfile_one, mkProfile_two, Pi.zero_apply, deriv_const,
      star_zero, mul_zero, sub_zero, zero_add] at h
    rw [hbc_θ1, hΨbc2_s] at h
    have hmu : (anisoMu kt2 nu Fc : ℂ) = (kt2 : ℂ) * (nu : ℂ) + (Fc : ℂ) := by
      rw [anisoMu_def]; push_cast; ring
    linear_combination h - y 1 * hΨbc1_s - star (ΨY 1) * θ 1 * hmu
  have hbc_y1 : deriv (fun s ↦ Φ s 1) 1 - (nu : ℂ) * Φ 1 2 = 0 := by
    simp only [Φ, mkProfile_one, mkProfile_two]
    have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
    have hstarΨY1 : star (ΨY 1) ≠ 0 := by simpa using hΨY1
    exact (mul_eq_zero.mp hterm.symm).resolve_left (mul_ne_zero hkt2_c hstarΨY1)
  refine ⟨y, θ, hy_cd, hθ_cd, ?_, hode_L⟩
  rw [SatisfiesPrimalBC_def]
  exact ⟨by simp [mkProfile_zero], by simp [mkProfile_one, y, z, duhamelSol_zero, z0],
    by simp [mkProfile_two, θ, z, duhamelSol_zero, z0], by simp [mkProfile_zero],
    hbc_y1, by simpa [Φ, θ, mkProfile_two] using hbc_θ1⟩

/-! ### Section 3: Shear-Stretch Anisotropic Rescaling of Shooting Conditions -/

/-- Under the shear-stretch anisotropic rescaling (`anisotropic_hopf_scaling`) with parameter
$c \neq 0$, `shootingMatrix` conjugates by $\mathrm{diag}(1, c)$, leaving $S_{1,0} \neq 0$ and
$\det S \neq 0$ invariant across all anisotropic scales $c$. -/
theorem shootingMatrix_anisoScaling {κ gt3 nu Fc ωc kt2' gt3' nu' Fc' ωc' c : ℝ}
    (hc : c ≠ 0) (hkt2' : kt2' = c ^ 2 * κ) (hgt3' : gt3' = gt3 / c ^ 2)
    (hnu' : nu' = nu / c) (hmu_iso : anisoMu κ nu Fc = κ)
    (hmu' : anisoMu kt2' nu' Fc' = c * κ) (m : ℂ) :
    let S := shootingMatrix κ gt3 nu Fc (m * (ωc : ℂ))
    let S' := shootingMatrix kt2' gt3' nu' Fc' (m * (ωc' : ℂ))
    (ωc' = c ^ 2 * ωc →
      S' 1 0 = (c : ℂ) * S 1 0 ∧ S'.det = S.det) := by
  intro S S' hωc'
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, (c : ℂ), (c : ℂ)]
  let Dinv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, (c : ℂ)⁻¹, (c : ℂ)⁻¹]
  have hDDinv : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, hc_c]
  have hDinvD : Dinv * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, hc_c]
  let A := transverseMatrix κ gt3 nu Fc (m * (ωc : ℂ))
  let A' := transverseMatrix kt2' gt3' nu' Fc' (m * (ωc' : ℂ))
  have hA'_eq : A' = D * A * Dinv := by
    have h1 := mul_inv_cancel₀ hc_c
    have h2 := mul_inv_cancel₀ (pow_ne_zero 2 hc_c)
    ext i j
    dsimp only [A, A', D, Dinv]
    rw [transverseMatrix_def, transverseMatrix_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul, hmu_iso, hmu']
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
       first
       | (simp [hkt2', hgt3', hnu', hωc']; done)
       | simpa [hkt2', hωc', div_eq_mul_inv, mul_inv_rev] using
           (by linear_combination m * (ωc : ℂ) * (κ : ℂ)⁻¹ * h2 :
             m * ((c : ℂ) ^ 2 * (ωc : ℂ)) * ((κ : ℂ)⁻¹ * ((c : ℂ) ^ 2)⁻¹) =
               1 * (m * (ωc : ℂ) * (κ : ℂ)⁻¹) * 1)
       | simpa [hkt2', div_eq_mul_inv, mul_inv_rev, sq, mul_inv] using
           (by linear_combination (κ : ℂ) * (κ : ℂ)⁻¹ * (c : ℂ)⁻¹ * h1 :
             ((c : ℂ) * (κ : ℂ)) * ((κ : ℂ)⁻¹ * ((c : ℂ)⁻¹ * (c : ℂ)⁻¹)) =
               1 * ((κ : ℂ) * (κ : ℂ)⁻¹) * (c : ℂ)⁻¹)
       | simpa using h1.symm
       | simpa [hgt3', hnu', hωc', div_eq_mul_inv] using
           (by linear_combination (gt3 : ℂ) * (m * (ωc : ℂ)) * (h2 - h1) :
             ((c : ℂ) * (κ : ℂ)) * ((nu : ℂ) * (c : ℂ)⁻¹) +
               ((gt3 : ℂ) * ((c : ℂ) ^ 2)⁻¹) * (m * ((c : ℂ) ^ 2 * (ωc : ℂ))) =
               (c : ℂ) * ((κ : ℂ) * (nu : ℂ) + (gt3 : ℂ) * (m * (ωc : ℂ))) * (c : ℂ)⁻¹))
  have hpow (k : ℕ) : (D * A * Dinv) ^ k = D * A ^ k * Dinv := by
    induction k with
    | zero => simp [hDDinv]
    | succ n ih =>
      rw [pow_succ, ih]
      calc (D * A ^ n * Dinv) * (D * A * Dinv)
        _ = D * A ^ n * (Dinv * D) * A * Dinv := by simp only [Matrix.mul_assoc]
        _ = D * A ^ (n + 1) * Dinv := by
          rw [hDinvD, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]
  let conjL : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 4) (Fin 4) ℂ) D).comp
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin 4) (Fin 4) ℂ)).flip Dinv)
  have hconjL_apply (X : Matrix (Fin 4) (Fin 4) ℂ) : conjL X = D * X * Dinv := by
    change ContinuousLinearMap.mul ℝ (Matrix (Fin 4) (Fin 4) ℂ) D
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 4) (Fin 4) ℂ) X Dinv) = D * X * Dinv
    simp [Matrix.mul_assoc]
  have hsumA := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hsumA' := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A'
  have hsum_conj : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (D * A * Dinv) ^ k)
      (D * NormedSpace.exp A * Dinv) := by
    have hmap := conjL.hasSum hsumA
    refine (hconjL_apply (NormedSpace.exp A) ▸ hmap).congr_fun fun k ↦ ?_
    rw [hpow k, hconjL_apply, mul_smul_comm, smul_mul_assoc]
  have hE' : NormedSpace.exp A' = D * NormedSpace.exp A * Dinv := by
    rw [← hA'_eq] at hsum_conj
    exact hsumA'.unique hsum_conj
  have hE11 : (NormedSpace.exp A') 1 1 = (NormedSpace.exp A) 1 1 := by
    rw [hE']; simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_four]
  have hE13 : (NormedSpace.exp A') 1 3 = (NormedSpace.exp A) 1 3 * (c : ℂ)⁻¹ := by
    rw [hE']; simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_four]
  have hE21 : (NormedSpace.exp A') 2 1 = (c : ℂ) * (NormedSpace.exp A) 2 1 := by
    rw [hE']; simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_four]
  have hE23 : (NormedSpace.exp A') 2 3 = (NormedSpace.exp A) 2 3 := by
    calc (NormedSpace.exp A') 2 3
      _ = (D * NormedSpace.exp A * Dinv) 2 3 := by rw [hE']
      _ = (c : ℂ) * (NormedSpace.exp A) 2 3 * (c : ℂ)⁻¹ := by
        simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_four]
      _ = (NormedSpace.exp A) 2 3 := by rw [mul_right_comm, mul_inv_cancel₀ hc_c, one_mul]
  have hE31 : (NormedSpace.exp A') 3 1 = (c : ℂ) * (NormedSpace.exp A) 3 1 := by
    rw [hE']; simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_four]
  have hE33 : (NormedSpace.exp A') 3 3 = (NormedSpace.exp A) 3 3 := by
    calc (NormedSpace.exp A') 3 3
      _ = (D * NormedSpace.exp A * Dinv) 3 3 := by rw [hE']
      _ = (c : ℂ) * (NormedSpace.exp A) 3 3 * (c : ℂ)⁻¹ := by
        simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_four]
      _ = (NormedSpace.exp A) 3 3 := by rw [mul_right_comm, mul_inv_cancel₀ hc_c, one_mul]
  refine ⟨by simpa [S, S', shootingMatrix_def, A, A'] using hE31, ?_⟩
  simp only [S, S', shootingMatrix_def, Matrix.det_fin_two]
  change ((NormedSpace.exp A') 1 1 - (nu' : ℂ) * (NormedSpace.exp A') 2 1) *
      (NormedSpace.exp A') 3 3 -
      ((NormedSpace.exp A') 1 3 - (nu' : ℂ) * (NormedSpace.exp A') 2 3) *
      (NormedSpace.exp A') 3 1 =
    ((NormedSpace.exp A) 1 1 - (nu : ℂ) * (NormedSpace.exp A) 2 1) *
      (NormedSpace.exp A) 3 3 -
      ((NormedSpace.exp A) 1 3 - (nu : ℂ) * (NormedSpace.exp A) 2 3) *
      (NormedSpace.exp A) 3 1
  rw [hE11, hE13, hE21, hE23, hE31, hE33, hnu']
  push_cast
  field_simp [hc_c]

end Papers.arxiv_2605_14702

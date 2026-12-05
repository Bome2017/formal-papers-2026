module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nibedita Ghosh, "Analysis of an inexact
   Schwarz domain decomposition method in 3D", arXiv:2610.13793, https://arxiv.org/abs/2610.13793.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13793.ClassicalSchwarz
public import Papers.arxiv_2610_13793.TruncatedKernel

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Inexact Schwarz-Spherical Domain Decomposition Method in 3D (`arXiv:2610.13793`)

Formalizes the second-ball spherical harmonic projection $P_N^2$, the coupled inexact Schwarz
iterations `\eqref{eqn:inexsch}`, the error splitting $e_1^{(k)} = e_{1,\mathrm{discr}} +
e_{1,\mathrm{iter}}$, the bounded linear Dirichlet-to-Dirichlet operators $\Lambda_{1,N}$,
$\Lambda_{2,N}$, and block operator $\Lambda_N$, the $\overline{\Gamma}_2 = \Gamma_2^{(N)} \cup
(\overline{\Gamma}_2 \setminus \Gamma_2^{(N)})$ norm decomposition, and the $\Gamma_2^{(N)}$
bound via $\Delta_1^{-1} P_N^1 \chi_{\Gamma_1}$ from Sections 5 and 5.1 of Nibedita Ghosh,
*Analysis of an inexact Schwarz domain decomposition method in 3D* (`arXiv:2610.13793`,
`main.tex`, lines 319–371 and 576–602).

## Main declarations

* Second-ball harmonic projection and inexact solver:
  `Papers.arxiv_2610_13793.sphericalHarmonicProjFun2`,
  `Papers.arxiv_2610_13793.inexactBall2Sol`,
  `Papers.arxiv_2610_13793.inexactBall2SolExt`,
  `Papers.arxiv_2610_13793.harmonicOnNhd_inexactBall2SolExt`,
  `Papers.arxiv_2610_13793.continuousOn_closedBall_inexactBall2SolExt`,
  `Papers.arxiv_2610_13793.inexactBall2Sol_eq_sum_fourierLaplace`.
* Inexact Schwarz iterations and error splitting:
  `Papers.arxiv_2610_13793.inexactSchwarzIterPair`,
  `Papers.arxiv_2610_13793.inexactSchwarzIter1`,
  `Papers.arxiv_2610_13793.inexactSchwarzIter2`,
  `Papers.arxiv_2610_13793.harmonicOnNhd_inexactSchwarzIter1`,
  `Papers.arxiv_2610_13793.harmonicOnNhd_inexactSchwarzIter2`,
  `Papers.arxiv_2610_13793.continuousOn_closedBall_inexactSchwarzIter1`,
  `Papers.arxiv_2610_13793.continuousOn_closedBall_inexactSchwarzIter2`,
  `Papers.arxiv_2610_13793.inexactSchwarzIter1_eq_sum_fourierLaplace`,
  `Papers.arxiv_2610_13793.inexactSchwarz_error_split`.
* Bounded linear operators and trace matrix formulation:
  `Papers.arxiv_2610_13793.zeroExtendClosed2Cont`, `Papers.arxiv_2610_13793.inexactD2D1Op`,
  `Papers.arxiv_2610_13793.inexactD2D2Op`, `Papers.arxiv_2610_13793.inexactSchwarzBlockOp`,
  `Papers.arxiv_2610_13793.inexactSchwarzIter_matrix_eq`,
  `Papers.arxiv_2610_13793.inexactSchwarzIter_error_matrix_eq`.
* Positivity-subball norm splitting and $\Gamma_2^{(N)}$ bound:
  `Papers.arxiv_2610_13793.gamma2Subball`, `Papers.arxiv_2610_13793.gamma2Subball_union_compl`,
  `Papers.arxiv_2610_13793.norm_inexactD2D1Op_eq_max_subball`,
  `Papers.arxiv_2610_13793.abs_inexactD2D1Op_le_indicator_of_mem_gamma2Subball`,
  `Papers.arxiv_2610_13793.inexactD2D1Op_one_eq_indicator`,
  `Papers.arxiv_2610_13793.sSup_gamma2Subball_inexactD2D1Op_le`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjFun_indicator_interiorBdry1_eq`,
  `Papers.arxiv_2610_13793.fourierLaplaceCoeff_indicator_interiorBdry1_eq_sphericalIntegral`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_indicator_interiorBdry1_eq_sum_fourierLaplace`.
* Witness: `Papers.arxiv_2610_13793.inexactSchwarz_nonvacuity_witness`.

## Source correspondence

* `main.tex` (Sections 5 & 5.1, lines 319–371 and 576–602):
  - Lines 324–345 (`\eqref{eqn:inexsch}`): `sphericalHarmonicProjFun2`, `inexactBall2Sol`,
    `inexactBall2SolExt`, `inexactSchwarzIter1`, `inexactSchwarzIter2`,
    `inexactSchwarzIter1_eq_sum_fourierLaplace`, `inexactSchwarz_error_split`.
  - Lines 347–370: `inexactD2D1Op`, `inexactD2D2Op`, `inexactSchwarzBlockOp`,
    `inexactSchwarzIter_matrix_eq`, `inexactSchwarzIter_error_matrix_eq`.
  - Lines 576–602: `gamma2Subball`, `gamma2Subball_union_compl`,
    `norm_inexactD2D1Op_eq_max_subball`,
    `abs_inexactD2D1Op_le_indicator_of_mem_gamma2Subball`,
    `sSup_gamma2Subball_inexactD2D1Op_le`,
    `fourierLaplaceCoeff_indicator_interiorBdry1_eq_sphericalIntegral`,
    `inexactUnitBallSol_indicator_interiorBdry1_eq_sum_fourierLaplace`.

## Formalization Notes

None (in `main.tex` line 329 the boundary condition writes `(f_1, w_2^{(k-1)})` on
$\partial B_1$, and in line 596 the final evaluation point of $\Delta_1^{-1} P_N^1 \chi_{\Gamma_1}$
prints `(\xi)` for `(r\eta)`; both notations are normalized directly).
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter
open scoped Topology

namespace Papers.arxiv_2610_13793

/-! ### Section 1: Second-Ball Projection $P_N^2$ and Inexact Solver $\Delta_2^{-1} P_N^2$ -/

/-- The degree-`N` spherical harmonic projection $P_N^2 g$ on $\partial B_2 = S_R(m, 0, 0)$,
computed by pulling `g` back to $\mathbb{S}^2$ along `sphere2Equiv m R hR`, applying $P_N^1$,
and pushing forward along `(sphere2Equiv m R hR).symm`. -/
def sphericalHarmonicProjFun2 (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ)
    (η : sphere2 m R) : ℝ :=
  sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ))
    ((sphere2Equiv m R hR).symm η)

lemma sphericalHarmonicProjFun2_def (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ)
    (η : sphere2 m R) :
    sphericalHarmonicProjFun2 m R hR N g η =
      sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ))
        ((sphere2Equiv m R hR).symm η) := rfl

@[simp, grind =]
lemma sphericalHarmonicProjFun2_apply (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ)
    (η : sphere2 m R) :
    sphericalHarmonicProjFun2 m R hR N g η =
      sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ))
        ((sphere2Equiv m R hR).symm η) := rfl

/-- Almost-everywhere congruence for `sphericalHarmonicProjFun2`. -/
theorem sphericalHarmonicProjFun2_congr_ae {m R : ℝ} (hR : 0 < R) (N : ℕ)
    {g₁ g₂ : sphere2 m R → ℝ}
    (hg : (fun ξ : UnitSphere3 ↦ g₁ (sphere2Equiv m R hR ξ)) =ᵐ[sphereMeasure3]
      fun ξ : UnitSphere3 ↦ g₂ (sphere2Equiv m R hR ξ)) :
    sphericalHarmonicProjFun2 m R hR N g₁ = sphericalHarmonicProjFun2 m R hR N g₂ := by
  ext η
  simp only [sphericalHarmonicProjFun2_apply, sphericalHarmonicProjFun_congr_ae hg]

/-- Continuity of `sphericalHarmonicProjFun2 m R hR N g` on `sphere2 m R`. -/
@[fun_prop]
theorem continuous_sphericalHarmonicProjFun2 (m R : ℝ) (hR : 0 < R) (N : ℕ)
    {g : sphere2 m R → ℝ}
    (hg : Integrable (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) sphereMeasure3) :
    Continuous (sphericalHarmonicProjFun2 m R hR N g) :=
  (continuous_sphericalHarmonicProjFun N hg).comp (sphere2Equiv m R hR).symm.continuous

/-- Scaling linearity of `sphericalHarmonicProjFun2`. -/
theorem sphericalHarmonicProjFun2_smul (m R : ℝ) (hR : 0 < R) (N : ℕ) (c : ℝ)
    (g : sphere2 m R → ℝ) (η : sphere2 m R) :
    sphericalHarmonicProjFun2 m R hR N (c • g) η =
      c * sphericalHarmonicProjFun2 m R hR N g η := by
  rw [sphericalHarmonicProjFun2_apply, sphericalHarmonicProjFun2_apply]
  exact sphericalHarmonicProjFun_smul N c (fun ξ ↦ g (sphere2Equiv m R hR ξ)) _

/-- Additivity of `sphericalHarmonicProjFun2`. -/
theorem sphericalHarmonicProjFun2_add (m R : ℝ) (hR : 0 < R) (N : ℕ)
    {g₁ g₂ : sphere2 m R → ℝ}
    (hg₁ : Integrable (fun ξ : UnitSphere3 ↦ g₁ (sphere2Equiv m R hR ξ)) sphereMeasure3)
    (hg₂ : Integrable (fun ξ : UnitSphere3 ↦ g₂ (sphere2Equiv m R hR ξ)) sphereMeasure3)
    (η : sphere2 m R) :
    sphericalHarmonicProjFun2 m R hR N (g₁ + g₂) η =
      sphericalHarmonicProjFun2 m R hR N g₁ η + sphericalHarmonicProjFun2 m R hR N g₂ η := by
  rw [sphericalHarmonicProjFun2_apply, sphericalHarmonicProjFun2_apply,
    sphericalHarmonicProjFun2_apply]
  exact sphericalHarmonicProjFun_add N hg₁ hg₂ _

/-- Inexact local Dirichlet solver $\Delta_2^{-1} P_N^2 g$ on the second ball $B_2 = B_R(m, 0, 0)$,
defined by rescaling `inexactUnitBallSol` via `ball2Inv m R`. -/
def inexactBall2Sol (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ) (y : E3) : ℝ :=
  inexactUnitBallSol N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) (ball2Inv m R y)

lemma inexactBall2Sol_def (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ) (y : E3) :
    inexactBall2Sol m R hR N g y =
      inexactUnitBallSol N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) (ball2Inv m R y) :=
  rfl

@[simp, grind =]
lemma inexactBall2Sol_apply (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ) (y : E3) :
    inexactBall2Sol m R hR N g y =
      inexactUnitBallSol N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) (ball2Inv m R y) :=
  rfl

/-- Agreement between `inexactBall2Sol` and the rescaled second-ball Poisson integral of
`sphericalHarmonicProjFun2`. -/
theorem inexactBall2Sol_eq_ball2PoissonIntegral (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (g : sphere2 m R → ℝ) (y : E3) :
    inexactBall2Sol m R hR N g y =
      ball2PoissonIntegral m R hR (sphericalHarmonicProjFun2 m R hR N g) y := by
  rw [inexactBall2Sol_apply, inexactUnitBallSol_apply, ball2PoissonIntegral_apply]
  congr 1
  ext ξ
  simp [sphericalHarmonicProjFun2_apply]

/-- Boundary-continuous extension of $\Delta_2^{-1} P_N^2 g$ to $\mathbb{R}^3$, matching
`sphericalHarmonicProjFun2` on `sphere2 m R` and `inexactBall2Sol` on `ball2 m R`. -/
def inexactBall2SolExt (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ) (y : E3) : ℝ :=
  inexactUnitBallSolExt N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) (ball2Inv m R y)

lemma inexactBall2SolExt_def (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ) (y : E3) :
    inexactBall2SolExt m R hR N g y =
      inexactUnitBallSolExt N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ))
        (ball2Inv m R y) :=
  rfl

@[simp, grind =]
lemma inexactBall2SolExt_apply (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ) (y : E3) :
    inexactBall2SolExt m R hR N g y =
      inexactUnitBallSolExt N (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ))
        (ball2Inv m R y) :=
  rfl

/-- On `sphere2 m R`, `inexactBall2SolExt` equals `sphericalHarmonicProjFun2`. -/
theorem eq_sphericalHarmonicProjFun2_on_sphere2 (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (g : sphere2 m R → ℝ) (η : sphere2 m R) :
    inexactBall2SolExt m R hR N g (η : E3) = sphericalHarmonicProjFun2 m R hR N g η := by
  rw [inexactBall2SolExt_apply, ← coe_sphere2Equiv_symm_apply m R hR η]
  exact eq_sphericalHarmonicProjFun_on_sphere_inexactUnitBallSolExt N _ _

/-- On the open ball `ball2 m R`, `inexactBall2SolExt` agrees with `inexactBall2Sol`. -/
theorem eq_inexactBall2Sol_on_ball2 (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ) :
    Set.EqOn (inexactBall2SolExt m R hR N g) (inexactBall2Sol m R hR N g) (ball2 m R) :=
  fun _ hy ↦ eq_inexactUnitBallSol_on_unitBall3 N _ ((ball2Inv_mem_unitBall3_iff hR _).mpr hy)

/-- `inexactBall2SolExt` is harmonic throughout `ball2 m R`. -/
theorem harmonicOnNhd_inexactBall2SolExt (m R : ℝ) (hR : 0 < R) (N : ℕ) (g : sphere2 m R → ℝ) :
    InnerProductSpace.HarmonicOnNhd (inexactBall2SolExt m R hR N g) (ball2 m R) := by
  intro y hy
  have hnhds : inexactBall2SolExt m R hR N g =ᶠ[𝓝 y] inexactBall2Sol m R hR N g :=
    Filter.eventually_of_mem ((isOpen_ball2 m R).mem_nhds hy)
      (eq_inexactBall2Sol_on_ball2 m R hR N g)
  have hharm : InnerProductSpace.HarmonicOnNhd (inexactBall2Sol m R hR N g) (ball2 m R) := by
    have hfun : inexactBall2Sol m R hR N g =
        ball2PoissonIntegral m R hR (sphericalHarmonicProjFun2 m R hR N g) :=
      funext (inexactBall2Sol_eq_ball2PoissonIntegral m R hR N g)
    rw [hfun]
    exact harmonicOnNhd_ball2PoissonIntegral m R hR _
  exact (InnerProductSpace.harmonicAt_congr_nhds hnhds).2 (hharm y hy)

/-- `inexactBall2SolExt` is continuous on the closed ball `Metric.closedBall (ball2Center m) R`
whenever `g ∘ sphere2Equiv m R hR` is integrable on $\mathbb{S}^2$. -/
theorem continuousOn_closedBall_inexactBall2SolExt {m R : ℝ} (hR : 0 < R) (N : ℕ)
    {g : sphere2 m R → ℝ}
    (hg : Integrable (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) sphereMeasure3) :
    ContinuousOn (inexactBall2SolExt m R hR N g) (Metric.closedBall (ball2Center m) R) := by
  have hmaps : Set.MapsTo (ball2Inv m R) (Metric.closedBall (ball2Center m) R)
      (Metric.closedBall (0 : E3) 1) := by
    intro y hy
    rw [mem_closedBall_zero_iff, ball2Inv_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le, inv_mul_le_one₀ hR]
    exact mem_closedBall.mp hy
  have hcont_inv : Continuous (ball2Inv m R) := by
    have hfun : ball2Inv m R = fun y : E3 ↦ R⁻¹ • (y - ball2Center m) :=
      funext (ball2Inv_apply m R)
    rw [hfun]
    fun_prop
  exact (continuousOn_closedBall_inexactUnitBallSolExt N hg).comp hcont_inv.continuousOn hmaps

/-- Fourier–Laplace expansion of `inexactBall2Sol` on $B_2$ (`main.tex` line 324 & 345):
$(\Delta_2^{-1} P_N^2 g)(c_2 + r\eta) = \sum_{n=0}^N (r/R)^n \sum_{m=-n}^n a_{nm}(g \circ \Phi)
Y_n^m(\eta)$. -/
theorem inexactBall2Sol_eq_sum_fourierLaplace {m R : ℝ} (hR : 0 < R) (N : ℕ)
    {g : sphere2 m R → ℝ}
    (hg : Integrable (fun ξ : UnitSphere3 ↦ g (sphere2Equiv m R hR ξ)) sphereMeasure3)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (η : UnitSphere3) :
    ((inexactBall2Sol m R hR N g (ball2Center m + r • (η : E3)) : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), ((r / R : ℝ) : ℂ) ^ n *
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
          fourierLaplaceCoeff (fun ξ ↦ (g (sphere2Equiv m R hR ξ) : ℂ)) n k *
            sphericalHarmonicSphere n k η := by
  have hinv : ball2Inv m R (ball2Center m + r • (η : E3)) = (r / R) • (η : E3) := by
    rw [ball2Inv_apply, add_sub_cancel_left, smul_smul, div_eq_inv_mul]
  rw [inexactBall2Sol_apply, hinv]
  exact inexactUnitBallSol_eq_sum_fourierLaplace N hg (div_nonneg hr0 hR.le)
    ((div_lt_one hR).mpr hrR) η

/-! ### Section 2: Inexact Schwarz Iterations (`eqn:inexsch`) and Error Splitting -/

/-- Coupled inexact Schwarz-spherical iteration pair `(w₁^(k), w₂^(k))` (`eqn:inexsch`):
at step `k + 1`, `w₁^(k+1) = Δ₁⁻¹ P_N¹ (f₁, w₂^(k))` and `w₂^(k+1) = Δ₂⁻¹ P_N² (f₂, w₁^(k))`. -/
def inexactSchwarzIterPair (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) :
    ℕ → (E3 → ℝ) × (E3 → ℝ)
  | 0 => (w₁₀, w₂₀)
  | k + 1 =>
    let prev := inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ k
    (inexactUnitBallSolExt N (spliceBoundary1 m R f₁ (fun ξ : UnitSphere3 ↦ prev.2 (ξ : E3))),
     inexactBall2SolExt m R hR N
       (spliceBoundary2 m R f₂ (fun η : sphere2 m R ↦ prev.1 (η : E3))))

@[simp, grind =]
lemma inexactSchwarzIterPair_zero (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) :
    inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ 0 = (w₁₀, w₂₀) := rfl

@[simp, grind =]
lemma inexactSchwarzIterPair_succ (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1) =
      (inexactUnitBallSolExt N (spliceBoundary1 m R f₁
          (fun ξ : UnitSphere3 ↦ (inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ k).2 (ξ : E3))),
       inexactBall2SolExt m R hR N (spliceBoundary2 m R f₂
          (fun η : sphere2 m R ↦ (inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ k).1 (η : E3)))) :=
  rfl

/-- First-subdomain inexact Schwarz iterate $w_1^{(k)}$ on $\overline{B}_1$. -/
def inexactSchwarzIter1 (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) : E3 → ℝ :=
  (inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ k).1

lemma inexactSchwarzIter1_def (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k =
      (inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ k).1 := rfl

@[simp, grind =]
lemma inexactSchwarzIter1_zero (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) :
    inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ 0 = w₁₀ := rfl

/-- Second-subdomain inexact Schwarz iterate $w_2^{(k)}$ on $\overline{B}_2$. -/
def inexactSchwarzIter2 (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) : E3 → ℝ :=
  (inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ k).2

lemma inexactSchwarzIter2_def (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k =
      (inexactSchwarzIterPair m R hR N f₁ f₂ w₁₀ w₂₀ k).2 := rfl

@[simp, grind =]
lemma inexactSchwarzIter2_zero (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) :
    inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ 0 = w₂₀ := rfl

@[simp, grind =]
lemma inexactSchwarzIter1_succ (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1) =
      inexactUnitBallSolExt N (spliceBoundary1 m R f₁
        (fun ξ : UnitSphere3 ↦ inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k (ξ : E3))) := rfl

@[simp, grind =]
lemma inexactSchwarzIter2_succ (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1) =
      inexactBall2SolExt m R hR N (spliceBoundary2 m R f₂
        (fun η : sphere2 m R ↦ inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k (η : E3))) := rfl

/-- PDE condition in `\eqref{eqn:inexsch}`: for $k \ge 0$, $w_1^{(k+1)}$ is harmonic on $B_1$. -/
theorem harmonicOnNhd_inexactSchwarzIter1 (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    InnerProductSpace.HarmonicOnNhd
      (inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1)) unitBall3 := by
  rw [inexactSchwarzIter1_succ]
  exact harmonicOnNhd_inexactUnitBallSolExt N _

/-- PDE condition in `\eqref{eqn:inexsch}`: for $k \ge 0$, $w_2^{(k+1)}$ is harmonic on $B_2$. -/
theorem harmonicOnNhd_inexactSchwarzIter2 (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ) :
    InnerProductSpace.HarmonicOnNhd
      (inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1)) (ball2 m R) := by
  rw [inexactSchwarzIter2_succ]
  exact harmonicOnNhd_inexactBall2SolExt m R hR N _

/-- Boundary condition in `\eqref{eqn:inexsch}`: on $\partial B_1$, $w_1^{(k+1)}$ equals
$P_N^1(f_1, w_2^{(k)})$. -/
theorem inexactSchwarzIter1_on_sphere1 (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ)
    (ξ : UnitSphere3) :
    inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1) (ξ : E3) =
      sphericalHarmonicProjFun N
        (spliceBoundary1 m R f₁ (fun ζ : UnitSphere3 ↦
          inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k (ζ : E3))) ξ := by
  rw [inexactSchwarzIter1_succ]
  exact eq_sphericalHarmonicProjFun_on_sphere_inexactUnitBallSolExt N _ ξ

/-- Boundary condition in `\eqref{eqn:inexsch}`: on $\partial B_2$, $w_2^{(k+1)}$ equals
$P_N^2(f_2, w_1^{(k)})$. -/
theorem inexactSchwarzIter2_on_sphere2 (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (f₁ : UnitSphere3 → ℝ) (f₂ : sphere2 m R → ℝ) (w₁₀ w₂₀ : E3 → ℝ) (k : ℕ)
    (η : sphere2 m R) :
    inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1) (η : E3) =
      sphericalHarmonicProjFun2 m R hR N
        (spliceBoundary2 m R f₂ (fun ζ : sphere2 m R ↦
          inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k (ζ : E3))) η := by
  rw [inexactSchwarzIter2_succ]
  exact eq_sphericalHarmonicProjFun2_on_sphere2 m R hR N _ η

private lemma inexactSchwarzIter_continuousOn_closedBalls {m R : ℝ} (hR : 0 < R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀ : ContinuousOn w₁₀ (Metric.closedBall (0 : E3) 1))
    (hw₂₀ : ContinuousOn w₂₀ (Metric.closedBall (ball2Center m) R)) (k : ℕ) :
    ContinuousOn (inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k) (Metric.closedBall (0 : E3) 1) ∧
      ContinuousOn (inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k)
        (Metric.closedBall (ball2Center m) R) := by
  induction k with
  | zero => exact ⟨hw₁₀, hw₂₀⟩
  | succ k ih =>
    have h2_on : ContinuousOn
        (fun ξ : UnitSphere3 ↦ inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k (ξ : E3))
        (closedInteriorBdry1 m R) :=
      ih.2.comp continuous_subtype_val.continuousOn fun ξ hξ ↦ hξ
    have h1_on : ContinuousOn
        (fun η : sphere2 m R ↦ inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k (η : E3))
        (closedInteriorBdry2Sphere m R) :=
      ih.1.comp continuous_subtype_val.continuousOn fun η hη ↦ hη
    exact ⟨continuousOn_closedBall_inexactUnitBallSolExt N (integrable_spliceBoundary1 hf₁ h2_on),
      continuousOn_closedBall_inexactBall2SolExt hR N
        (integrable_spliceBoundary2_comp hR hf₂ h1_on)⟩

/-- Continuity of `inexactSchwarzIter1 ... k` throughout the closed unit ball $\overline{B}_1$. -/
theorem continuousOn_closedBall_inexactSchwarzIter1 {m R : ℝ} (hR : 0 < R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀ : ContinuousOn w₁₀ (Metric.closedBall (0 : E3) 1))
    (hw₂₀ : ContinuousOn w₂₀ (Metric.closedBall (ball2Center m) R)) (k : ℕ) :
    ContinuousOn (inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k)
      (Metric.closedBall (0 : E3) 1) :=
  (inexactSchwarzIter_continuousOn_closedBalls hR N hf₁ hf₂ hw₁₀ hw₂₀ k).1

/-- Continuity of `inexactSchwarzIter2 ... k` throughout the closed ball $\overline{B}_2$. -/
theorem continuousOn_closedBall_inexactSchwarzIter2 {m R : ℝ} (hR : 0 < R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀ : ContinuousOn w₁₀ (Metric.closedBall (0 : E3) 1))
    (hw₂₀ : ContinuousOn w₂₀ (Metric.closedBall (ball2Center m) R)) (k : ℕ) :
    ContinuousOn (inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k)
      (Metric.closedBall (ball2Center m) R) :=
  (inexactSchwarzIter_continuousOn_closedBalls hR N hf₁ hf₂ hw₁₀ hw₂₀ k).2

/-- Fourier–Laplace expansion of `inexactSchwarzIter1` (`main.tex` line 343). -/
theorem inexactSchwarzIter1_eq_sum_fourierLaplace {m R : ℝ} (hR : 0 < R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀ : ContinuousOn w₁₀ (Metric.closedBall (0 : E3) 1))
    (hw₂₀ : ContinuousOn w₂₀ (Metric.closedBall (ball2Center m) R))
    (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (η : UnitSphere3) :
    ((inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1) (r • (η : E3)) : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), (r : ℂ) ^ n * ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff (fun ξ ↦
          (spliceBoundary1 m R f₁
            (fun ζ ↦ inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k (ζ : E3)) ξ : ℂ)) n j *
          sphericalHarmonicSphere n j η := by
  have h2_on : ContinuousOn
      (fun ζ : UnitSphere3 ↦ inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k (ζ : E3))
      (closedInteriorBdry1 m R) :=
    (continuousOn_closedBall_inexactSchwarzIter2 hR N hf₁ hf₂ hw₁₀ hw₂₀ k).comp
      continuous_subtype_val.continuousOn fun _ hζ ↦ hζ
  have hint := integrable_spliceBoundary1 hf₁ h2_on
  have hr_ball : r • (η : E3) ∈ unitBall3 := by
    rw [mem_unitBall3_iff, norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hr0]
    exact hr1
  rw [inexactSchwarzIter1_succ, eq_inexactUnitBallSol_on_unitBall3 N _ hr_ball]
  exact inexactUnitBallSol_eq_sum_fourierLaplace N hint hr0 hr1 η

/-- Total-error decomposition `e_1^(k) = e_{1,discr} + e_{1,iter}` (`main.tex` line 345):
$w(x) - w_1^{(k)}(x) = (w(x) - w_1^{(\infty)}(x)) + (w_1^{(\infty)}(x) - w_1^{(k)}(x))$. -/
theorem inexactSchwarz_error_split (w w₁_inf w₁_k : E3 → ℝ) (x : E3) :
    w x - w₁_k x = (w x - w₁_inf x) + (w₁_inf x - w₁_k x) := by ring

/-! ### Section 3: Bounded Linear Operators $\Lambda_{1,N}, \Lambda_{2,N}$, and Matrix Iteration -/

/-- Uniform bound $|K_N(1, t)| \le (N + 1)^2$ for $t \in [-1, 1]$. -/
theorem abs_truncatedPoissonKernel_one_le (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |truncatedPoissonKernel N 1 t| ≤ ((N : ℝ) + 1) ^ 2 := by
  rw [truncatedPoissonKernel_apply]
  have hid : ∑ n ∈ Finset.range (N + 1), (2 * (n : ℝ) + 1) = ((N : ℝ) + 1) ^ 2 := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have htri : |∑ n ∈ Finset.range (N + 1),
      (2 * (n : ℝ) + 1) * (1 : ℝ) ^ n * (Polynomial.legendre n).eval t| ≤
      ∑ n ∈ Finset.range (N + 1), |(2 * (n : ℝ) + 1) * (1 : ℝ) ^ n *
        (Polynomial.legendre n).eval t| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum : ∑ n ∈ Finset.range (N + 1), |(2 * (n : ℝ) + 1) * (1 : ℝ) ^ n *
      (Polynomial.legendre n).eval t| ≤ ∑ n ∈ Finset.range (N + 1), (2 * (n : ℝ) + 1) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [one_pow, mul_one, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Polynomial.abs_legendre_eval_le_one n ht)
      (by positivity)).trans_eq (mul_one _)
  exact htri.trans (hsum.trans_eq hid)

private lemma inner_mem_Icc_sphere3 (η ξ : UnitSphere3) :
    ⟪(η : E3), (ξ : E3)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (η : E3) (ξ : E3)
  rw [norm_eq_of_mem_sphere η, norm_eq_of_mem_sphere ξ, mul_one] at h
  exact abs_le.mp h

/-- Uniform pointwise bound $|(P_N^1 f)(\eta)| \le (N + 1)^2 C$ whenever $|f(\xi)| \le C$ on
$\mathbb{S}^2$. -/
theorem abs_sphericalHarmonicProjFun_le (N : ℕ) {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) {C : ℝ}
    (hC : ∀ ξ : UnitSphere3, |f ξ| ≤ C) (η : UnitSphere3) :
    |sphericalHarmonicProjFun N f η| ≤ ((N : ℝ) + 1) ^ 2 * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (sphericalDir 0 0))
  rw [sphericalHarmonicProjFun_apply, abs_mul, abs_of_nonneg (by positivity)]
  have hK_int : Integrable (fun _ : UnitSphere3 ↦ ((N : ℝ) + 1) ^ 2 * C) sphereMeasure3 :=
    integrable_const _
  have hc_ker : Continuous (fun ξ : UnitSphere3 ↦
      truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ) := by
    rw [show (fun ξ : UnitSphere3 ↦ truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ) =
        fun ξ : UnitSphere3 ↦ ∑ n ∈ Finset.range (N + 1),
          (2 * (n : ℝ) + 1) * (1 : ℝ) ^ n * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ
        from funext fun ξ ↦ truncatedPoissonKernel_apply N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ]
    fun_prop
  have hmul_int : Integrable (fun ξ : UnitSphere3 ↦
      truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) sphereMeasure3 := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc_ker.continuousOn
    exact hf.bdd_mul hc_ker.aestronglyMeasurable (ae_of_all _ fun ξ ↦ hM ξ (mem_univ ξ))
  calc (4 * Real.pi)⁻¹ *
        |∫ ξ : UnitSphere3, truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ
          ∂sphereMeasure3|
      ≤ (4 * Real.pi)⁻¹ *
          ∫ ξ : UnitSphere3, |truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ|
            ∂sphereMeasure3 :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
    _ ≤ (4 * Real.pi)⁻¹ * ∫ _ : UnitSphere3, ((N : ℝ) + 1) ^ 2 * C ∂sphereMeasure3 := by
        refine mul_le_mul_of_nonneg_left (integral_mono hmul_int.abs hK_int fun ξ ↦ ?_)
          (by positivity)
        rw [abs_mul]
        exact mul_le_mul (abs_truncatedPoissonKernel_one_le N (inner_mem_Icc_sphere3 η ξ))
          (hC ξ) (abs_nonneg _) (by positivity)
    _ = ((N : ℝ) + 1) ^ 2 * C := by
        rw [integral_const, smul_eq_mul, sphereMeasure3_real_univ]
        have h4pi : (4 * Real.pi) ≠ 0 := by positivity
        field_simp [h4pi]

/-- Uniform closed-ball bound $|(\Delta_1^{-1} P_N^1 f)(x)| \le (N + 1)^2 C$ on
$\overline{B}_1$. -/
theorem abs_inexactUnitBallSolExt_le_of_mem_closedBall (N : ℕ) {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) {C : ℝ}
    (hC : ∀ ξ : UnitSphere3, |f ξ| ≤ C) {x : E3} (hx : x ∈ Metric.closedBall (0 : E3) 1) :
    |inexactUnitBallSolExt N f x| ≤ ((N : ℝ) + 1) ^ 2 * C := by
  by_cases hs : x ∈ Metric.sphere (0 : E3) 1
  · rw [inexactUnitBallSolExt_apply, dite_eq_left hs]
    exact abs_sphericalHarmonicProjFun_le N hf hC ⟨x, hs⟩
  · have hx_ball : ‖x‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) fun h ↦ hs (mem_sphere_zero_iff_norm.mpr h)
    rw [inexactUnitBallSolExt_apply, dite_eq_right hs, inexactUnitBallSol_apply]
    have hint_proj : Integrable (sphericalHarmonicProjFun N f) volume.toSphere :=
      integrable_toSphere_of_integrable_sphereMeasure3
        ((continuous_sphericalHarmonicProjFun N hf).integrable_of_hasCompactSupport
          (.of_compactSpace _))
    have hle := fun ξ : UnitSphere3 ↦ abs_sphericalHarmonicProjFun_le N hf hC ξ
    rw [abs_le]
    exact ⟨(TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hx_ball
        (-(((N : ℝ) + 1) ^ 2 * C))).symm.trans_le
        (TauCeti.ballPoissonIntegral_mono (integrable_const _) hint_proj
          (fun ξ ↦ neg_le_of_abs_le (hle ξ)) hx_ball),
      (TauCeti.ballPoissonIntegral_mono hint_proj (integrable_const _)
        (fun ξ ↦ le_of_abs_le (hle ξ)) hx_ball).trans_eq
        (TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hx_ball _)⟩

/-- `closedInteriorBdry2 m R` is compact in $\mathbb{R}^3$. -/
theorem isCompact_closedInteriorBdry2 (m R : ℝ) : IsCompact (closedInteriorBdry2 m R) := by
  have hsub : closedInteriorBdry2 m R ⊆ Metric.closedBall (0 : E3) 1 := fun _ hy ↦ hy.2
  have hcl : IsClosed (closedInteriorBdry2 m R) := by
    rw [closedInteriorBdry2_def]
    exact isClosed_sphere.inter isClosed_closedBall
  exact (isCompact_closedBall (0 : E3) 1).of_isClosed_subset hcl hsub

/-- `closedInteriorBdry2 m R` is compact as a subtype (`CompactSpace`). -/
instance instCompactSpaceClosedInteriorBdry2 (m R : ℝ) :
    CompactSpace (closedInteriorBdry2 m R) :=
  isCompact_iff_compactSpace.mp (isCompact_closedInteriorBdry2 m R)

/-- Under `IsOverlappingBalls m R`, `closedInteriorBdry2 m R` is nonempty. -/
theorem nonempty_closedInteriorBdry2_of_overlapping {m R : ℝ} (h : IsOverlappingBalls m R) :
    Nonempty (closedInteriorBdry2 m R) := by
  obtain ⟨y, hy⟩ := interiorBdry2_nonempty h
  rw [mem_interiorBdry2_iff, mem_unitBall3_iff] at hy
  exact ⟨⟨y, (mem_closedInteriorBdry2_iff m R y).mpr ⟨hy.1, mem_closedBall_zero_iff.mpr hy.2.le⟩⟩⟩

/-- Zero-extension of continuous data $w \in C(\overline{\Gamma}_2, \mathbb{R})$ to
`sphere2 m R`. -/
def zeroExtendClosed2Cont {m R : ℝ} (w : C(closedInteriorBdry2 m R, ℝ))
    (η : sphere2 m R) : ℝ := by
  classical exact if h : (η : E3) ∈ closedInteriorBdry2 m R then w ⟨(η : E3), h⟩ else 0

lemma zeroExtendClosed2Cont_def {m R : ℝ} (w : C(closedInteriorBdry2 m R, ℝ))
    (η : sphere2 m R) :
    zeroExtendClosed2Cont w η = by
      classical exact if h : (η : E3) ∈ closedInteriorBdry2 m R then w ⟨(η : E3), h⟩ else 0 :=
  rfl

@[simp, grind =]
lemma zeroExtendClosed2Cont_apply {m R : ℝ} (w : C(closedInteriorBdry2 m R, ℝ))
    (η : sphere2 m R) :
    zeroExtendClosed2Cont w η =
      @dite _ ((η : E3) ∈ closedInteriorBdry2 m R) (Classical.propDecidable _)
        (fun h ↦ w ⟨(η : E3), h⟩) (fun _ ↦ 0) := rfl

/-- Integrability of `zeroExtendClosed2Cont w` pulled back to $\mathbb{S}^2$ under
`sphere2Equiv m R hR`. -/
theorem integrable_zeroExtendClosed2Cont_comp {m R : ℝ} (hR : 0 < R)
    (w : C(closedInteriorBdry2 m R, ℝ)) :
    Integrable (fun ξ : UnitSphere3 ↦ zeroExtendClosed2Cont w (sphere2Equiv m R hR ξ))
      sphereMeasure3 := by
  classical
  let e := sphere2Equiv m R hR
  let S : Set UnitSphere3 := e ⁻¹' closedInteriorBdry2Sphere m R
  have hS_closed : IsClosed S := (isClosed_closedInteriorBdry2Sphere m R).preimage e.continuous
  have hcont : ContinuousOn (fun ξ : UnitSphere3 ↦ zeroExtendClosed2Cont w (e ξ)) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let mapS : S → closedInteriorBdry2 m R := fun ⟨ξ, hξ⟩ ↦
      ⟨(e ξ : E3), (e ξ).2, (mem_closedInteriorBdry2Sphere_iff m R _).mp hξ⟩
    have hmapS_cont : Continuous mapS :=
      Continuous.subtype_mk (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val))
        _
    have hfun : S.domRestrict (fun ξ ↦ zeroExtendClosed2Cont w (e ξ)) = w ∘ mapS := by
      ext ⟨ξ, hξ⟩
      have hmem : (e ξ : E3) ∈ closedInteriorBdry2 m R :=
        ⟨(e ξ).2, (mem_closedInteriorBdry2Sphere_iff m R _).mp hξ⟩
      simp only [Set.domRestrict_apply, zeroExtendClosed2Cont_apply, hmem, ↓reduceDIte,
        Function.comp_apply, mapS]
    rw [hfun]
    exact w.continuous.comp hmapS_cont
  have hind : (fun ξ : UnitSphere3 ↦ zeroExtendClosed2Cont w (e ξ)) =
      S.indicator (fun ξ ↦ zeroExtendClosed2Cont w (e ξ)) := by
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [Set.indicator, hξ]
    · have hnot : (e ξ : E3) ∉ closedInteriorBdry2 m R := fun hm ↦ hξ hm.2
      simp [Set.indicator, hξ, zeroExtendClosed2Cont_apply, hnot]
  rw [hind]
  exact (hcont.integrableOn_compact hS_closed.isCompact).integrable_indicator
    hS_closed.measurableSet

/-- Genuine bounded linear inexact Dirichlet-to-Dirichlet operator $\Lambda_{1,N}$ from
$C(\overline{\Gamma}_1, \mathbb{R})$ to $C(\overline{\Gamma}_2, \mathbb{R})$
(`main.tex` line 349). -/
def inexactD2D1Op (m R : ℝ) (N : ℕ) :
    C(closedInteriorBdry1 m R, ℝ) →L[ℝ] C(closedInteriorBdry2 m R, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ⟨fun y : closedInteriorBdry2 m R ↦
            inexactUnitBallSolExt N (zeroExtendClosed1Cont w) (y : E3),
          (continuousOn_closedBall_inexactUnitBallSolExt N
            (integrable_zeroExtendClosed1Cont w)).comp_continuous continuous_subtype_val
            fun y ↦ y.2.2⟩
      map_add' := fun w₁ w₂ ↦ by
        ext y
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hsum : zeroExtendClosed1Cont (w₁ + w₂) =
            zeroExtendClosed1Cont w₁ + zeroExtendClosed1Cont w₂ := by
          ext ξ
          by_cases hξ : ξ ∈ closedInteriorBdry1 m R <;>
            simp [zeroExtendClosed1Cont_apply, hξ]
        have hproj (η : UnitSphere3) :
            sphericalHarmonicProjFun N (zeroExtendClosed1Cont (w₁ + w₂)) η =
              sphericalHarmonicProjFun N (zeroExtendClosed1Cont w₁) η +
                sphericalHarmonicProjFun N (zeroExtendClosed1Cont w₂) η := by
          rw [hsum]
          exact sphericalHarmonicProjFun_add N (integrable_zeroExtendClosed1Cont w₁)
            (integrable_zeroExtendClosed1Cont w₂) η
        by_cases hs : (y : E3) ∈ Metric.sphere (0 : E3) 1
        · simp only [inexactUnitBallSolExt_apply, dite_eq_left hs]
          exact hproj ⟨(y : E3), hs⟩
        · simp only [inexactUnitBallSolExt_apply, dite_eq_right hs, inexactUnitBallSol_apply]
          have hfun : sphericalHarmonicProjFun N (zeroExtendClosed1Cont (w₁ + w₂)) =
              sphericalHarmonicProjFun N (zeroExtendClosed1Cont w₁) +
                sphericalHarmonicProjFun N (zeroExtendClosed1Cont w₂) := funext hproj
          rw [hfun]
          exact TauCeti.ballPoissonIntegral_add
            (integrable_toSphere_of_integrable_sphereMeasure3
              ((continuous_sphericalHarmonicProjFun N
                (integrable_zeroExtendClosed1Cont w₁)).integrable_of_hasCompactSupport
                  (.of_compactSpace _)))
            (integrable_toSphere_of_integrable_sphereMeasure3
              ((continuous_sphericalHarmonicProjFun N
                (integrable_zeroExtendClosed1Cont w₂)).integrable_of_hasCompactSupport
                  (.of_compactSpace _)))
      map_smul' := fun c w ↦ by
        ext y
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        have hsmul : zeroExtendClosed1Cont (c • w) = c • zeroExtendClosed1Cont w := by
          ext ξ
          by_cases hξ : ξ ∈ closedInteriorBdry1 m R <;>
            simp [zeroExtendClosed1Cont_apply, hξ]
        have hproj (η : UnitSphere3) :
            sphericalHarmonicProjFun N (zeroExtendClosed1Cont (c • w)) η =
              c * sphericalHarmonicProjFun N (zeroExtendClosed1Cont w) η := by
          rw [hsmul]
          exact sphericalHarmonicProjFun_smul N c _ η
        by_cases hs : (y : E3) ∈ Metric.sphere (0 : E3) 1
        · simp only [inexactUnitBallSolExt_apply, dite_eq_left hs]
          exact hproj ⟨(y : E3), hs⟩
        · simp only [inexactUnitBallSolExt_apply, dite_eq_right hs, inexactUnitBallSol_apply]
          have hfun : sphericalHarmonicProjFun N (zeroExtendClosed1Cont (c • w)) =
              c • sphericalHarmonicProjFun N (zeroExtendClosed1Cont w) := funext hproj
          rw [hfun]
          exact TauCeti.ballPoissonIntegral_smul c _ (y : E3) }
    (((N : ℝ) + 1) ^ 2)
    fun w ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro y
      rw [Real.norm_eq_abs]
      exact abs_inexactUnitBallSolExt_le_of_mem_closedBall N (integrable_zeroExtendClosed1Cont w)
        (fun ξ ↦ by
          by_cases hξ : ξ ∈ closedInteriorBdry1 m R
          · simp only [zeroExtendClosed1Cont_apply, dite_eq_left hξ]
            exact (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm w ⟨ξ, hξ⟩)
          · simp [zeroExtendClosed1Cont_apply, hξ, norm_nonneg])
        y.2.2

@[simp, grind =]
lemma inexactD2D1Op_apply (m R : ℝ) (N : ℕ) (w : C(closedInteriorBdry1 m R, ℝ))
    (y : closedInteriorBdry2 m R) :
    inexactD2D1Op m R N w y =
      inexactUnitBallSolExt N (zeroExtendClosed1Cont w) (y : E3) := rfl

/-- Explicit operator norm bound `‖inexactD2D1Op m R N‖ ≤ (N + 1)^2`. -/
theorem norm_inexactD2D1Op_le (m R : ℝ) (N : ℕ) :
    ‖inexactD2D1Op m R N‖ ≤ ((N : ℝ) + 1) ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Genuine bounded linear inexact Dirichlet-to-Dirichlet operator $\Lambda_{2,N}$ from
$C(\overline{\Gamma}_2, \mathbb{R})$ to $C(\overline{\Gamma}_1, \mathbb{R})$
(`main.tex` line 349). -/
def inexactD2D2Op (m R : ℝ) (hR : 0 < R) (N : ℕ) :
    C(closedInteriorBdry2 m R, ℝ) →L[ℝ] C(closedInteriorBdry1 m R, ℝ) :=
  let toFun : C(closedInteriorBdry2 m R, ℝ) → C(closedInteriorBdry1 m R, ℝ) := fun w ↦
    ⟨fun ξ : closedInteriorBdry1 m R ↦
        inexactBall2SolExt m R hR N (zeroExtendClosed2Cont w) ((ξ : UnitSphere3) : E3),
      (continuousOn_closedBall_inexactBall2SolExt hR N
        (integrable_zeroExtendClosed2Cont_comp hR w)).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun ξ ↦ ξ.2⟩
  have hadd : ∀ w₁ w₂ : C(closedInteriorBdry2 m R, ℝ),
      toFun (w₁ + w₂) = toFun w₁ + toFun w₂ := fun w₁ w₂ ↦ by
    ext ξ
    simp only [toFun, ContinuousMap.coe_mk, ContinuousMap.add_apply, inexactBall2SolExt_apply]
    have hsum : (fun ζ : UnitSphere3 ↦
          zeroExtendClosed2Cont (w₁ + w₂) (sphere2Equiv m R hR ζ)) =
        (fun ζ ↦ zeroExtendClosed2Cont w₁ (sphere2Equiv m R hR ζ)) +
          fun ζ ↦ zeroExtendClosed2Cont w₂ (sphere2Equiv m R hR ζ) := by
      ext ζ
      simp only [zeroExtendClosed2Cont_apply, Pi.add_apply]
      split_ifs <;> simp
    have hproj (η : UnitSphere3) :
        sphericalHarmonicProjFun N
            (fun ζ ↦ zeroExtendClosed2Cont (w₁ + w₂) (sphere2Equiv m R hR ζ)) η =
          sphericalHarmonicProjFun N
              (fun ζ ↦ zeroExtendClosed2Cont w₁ (sphere2Equiv m R hR ζ)) η +
            sphericalHarmonicProjFun N
              (fun ζ ↦ zeroExtendClosed2Cont w₂ (sphere2Equiv m R hR ζ)) η := by
      rw [hsum]
      exact sphericalHarmonicProjFun_add N (integrable_zeroExtendClosed2Cont_comp hR w₁)
        (integrable_zeroExtendClosed2Cont_comp hR w₂) η
    by_cases hs : ball2Inv m R ((ξ : UnitSphere3) : E3) ∈ Metric.sphere (0 : E3) 1
    · simp only [inexactUnitBallSolExt_apply, dite_eq_left hs]
      exact hproj ⟨ball2Inv m R ((ξ : UnitSphere3) : E3), hs⟩
    · simp only [inexactUnitBallSolExt_apply, dite_eq_right hs, inexactUnitBallSol_apply]
      have hfun : sphericalHarmonicProjFun N
            (fun ζ ↦ zeroExtendClosed2Cont (w₁ + w₂) (sphere2Equiv m R hR ζ)) =
          sphericalHarmonicProjFun N
              (fun ζ ↦ zeroExtendClosed2Cont w₁ (sphere2Equiv m R hR ζ)) +
            sphericalHarmonicProjFun N
              (fun ζ ↦ zeroExtendClosed2Cont w₂ (sphere2Equiv m R hR ζ)) := funext hproj
      rw [hfun]
      exact TauCeti.ballPoissonIntegral_add
        (integrable_toSphere_of_integrable_sphereMeasure3
          ((continuous_sphericalHarmonicProjFun N
            (integrable_zeroExtendClosed2Cont_comp hR w₁)).integrable_of_hasCompactSupport
              (.of_compactSpace _)))
        (integrable_toSphere_of_integrable_sphereMeasure3
          ((continuous_sphericalHarmonicProjFun N
            (integrable_zeroExtendClosed2Cont_comp hR w₂)).integrable_of_hasCompactSupport
              (.of_compactSpace _)))
  have hsmul : ∀ (c : ℝ) (w : C(closedInteriorBdry2 m R, ℝ)),
      toFun (c • w) = c • toFun w := fun c w ↦ by
    ext ξ
    simp only [toFun, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
      inexactBall2SolExt_apply]
    have hsmul' : (fun ζ : UnitSphere3 ↦
          zeroExtendClosed2Cont (c • w) (sphere2Equiv m R hR ζ)) =
        c • fun ζ ↦ zeroExtendClosed2Cont w (sphere2Equiv m R hR ζ) := by
      ext ζ
      simp only [zeroExtendClosed2Cont_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    have hproj (η : UnitSphere3) :
        sphericalHarmonicProjFun N
            (fun ζ ↦ zeroExtendClosed2Cont (c • w) (sphere2Equiv m R hR ζ)) η =
          c * sphericalHarmonicProjFun N
            (fun ζ ↦ zeroExtendClosed2Cont w (sphere2Equiv m R hR ζ)) η := by
      rw [hsmul']
      exact sphericalHarmonicProjFun_smul N c _ η
    by_cases hs : ball2Inv m R ((ξ : UnitSphere3) : E3) ∈ Metric.sphere (0 : E3) 1
    · simp only [inexactUnitBallSolExt_apply, dite_eq_left hs]
      exact hproj ⟨ball2Inv m R ((ξ : UnitSphere3) : E3), hs⟩
    · simp only [inexactUnitBallSolExt_apply, dite_eq_right hs, inexactUnitBallSol_apply]
      have hfun : sphericalHarmonicProjFun N
            (fun ζ ↦ zeroExtendClosed2Cont (c • w) (sphere2Equiv m R hR ζ)) =
          c • sphericalHarmonicProjFun N
            (fun ζ ↦ zeroExtendClosed2Cont w (sphere2Equiv m R hR ζ)) := funext hproj
      rw [hfun]
      exact TauCeti.ballPoissonIntegral_smul c _ (ball2Inv m R ((ξ : UnitSphere3) : E3))
  have hbound : ∀ w : C(closedInteriorBdry2 m R, ℝ),
      ‖toFun w‖ ≤ ((N : ℝ) + 1) ^ 2 * ‖w‖ := fun w ↦
    (ContinuousMap.norm_le (toFun w) (by positivity)).2 fun ξ ↦ by
      rw [Real.norm_eq_abs]
      change |inexactBall2SolExt m R hR N (zeroExtendClosed2Cont w) ((ξ : UnitSphere3) : E3)| ≤
        ((N : ℝ) + 1) ^ 2 * ‖w‖
      rw [inexactBall2SolExt_apply]
      have hball : ball2Inv m R ((ξ : UnitSphere3) : E3) ∈ Metric.closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff, ball2Inv_apply, norm_smul, norm_inv,
          Real.norm_of_nonneg hR.le, inv_mul_le_one₀ hR, ← dist_eq_norm]
        exact mem_closedBall.mp ((mem_closedInteriorBdry1_iff m R _).mp ξ.2)
      exact abs_inexactUnitBallSolExt_le_of_mem_closedBall N
        (integrable_zeroExtendClosed2Cont_comp hR w) (fun ζ ↦ by
          simp only [zeroExtendClosed2Cont_apply]
          split_ifs with hζ
          · exact (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm w ⟨_, hζ⟩)
          · simpa only [abs_zero] using norm_nonneg w)
        hball
  LinearMap.mkContinuous { toFun := toFun, map_add' := hadd, map_smul' := hsmul }
    (((N : ℝ) + 1) ^ 2) hbound

@[simp, grind =]
lemma inexactD2D2Op_apply (m R : ℝ) (hR : 0 < R) (N : ℕ) (w : C(closedInteriorBdry2 m R, ℝ))
    (ξ : closedInteriorBdry1 m R) :
    inexactD2D2Op m R hR N w ξ =
      inexactBall2SolExt m R hR N (zeroExtendClosed2Cont w) ((ξ : UnitSphere3) : E3) := rfl

/-- Explicit operator norm bound `‖inexactD2D2Op m R hR N‖ ≤ (N + 1)^2`. -/
theorem norm_inexactD2D2Op_le (m R : ℝ) (hR : 0 < R) (N : ℕ) :
    ‖inexactD2D2Op m R hR N‖ ≤ ((N : ℝ) + 1) ^ 2 := by
  dsimp only [inexactD2D2Op]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Bounded linear $2 \times 2$ off-diagonal block operator
$\Lambda_N = \begin{pmatrix} 0 & \Lambda_{1,N} \\ \Lambda_{2,N} & 0 \end{pmatrix}$ on
$C(\overline{\Gamma}_2, \mathbb{R}) \times C(\overline{\Gamma}_1, \mathbb{R})$
(`main.tex` lines 367–370). -/
def inexactSchwarzBlockOp (m R : ℝ) (hR : 0 < R) (N : ℕ) :
    (C(closedInteriorBdry2 m R, ℝ) × C(closedInteriorBdry1 m R, ℝ)) →L[ℝ]
      (C(closedInteriorBdry2 m R, ℝ) × C(closedInteriorBdry1 m R, ℝ)) :=
  ((inexactD2D1Op m R N).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((inexactD2D2Op m R hR N).comp (ContinuousLinearMap.fst ℝ _ _))

@[simp, grind =]
lemma inexactSchwarzBlockOp_apply (m R : ℝ) (hR : 0 < R) (N : ℕ)
    (v : C(closedInteriorBdry2 m R, ℝ) × C(closedInteriorBdry1 m R, ℝ)) :
    inexactSchwarzBlockOp m R hR N v =
      (inexactD2D1Op m R N v.2, inexactD2D2Op m R hR N v.1) := rfl

/-- Continuous trace of a function on $\overline{B}_1$ to $C(\overline{\Gamma}_2, \mathbb{R})$. -/
def traceClosedInteriorBdry2 (m R : ℝ) (u : E3 → ℝ)
    (hu : ContinuousOn u (Metric.closedBall (0 : E3) 1)) : C(closedInteriorBdry2 m R, ℝ) :=
  ⟨fun y : closedInteriorBdry2 m R ↦ u (y : E3),
    hu.comp_continuous continuous_subtype_val fun y ↦ y.2.2⟩

lemma traceClosedInteriorBdry2_def (m R : ℝ) (u : E3 → ℝ)
    (hu : ContinuousOn u (Metric.closedBall (0 : E3) 1)) (y : closedInteriorBdry2 m R) :
    traceClosedInteriorBdry2 m R u hu y = u (y : E3) := rfl

@[simp, grind =]
lemma traceClosedInteriorBdry2_apply (m R : ℝ) (u : E3 → ℝ)
    (hu : ContinuousOn u (Metric.closedBall (0 : E3) 1)) (y : closedInteriorBdry2 m R) :
    traceClosedInteriorBdry2 m R u hu y = u (y : E3) := rfl

/-- Continuous trace of a function on $\overline{B}_2$ to $C(\overline{\Gamma}_1, \mathbb{R})$. -/
def traceClosedInteriorBdry1 (m R : ℝ) (u : E3 → ℝ)
    (hu : ContinuousOn u (Metric.closedBall (ball2Center m) R)) : C(closedInteriorBdry1 m R, ℝ) :=
  ⟨fun ξ : closedInteriorBdry1 m R ↦ u ((ξ : UnitSphere3) : E3),
    hu.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun ξ ↦ ξ.2⟩

lemma traceClosedInteriorBdry1_def (m R : ℝ) (u : E3 → ℝ)
    (hu : ContinuousOn u (Metric.closedBall (ball2Center m) R))
    (ξ : closedInteriorBdry1 m R) :
    traceClosedInteriorBdry1 m R u hu ξ = u ((ξ : UnitSphere3) : E3) := rfl

@[simp, grind =]
lemma traceClosedInteriorBdry1_apply (m R : ℝ) (u : E3 → ℝ)
    (hu : ContinuousOn u (Metric.closedBall (ball2Center m) R))
    (ξ : closedInteriorBdry1 m R) :
    traceClosedInteriorBdry1 m R u hu ξ = u ((ξ : UnitSphere3) : E3) := rfl

private lemma frontier_interiorBdry2Sphere_eq {m R : ℝ} (h : IsOverlappingBalls m R) :
    frontier (interiorBdry2Sphere m R) =
      closedInteriorBdry2Sphere m R \ interiorBdry2Sphere m R := by
  rw [frontier, closure_interiorBdry2Sphere h, (isOpen_interiorBdry2Sphere m R).interior_eq]

private lemma sphereMeasure3_preimage_frontier_interiorBdry2Sphere {m R : ℝ}
    (h : IsOverlappingBalls m R) :
    sphereMeasure3 ((sphere2Equiv m R (isOverlappingBalls_iff m R |>.mp h).2.1) ⁻¹'
      frontier (interiorBdry2Sphere m R)) = 0 := by
  obtain ⟨hm, hR, _, _⟩ := (isOverlappingBalls_iff m R).mp h
  let e := sphere2Equiv m R hR
  have hpre : e ⁻¹' frontier (interiorBdry2Sphere m R) =
      (fun ξ : UnitSphere3 ↦ ⟪-(eastUnit3 : E3), (ξ : E3)⟫_ℝ) ⁻¹' {overlapThreshold2 m R} := by
    rw [frontier_interiorBdry2Sphere_eq h]
    ext ξ
    simp only [Set.mem_preimage, Set.mem_sdiff, mem_closedInteriorBdry2Sphere_iff,
      mem_interiorBdry2Sphere_iff, Set.mem_singleton_iff]
    have h1 := Set.ext_iff.mp (preimage_sphere2Equiv_closedInteriorBdry2Sphere hm hR) ξ
    have h2 := Set.ext_iff.mp (preimage_sphere2Equiv_interiorBdry2Sphere hm hR) ξ
    simp only [Set.mem_preimage, mem_closedInteriorBdry2Sphere_iff, mem_interiorBdry2Sphere_iff,
      Metric.mem_closedSphericalCap, Metric.mem_openSphericalCap] at h1 h2
    rw [h1, h2, real_inner_comm (ξ : E3) (-(eastUnit3 : E3))]
    exact ⟨fun ⟨ha, hb⟩ ↦ le_antisymm (not_lt.mp hb) ha, fun heq ↦ ⟨heq.ge, heq.not_gt⟩⟩
  rw [hpre, sphereMeasure3_def]
  have hmeas : Measurable (fun ξ : UnitSphere3 ↦ ⟪-(eastUnit3 : E3), (ξ : E3)⟫_ℝ) := by
    fun_prop
  rw [← Measure.map_apply hmeas (measurableSet_singleton _), ← coe_neg_sphere eastUnit3,
    MvPolynomial.map_inner_toSphere_fin_three (-eastUnit3), smul_apply,
    Measure.restrict_apply (measurableSet_singleton _)]
  exact smul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left (by simp))

private lemma inexactUnitBallSolExt_congr_ae {N : ℕ} {f₁ f₂ : UnitSphere3 → ℝ}
    (hf : f₁ =ᵐ[sphereMeasure3] f₂) (x : E3) :
    inexactUnitBallSolExt N f₁ x = inexactUnitBallSolExt N f₂ x := by
  have hproj : sphericalHarmonicProjFun N f₁ = sphericalHarmonicProjFun N f₂ :=
    sphericalHarmonicProjFun_congr_ae hf
  by_cases hs : x ∈ Metric.sphere (0 : E3) 1
  · rw [inexactUnitBallSolExt_apply, dite_eq_left hs, inexactUnitBallSolExt_apply,
      dite_eq_left hs, hproj]
  · rw [inexactUnitBallSolExt_apply, dite_eq_right hs, inexactUnitBallSolExt_apply,
      dite_eq_right hs, inexactUnitBallSol_apply, inexactUnitBallSol_apply, hproj]

private lemma inexactUnitBallSolExt_add {N : ℕ} {f g : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) (hg : Integrable g sphereMeasure3) (x : E3) :
    inexactUnitBallSolExt N (f + g) x =
      inexactUnitBallSolExt N f x + inexactUnitBallSolExt N g x := by
  have hproj : sphericalHarmonicProjFun N (f + g) =
      sphericalHarmonicProjFun N f + sphericalHarmonicProjFun N g :=
    funext (sphericalHarmonicProjFun_add N hf hg)
  by_cases hs : x ∈ Metric.sphere (0 : E3) 1
  · rw [inexactUnitBallSolExt_apply, dite_eq_left hs, inexactUnitBallSolExt_apply,
      dite_eq_left hs, inexactUnitBallSolExt_apply, dite_eq_left hs, hproj, Pi.add_apply]
  · rw [inexactUnitBallSolExt_apply, dite_eq_right hs, inexactUnitBallSolExt_apply,
      dite_eq_right hs, inexactUnitBallSolExt_apply, dite_eq_right hs,
      inexactUnitBallSol_apply, inexactUnitBallSol_apply, inexactUnitBallSol_apply, hproj]
    exact TauCeti.ballPoissonIntegral_add
      (integrable_toSphere_of_integrable_sphereMeasure3
        ((continuous_sphericalHarmonicProjFun N hf).integrable_of_hasCompactSupport
          (.of_compactSpace _)))
      (integrable_toSphere_of_integrable_sphereMeasure3
        ((continuous_sphericalHarmonicProjFun N hg).integrable_of_hasCompactSupport
          (.of_compactSpace _)))

private lemma inexactBall2SolExt_add {m R : ℝ} (hR : 0 < R) {N : ℕ} {f g : sphere2 m R → ℝ}
    (hf : Integrable (fun ξ ↦ f (sphere2Equiv m R hR ξ)) sphereMeasure3)
    (hg : Integrable (fun ξ ↦ g (sphere2Equiv m R hR ξ)) sphereMeasure3) (y : E3) :
    inexactBall2SolExt m R hR N (f + g) y =
      inexactBall2SolExt m R hR N f y + inexactBall2SolExt m R hR N g y := by
  simp only [inexactBall2SolExt_apply]
  exact inexactUnitBallSolExt_add hf hg (ball2Inv m R y)

/-- Inhomogeneous trace vector
$(R_{\overline{\Gamma}_2} \Delta_1^{-1} P_N^1(f_1, 0),\,
  R_{\overline{\Gamma}_1} \Delta_2^{-1} P_N^2(f_2, 0))$
in `\eqref{eqn:inexsch}` matrix form (`main.tex` lines 363–365). -/
def inexactSchwarzRhs (m R : ℝ) (hR : 0 < R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R)) :
    C(closedInteriorBdry2 m R, ℝ) × C(closedInteriorBdry1 m R, ℝ) :=
  (traceClosedInteriorBdry2 m R (inexactUnitBallSolExt N (spliceBoundary1 m R f₁ 0))
      (continuousOn_closedBall_inexactUnitBallSolExt N
        (integrable_spliceBoundary1 hf₁ continuousOn_const)),
   traceClosedInteriorBdry1 m R (inexactBall2SolExt m R hR N (spliceBoundary2 m R f₂ 0))
      (continuousOn_closedBall_inexactBall2SolExt hR N
        (integrable_spliceBoundary2_comp hR hf₂ continuousOn_const)))

lemma inexactSchwarzRhs_def (m R : ℝ) (hR : 0 < R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R)) :
    inexactSchwarzRhs m R hR N hf₁ hf₂ =
      (traceClosedInteriorBdry2 m R (inexactUnitBallSolExt N (spliceBoundary1 m R f₁ 0))
          (continuousOn_closedBall_inexactUnitBallSolExt N
            (integrable_spliceBoundary1 hf₁ continuousOn_const)),
       traceClosedInteriorBdry1 m R (inexactBall2SolExt m R hR N (spliceBoundary2 m R f₂ 0))
          (continuousOn_closedBall_inexactBall2SolExt hR N
            (integrable_spliceBoundary2_comp hR hf₂ continuousOn_const))) := rfl

@[simp, grind =]
lemma inexactSchwarzRhs_fst (m R : ℝ) (hR : 0 < R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (y : closedInteriorBdry2 m R) :
    (inexactSchwarzRhs m R hR N hf₁ hf₂).1 y =
      inexactUnitBallSolExt N (spliceBoundary1 m R f₁ 0) (y : E3) := rfl

@[simp, grind =]
lemma inexactSchwarzRhs_snd (m R : ℝ) (hR : 0 < R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (ξ : closedInteriorBdry1 m R) :
    (inexactSchwarzRhs m R hR N hf₁ hf₂).2 ξ =
      inexactBall2SolExt m R hR N (spliceBoundary2 m R f₂ 0) ((ξ : UnitSphere3) : E3) := rfl

/-- $2 \times 2$ operator-matrix equation for the inexact Schwarz-spherical iteration
on $C(\overline{\Gamma}_2, \mathbb{R}) \times C(\overline{\Gamma}_1, \mathbb{R})$
(`main.tex` lines 351–366). -/
theorem inexactSchwarzIter_matrix_eq {m R : ℝ} (h : IsOverlappingBalls m R) (N : ℕ)
    {f₁ : UnitSphere3 → ℝ} {f₂ : sphere2 m R → ℝ} {w₁₀ w₂₀ : E3 → ℝ}
    (hf₁ : ContinuousOn f₁ (extBdry1 m R)) (hf₂ : ContinuousOn f₂ (extBdry2Sphere m R))
    (hw₁₀ : ContinuousOn w₁₀ (Metric.closedBall (0 : E3) 1))
    (hw₂₀ : ContinuousOn w₂₀ (Metric.closedBall (ball2Center m) R)) (k : ℕ) :
    let hR : 0 < R := (isOverlappingBalls_iff m R |>.mp h).2.1
    let c₁ := continuousOn_closedBall_inexactSchwarzIter1 hR N hf₁ hf₂ hw₁₀ hw₂₀
    let c₂ := continuousOn_closedBall_inexactSchwarzIter2 hR N hf₁ hf₂ hw₁₀ hw₂₀
    (traceClosedInteriorBdry2 m R (inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1)) (c₁ (k + 1)),
     traceClosedInteriorBdry1 m R
       (inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ (k + 1)) (c₂ (k + 1))) =
      inexactSchwarzBlockOp m R hR N
        (traceClosedInteriorBdry2 m R (inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k) (c₁ k),
         traceClosedInteriorBdry1 m R (inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k) (c₂ k)) +
        inexactSchwarzRhs m R hR N hf₁ hf₂ := by
  intro hR c₁ c₂
  ext z
  · change inexactUnitBallSolExt N (spliceBoundary1 m R f₁
        (fun ξ : UnitSphere3 ↦ inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k (ξ : E3))) (z : E3) =
      inexactUnitBallSolExt N (zeroExtendClosed1Cont
        (traceClosedInteriorBdry1 m R (inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k) (c₂ k)))
          (z : E3) +
        inexactUnitBallSolExt N (spliceBoundary1 m R f₁ 0) (z : E3)
    have hae : spliceBoundary1 m R f₁
          (fun ξ : UnitSphere3 ↦ inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k (ξ : E3)) =ᵐ[
            sphereMeasure3]
        zeroExtendClosed1Cont (traceClosedInteriorBdry1 m R
          (inexactSchwarzIter2 m R hR N f₁ f₂ w₁₀ w₂₀ k) (c₂ k)) + spliceBoundary1 m R f₁ 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (sphereMeasure3_frontier_interiorBdry1 h)] with ξ hξ
      rw [frontier_interiorBdry1 h] at hξ
      by_cases hmem : ξ ∈ interiorBdry1 m R
      · have hcl : ξ ∈ closedInteriorBdry1 m R := interiorBdry1_subset_closedInteriorBdry1 m R hmem
        simp [spliceBoundary1_apply, zeroExtendClosed1Cont_apply, traceClosedInteriorBdry1,
          hmem, hcl]
      · have hnot : ξ ∉ closedInteriorBdry1 m R := fun hcl ↦ hξ ⟨hcl, hmem⟩
        simp [spliceBoundary1_apply, zeroExtendClosed1Cont_apply, hmem, hnot]
    rw [inexactUnitBallSolExt_congr_ae hae]
    exact inexactUnitBallSolExt_add
      (integrable_zeroExtendClosed1Cont _) (integrable_spliceBoundary1 hf₁ continuousOn_const) _
  · change inexactBall2SolExt m R hR N (spliceBoundary2 m R f₂
        (fun η : sphere2 m R ↦ inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k (η : E3)))
          ((z : UnitSphere3) : E3) =
      inexactBall2SolExt m R hR N (zeroExtendClosed2Cont
        (traceClosedInteriorBdry2 m R (inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k) (c₁ k)))
          ((z : UnitSphere3) : E3) +
        inexactBall2SolExt m R hR N (spliceBoundary2 m R f₂ 0) ((z : UnitSphere3) : E3)
    let tr := traceClosedInteriorBdry2 m R
      (inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k) (c₁ k)
    have hae : (fun ξ : UnitSphere3 ↦ spliceBoundary2 m R f₂
          (fun η : sphere2 m R ↦ inexactSchwarzIter1 m R hR N f₁ f₂ w₁₀ w₂₀ k (η : E3))
          (sphere2Equiv m R hR ξ)) =ᵐ[sphereMeasure3]
        fun ξ : UnitSphere3 ↦ (zeroExtendClosed2Cont tr + spliceBoundary2 m R f₂ 0)
          (sphere2Equiv m R hR ξ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (sphereMeasure3_preimage_frontier_interiorBdry2Sphere h)] with ξ hξ
      rw [Set.mem_preimage, frontier_interiorBdry2Sphere_eq h] at hξ
      by_cases hmem : sphere2Equiv m R hR ξ ∈ interiorBdry2Sphere m R
      · have hcl : ((sphere2Equiv m R hR ξ : sphere2 m R) : E3) ∈ closedInteriorBdry2 m R :=
          ⟨(sphere2Equiv m R hR ξ).2,
            (mem_closedInteriorBdry2Sphere_iff m R _).mp
              (interiorBdry2Sphere_subset_closedInteriorBdry2Sphere m R hmem)⟩
        simp only [Pi.add_apply, spliceBoundary2_apply, zeroExtendClosed2Cont_apply,
          traceClosedInteriorBdry2, tr, hmem, ↓reduceIte, dite_eq_left hcl,
          ContinuousMap.coe_mk, Pi.zero_apply, add_zero]
      · have hnot : ((sphere2Equiv m R hR ξ : sphere2 m R) : E3) ∉ closedInteriorBdry2 m R :=
          fun hcl ↦ hξ ⟨hcl.2, hmem⟩
        simp only [Pi.add_apply, spliceBoundary2_apply, zeroExtendClosed2Cont_apply,
          hmem, ↓reduceIte, dite_eq_right hnot, zero_add]
    simp only [inexactBall2SolExt_apply]
    rw [inexactUnitBallSolExt_congr_ae hae]
    exact inexactUnitBallSolExt_add
      (integrable_zeroExtendClosed2Cont_comp hR tr)
      (integrable_spliceBoundary2_comp hR hf₂ continuousOn_const) _

/-- Fixed-point propagation of the iteration error (`main.tex` line 345): if `u_inf` is a fixed
point `u_inf = Λ_N u_inf + rhs`, then `u_inf - u_(k+1) = Λ_N (u_inf - u_k)`. -/
theorem inexactSchwarzIter_error_matrix_eq {m R : ℝ} (hR : 0 < R) (N : ℕ)
    {rhs u_inf u_k u_succ : C(closedInteriorBdry2 m R, ℝ) × C(closedInteriorBdry1 m R, ℝ)}
    (hfix : u_inf = inexactSchwarzBlockOp m R hR N u_inf + rhs)
    (hstep : u_succ = inexactSchwarzBlockOp m R hR N u_k + rhs) :
    u_inf - u_succ = inexactSchwarzBlockOp m R hR N (u_inf - u_k) := by
  conv_lhs => rw [hfix, hstep]
  rw [add_sub_add_right_eq_sub, ← map_sub]

/-! ### Section 4: $\Gamma_2^{(N)}$ Norm Decomposition, Operator Bound, and Witnesses -/

/-- The subball portion $\Gamma_2^{(N)} = \overline{\Gamma}_2 \cap B_1^+(N)$ inside
$\overline{\Gamma}_2$ (`main.tex` line 580). -/
def gamma2Subball (m R : ℝ) (N : ℕ) : Set (closedInteriorBdry2 m R) :=
  {y : closedInteriorBdry2 m R | (y : E3) ∈ positiveKernelSubball N}

lemma gamma2Subball_def (m R : ℝ) (N : ℕ) :
    gamma2Subball m R N = {y : closedInteriorBdry2 m R | (y : E3) ∈ positiveKernelSubball N} :=
  rfl

@[simp, grind =]
theorem mem_gamma2Subball_iff (m R : ℝ) (N : ℕ) (y : closedInteriorBdry2 m R) :
    y ∈ gamma2Subball m R N ↔ (y : E3) ∈ positiveKernelSubball N := Iff.rfl

/-- Partition $\overline{\Gamma}_2 = \Gamma_2^{(N)} \cup (\overline{\Gamma}_2 \setminus
\Gamma_2^{(N)})$ (`main.tex` line 580). -/
theorem gamma2Subball_union_compl (m R : ℝ) (N : ℕ) :
    gamma2Subball m R N ∪ (gamma2Subball m R N)ᶜ = Set.univ :=
  Set.union_compl_self _

/-- Sup-norm decomposition over $\Gamma_2^{(N)}$ and $\overline{\Gamma}_2 \setminus \Gamma_2^{(N)}$
(`main.tex` line 582), for any nonempty `closedInteriorBdry2 m R`. -/
theorem norm_inexactD2D1Op_eq_max_subball (m R : ℝ) (N : ℕ)
    [Nonempty (closedInteriorBdry2 m R)] (w : C(closedInteriorBdry1 m R, ℝ)) :
    ‖inexactD2D1Op m R N w‖ =
      max (sSup ((fun y : closedInteriorBdry2 m R ↦ |inexactD2D1Op m R N w y|) ''
          gamma2Subball m R N))
        (sSup ((fun y : closedInteriorBdry2 m R ↦ |inexactD2D1Op m R N w y|) ''
          (gamma2Subball m R N)ᶜ)) := by
  let S₁ : Set ℝ :=
    (fun y : closedInteriorBdry2 m R ↦ |inexactD2D1Op m R N w y|) '' gamma2Subball m R N
  let S₂ : Set ℝ :=
    (fun y : closedInteriorBdry2 m R ↦ |inexactD2D1Op m R N w y|) '' (gamma2Subball m R N)ᶜ
  have hS_bdd (T : Set (closedInteriorBdry2 m R)) :
      BddAbove ((fun y : closedInteriorBdry2 m R ↦ |inexactD2D1Op m R N w y|) '' T) :=
    ⟨‖inexactD2D1Op m R N w‖, by
      rintro _ ⟨y, _, rfl⟩
      exact (inexactD2D1Op m R N w).norm_coe_le_norm y⟩
  have hle1 : sSup S₁ ≤ ‖inexactD2D1Op m R N w‖ := by
    by_cases hne : S₁.Nonempty
    · exact csSup_le hne (by rintro _ ⟨y, _, rfl⟩; exact (inexactD2D1Op m R N w).norm_coe_le_norm y)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact norm_nonneg _
  have hle2 : sSup S₂ ≤ ‖inexactD2D1Op m R N w‖ := by
    by_cases hne : S₂.Nonempty
    · exact csSup_le hne (by rintro _ ⟨y, _, rfl⟩; exact (inexactD2D1Op m R N w).norm_coe_le_norm y)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact norm_nonneg _
  refine le_antisymm ?_ (max_le hle1 hle2)
  have hnonneg : 0 ≤ max (sSup S₁) (sSup S₂) := by
    obtain ⟨y₀⟩ := ‹Nonempty (closedInteriorBdry2 m R)›
    by_cases hy₀ : y₀ ∈ gamma2Subball m R N
    · exact le_max_of_le_left ((abs_nonneg _).trans
        (le_csSup (hS_bdd _) ⟨y₀, hy₀, rfl⟩))
    · exact le_max_of_le_right ((abs_nonneg _).trans
        (le_csSup (hS_bdd _) ⟨y₀, hy₀, rfl⟩))
  rw [ContinuousMap.norm_le _ hnonneg]
  intro y
  rw [Real.norm_eq_abs]
  by_cases hy : y ∈ gamma2Subball m R N
  · exact le_max_of_le_left (le_csSup (hS_bdd _) ⟨y, hy, rfl⟩)
  · exact le_max_of_le_right (le_csSup (hS_bdd _) ⟨y, hy, rfl⟩)

/-- Under `IsOverlappingBalls m R`, `inexactUnitBallSol N (interiorBdry1.indicator 1)` agrees with
`inexactUnitBallSol N (closedInteriorBdry1.indicator 1)`. -/
theorem inexactUnitBallSol_indicator_closedInteriorBdry1_eq {m R : ℝ}
    (h : IsOverlappingBalls m R) (N : ℕ) (y : E3) :
    inexactUnitBallSol N ((closedInteriorBdry1 m R).indicator (fun _ ↦ 1)) y =
      inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) y := by
  have hae : (closedInteriorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)) =ᵐ[
        sphereMeasure3]
      (interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (sphereMeasure3_frontier_interiorBdry1 h)] with ξ hξ
    rw [frontier_interiorBdry1 h] at hξ
    by_cases hmem : ξ ∈ interiorBdry1 m R
    · simp [Set.indicator, hmem, interiorBdry1_subset_closedInteriorBdry1 m R hmem]
    · have hnot : ξ ∉ closedInteriorBdry1 m R := fun hcl ↦ hξ ⟨hcl, hmem⟩
      simp [Set.indicator, hmem, hnot]
  rw [inexactUnitBallSol_apply, inexactUnitBallSol_apply,
    sphericalHarmonicProjFun_congr_ae hae]

/-- Sharpness witness (`w = 1`): on $\Gamma_2^{(N)}$, `inexactD2D1Op m R N 1 y` equals
`(\Delta_1^{-1} P_N^1 \chi_{\Gamma_1})(y)`. -/
theorem inexactD2D1Op_one_eq_indicator {m R : ℝ} (h : IsOverlappingBalls m R) (N : ℕ)
    {y : closedInteriorBdry2 m R} (hy : y ∈ gamma2Subball m R N) :
    inexactD2D1Op m R N 1 y =
      inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3) := by
  have hy_ball : (y : E3) ∈ unitBall3 :=
    positiveKernelSubball_subset_unitBall3 N ((mem_gamma2Subball_iff m R N y).mp hy)
  have h1 : zeroExtendClosed1Cont (1 : C(closedInteriorBdry1 m R, ℝ)) =
      (closedInteriorBdry1 m R).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ξ
    by_cases hξ : ξ ∈ closedInteriorBdry1 m R <;>
      simp [zeroExtendClosed1Cont_apply, Set.indicator, hξ]
  rw [inexactD2D1Op_apply, eq_inexactUnitBallSol_on_unitBall3 N _ hy_ball, h1,
    inexactUnitBallSol_indicator_closedInteriorBdry1_eq h N (y : E3)]

/-- Pointwise bound on $\Gamma_2^{(N)}$ (`main.tex` lines 591–596, generalized to all $N \ge 4$):
for $y \in \Gamma_2^{(N)}$,
$|(\Lambda_{1,N} w)(y)| \le (\Delta_1^{-1} P_N^1 \chi_{\Gamma_1})(y) \|w\|_\infty$. -/
theorem abs_inexactD2D1Op_le_indicator_of_mem_gamma2Subball {m R : ℝ}
    (h : IsOverlappingBalls m R) {N : ℕ} (hN : 4 ≤ N)
    (w : C(closedInteriorBdry1 m R, ℝ)) {y : closedInteriorBdry2 m R}
    (hy : y ∈ gamma2Subball m R N) :
    0 ≤ inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3) ∧
      |inexactD2D1Op m R N w y| ≤
        inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3) * ‖w‖ := by
  have hy_sub : (y : E3) ∈ positiveKernelSubball N := (mem_gamma2Subball_iff m R N y).mp hy
  have hy_ball : (y : E3) ∈ unitBall3 := positiveKernelSubball_subset_unitBall3 N hy_sub
  have hind_int : Integrable ((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)))
      sphereMeasure3 :=
    (integrable_const (1 : ℝ)).indicator (isOpen_interiorBdry1 m R).measurableSet
  have hnonneg : 0 ≤ inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3) := by
    have h0 : inexactUnitBallSol N (fun _ : UnitSphere3 ↦ (0 : ℝ)) (y : E3) = 0 :=
      inexactUnitBallSol_const N 0 ((mem_unitBall3_iff _).mp hy_ball)
    rw [← h0]
    exact inexactUnitBallSol_le_of_le_of_mem_positiveKernelSubball hN (integrable_const _) hind_int
      (fun ξ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ) hy_sub
  refine ⟨hnonneg, ?_⟩
  rw [inexactD2D1Op_apply, eq_inexactUnitBallSol_on_unitBall3 N _ hy_ball]
  have hsmul_sol :
      inexactUnitBallSol N (‖w‖ • (closedInteriorBdry1 m R).indicator (fun _ ↦ (1 : ℝ)))
          (y : E3) =
        ‖w‖ * inexactUnitBallSol N ((closedInteriorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3) := by
    rw [inexactUnitBallSol_apply, inexactUnitBallSol_apply,
      show sphericalHarmonicProjFun N
          (‖w‖ • (closedInteriorBdry1 m R).indicator (fun _ ↦ (1 : ℝ))) =
        ‖w‖ • sphericalHarmonicProjFun N
          ((closedInteriorBdry1 m R).indicator (fun _ ↦ 1)) from
        funext (sphericalHarmonicProjFun_smul N ‖w‖ _),
      TauCeti.ballPoissonIntegral_smul, smul_eq_mul]
  have hcl_int :
      Integrable ((closedInteriorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)))
        sphereMeasure3 :=
    (integrable_const (1 : ℝ)).indicator (isClosed_closedInteriorBdry1 m R).measurableSet
  have hle_ind : |zeroExtendClosed1Cont w| ≤
      ‖w‖ • (closedInteriorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)) := fun ξ ↦ by
    by_cases hξ : ξ ∈ closedInteriorBdry1 m R
    · simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hξ, mul_one,
        zeroExtendClosed1Cont_apply, dite_eq_left hξ]
      exact (Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm w ⟨ξ, hξ⟩)
    · simp [zeroExtendClosed1Cont_apply, hξ]
  have h1 := abs_inexactUnitBallSol_le_inexactUnitBallSol_abs hN
    (integrable_zeroExtendClosed1Cont w) hy_sub
  have h2 := inexactUnitBallSol_le_of_le_of_mem_positiveKernelSubball hN
    (integrable_zeroExtendClosed1Cont w).abs (hcl_int.smul ‖w‖) hle_ind hy_sub
  rw [hsmul_sol, inexactUnitBallSol_indicator_closedInteriorBdry1_eq h N (y : E3), mul_comm] at h2
  exact h1.trans h2

/-- Supremum norm bound on $\Gamma_2^{(N)}$ when $\Gamma_2^{(N)}$ is nonempty (`main.tex:596`):
$\sup_{y \in \Gamma_2^{(N)}} |(\Lambda_{1,N} w)(y)| \le
  \bigl(\sup_{y \in \Gamma_2^{(N)}} (\Delta_1^{-1} P_N^1 \chi_{\Gamma_1})(y)\bigr) \|w\|_\infty$. -/
theorem sSup_gamma2Subball_inexactD2D1Op_le {m R : ℝ} (h : IsOverlappingBalls m R)
    {N : ℕ} (hN : 4 ≤ N) (hne : (gamma2Subball m R N).Nonempty)
    (w : C(closedInteriorBdry1 m R, ℝ)) :
    sSup ((fun y : closedInteriorBdry2 m R ↦ |inexactD2D1Op m R N w y|) ''
        gamma2Subball m R N) ≤
      sSup ((fun y : closedInteriorBdry2 m R ↦
          inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3)) ''
          gamma2Subball m R N) * ‖w‖ := by
  have hbdd_chi : BddAbove ((fun y : closedInteriorBdry2 m R ↦
      inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3)) ''
      gamma2Subball m R N) := by
    refine ⟨‖inexactD2D1Op m R N 1‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [← inexactD2D1Op_one_eq_indicator h N hy]
    exact ContinuousMap.apply_le_norm (inexactD2D1Op m R N 1) y
  have hne_img : ((fun y : closedInteriorBdry2 m R ↦ |inexactD2D1Op m R N w y|) ''
      gamma2Subball m R N).Nonempty := hne.image _
  refine csSup_le hne_img ?_
  rintro _ ⟨y, hy, rfl⟩
  have hpt := (abs_inexactD2D1Op_le_indicator_of_mem_gamma2Subball h hN w hy).2
  have hle_sup :
      inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3) ≤
        sSup ((fun y : closedInteriorBdry2 m R ↦
            inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ ↦ 1)) (y : E3)) ''
            gamma2Subball m R N) :=
    le_csSup hbdd_chi ⟨y, hy, rfl⟩
  exact hpt.trans (mul_le_mul_of_nonneg_right hle_sup (norm_nonneg w))

/-- Spherical harmonic projection $P_N^1 \chi_{\Gamma_1}$ on $\mathbb{S}^2$ expanded in
complex spherical harmonics (`main.tex` lines 598–600):
$$(P_N^1 \chi_{\Gamma_1})(\theta, \phi) =
  \sum_{n=0}^N \sum_{j=-n}^n a_{nj}(\chi_{\Gamma_1}) Y_n^j(\theta, \phi).$$ -/
theorem sphericalHarmonicProjFun_indicator_interiorBdry1_eq (m R : ℝ) (N : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    ((sphericalHarmonicProjFun N
        ((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)))
        (sphericalDir θ φ) : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff (fun ξ : UnitSphere3 ↦
            (((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)) ξ : ℝ) : ℂ)) n j *
          SphericalHarmonic.sphericalHarmonic n j φ θ := by
  have hint : Integrable ((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)))
      sphereMeasure3 :=
    (integrable_const (1 : ℝ)).indicator (isOpen_interiorBdry1 m R).measurableSet
  rw [sphericalHarmonicProjFun_sphericalDir_eq_fourierLaplacePartialSum N hint hθ φ,
    fourierLaplacePartialSum_def]

/-- Spherical-coordinate surface-integral formula for $a_{nm}(\chi_{\Gamma_1})$
(`main.tex` line 601):
$$a_{nm}(\chi_{\Gamma_1}) = \int_0^\pi \int_0^{2\pi} \chi_{\Gamma_1}(\theta, \phi)
  \overline{Y_n^m(\theta, \phi)} \sin\theta\,d\phi\,d\theta.$$ -/
theorem fourierLaplaceCoeff_indicator_interiorBdry1_eq_sphericalIntegral (m R : ℝ) (n : ℕ)
    (j : ℤ) :
    fourierLaplaceCoeff (fun ξ : UnitSphere3 ↦
        (((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)) ξ : ℝ) : ℂ)) n j =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ))
          (sphericalDir θ φ) : ℝ) : ℂ) *
          star (SphericalHarmonic.sphericalHarmonic n j φ θ) := by
  have hint : Integrable (fun ξ : UnitSphere3 ↦
      (((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)) ξ : ℝ) : ℂ))
      sphereMeasure3 :=
    ((integrable_const (1 : ℝ)).indicator (isOpen_interiorBdry1 m R).measurableSet).ofReal
  exact fourierLaplaceCoeff_eq_sphericalIntegral hint n j

/-- Fourier–Laplace expansion of $(\Delta_1^{-1} P_N^1 \chi_{\Gamma_1})(r\eta)$ for
$0 \le r < 1$ (`main.tex` lines 596–601). -/
theorem inexactUnitBallSol_indicator_interiorBdry1_eq_sum_fourierLaplace (m R : ℝ) (N : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (η : UnitSphere3) :
    ((inexactUnitBallSol N ((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)))
        (r • (η : E3)) : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), (r : ℂ) ^ n * ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff (fun ξ : UnitSphere3 ↦
            (((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)) ξ : ℝ) : ℂ)) n j *
          sphericalHarmonicSphere n j η := by
  have hint : Integrable ((interiorBdry1 m R).indicator (fun _ : UnitSphere3 ↦ (1 : ℝ)))
      sphereMeasure3 :=
    (integrable_const (1 : ℝ)).indicator (isOpen_interiorBdry1 m R).measurableSet
  exact inexactUnitBallSol_eq_sum_fourierLaplace N hint hr0 hr1 η

/-! ### Section 5: Joint Non-Vacuity Witness -/

private lemma one_sixth_lt_theoreticalRadius_five : (1 / 6 : ℝ) < theoreticalRadius 5 := by
  rw [theoreticalRadius_apply, theoreticalWidth_apply]
  have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp5 : (12 : ℝ) ^ 2 < Real.exp 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc (12 : ℝ) ^ 2 = 144 := by norm_num
      _ < (2.718 : ℝ) ^ 5 := by norm_num
      _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hexp_half : (12 : ℝ) < Real.exp (5 / 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le ?_
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = 5 by norm_num]
  have hlog : Real.log (2 * (((5 : ℕ) : ℝ) + 1)) < 5 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    norm_num at hexp_half ⊢
    exact hexp_half
  norm_num at hlog ⊢
  linarith

/-- Joint non-vacuity witness at `m = 1, R = 19 / 20, N = 5`:
- `IsOverlappingBalls 1 (19 / 20)` holds, with `Odd 5` and `4 ≤ 5`;
- both $\Gamma_2^{(5)}$ (`gamma2Subball 1 (19 / 20) 5`) and $\overline{\Gamma}_2 \setminus
  \Gamma_2^{(5)}$ are simultaneously nonempty (witnessed by `(1/20, 0, 0)` and an intersection
  circle point of norm `1`);
- the non-constant datum $w(\xi) = \xi_2$ has $0 < \|w\|$ and satisfies the $\Gamma_2^{(5)}$
  pointwise and supremum operator bounds nontrivially. -/
theorem inexactSchwarz_nonvacuity_witness :
    let w : C(closedInteriorBdry1 1 (19 / 20), ℝ) :=
      ⟨fun ξ : closedInteriorBdry1 1 (19 / 20) ↦ ((ξ : UnitSphere3) : E3) 2,
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
          (continuous_subtype_val.comp continuous_subtype_val))⟩
    IsOverlappingBalls 1 (19 / 20) ∧ Odd (5 : ℕ) ∧ 4 ≤ (5 : ℕ) ∧
      (gamma2Subball 1 (19 / 20) 5).Nonempty ∧ (gamma2Subball 1 (19 / 20) 5)ᶜ.Nonempty ∧
        0 < ‖w‖ ∧
        (∀ y ∈ gamma2Subball 1 (19 / 20) 5,
          |inexactD2D1Op 1 (19 / 20) 5 w y| ≤
            inexactUnitBallSol 5 ((interiorBdry1 1 (19 / 20)).indicator (fun _ ↦ 1)) (y : E3) *
              ‖w‖) ∧
        sSup ((fun y : closedInteriorBdry2 1 (19 / 20) ↦ |inexactD2D1Op 1 (19 / 20) 5 w y|) ''
            gamma2Subball 1 (19 / 20) 5) ≤
          sSup ((fun y : closedInteriorBdry2 1 (19 / 20) ↦
              inexactUnitBallSol 5 ((interiorBdry1 1 (19 / 20)).indicator (fun _ ↦ 1)) (y : E3)) ''
              gamma2Subball 1 (19 / 20) 5) * ‖w‖ := by
  dsimp only
  let w : C(closedInteriorBdry1 1 (19 / 20), ℝ) :=
    ⟨fun ξ : closedInteriorBdry1 1 (19 / 20) ↦ ((ξ : UnitSphere3) : E3) 2,
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
        (continuous_subtype_val.comp continuous_subtype_val))⟩
  let yIn : E3 := WithLp.toLp 2 ![1 / 20, 0, 0]
  have hyIn_norm : ‖yIn‖ = 1 / 20 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20),
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [yIn]
  have hyIn_bdry : yIn ∈ closedInteriorBdry2 1 (19 / 20) := by
    rw [mem_closedInteriorBdry2_iff, mem_sphere, dist_eq_norm, mem_closedBall_zero_iff, hyIn_norm]
    refine ⟨?_, by norm_num⟩
    have hdiff : yIn - ball2Center 1 = WithLp.toLp 2 ![-(19 / 20 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> simp [yIn, ball2Center_apply]; norm_num
    rw [hdiff, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 19 / 20),
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hyIn_sub : (⟨yIn, hyIn_bdry⟩ : closedInteriorBdry2 1 (19 / 20)) ∈
      gamma2Subball 1 (19 / 20) 5 := by
    rw [mem_gamma2Subball_iff, mem_positiveKernelSubball_iff]
    exact hyIn_norm.trans_le (by linarith [one_sixth_lt_theoreticalRadius_five])
  let x₀ : ℝ := overlapThreshold1 1 (19 / 20)
  have hx₀_Ioo : x₀ ∈ Set.Ioo (-1 : ℝ) 1 := overlapThreshold1_mem_Ioo isOverlappingBalls_witness
  have hx₀_nonneg : 0 ≤ 1 - x₀ ^ 2 := by nlinarith [hx₀_Ioo.1, hx₀_Ioo.2]
  have hx₀_pos : 0 < 1 - x₀ ^ 2 := by nlinarith [hx₀_Ioo.1, hx₀_Ioo.2]
  let yOut : E3 := WithLp.toLp 2 ![x₀, Real.sqrt (1 - x₀ ^ 2), 0]
  have hy0 : yOut 0 = x₀ := rfl
  have hy1 : yOut 1 = Real.sqrt (1 - x₀ ^ 2) := rfl
  have hy2 : yOut 2 = 0 := rfl
  have hc0 : ball2Center 1 0 = 1 := rfl
  have hc1 : ball2Center 1 1 = 0 := rfl
  have hc2 : ball2Center 1 2 = 0 := rfl
  have hyOut_norm : ‖yOut‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hy0, hy1, hy2,
      mul_zero, add_zero]
    rw [Real.mul_self_sqrt hx₀_nonneg]
    ring
  have hyOut_bdry : yOut ∈ closedInteriorBdry2 1 (19 / 20) := by
    rw [mem_closedInteriorBdry2_iff, mem_sphere, dist_eq_norm, mem_closedBall_zero_iff,
      hyOut_norm]
    refine ⟨?_, le_rfl⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 19 / 20),
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      hy0, hy1, hy2, hc0, hc1, hc2, sub_zero, mul_zero, add_zero]
    rw [Real.mul_self_sqrt hx₀_nonneg]
    have hx₀_val : x₀ = (1 + (1 : ℝ) ^ 2 - (19 / 20 : ℝ) ^ 2) / (2 * 1) := rfl
    linarith
  have hyOut_not : (⟨yOut, hyOut_bdry⟩ : closedInteriorBdry2 1 (19 / 20)) ∈
      (gamma2Subball 1 (19 / 20) 5)ᶜ := by
    rw [Set.mem_compl_iff, mem_gamma2Subball_iff, mem_positiveKernelSubball_iff, hyOut_norm,
      not_le]
    exact theoreticalRadius_lt_one 5
  let ξ₁ : E3 := WithLp.toLp 2 ![x₀, 0, Real.sqrt (1 - x₀ ^ 2)]
  have hξ0 : ξ₁ 0 = x₀ := rfl
  have hξ1 : ξ₁ 1 = 0 := rfl
  have hξ2 : ξ₁ 2 = Real.sqrt (1 - x₀ ^ 2) := rfl
  have hξ₁_sph : ξ₁ ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hξ0, hξ1, hξ2,
      mul_zero, add_zero]
    rw [Real.mul_self_sqrt hx₀_nonneg]
    ring
  have hξ₁_bdry : (⟨ξ₁, hξ₁_sph⟩ : UnitSphere3) ∈ closedInteriorBdry1 1 (19 / 20) := by
    rw [mem_closedInteriorBdry1_iff, mem_closedBall, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 19 / 20),
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      hξ0, hξ1, hξ2, hc0, hc1, hc2, sub_zero, mul_zero, add_zero]
    rw [Real.mul_self_sqrt hx₀_nonneg]
    have hx₀_val : x₀ = (1 + (1 : ℝ) ^ 2 - (19 / 20 : ℝ) ^ 2) / (2 * 1) := rfl
    linarith
  have hw_pos : 0 < ‖w‖ := by
    have hval : 0 < w ⟨⟨ξ₁, hξ₁_sph⟩, hξ₁_bdry⟩ := Real.sqrt_pos.mpr hx₀_pos
    exact hval.trans_le (ContinuousMap.apply_le_norm w ⟨⟨ξ₁, hξ₁_sph⟩, hξ₁_bdry⟩)
  refine ⟨isOverlappingBalls_witness, by decide, by decide,
    ⟨⟨yIn, hyIn_bdry⟩, hyIn_sub⟩, ⟨⟨yOut, hyOut_bdry⟩, hyOut_not⟩, hw_pos,
    fun y hy ↦ (abs_inexactD2D1Op_le_indicator_of_mem_gamma2Subball
      isOverlappingBalls_witness (by decide) w hy).2,
    sSup_gamma2Subball_inexactD2D1Op_le isOverlappingBalls_witness (by decide)
      ⟨⟨yIn, hyIn_bdry⟩, hyIn_sub⟩ w⟩

end Papers.arxiv_2610_13793

end

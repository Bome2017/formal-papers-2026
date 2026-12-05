module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12847.Basic
public import Papers.arxiv_2609_12847.BoundaryHardy
public import Papers.arxiv_2609_12847.NormalizedLift

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Properties of Normalized Holomorphic Spinor Lifts

Uniqueness up to $SU(2)$, the converse reconstruction of Liouville--Robin solutions from
boundary-normalized spinors, and the projective developing map and Schwarzian derivative
identities for Jingbo Dou, Yunyun Hu, and Keqing Peng, *Classification of solutions to the
Liouville equation with a nonlinear Robin boundary condition on the unit disk*
(`arXiv:2609.12847`).

## Main declarations

- `Papers.arxiv_2609_12847.normalized_lift_unique_su2`: uniqueness of the normalized holomorphic
  lift $Y \in A^\infty(\mathbb{D}; \mathbb{C}^2)$ up to left multiplication by a constant matrix
  $C \in SU(2)$.
- `Papers.arxiv_2609_12847.half_vecNormSq_pos_of_normalized_lift`,
  `Papers.arxiv_2609_12847.isLiouvilleRobinSol_of_normalized_lift`: converse lift construction
  recovering a smooth Liouville--Robin solution $u = -\log(|Y|^2 / 2)$ from a spinor
  $Y \in A^\infty(\mathbb{D}; \mathbb{C}^2)$ satisfying $\det(Y', Y) = 1$ in $\mathbb{D}$ and
  $\partial_r |Y|^2 = \lambda |Y|^2 - 2$ on $\mathbb{S}^1$.
- `Papers.arxiv_2609_12847.developingMap`, `Papers.arxiv_2609_12847.developingMap_def`,
  `Papers.arxiv_2609_12847.schwarzianDeriv`, `Papers.arxiv_2609_12847.schwarzianDeriv_def`,
  `Papers.arxiv_2609_12847.deriv_developingMap_eq`,
  `Papers.arxiv_2609_12847.exp_u_eq_developingMap`,
  `Papers.arxiv_2609_12847.schwarzianDeriv_developingMap_eq`: projective developing map
  $f = y_1 / y_2$, conformal factor formula $e^u = 2|f'| / (1 + |f|^2)$, and Schwarzian identity
  $S(f) = -2q$.

## Source correspondence

- Proposition 2.2:
  `Papers.arxiv_2609_12847.normalized_lift_unique_su2`.
- Proposition 2.3:
  `Papers.arxiv_2609_12847.half_vecNormSq_pos_of_normalized_lift`,
  `Papers.arxiv_2609_12847.isLiouvilleRobinSol_of_normalized_lift`.
- Remark 2.4:
  `Papers.arxiv_2609_12847.developingMap`, `Papers.arxiv_2609_12847.schwarzianDeriv`,
  `Papers.arxiv_2609_12847.deriv_developingMap_eq`,
  `Papers.arxiv_2609_12847.exp_u_eq_developingMap`,
  `Papers.arxiv_2609_12847.schwarzianDeriv_developingMap_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate ContDiff Gradient Laplacian Matrix

namespace Papers.arxiv_2609_12847

private lemma closedBall_mem_nhds_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
  Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall

private lemma differentiableAt_star {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun w ↦ star (g w)) z :=
  Complex.conjCLE.differentiableAt.comp z hg

private lemma dZ_congr_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h : f =ᶠ[𝓝 z] g) : dZ f z = dZ g z := by
  rw [dZ_eq_wirtingerDeriv_of_mem_ball hz, h.wirtingerDeriv_eq,
    ← dZ_eq_wirtingerDeriv_of_mem_ball hz]

private lemma dZBar_congr_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h : f =ᶠ[𝓝 z] g) : dZBar f z = dZBar g z := by
  rw [dZBar_eq_conjWirtingerDeriv_of_mem_ball hz, h.conjWirtingerDeriv_eq,
    ← dZBar_eq_conjWirtingerDeriv_of_mem_ball hz]

private lemma dZBar_const_mul_of_mem_ball (c : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hf : DifferentiableAt ℝ f z) :
    dZBar (fun w ↦ c * f w) z = c * dZBar f z := by
  rw [dZBar_mul_ball hz (differentiableAt_const c) hf]
  have hc : dZBar (fun _ : ℂ ↦ c) z = 0 := by
    rw [dZBar_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hz)]; simp
  rw [hc, mul_zero, add_zero]

private lemma iteratedDeriv_two (g : ℂ → ℂ) (w : ℂ) :
    iteratedDeriv 2 g w = deriv (deriv g) w := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_eq_vec_of_mem_ball {Y : ℂ → Fin 2 → ℂ}
    (hY : DifferentiableOn ℂ Y (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv Y z = ![deriv (fun w ↦ Y w 0) z, deriv (fun w ↦ Y w 1) z] := by
  ext j; rw [deriv_apply_eq_deriv_comp hY hz j]; fin_cases j <;> rfl

private lemma holoDerivWithin_two_apply_eq_iteratedDeriv {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin 2) :
    holoDerivWithin (holoDerivWithin Y) z j = iteratedDeriv 2 (fun w ↦ Y w j) z := by
  rw [holoDerivWithin_apply_eq hY.holoDerivWithin (Metric.ball_subset_closedBall hz) j,
    ← holoDerivWithin_two_eq_iteratedDeriv (hY.eval j) hz,
    holoDerivWithin_eq_deriv_of_mem_ball (hY.holoDerivWithin.eval j).differentiableOn hz,
    holoDerivWithin_eq_deriv_of_mem_ball (hY.eval j).holoDerivWithin.differentiableOn hz]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact holoDerivWithin_apply_eq hY (Metric.ball_subset_closedBall hw) j

private lemma conjTranspose_mul_mul_apply (W K : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (Wᴴ * K * W) i j = star (fun k ↦ W k i) ⬝ᵥ K.mulVec (fun k ↦ W k j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Pi.star_apply]
  ring

/-! ### 1. Uniqueness of the normalized holomorphic lift up to `SU(2)` (Proposition 2.2) -/

/-- Uniqueness of the normalized holomorphic lift up to $SU(2)$: if
$Y, \widetilde{Y} \in A^\infty(\mathbb{D}; \mathbb{C}^2)$ are both normalized holomorphic lifts of
the same Liouville--Robin solution `u`, then $\widetilde{Y}(z) = C \cdot Y(z)$ on
$\overline{\mathbb{D}}$ for a constant special unitary matrix $C \in SU(2)$. -/
theorem normalized_lift_unique_su2 {lam : ℝ} {u : ℂ → ℝ} (hsol : IsLiouvilleRobinSol lam u)
    {Y Ytilde : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y) (hYtilde : IsAInfty Ytilde)
    (hWY : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hWYtilde : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Ytilde z) (Ytilde z) = 1)
    (hnormY : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, vecNormSq (Y z) / 2 = Real.exp (-u z))
    (hnormYtilde : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      vecNormSq (Ytilde z) / 2 = Real.exp (-u z)) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℂ,
      C ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ C.det = 1 ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Ytilde z = C.mulVec (Y z) := by
  let ϕ : ℂ → ℂ := projPotential u
  have hϕ : IsAInfty ϕ := isAInfty_projPotential hsol
  -- Every component of a normalized lift `Z` of `u` solves `Z_j'' + ϕ Z_j = 0` on `ball 0 1`.
  have hcomp_ode : ∀ (Z : ℂ → Fin 2 → ℂ), IsAInfty Z →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Z z) (Z z) = 1) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, vecNormSq (Z z) / 2 = Real.exp (-u z)) →
      ∀ (j : Fin 2) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
        iteratedDeriv 2 (fun w ↦ Z w j) z + ϕ z * Z z j = 0 := by
    intro Z hZ hWZ hnormZ j z hz
    have hcb := Metric.ball_subset_closedBall hz
    have hq_def := congrFun (holoDerivWithin_two_eq_wronskianDet_smul hZ hWZ hcb) j
    rw [holoDerivWithin_two_apply_eq_iteratedDeriv hZ hz j,
      projCoeff_eq_neg_projPotential hsol hZ hWZ hnormZ z hcb,
      Pi.smul_apply, smul_eq_mul] at hq_def
    dsimp only [ϕ]
    linear_combination hq_def
  -- Express `Y` and `Ytilde` in the fundamental basis `Y₀ = ![y₁, y₂]` to get `Ytilde = C · Y`.
  let y₁ : ℂ → ℂ := odeSeriesFun ϕ 0 1
  let y₂ : ℂ → ℂ := odeSeriesFun ϕ 1 0
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => deriv (fun w ↦ Y w 0) 0
      | 0, 1 => Y 0 0
      | 1, 0 => deriv (fun w ↦ Y w 1) 0
      | 1, 1 => Y 0 1
  let Atilde : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => deriv (fun w ↦ Ytilde w 0) 0
      | 0, 1 => Ytilde 0 0
      | 1, 0 => deriv (fun w ↦ Ytilde w 1) 0
      | 1, 1 => Ytilde 0 1
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hA_det : A.det = 1 := by
    have hW := hWY 0 h0_ball
    rw [deriv_eq_vec_of_mem_ball hY.differentiableOn h0_ball, wronskianDet_def] at hW
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hW
    simp only [A, Matrix.det_fin_two, Matrix.of_apply]
    linear_combination hW
  let C : Matrix (Fin 2) (Fin 2) ℂ := Atilde * A⁻¹
  have hC_mul : ∀ z ∈ Metric.ball (0 : ℂ) 1, Ytilde z = C.mulVec (Y z) := by
    intro z hz
    let Y₀ : Fin 2 → ℂ := ![y₁ z, y₂ z]
    have hY_eq : Y z = A.mulVec Y₀ := by
      ext j
      fin_cases j
      · simpa [A, Y₀, y₁, y₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          holo_ode_unique_expansion hϕ (hY.eval 0).differentiableOn
            (hcomp_ode Y hY hWY hnormY 0) hz
      · simpa [A, Y₀, y₁, y₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          holo_ode_unique_expansion hϕ (hY.eval 1).differentiableOn
            (hcomp_ode Y hY hWY hnormY 1) hz
    have hYt_eq : Ytilde z = Atilde.mulVec Y₀ := by
      ext j
      fin_cases j
      · simpa [Atilde, Y₀, y₁, y₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          holo_ode_unique_expansion hϕ (hYtilde.eval 0).differentiableOn
            (hcomp_ode Ytilde hYtilde hWYtilde hnormYtilde 0) hz
      · simpa [Atilde, Y₀, y₁, y₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          holo_ode_unique_expansion hϕ (hYtilde.eval 1).differentiableOn
            (hcomp_ode Ytilde hYtilde hWYtilde hnormYtilde 1) hz
    have hdet_u : IsUnit A.det := by rw [hA_det]; exact isUnit_one
    rw [hYt_eq, hY_eq, Matrix.mulVec_mulVec]
    dsimp only [C]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet_u, Matrix.mul_one]
  have hC_closed : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Ytilde z = C.mulVec (Y z) := by
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
    exact Set.EqOn.of_subset_closure hC_mul hYtilde.continuousOn
      (isAInfty_matrix_mulVec hY).continuousOn Metric.ball_subset_closedBall hsub
  have hC_det : C.det = 1 := by
    have h1 := hWYtilde 0 h0_ball
    have hev : Ytilde =ᶠ[𝓝 (0 : ℂ)] fun w ↦ C.mulVec (Y w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_ball] with w hw; exact hC_mul w hw
    rw [hev.deriv_eq, hC_mul 0 h0_ball, deriv_matrix_mulVec hY.differentiableOn h0_ball,
      wronskianDet_mulVec, hWY 0 h0_ball, mul_one] at h1
    exact h1
  -- Show `Cᴴ * C = 1` by differentiating `|C · Y(z)|² = |Y(z)|²` at `z = 0`.
  have hC_unitary : C ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    let K : Matrix (Fin 2) (Fin 2) ℂ := Cᴴ * C - 1
    have hK_quad : ∀ z ∈ Metric.ball (0 : ℂ) 1, star (Y z) ⬝ᵥ K.mulVec (Y z) = 0 := by
      intro z hz
      have h1 := congrArg (fun r : ℝ ↦ (r : ℂ))
        (hnormY z (Metric.ball_subset_closedBall hz))
      have h2 := congrArg (fun r : ℝ ↦ (r : ℂ))
        (hnormYtilde z (Metric.ball_subset_closedBall hz))
      rw [hC_mul z hz] at h2
      have hnorm_eq : (vecNormSq (C.mulVec (Y z)) : ℂ) = (vecNormSq (Y z) : ℂ) := by
        simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at h1 h2
        linear_combination 2 * (h2 - h1)
      have hdotC : (vecNormSq (C.mulVec (Y z)) : ℂ) =
          star (Y z) ⬝ᵥ (Cᴴ * C).mulVec (Y z) := by
        rw [← hermInner_self]
        simp only [hermInner_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul]
        ring
      have hdot1 : (vecNormSq (Y z) : ℂ) =
          star (Y z) ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec (Y z) := by
        rw [← hermInner_self, Matrix.one_mulVec, hermInner_def]
        simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
        ring
      rw [hdotC, hdot1] at hnorm_eq
      dsimp only [K]
      rw [Matrix.sub_mulVec, dotProduct_sub, hnorm_eq, sub_self]
    let Q : ℂ → ℂ := fun z ↦ star (Y z) ⬝ᵥ K.mulVec (Y z)
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.isOpen_ball.mem_nhds h0_ball
    have hY_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ Y w i) 0 := fun i ↦
      ((hY.eval i).differentiableOn.differentiableAt hnhds).restrictScalars ℝ
    have hYd_d : ∀ i : Fin 2, DifferentiableAt ℝ (deriv (fun w ↦ Y w i)) 0 := fun i ↦
      (((hY.eval i).differentiableOn.deriv Metric.isOpen_ball).differentiableAt
        hnhds).restrictScalars ℝ
    have hQ_exp : Q = fun ζ ↦
        star (Y ζ 0) * (K.mulVec (Y ζ) 0) + star (Y ζ 1) * (K.mulVec (Y ζ) 1) := by
      ext ζ; simp [Q, dotProduct, Fin.sum_univ_two]
    have hdZQ : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        dZ Q w = star (Y w) ⬝ᵥ K.mulVec (deriv Y w) := by
      intro w hw
      have hnhw := Metric.isOpen_ball.mem_nhds hw
      have hY0w : DifferentiableAt ℝ (fun ζ ↦ Y ζ 0) w :=
        ((hY.eval 0).differentiableOn.differentiableAt hnhw).restrictScalars ℝ
      have hY1w : DifferentiableAt ℝ (fun ζ ↦ Y ζ 1) w :=
        ((hY.eval 1).differentiableOn.differentiableAt hnhw).restrictScalars ℝ
      have hdYw := deriv_eq_vec_of_mem_ball hY.differentiableOn hw
      have hKY_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun ζ ↦ K.mulVec (Y ζ) i) w := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact (hY0w.const_mul (K i 0)).fun_add (hY1w.const_mul (K i 1))
      have hdZ_KY : ∀ i : Fin 2,
          dZ (fun ζ ↦ K.mulVec (Y ζ) i) w = K.mulVec (deriv Y w) i := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdYw, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [dZ_add_of_mem_ball hw (hY0w.const_mul (K i 0)) (hY1w.const_mul (K i 1)),
          dZ_const_mul_of_mem_ball _ hw hY0w, dZ_const_mul_of_mem_ball _ hw hY1w,
          dZ_holo_eq_deriv (hY.eval 0).differentiableOn hw,
          dZ_holo_eq_deriv (hY.eval 1).differentiableOn hw]
      rw [hQ_exp,
        dZ_add_of_mem_ball hw ((differentiableAt_star hY0w).fun_mul (hKY_d 0))
          ((differentiableAt_star hY1w).fun_mul (hKY_d 1)),
        dZ_mul_ball hw (differentiableAt_star hY0w) (hKY_d 0),
        dZ_mul_ball hw (differentiableAt_star hY1w) (hKY_d 1),
        dZ_star_of_mem_ball hw hY0w, dZ_star_of_mem_ball hw hY1w,
        dZBar_holo_eq_zero (hY.eval 0).differentiableOn hw,
        dZBar_holo_eq_zero (hY.eval 1).differentiableOn hw,
        hdZ_KY 0, hdZ_KY 1]
      simp [dotProduct, Fin.sum_univ_two]
    have hevQ : Q =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hnhds] with w hw; exact hK_quad w hw
    have hdZQ0 : dZ Q 0 = 0 := by
      rw [dZ_congr_of_mem_ball h0_ball hevQ, dZ_def,
        fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball h0_ball)]
      simp
    have h01_bilin : star (Y 0) ⬝ᵥ K.mulVec (deriv Y 0) = 0 := by
      rw [← hdZQ 0 h0_ball, hdZQ0]
    have h10_bilin : star (deriv Y 0) ⬝ᵥ K.mulVec (Y 0) = 0 := by
      have hdZBarQ0 : dZBar Q 0 = 0 := by
        rw [dZBar_congr_of_mem_ball h0_ball hevQ, dZBar_def,
          fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball h0_ball)]
        simp
      have hdY0 := deriv_eq_vec_of_mem_ball hY.differentiableOn h0_ball
      have hKY_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun ζ ↦ K.mulVec (Y ζ) i) 0 := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact ((hY_d 0).const_mul (K i 0)).fun_add ((hY_d 1).const_mul (K i 1))
      have hdZBar_KY : ∀ i : Fin 2, dZBar (fun ζ ↦ K.mulVec (Y ζ) i) 0 = 0 := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [dZBar_add_of_mem_ball h0_ball ((hY_d 0).const_mul (K i 0)) ((hY_d 1).const_mul (K i 1)),
          dZBar_const_mul_of_mem_ball _ h0_ball (hY_d 0),
          dZBar_const_mul_of_mem_ball _ h0_ball (hY_d 1),
          dZBar_holo_eq_zero (hY.eval 0).differentiableOn h0_ball,
          dZBar_holo_eq_zero (hY.eval 1).differentiableOn h0_ball, mul_zero, mul_zero, add_zero]
      rw [hQ_exp,
        dZBar_add_of_mem_ball h0_ball ((differentiableAt_star (hY_d 0)).fun_mul (hKY_d 0))
          ((differentiableAt_star (hY_d 1)).fun_mul (hKY_d 1)),
        dZBar_mul_ball h0_ball (differentiableAt_star (hY_d 0)) (hKY_d 0),
        dZBar_mul_ball h0_ball (differentiableAt_star (hY_d 1)) (hKY_d 1),
        dZBar_star_of_mem_ball h0_ball (hY_d 0), dZBar_star_of_mem_ball h0_ball (hY_d 1),
        dZ_holo_eq_deriv (hY.eval 0).differentiableOn h0_ball,
        dZ_holo_eq_deriv (hY.eval 1).differentiableOn h0_ball,
        hdZBar_KY 0, hdZBar_KY 1] at hdZBarQ0
      simp only [hdY0, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination hdZBarQ0
    have h11_bilin : star (deriv Y 0) ⬝ᵥ K.mulVec (deriv Y 0) = 0 := by
      have hev_dZQ : dZ Q =ᶠ[𝓝 (0 : ℂ)] fun w ↦ star (Y w) ⬝ᵥ K.mulVec (deriv Y w) := by
        filter_upwards [hnhds] with w hw; exact hdZQ w hw
      have hdZBar_dZQ0 : dZBar (dZ Q) 0 = star (deriv Y 0) ⬝ᵥ K.mulVec (deriv Y 0) := by
        rw [dZBar_congr_of_mem_ball h0_ball hev_dZQ]
        have hdY0 := deriv_eq_vec_of_mem_ball hY.differentiableOn h0_ball
        have h_exp : (fun w ↦ star (Y w) ⬝ᵥ K.mulVec (deriv Y w)) = fun w ↦
            star (Y w 0) * (K.mulVec (deriv Y w) 0) +
              star (Y w 1) * (K.mulVec (deriv Y w) 1) := by
          ext w; simp [dotProduct, Fin.sum_univ_two]
        have heq_KdY (i : Fin 2) : (fun w ↦ K.mulVec (deriv Y w) i) =ᶠ[𝓝 (0 : ℂ)]
            fun w ↦ K i 0 * deriv (fun ζ ↦ Y ζ 0) w + K i 1 * deriv (fun ζ ↦ Y ζ 1) w := by
          filter_upwards [hnhds] with w hw
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            deriv_apply_eq_deriv_comp hY.differentiableOn hw]
        have hKdY_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ K.mulVec (deriv Y w) i) 0 :=
          fun i ↦ (((hYd_d 0).const_mul (K i 0)).fun_add
            ((hYd_d 1).const_mul (K i 1))).congr_of_eventuallyEq (heq_KdY i)
        have hdZBar_KdY : ∀ i : Fin 2, dZBar (fun w ↦ K.mulVec (deriv Y w) i) 0 = 0 := fun i ↦ by
          rw [dZBar_congr_of_mem_ball h0_ball (heq_KdY i),
            dZBar_add_of_mem_ball h0_ball ((hYd_d 0).const_mul (K i 0))
              ((hYd_d 1).const_mul (K i 1)),
            dZBar_const_mul_of_mem_ball _ h0_ball (hYd_d 0),
            dZBar_const_mul_of_mem_ball _ h0_ball (hYd_d 1),
            dZBar_holo_eq_zero ((hY.eval 0).differentiableOn.deriv Metric.isOpen_ball) h0_ball,
            dZBar_holo_eq_zero ((hY.eval 1).differentiableOn.deriv Metric.isOpen_ball) h0_ball,
            mul_zero, mul_zero, add_zero]
        rw [h_exp,
          dZBar_add_of_mem_ball h0_ball
            ((differentiableAt_star (hY_d 0)).fun_mul (hKdY_d 0))
            ((differentiableAt_star (hY_d 1)).fun_mul (hKdY_d 1)),
          dZBar_mul_ball h0_ball (differentiableAt_star (hY_d 0)) (hKdY_d 0),
          dZBar_mul_ball h0_ball (differentiableAt_star (hY_d 1)) (hKdY_d 1),
          dZBar_star_of_mem_ball h0_ball (hY_d 0), dZBar_star_of_mem_ball h0_ball (hY_d 1),
          dZ_holo_eq_deriv (hY.eval 0).differentiableOn h0_ball,
          dZ_holo_eq_deriv (hY.eval 1).differentiableOn h0_ball,
          hdZBar_KdY 0, hdZBar_KdY 1]
        simp only [hdY0, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
        ring
      have h0_eq : dZBar (dZ Q) 0 = 0 := by
        have hev0 : dZ Q =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hnhds] with w hw
          have hQw : Q =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hw] with ζ hζ; exact hK_quad ζ hζ
          rw [dZ_congr_of_mem_ball hw hQw, dZ_def,
            fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw)]
          simp
        rw [dZBar_congr_of_mem_ball h0_ball hev0, dZBar_def,
          fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball h0_ball)]
        simp
      rw [h0_eq] at hdZBar_dZQ0
      exact hdZBar_dZQ0.symm
    -- Basis matrix `A` has `A.det = 1` and columns `deriv Y 0`, `Y 0`, so `Aᴴ * K * A = 0 ⇒ K = 0`.
    have hA_col0 : (fun k ↦ A k 0) = deriv Y 0 := by
      ext k; rw [deriv_apply_eq_deriv_comp hY.differentiableOn h0_ball k]; fin_cases k <;> rfl
    have hA_col1 : (fun k ↦ A k 1) = Y 0 := by
      ext k; fin_cases k <;> rfl
    have hA_prod : Aᴴ * K * A = 0 := by
      ext i j
      rw [conjTranspose_mul_mul_apply, Matrix.zero_apply]
      fin_cases i <;> fin_cases j
      · change star (fun k ↦ A k 0) ⬝ᵥ K.mulVec (fun k ↦ A k 0) = 0
        rw [hA_col0]; exact h11_bilin
      · change star (fun k ↦ A k 0) ⬝ᵥ K.mulVec (fun k ↦ A k 1) = 0
        rw [hA_col0, hA_col1]; exact h10_bilin
      · change star (fun k ↦ A k 1) ⬝ᵥ K.mulVec (fun k ↦ A k 0) = 0
        rw [hA_col0, hA_col1]; exact h01_bilin
      · change star (fun k ↦ A k 1) ⬝ᵥ K.mulVec (fun k ↦ A k 1) = 0
        rw [hA_col1]; exact hK_quad 0 h0_ball
    have hA_u : IsUnit A.det := by rw [hA_det]; exact isUnit_one
    have hAH_u : IsUnit Aᴴ.det := by
      rw [Matrix.det_conjTranspose]; exact hA_u.map (starRingEnd ℂ)
    have hK_zero : K = 0 := by
      have h1 : Aᴴ * K = 0 := by
        calc Aᴴ * K = (Aᴴ * K * A) * A⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_u, Matrix.mul_one]
          _ = 0 := by rw [hA_prod, Matrix.zero_mul]
      calc K = Aᴴ⁻¹ * (Aᴴ * K) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Aᴴ hAH_u, Matrix.one_mul]
        _ = 0 := by rw [h1, Matrix.mul_zero]
    exact sub_eq_zero.mp hK_zero
  exact ⟨C, hC_unitary, hC_det, hC_closed⟩

/-! ### 2. Converse lift construction (Proposition 2.3) -/

/-- Positivity of $|Y(z)|^2 / 2$ on the closed unit disk for any Wronskian-normalized spinor
$Y \in A^\infty(\mathbb{D}; \mathbb{C}^2)$. -/
theorem half_vecNormSq_pos_of_normalized_lift {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < vecNormSq (Y z) / 2 :=
  half_pos (vecNormSq_pos_of_mem_closedBall hY hW hz)

/-- Converse lift construction: if $Y \in A^\infty(\mathbb{D}; \mathbb{C}^2)$ satisfies
$\det(Y', Y) = 1$ in $\mathbb{D}$ and $\partial_r |Y|^2 = \lambda |Y|^2 - 2$ on $\mathbb{S}^1$,
then $u(z) = -\log(|Y(z)|^2 / 2)$ is a smooth solution of the Liouville-Robin problem. -/
theorem isLiouvilleRobinSol_of_normalized_lift {lam : ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2) :
    IsLiouvilleRobinSol lam (fun z ↦ -Real.log (vecNormSq (Y z) / 2)) := by
  let p : ℂ → ℝ := fun z ↦ vecNormSq (Y z) / 2
  have hp_pos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < p z := fun z hz ↦
    half_vecNormSq_pos_of_normalized_lift hY hW hz
  have hp_cd : ContDiffOn ℝ ∞ p (Metric.closedBall (0 : ℂ) 1) :=
    (contDiffOn_vecNormSq_of_isAInfty hY).div_const 2
  let u : ℂ → ℝ := fun z ↦ -Real.log (p z)
  have hu_cd : ContDiffOn ℝ ∞ u (Metric.closedBall (0 : ℂ) 1) :=
    (hp_cd.log fun z hz ↦ (hp_pos z hz).ne').neg
  rw [isLiouvilleRobinSol_iff]
  refine ⟨hu_cd, ?_, ?_⟩
  · intro z hz
    have hnhds := Metric.isOpen_ball.mem_nhds hz
    have hcb_nhds := closedBall_mem_nhds_of_mem_ball hz
    let pC : ℂ → ℂ := fun w ↦ (p w : ℂ)
    have hpC_cd : ContDiffOn ℝ ∞ pC (Metric.closedBall (0 : ℂ) 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hp_cd
    have hY_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ Y w i) z := fun i ↦
      ((hY.eval i).differentiableOn.differentiableAt hnhds).restrictScalars ℝ
    have hYd_d : ∀ i : Fin 2, DifferentiableAt ℝ (deriv (fun w ↦ Y w i)) z := fun i ↦
      (((hY.eval i).differentiableOn.deriv Metric.isOpen_ball).differentiableAt
        hnhds).restrictScalars ℝ
    have hdZp : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        dZ pC w = (2 : ℂ)⁻¹ * hermInner (deriv Y w) (Y w) := by
      intro w hw
      have hnhw := Metric.isOpen_ball.mem_nhds hw
      have hY0w : DifferentiableAt ℝ (fun ζ ↦ Y ζ 0) w :=
        ((hY.eval 0).differentiableOn.differentiableAt hnhw).restrictScalars ℝ
      have hY1w : DifferentiableAt ℝ (fun ζ ↦ Y ζ 1) w :=
        ((hY.eval 1).differentiableOn.differentiableAt hnhw).restrictScalars ℝ
      have hdYw := deriv_eq_vec_of_mem_ball hY.differentiableOn hw
      have hp_exp : pC = fun ζ ↦ (2 : ℂ)⁻¹ *
          (Y ζ 0 * star (Y ζ 0) + Y ζ 1 * star (Y ζ 1)) := by
        ext ζ
        simp only [pC, p, vecNormSq_def, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
        ring
      rw [hp_exp,
        dZ_const_mul_of_mem_ball _ hw
          ((hY0w.fun_mul (differentiableAt_star hY0w)).fun_add
            (hY1w.fun_mul (differentiableAt_star hY1w))),
        dZ_add_of_mem_ball hw (hY0w.fun_mul (differentiableAt_star hY0w))
          (hY1w.fun_mul (differentiableAt_star hY1w)),
        dZ_mul_ball hw hY0w (differentiableAt_star hY0w),
        dZ_mul_ball hw hY1w (differentiableAt_star hY1w),
        dZ_holo_eq_deriv (hY.eval 0).differentiableOn hw,
        dZ_holo_eq_deriv (hY.eval 1).differentiableOn hw,
        dZ_star_of_mem_ball hw hY0w, dZ_star_of_mem_ball hw hY1w,
        dZBar_holo_eq_zero (hY.eval 0).differentiableOn hw,
        dZBar_holo_eq_zero (hY.eval 1).differentiableOn hw]
      simp [hdYw, hermInner_def]
    have hev_dp : dZ pC =ᶠ[𝓝 z] fun w ↦ (2 : ℂ)⁻¹ *
        (deriv (fun ζ ↦ Y ζ 0) w * star (Y w 0) + deriv (fun ζ ↦ Y ζ 1) w * star (Y w 1)) := by
      filter_upwards [hnhds] with w hw
      rw [hdZp w hw, deriv_eq_vec_of_mem_ball hY.differentiableOn hw]
      simp [hermInner_def]
    have hd2p : dZBar (dZ pC) z = (2 : ℂ)⁻¹ * (vecNormSq (deriv Y z) : ℂ) := by
      have hdYz := deriv_eq_vec_of_mem_ball hY.differentiableOn hz
      rw [dZBar_congr_of_mem_ball hz hev_dp,
        dZBar_const_mul_of_mem_ball _ hz
          (((hYd_d 0).fun_mul (differentiableAt_star (hY_d 0))).fun_add
            ((hYd_d 1).fun_mul (differentiableAt_star (hY_d 1)))),
        dZBar_add_of_mem_ball hz ((hYd_d 0).fun_mul (differentiableAt_star (hY_d 0)))
          ((hYd_d 1).fun_mul (differentiableAt_star (hY_d 1))),
        dZBar_mul_ball hz (hYd_d 0) (differentiableAt_star (hY_d 0)),
        dZBar_mul_ball hz (hYd_d 1) (differentiableAt_star (hY_d 1)),
        dZBar_holo_eq_zero ((hY.eval 0).differentiableOn.deriv Metric.isOpen_ball) hz,
        dZBar_holo_eq_zero ((hY.eval 1).differentiableOn.deriv Metric.isOpen_ball) hz,
        dZBar_star_of_mem_ball hz (hY_d 0), dZBar_star_of_mem_ball hz (hY_d 1),
        dZ_holo_eq_deriv (hY.eval 0).differentiableOn hz,
        dZ_holo_eq_deriv (hY.eval 1).differentiableOn hz]
      simp only [hdYz, vecNormSq_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj',
        Complex.star_def]
      ring
    have hp_real : (fun w ↦ star (pC w)) = pC := funext fun w ↦ Complex.conj_ofReal (p w)
    have hp_d : DifferentiableAt ℝ pC z := (hpC_cd.contDiffAt hcb_nhds).differentiableAt (by simp)
    have hdZBarp : dZBar pC z = (2 : ℂ)⁻¹ * star (hermInner (deriv Y z) (Y z)) := by
      calc dZBar pC z = dZBar (fun w ↦ star (pC w)) z := by rw [hp_real]
        _ = star (dZ pC z) := dZBar_star_of_mem_ball hz hp_d
        _ = (2 : ℂ)⁻¹ * star (hermInner (deriv Y z) (Y z)) := by
          rw [hdZp z hz, star_mul, Complex.star_def, map_inv₀, map_ofNat]
          ring
    have hgram_p : pC z * dZBar (dZ pC) z - dZ pC z * dZBar pC z = 1 / 4 := by
      rw [hdZp z hz, hdZBarp, hd2p]
      have hgram := congrArg (fun r : ℝ ↦ (r : ℂ)) (gram_identity (deriv Y z) (Y z))
      rw [hW z hz, norm_one, one_pow] at hgram
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
        ← Complex.mul_conj'] at hgram
      simp only [pC, p, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.star_def]
      linear_combination (1 / 4 : ℂ) * hgram
    -- Compute `Δ u` via `Δ(-log p) = -(p Δ p - ‖∇ p‖²) / p²`.
    have hp2 : ContDiffAt ℝ 2 p z := (hp_cd.contDiffAt hcb_nhds).of_le (by simp)
    have hp_pos_z : 0 < p z := hp_pos z (Metric.ball_subset_closedBall hz)
    have hlog_lap : Laplacian.laplacian (fun w ↦ Real.log (p w)) z =
        (p z * Laplacian.laplacian p z - ‖∇ p z‖ ^ 2) / p z ^ 2 := by
      have hF : ContDiffAt ℝ 2 Real.log (p z) := Real.contDiffAt_log.mpr hp_pos_z.ne'
      have hd1 : ∀ᶠ t in 𝓝 (p z), deriv Real.log t = t⁻¹ := by
        filter_upwards [Ioi_mem_nhds hp_pos_z] with t ht
        exact (Real.hasDerivAt_log ht.ne').deriv
      have hd2 : deriv (deriv Real.log) (p z) = -(p z ^ 2)⁻¹ := by
        rw [Filter.EventuallyEq.deriv_eq hd1, (hasDerivAt_inv hp_pos_z.ne').deriv]
      change Laplacian.laplacian (Real.log ∘ p) z = _
      rw [hF.laplacian_comp hp2, hd1.self_of_nhds, hd2]
      have hp_ne : p z ≠ 0 := hp_pos_z.ne'
      field_simp [hp_ne]; ring
    -- Bridge `dZ pC`, `dZBar (dZ pC)` to `∇ p` and `Δ p`.
    have hlap_p_bridge :
        ((p z * Laplacian.laplacian p z - ‖∇ p z‖ ^ 2 : ℝ) : ℂ) =
          4 * (pC z * dZBar (dZ pC) z - dZ pC z * dZBar pC z) := by
      have hdpC_fd (v : ℂ) : fderiv ℝ pC z v = (fderiv ℝ p z v : ℂ) := by
        have hc :=
          (Complex.ofRealCLM.hasFDerivAt.comp z (hp2.differentiableAt (by simp)).hasFDerivAt).fderiv
        exact congrFun (congrArg DFunLike.coe hc) v
      have hgrad_sq : (‖∇ p z‖ ^ 2 : ℂ) = 4 * (dZ pC z * dZBar pC z) := by
        have h1 : fderiv ℝ p z 1 = ⟪∇ p z, (1 : ℂ)⟫_ℝ := inner_gradient_left.symm
        have hI : fderiv ℝ p z Complex.I = ⟪∇ p z, Complex.I⟫_ℝ := inner_gradient_left.symm
        have hnorm_onb : ‖∇ p z‖ ^ 2 = ⟪∇ p z, (1 : ℂ)⟫_ℝ ^ 2 + ⟪∇ p z, Complex.I⟫_ℝ ^ 2 := by
          have h := Complex.orthonormalBasisOneI.sum_sq_norm_inner_left (∇ p z)
          simp only [Fin.sum_univ_two, Fin.isValue, Complex.coe_orthonormalBasisOneI,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Real.norm_eq_abs, sq_abs] at h
          exact h.symm
        rw [dZ_def, dZBar_def, fderivWithin_of_mem_nhds hcb_nhds,
          hdpC_fd 1, hdpC_fd Complex.I, h1, hI, ← Complex.ofReal_pow, hnorm_onb]
        push_cast
        linear_combination (⟪∇ p z, Complex.I⟫_ℝ : ℂ) ^ 2 * Complex.I_sq
      have hlap_eq : (Laplacian.laplacian p z : ℂ) = 4 * dZBar (dZ pC) z := by
        have hlapC : Laplacian.laplacian pC z = (Laplacian.laplacian p z : ℂ) :=
          hp2.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
        have hpC2 : ContDiffAt ℝ 2 pC z := (hpC_cd.contDiffAt hcb_nhds).of_le (by simp)
        have hdfC : DifferentiableAt ℝ (fderiv ℝ pC) z :=
          (hpC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hsymmC := hpC2.isSymmSndFDerivAt (by simp)
        have hHC (v : ℂ) :
            fderiv ℝ (fun w ↦ fderiv ℝ pC w v) z v = fderiv ℝ (fderiv ℝ pC) z v v := by
          rw [fderiv_clm_apply hdfC (differentiableAt_const v)]; simp
        have hev1 : dZ pC =ᶠ[𝓝 z]
            fun w ↦ (2 : ℂ)⁻¹ * fderiv ℝ pC w 1 +
              (-(2 : ℂ)⁻¹ * Complex.I) * fderiv ℝ pC w Complex.I := by
          filter_upwards [hnhds] with w hw
          rw [dZ_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw)]; ring
        have hlin (a b v : ℂ) :
            fderiv ℝ (fun w ↦ a * fderiv ℝ pC w 1 + b * fderiv ℝ pC w Complex.I) z v =
              a * fderiv ℝ (fderiv ℝ pC) z v 1 + b * fderiv ℝ (fderiv ℝ pC) z v Complex.I := by
          have hd (w : ℂ) : DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ pC ζ w) z :=
            hdfC.clm_apply (differentiableAt_const w)
          have hv (w : ℂ) :
              fderiv ℝ (fun ζ ↦ fderiv ℝ pC ζ w) z v = fderiv ℝ (fderiv ℝ pC) z v w := by
            rw [fderiv_clm_apply hdfC (differentiableAt_const w)]; simp
          rw [fderiv_fun_add ((hd 1).const_mul a) ((hd Complex.I).const_mul b),
            add_apply, fderiv_const_mul (hd 1), fderiv_const_mul (hd Complex.I),
            smul_apply, smul_apply, hv 1, hv Complex.I, smul_eq_mul, smul_eq_mul]
        rw [← hlapC, dZBar_congr_of_mem_ball hz hev1, dZBar_def, fderivWithin_of_mem_nhds hcb_nhds,
          hlin _ _ 1, hlin _ _ Complex.I,
          TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdfC,
          hHC 1, hHC Complex.I, hsymmC 1 Complex.I]
        linear_combination Complex.I_sq * fderiv ℝ (fderiv ℝ pC) z Complex.I Complex.I
      push_cast
      rw [hlap_eq, hgrad_sq]
      dsimp only [pC]
      ring
    have hnum_real : p z * Laplacian.laplacian p z - ‖∇ p z‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [hlap_p_bridge, hgram_p]
      norm_num
    have hlap_u : Laplacian.laplacian u z = -Laplacian.laplacian (fun w ↦ Real.log (p w)) z := by
      change Laplacian.laplacian (-fun w ↦ Real.log (p w)) z = _
      rw [InnerProductSpace.laplacian_neg, Pi.neg_apply]
    have hexp2 : Real.exp (2 * u z) = (p z ^ 2)⁻¹ := by
      dsimp only [u]
      rw [mul_neg, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hp_pos_z, Real.rpow_two]
    rw [hlap_u, neg_neg, hlog_lap, hnum_real, one_div, hexp2]
  · intro z hz
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz
    have hp_pos_z : 0 < p z := hp_pos z hz_cb
    have huniq : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) := by
      refine uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ?_
      rw [interior_closedBall (0 : ℂ) one_ne_zero]
      exact Metric.nonempty_ball.mpr zero_lt_one
    have hfd_log : HasFDerivWithinAt (fun w ↦ Real.log (p w))
        ((p z)⁻¹ • fderivWithin ℝ p (Metric.closedBall (0 : ℂ) 1) z)
        (Metric.closedBall (0 : ℂ) 1) z :=
      (hp_cd.differentiableOn (by simp) z hz_cb).hasFDerivWithinAt.log hp_pos_z.ne'
    have hfd_u : HasFDerivWithinAt u
        (-((p z)⁻¹ • fderivWithin ℝ p (Metric.closedBall (0 : ℂ) 1) z))
        (Metric.closedBall (0 : ℂ) 1) z :=
      hfd_log.neg
    have hrad_u : radialDeriv u z = -(radialDeriv p z / p z) := by
      rw [radialDeriv_def, hfd_u.fderivWithin (huniq z hz_cb), neg_apply, smul_apply,
        smul_eq_mul, inv_mul_eq_div, ← radialDeriv_def]
    have hrad_p : radialDeriv p z = lam * p z - 1 := by
      have hfd_p : HasFDerivWithinAt p
          ((2 : ℝ)⁻¹ • fderivWithin ℝ (fun w ↦ vecNormSq (Y w)) (Metric.closedBall (0 : ℂ) 1) z)
          (Metric.closedBall (0 : ℂ) 1) z := by
        have h1 := ((contDiffOn_vecNormSq_of_isAInfty hY).differentiableOn (by simp) z hz_cb
          ).hasFDerivWithinAt.const_mul (2 : ℝ)⁻¹
        simpa only [p, div_eq_inv_mul] using h1
      rw [radialDeriv_def, hfd_p.fderivWithin (huniq z hz_cb), smul_apply, smul_eq_mul,
        ← radialDeriv_def, hbdry z hz]
      dsimp only [p]; ring
    have hexp_u : Real.exp (u z) = (p z)⁻¹ := by
      dsimp only [u]; rw [Real.exp_neg, Real.exp_log hp_pos_z]
    rw [hrad_u, hrad_p, hexp_u]
    have hp_ne : p z ≠ 0 := hp_pos_z.ne'
    field_simp [hp_ne]; ring

/-! ### 3. Projective developing map and Schwarzian derivative (Remark 2.4) -/

/-- Projective developing map `f(z) = y₁(z) / y₂(z)` associated with a spinor `Y = (y₁, y₂)`. -/
def developingMap (Y : ℂ → Fin 2 → ℂ) (z : ℂ) : ℂ :=
  Y z 0 / Y z 1

/-- Definitional unfolding of `developingMap`. -/
theorem developingMap_def (Y : ℂ → Fin 2 → ℂ) (z : ℂ) :
    developingMap Y z = Y z 0 / Y z 1 := by
  rfl

/-- Classical Schwarzian derivative `S(f) = f''' / f' - (3/2) (f'' / f')²`. -/
def schwarzianDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  iteratedDeriv 3 f z / deriv f z - (3 / 2 : ℂ) * (iteratedDeriv 2 f z / deriv f z) ^ 2

/-- Definitional unfolding of `schwarzianDeriv`. -/
theorem schwarzianDeriv_def (f : ℂ → ℂ) (z : ℂ) :
    schwarzianDeriv f z =
      iteratedDeriv 3 f z / deriv f z - (3 / 2 : ℂ) * (iteratedDeriv 2 f z / deriv f z) ^ 2 := by
  rfl

/-- Complex derivative of the developing map `f = y₁ / y₂`: whenever `det(Y', Y) = 1` and
`y₂(z) ≠ 0`, `f'(z) = 1 / y₂(z)²`. -/
theorem deriv_developingMap_eq {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hy₂ : Y z 1 ≠ 0) :
    deriv (developingMap Y) z = (Y z 1 ^ 2)⁻¹ := by
  have hnhds := Metric.isOpen_ball.mem_nhds hz
  have hd0 : DifferentiableAt ℂ (fun w ↦ Y w 0) z :=
    (hY.eval 0).differentiableOn.differentiableAt hnhds
  have hd1 : DifferentiableAt ℂ (fun w ↦ Y w 1) z :=
    (hY.eval 1).differentiableOn.differentiableAt hnhds
  have hd : HasDerivAt (developingMap Y)
      ((deriv (fun w ↦ Y w 0) z * Y z 1 - Y z 0 * deriv (fun w ↦ Y w 1) z) / Y z 1 ^ 2) z :=
    hd0.hasDerivAt.div hd1.hasDerivAt hy₂
  have hW_z := hW z hz
  rw [wronskianDet_def, deriv_apply_eq_deriv_comp hY.differentiableOn hz 0,
    deriv_apply_eq_deriv_comp hY.differentiableOn hz 1] at hW_z
  rw [hd.deriv, mul_comm (Y z 0), hW_z, one_div]

/-- Liouville conformal factor formula `e^u = 2 |f'| / (1 + |f|²)` in terms of the developing map
`f = y₁ / y₂` wherever `y₂(z) ≠ 0`. -/
theorem exp_u_eq_developingMap {u : ℂ → ℝ} {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hnorm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, vecNormSq (Y z) / 2 = Real.exp (-u z))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hy₂ : Y z 1 ≠ 0) :
    Real.exp (u z) = 2 * ‖deriv (developingMap Y) z‖ / (1 + ‖developingMap Y z‖ ^ 2) := by
  have h1 := hnorm z (Metric.ball_subset_closedBall hz)
  have hexp_u : Real.exp (u z) = 2 / vecNormSq (Y z) := by
    have hneg : Real.exp (u z) = (Real.exp (-u z))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hneg, ← h1, inv_div]
  rw [hexp_u, deriv_developingMap_eq hY hW hz hy₂, developingMap_def, norm_inv, norm_pow, norm_div,
    div_pow, vecNormSq_def]
  have hy2_ne : ‖Y z 1‖ ≠ 0 := (norm_pos_iff.mpr hy₂).ne'
  field_simp [hy2_ne]
  ring

/-- Schwarzian derivative identity `S(f) = -2 q` relating the developing map `f = y₁ / y₂` of a
normalized lift `Y` to its projective coefficient `q = det(Y', Y'')`. -/
theorem schwarzianDeriv_developingMap_eq {Y : ℂ → Fin 2 → ℂ} (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hy₂ : Y z 1 ≠ 0) :
    schwarzianDeriv (developingMap Y) z =
      -2 * wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z) := by
  let q : ℂ → ℂ := fun w ↦
    wronskianDet (holoDerivWithin Y w) (holoDerivWithin (holoDerivWithin Y) w)
  have hy2_ana : AnalyticOnNhd ℂ (fun w ↦ Y w 1) (Metric.ball (0 : ℂ) 1) :=
    (hY.eval 1).differentiableOn.analyticOnNhd Metric.isOpen_ball
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | Y w 1 ≠ 0}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hcont : ContinuousAt (fun ζ ↦ Y ζ 1) w :=
      ((hY.eval 1).differentiableOn.differentiableAt
        (Metric.isOpen_ball.mem_nhds hw.1)).continuousAt
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw.1)
      (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hw.2))
  have hz_U : z ∈ U := ⟨hz, hy₂⟩
  have hU_nhds : U ∈ 𝓝 z := hU_open.mem_nhds hz_U
  have hy2_d2 : ∀ w ∈ U, iteratedDeriv 2 (fun ζ ↦ Y ζ 1) w = q w * Y w 1 := by
    intro w hw
    have hc1 := congrFun (holoDerivWithin_two_eq_wronskianDet_smul hY hW
      (Metric.ball_subset_closedBall hw.1)) 1
    rw [holoDerivWithin_two_apply_eq_iteratedDeriv hY hw.1 1] at hc1
    simpa [q] using hc1
  -- Compute `f''` and `f'''` on `U` from `f' = (y₂²)⁻¹` and `y₂'' = q y₂`.
  have hf''_eq : ∀ w ∈ U, iteratedDeriv 2 (developingMap Y) w =
      -2 * deriv (fun ζ ↦ Y ζ 1) w / Y w 1 ^ 3 := by
    intro w hw
    have hnhw := hU_open.mem_nhds hw
    have hd1 : DifferentiableAt ℂ (fun ζ ↦ Y ζ 1) w := (hy2_ana w hw.1).differentiableAt
    have hd : HasDerivAt (fun ζ ↦ (Y ζ 1 ^ 2)⁻¹)
        (-(2 * Y w 1 ^ 1 * deriv (fun ζ ↦ Y ζ 1) w) / (Y w 1 ^ 2) ^ 2) w :=
      (hd1.hasDerivAt.pow 2).inv (pow_ne_zero 2 hw.2)
    have hev_w : deriv (developingMap Y) =ᶠ[𝓝 w] fun ζ ↦ (Y ζ 1 ^ 2)⁻¹ := by
      filter_upwards [hnhw] with ζ hζ; exact deriv_developingMap_eq hY hW hζ.1 hζ.2
    rw [iteratedDeriv_two, hev_w.deriv_eq, hd.deriv]
    have hy2_ne : Y w 1 ≠ 0 := hw.2
    field_simp [hy2_ne]
  have hev_f'' : iteratedDeriv 2 (developingMap Y) =ᶠ[𝓝 z]
      fun w ↦ -2 * deriv (fun ζ ↦ Y ζ 1) w / Y w 1 ^ 3 := by
    filter_upwards [hU_nhds] with w hw; exact hf''_eq w hw
  have hf'''_z : iteratedDeriv 3 (developingMap Y) z =
      -2 * q z / Y z 1 ^ 2 + 6 * deriv (fun ζ ↦ Y ζ 1) z ^ 2 / Y z 1 ^ 4 := by
    have hd1 : DifferentiableAt ℂ (fun ζ ↦ Y ζ 1) z := (hy2_ana z hz).differentiableAt
    have hd2 : DifferentiableAt ℂ (deriv (fun ζ ↦ Y ζ 1)) z :=
      (hy2_ana.deriv z hz).differentiableAt
    have hnum : HasDerivAt (fun ζ ↦ -2 * deriv (fun ζ ↦ Y ζ 1) ζ)
        (-2 * iteratedDeriv 2 (fun ζ ↦ Y ζ 1) z) z := by
      have h := hd2.hasDerivAt.const_mul (-2 : ℂ)
      rwa [← iteratedDeriv_two] at h
    have hden : HasDerivAt (fun ζ ↦ Y ζ 1 ^ 3) (3 * Y z 1 ^ 2 * deriv (fun ζ ↦ Y ζ 1) z) z := by
      simpa using hd1.hasDerivAt.fun_pow 3
    have hquot := hnum.fun_div hden (pow_ne_zero 3 hy₂)
    rw [iteratedDeriv_succ, hev_f''.deriv_eq, hquot.deriv, hy2_d2 z hz_U]
    field_simp [hy₂]; ring
  rw [schwarzianDeriv_def, deriv_developingMap_eq hY hW hz hy₂, hf''_eq z hz_U, hf'''_z]
  change (-2 * q z / Y z 1 ^ 2 + 6 * deriv (fun ζ ↦ Y ζ 1) z ^ 2 / Y z 1 ^ 4) / (Y z 1 ^ 2)⁻¹ -
      (3 / 2 : ℂ) * ((-2 * deriv (fun ζ ↦ Y ζ 1) z / Y z 1 ^ 3) / (Y z 1 ^ 2)⁻¹) ^ 2 = -2 * q z
  field_simp [hy₂]; ring

end Papers.arxiv_2609_12847

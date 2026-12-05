module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06723.ActionBundle

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Matrix.Rpow

/-!
# Canonical Action Controller, Equivariance, Reference Congruence, and Certificates

This module formalizes the canonical controller section
$s_A(B) = \arg\min_{P \in \mathcal{P}_A(B)} d_{\mathrm{AI}}(I_d, P)$ and squared cost
$\mathfrak{C}_A(B)^2$ from Section 5 (,
–) and Appendix B of
`arXiv:2607.06723` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_06723.canonicalController`,
  `Papers.arxiv_2607_06723.canonicalCost`,
  `Papers.arxiv_2607_06723.actionHiddenMinimizer`,
  `Papers.arxiv_2607_06723.canonicalController_eq_actionBundleMap`: unique canonical
  determinant-one nearest-to-identity completion $s_A(B)$ and its bundle realization via
  $\Sigma_\star(B)$.
* `Papers.arxiv_2607_06723.detOneHalfDistSqEnergy`,
  `Papers.arxiv_2607_06723.detOneAction_convexFiberRegularity`,
  `Papers.arxiv_2607_06723.canonicalLift_detOneAction_eq_canonicalController`: specialization of
  `ConvexFiberRegularity` and `canonicalLift` (`06_spd_action_bundle.tex:105-115`).
* `Papers.arxiv_2607_06723.canonicalController_mul_right`,
  `Papers.arxiv_2607_06723.canonicalController_orthogonal_left`: action-basis $\mathrm{GL}_m$
  and orthogonal $O(d)$ equivariance.
* `Papers.arxiv_2607_06723.canonicalRefController`,
  `Papers.arxiv_2607_06723.canonicalRefController_eq_congr_sqrt`: non-identity reference
  controller congruence reduction (`06_spd_action_bundle.tex:87-93`).
* `Papers.arxiv_2607_06723.actionFiberObj`,
  `Papers.arxiv_2607_06723.actionResidual`,
  `Papers.arxiv_2607_06723.actionWhitenedResidual`,
  `Papers.arxiv_2607_06723.actionWhitenedResidual_eq_zero_iff_bundle`,
  `Papers.arxiv_2607_06723.dist_bundle_canonicalController_le`,
  `Papers.arxiv_2607_06723.actionFiberObj_sub_min_bounds`: residual normal equation and sharp
  a posteriori controller-distance and objective-gap certificates.

## Source correspondence

* `sections/06_spd_action_bundle.tex` &
  `appendix/b_action_bundle.tex`:
  , ,
  , ,
  , .
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open scoped ContDiff MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open Matrix.PosDefMatrix (frobNorm frobNormSq)

/-! ### Private matrix-determinant, convexity, and congruence helpers -/

section Helpers

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

private lemma isHermitian_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma hasDerivAt_half_mul_sq (c s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (c / 2) * u ^ 2) (c * s) s := by
  convert (hasDerivAt_pow 2 s).const_mul (c / 2) using 1
  norm_num
  ring

private lemma strongConvexOn_Icc_of_deriv2_ge {f : ℝ → ℝ} {a b μ : ℝ}
    (hf : ContDiff ℝ 2 f) (h2 : ∀ t ∈ Icc a b, μ ≤ deriv (deriv f) t) :
    StrongConvexOn (Icc a b) μ f := by
  let g : ℝ → ℝ := fun s ↦ f s - (μ / 2) * s ^ 2
  have hg : ContDiff ℝ 2 g := hf.sub ((contDiff_id.pow 2).const_smul (μ / 2))
  have hg1 : deriv g = fun r ↦ deriv f r - μ * r := funext fun r ↦
    (((hf.differentiable two_ne_zero) r).hasDerivAt.sub (hasDerivAt_half_mul_sq μ r)).deriv
  have hg_conv : ConvexOn ℝ (Icc a b) g := convexOn_of_deriv2_nonneg (convex_Icc a b)
    hg.continuous.continuousOn (hg.differentiable two_ne_zero).differentiableOn
    hg.differentiable_deriv_two.differentiableOn fun s hs ↦ by
      have hmul : HasDerivAt (fun u : ℝ ↦ μ * u) μ s := by
        simpa using (hasDerivAt_id s).const_mul μ
      have hg2 : deriv^[2] g s = deriv (deriv f) s - μ := by
        change deriv (deriv g) s = deriv (deriv f) s - μ
        rw [hg1]
        exact ((hf.differentiable_deriv_two s).hasDerivAt.sub hmul).deriv
      rw [hg2]
      linarith [h2 s (interior_subset hs)]
  refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hc := hg_conv.2 hx hy hu hv huv
  simp only [g, smul_eq_mul] at hc
  dsimp only
  have hsq : u * ((μ / 2) * x ^ 2) + v * ((μ / 2) * y ^ 2) -
      (μ / 2) * (u * x + v * y) ^ 2 = (μ / 2) * u * v * (x - y) ^ 2 := by
    calc u * ((μ / 2) * x ^ 2) + v * ((μ / 2) * y ^ 2) - (μ / 2) * (u * x + v * y) ^ 2
        = (u + v) * (u * ((μ / 2) * x ^ 2) + v * ((μ / 2) * y ^ 2)) -
            (μ / 2) * (u * x + v * y) ^ 2 := by rw [huv, one_mul]
      _ = (μ / 2) * u * v * (x - y) ^ 2 := by ring
  rw [Real.norm_eq_abs, sq_abs]
  simp only [smul_eq_mul]
  linarith only [hc, hsq]

private lemma orthogonal_mul_transpose {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : Rᵀ * R = 1) : R * Rᵀ = 1 :=
  mul_eq_one_comm.mp hR

end Helpers

/-- The symmetric square root of a `DetOneSPD d` matrix has unit determinant modulus. -/
theorem detOneSPD_sqrt_abs_det {d : ℕ} (P : DetOneSPD d) :
    |(P.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
  rw [PosDefMatrix.coe_sqrt, P.toPosDef.prop.posSemidef.det_rpow]
  simp [P.det_eq_one]

/-- The symmetric inverse square root of a `DetOneSPD d` matrix has unit determinant modulus. -/
theorem detOneSPD_invSqrt_abs_det {d : ℕ} (P : DetOneSPD d) :
    |(P.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
  rw [PosDefMatrix.coe_invSqrt, P.toPosDef.prop.posSemidef.det_rpow]
  simp [P.det_eq_one]

/-- The transpose of an orthogonal matrix $R \in O(d)$ has unit determinant modulus. -/
theorem orthogonal_transpose_abs_det {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : Rᵀ * R = 1) : |Rᵀ.det| = 1 := by
  have hsq : Rᵀ.det ^ 2 = 1 := by
    calc Rᵀ.det ^ 2 = Rᵀ.det * R.det := by rw [Matrix.det_transpose, sq]
      _ = (Rᵀ * R).det := (Matrix.det_mul Rᵀ R).symm
      _ = 1 := by rw [hR, Matrix.det_one]
  simpa [sq_eq_one_iff, abs_eq zero_le_one] using hsq

/-! ### 1. Canonical controller section `s_A(B)` and hidden minimizer `Sigma_star` -/

section CanonicalController

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Every admissible fiber $\mathcal{P}_A(B)$ over $B \in \mathcal{B}_A$ is nonempty when
$m < d$. -/
theorem actionFiber_nonempty_of_actionBase (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) :
    (ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)).Nonempty := by
  obtain ⟨F⟩ := exists_actionFrame hA (Nat.add_sub_of_le hlt.le) (Nat.sub_pos_of_lt hlt)
  exact actionFiber_nonempty F B

/-- The canonical action controller $s_A(B) = \arg\min_{P \in \mathcal{P}_A(B)}
d_{\mathrm{AI}}(I_d, P)$. -/
def canonicalController (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) : DetOneSPD d :=
  Metric.catZeroProj (actionFiber_nonempty_of_actionBase hA hlt B)
    (actionFiber_isComplete A (B : Matrix (Fin d) (Fin m) ℝ))
    (actionFiber_isGeodesicallyConvex hA) 1

/-- Definitional equality for `canonicalController`. -/
theorem canonicalController_def (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) :
    canonicalController hA hlt B =
      Metric.catZeroProj (actionFiber_nonempty_of_actionBase hA hlt B)
        (actionFiber_isComplete A (B : Matrix (Fin d) (Fin m) ℝ))
        (actionFiber_isGeodesicallyConvex hA) 1 := by
  rfl

/-- `canonicalController hA hlt B` lies in the action fiber $\mathcal{P}_A(B)$. -/
theorem canonicalController_mem_fiber (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) :
    canonicalController hA hlt B ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) :=
  Metric.catZeroProj_mem _ _ _ _

/-- Applying the action map to the canonical controller recovers $B$. -/
theorem actionMap_canonicalController (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) :
    actionMap A (canonicalController hA hlt B) = (B : Matrix (Fin d) (Fin m) ℝ) :=
  mem_actionFiber_iff.mp (canonicalController_mem_fiber hA hlt B)

/-- Matrix form $s_A(B) A = B$. -/
@[simp]
theorem canonicalController_mul_A (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) :
    ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) * A =
      (B : Matrix (Fin d) (Fin m) ℝ) := by
  rw [← actionMap_apply, actionMap_canonicalController]

/-- Optimality of `canonicalController hA hlt B` over the fiber $\mathcal{P}_A(B)$. -/
theorem dist_one_canonicalController_le (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) {P : DetOneSPD d}
    (hP : P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)) :
    dist (1 : DetOneSPD d) (canonicalController hA hlt B) ≤ dist (1 : DetOneSPD d) P :=
  Metric.dist_catZeroProj_le _ _ _ 1 hP

/-- Uniqueness characterization of `canonicalController hA hlt B`. -/
theorem eq_canonicalController_of_dist_le (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) {P : DetOneSPD d}
    (hP : P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ))
    (hmin : ∀ Q ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ),
      dist (1 : DetOneSPD d) P ≤ dist (1 : DetOneSPD d) Q) :
    P = canonicalController hA hlt B :=
  Metric.eq_catZeroProj_of_dist_le _ _ _ hP hmin

/-- The canonical AIRM cost $\mathfrak{C}_A(B) = d_{\mathrm{AI}}(I_d, s_A(B))$. -/
def canonicalCost (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A) : ℝ :=
  dist (1 : DetOneSPD d) (canonicalController hA hlt B)

/-- Definitional equality for `canonicalCost`. -/
theorem canonicalCost_def (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A) :
    canonicalCost hA hlt B = dist (1 : DetOneSPD d) (canonicalController hA hlt B) := by
  rfl

/-- Nonnegativity of `canonicalCost`. -/
theorem canonicalCost_nonneg (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A) :
    0 ≤ canonicalCost hA hlt B :=
  dist_nonneg

/-- Expression $\mathfrak{C}_A(B) = \|\log s_A(B)\|_F$ (`06_spd_action_bundle.tex:8`). -/
theorem canonicalCost_eq_frobNorm_log (hA : Function.Injective A.mulVec) (hlt : m < d)
    (B : ActionBase A) :
    canonicalCost hA hlt B =
      frobNorm (cfc Real.log ((canonicalController hA hlt B : PosDefMatrix (Fin d)) :
        Matrix (Fin d) (Fin d) ℝ)) := by
  rw [canonicalCost_def, dist_comm, DetOneSPD.dist_def, DetOneSPD.coe_one,
    PosDefMatrix.dist_one_right_eq_frobNorm]

/-- The canonical hidden-coordinate minimizer $\Sigma_\star(B) \in \mathscr{P}_n$ relative to
an orthonormal frame `F`. -/
def actionHiddenMinimizer (F : ActionFrame (n := n) A) (B : ActionBase A) : DetOneSPD n :=
  blockFiberMinimizer (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B)

/-- Definitional equality for `actionHiddenMinimizer`. -/
theorem actionHiddenMinimizer_def (F : ActionFrame (n := n) A) (B : ActionBase A) :
    actionHiddenMinimizer F B =
      blockFiberMinimizer (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B) := by
  rfl

/-- The bundle map at $\Sigma_\star(B)$ realizes the frame-independent canonical controller:
$\Phi_A(B, \Sigma_\star(B)) = s_A(B)$. -/
theorem canonicalController_eq_actionBundleMap (F : ActionFrame (n := n) A) (B : ActionBase A) :
    canonicalController F.mulVec_injective F.dim_lt B =
      actionBundleMap F B (actionHiddenMinimizer F B) := by
  refine (eq_canonicalController_of_dist_le F.mulVec_injective F.dim_lt B ?_ ?_).symm
  · exact mem_actionFiber_iff.mpr (actionMap_actionBundleMap F B _)
  · intro Q hQ
    obtain ⟨S, rfl⟩ := (actionFiber_mem_iff_exists F B Q).mp hQ
    have hobj : blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B)
          (actionHiddenMinimizer F B) ≤
        blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B) S :=
      blockFiberObj_minimizer_le _ _ _ _ S
    rw [← actionBundle_half_dist_sq_eq_blockFiberObj F B,
      ← actionBundle_half_dist_sq_eq_blockFiberObj F B] at hobj
    nlinarith [dist_nonneg (x := (1 : DetOneSPD d))
        (y := actionBundleMap F B (actionHiddenMinimizer F B)),
      dist_nonneg (x := (1 : DetOneSPD d)) (y := actionBundleMap F B S)]

/-- Bundle inverse coordinates of the canonical controller equal
`(B, actionHiddenMinimizer F B)`. -/
theorem actionBundleInv_canonicalController (F : ActionFrame (n := n) A) (B : ActionBase A) :
    actionBundleInv F (canonicalController F.mulVec_injective F.dim_lt B) =
      (B, actionHiddenMinimizer F B) := by
  rw [canonicalController_eq_actionBundleMap F B]
  simpa [actionBundleEquiv_apply, actionBundleEquiv_symm_apply] using
    (actionBundleEquiv F).left_inv (B, actionHiddenMinimizer F B)

/-- Cost formula $\frac{1}{2}\mathfrak{C}_A(B)^2 = f_B(\Sigma_\star(B))$. -/
theorem half_canonicalCost_sq_eq_blockFiberObj (F : ActionFrame (n := n) A) (B : ActionBase A) :
    (1 / 2 : ℝ) * canonicalCost F.mulVec_injective F.dim_lt B ^ 2 =
      blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B)
        (actionHiddenMinimizer F B) := by
  rw [canonicalCost_def, canonicalController_eq_actionBundleMap F B,
    actionBundle_half_dist_sq_eq_blockFiberObj]

end CanonicalController

/-! ### 2. `ConvexFiberRegularity` specialization (`06_spd_action_bundle.tex:105-115`) -/

section ConvexFiberSpecialization

private lemma geodesic_toPosDef_eq_spdGeodesicCurve {d : ℕ} (P₀ P₁ : DetOneSPD d) (t : ℝ) :
    let H := cfc Real.log
      ((P₀.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ) * (P₁.toPosDef : Matrix (Fin d) (Fin d) ℝ) *
        (P₀.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ))
    (DetOneSPD.geodesic P₀ P₁ t).toPosDef =
      spdGeodesicCurve P₀.toPosDef H (isHermitian_cfc_log _) t := by
  intro H
  ext : 1
  rw [DetOneSPD.coe_geodesic, PosDefMatrix.coe_geodesic, coe_spdGeodesicCurve,
    PosDefMatrix.coe_sqrt, ← PosDefMatrix.coe_invSqrt P₀.toPosDef]

private lemma frobNorm_log_whitened_eq_dist {d : ℕ} (P₀ P₁ : DetOneSPD d) :
    frobNorm (cfc Real.log
      ((P₀.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ) * (P₁.toPosDef : Matrix (Fin d) (Fin d) ℝ) *
        (P₀.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ))) = dist P₀ P₁ := by
  rw [DetOneSPD.dist_def, PosDefMatrix.dist_def, ← PosDefMatrix.coe_invSqrt P₀.toPosDef]

/-- The extended-real half-squared-distance energy $E(P) = \frac{1}{2} d_{\mathrm{AI}}(I_d, P)^2$
on $\mathscr{P}_d$. -/
def detOneHalfDistSqEnergy (d : ℕ) (P : DetOneSPD d) : EReal :=
  (((1 / 2 : ℝ) * dist (1 : DetOneSPD d) P ^ 2 : ℝ) : EReal)

/-- Definitional equality for `detOneHalfDistSqEnergy`. -/
theorem detOneHalfDistSqEnergy_def (d : ℕ) (P : DetOneSPD d) :
    detOneHalfDistSqEnergy d P = (((1 / 2 : ℝ) * dist (1 : DetOneSPD d) P ^ 2 : ℝ) : EReal) := by
  rfl

/-- `detOneHalfDistSqEnergy d` satisfies `ConvexFiberRegularity` with modulus $\mu = 1$ along
every full-column-rank action map `actionMap A` (`06_spd_action_bundle.tex:105-115`). -/
theorem detOneAction_convexFiberRegularity {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) :
    ConvexFiberRegularity (actionMap A) (detOneHalfDistSqEnergy d) 1 where
  mu_pos := zero_lt_one
  ne_bot _ := EReal.coe_ne_bot _
  isClosed_fiber y := by
    change IsClosed ({P : DetOneSPD d | actionMap A P = y})
    rw [← actionFiber_def]
    exact actionFiber_isClosed A y
  isGeodesicallyConvex_fiber y := by
    change Metric.IsGeodesicallyConvex ({P : DetOneSPD d | actionMap A P = y})
    rw [← actionFiber_def]
    exact actionFiber_isGeodesicallyConvex hA (B_mat := y)
  lowerSemicontinuous := by
    have hcont : Continuous fun P : DetOneSPD d ↦ (1 / 2 : ℝ) * dist (1 : DetOneSPD d) P ^ 2 :=
      continuous_const.mul ((continuous_const.dist continuous_id).pow 2)
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  fiber_coercive _ c := by
    refine (Metric.isBounded_closedBall (x := (1 : DetOneSPD d))
      (r := Real.sqrt (2 * max c 0) + 1)).subset ?_
    rintro P ⟨_, hPc⟩
    rw [detOneHalfDistSqEnergy_def, EReal.coe_le_coe_iff] at hPc
    have hsq : dist (1 : DetOneSPD d) P ^ 2 ≤ 2 * max c 0 := by
      linarith [le_max_left c 0]
    rw [Metric.mem_closedBall, dist_comm]
    linarith [Real.le_sqrt_of_sq_le hsq]
  fiber_strongly_convex _ γ P₀ P₁ hγ _ _ _ _ _ _ _ t ht := by
    let H := cfc Real.log
      ((P₀.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ) * (P₁.toPosDef : Matrix (Fin d) (Fin d) ℝ) *
        (P₀.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ))
    have hH : H.IsHermitian := isHermitian_cfc_log _
    have hfrob : frobNorm H = dist P₀ P₁ := frobNorm_log_whitened_eq_dist P₀ P₁
    let φ : ℝ → ℝ := halfDistSqCurve (1 : PosDefMatrix (Fin d)) P₀.toPosDef H hH
    have hφ_c2 : ContDiff ℝ 2 φ := (contDiff_halfDistSqCurve 1 P₀.toPosDef H hH).of_le (by simp)
    have hsc_icc : StrongConvexOn (Icc 0 1) (dist P₀ P₁ ^ 2) φ :=
      strongConvexOn_Icc_of_deriv2_ge hφ_c2 fun s _ ↦ by
        rw [← hfrob]
        exact (deriv2_halfDistSqCurve_bounds 1 P₀.toPosDef H hH s).1
    have hφ_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        φ s = (1 / 2 : ℝ) * dist (1 : DetOneSPD d) (γ s) ^ 2 := by
      dsimp only [φ]
      rw [hγ.eqOn (DetOneSPD.isGeodesicSegment_geodesic P₀ P₁) hs,
        halfDistSqCurve_apply, DetOneSPD.dist_def, DetOneSPD.coe_one,
        show spdGeodesicCurve P₀.toPosDef H hH s = (DetOneSPD.geodesic P₀ P₁ s).toPosDef from
          (geodesic_toPosDef_eq_spdGeodesicCurve P₀ P₁ s).symm]
    have hineq := hsc_icc.2 (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_sub, norm_neg, norm_one,
      one_pow] at hineq
    rw [hφ_eq t ht, hφ_eq 0 (by simp), hφ_eq 1 (by simp), hγ.source, hγ.target] at hineq
    simp only [detOneHalfDistSqEnergy_def, EReal.toReal_coe, EReal.coe_le_coe_iff]
    linarith only [hineq]

/-- Every admissible base matrix $B \in \mathcal{B}_A$ lies in the effective domain of
`detOneHalfDistSqEnergy` when $m < d$. -/
theorem infPushforward_detOneHalfDistSq_ne_top {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A) :
    infPushforward (actionMap A) (detOneHalfDistSqEnergy d)
      (B : Matrix (Fin d) (Fin m) ℝ) ≠ ⊤ := by
  obtain ⟨P, hP⟩ := actionFiber_nonempty_of_actionBase hA hlt B
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (infPushforward_le_of_eq (detOneHalfDistSqEnergy d) (mem_actionFiber_iff.mp hP))

/-- The abstract variational-reduction canonical lift `canonicalLift` specializes directly to
`canonicalController` (`06_spd_action_bundle.tex:105-115`). -/
theorem canonicalLift_detOneAction_eq_canonicalController {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A) :
    canonicalLift (detOneAction_convexFiberRegularity hA) (B : Matrix (Fin d) (Fin m) ℝ)
        (infPushforward_detOneHalfDistSq_ne_top hA hlt B) =
      canonicalController hA hlt B := by
  refine (eq_canonicalLift_of_mem_fiber_of_le (detOneAction_convexFiberRegularity hA)
    (infPushforward_detOneHalfDistSq_ne_top hA hlt B)
    (mem_actionFiber_iff.mp (canonicalController_mem_fiber hA hlt B)) fun P hP ↦ ?_).symm
  have hP' : P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) := mem_actionFiber_iff.mpr hP
  simp only [detOneHalfDistSqEnergy_def, EReal.coe_le_coe_iff]
  have hd := dist_one_canonicalController_le hA hlt B hP'
  nlinarith [dist_nonneg (x := (1 : DetOneSPD d)) (y := canonicalController hA hlt B),
    dist_nonneg (x := (1 : DetOneSPD d)) (y := P)]

end ConvexFiberSpecialization

/-! ### 3. Equivariance and reference congruence -/

section EquivarianceAndReference

/-- Action-basis equivariance $s_{AD}(BD) = s_A(B)$ for any $D \in \mathrm{GL}_m(\mathbb{R})$. -/
theorem canonicalController_mul_right {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A)
    {D : Matrix (Fin m) (Fin m) ℝ} (hD : IsUnit D) :
    have hAD : Function.Injective (A * D).mulVec := by
      intro x y hxy
      exact mulVec_injective_of_isUnit hD (hA (by simpa [mulVec_mulVec] using hxy))
    have hBD : ((A * D)ᵀ * ((B : Matrix (Fin d) (Fin m) ℝ) * D)).PosDef := by
      rw [transpose_mul, Matrix.mul_assoc Dᵀ, ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Dᵀ]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        B.posDef.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hD)
    canonicalController hAD hlt ⟨(B : Matrix (Fin d) (Fin m) ℝ) * D, hBD⟩ =
      canonicalController hA hlt B := by
  intro hAD hBD
  have hfib : ActionFiber (A * D) ((B : Matrix (Fin d) (Fin m) ℝ) * D) =
      ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) := by
    ext P
    simp only [mem_actionFiber_iff, actionMap_apply]
    constructor
    · intro hP
      have h1 := congrArg (· * D⁻¹) hP
      simp only [Matrix.mul_assoc] at h1
      rwa [mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD), Matrix.mul_one,
        Matrix.mul_one] at h1
    · intro hP
      rw [← Matrix.mul_assoc, hP]
  refine eq_canonicalController_of_dist_le hA hlt B ?_ ?_
  · rw [← hfib]; exact canonicalController_mem_fiber hAD hlt ⟨B.1 * D, hBD⟩
  · intro Q hQ
    rw [← hfib] at hQ
    exact dist_one_canonicalController_le hAD hlt ⟨B.1 * D, hBD⟩ hQ

/-- Orthogonal ambient equivariance $s_{RA}(RB) = R s_A(B) R^\top$ for any $R \in O(d)$. -/
theorem canonicalController_orthogonal_left {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    have hRA : Function.Injective (R * A).mulVec := fun x y hxy ↦ hA <| by
      have h := congrArg Rᵀ.mulVec hxy
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, hR] using h
    have hRB : ((R * A)ᵀ * (R * (B : Matrix (Fin d) (Fin m) ℝ))).PosDef := by
      rw [transpose_mul, Matrix.mul_assoc Aᵀ Rᵀ, ← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul]
      exact B.posDef
    canonicalController hRA hlt ⟨R * (B : Matrix (Fin d) (Fin m) ℝ), hRB⟩ =
      DetOneSPD.congrSL Rᵀ (orthogonal_transpose_abs_det hR) (canonicalController hA hlt B) := by
  intro hRA hRB
  have hRRt : R * Rᵀ = 1 := orthogonal_mul_transpose hR
  have hRt_det : |Rᵀ.det| = 1 := orthogonal_transpose_abs_det hR
  have hR_det : |R.det| = 1 := by simpa [Matrix.det_transpose] using hRt_det
  let g : DetOneSPD d → DetOneSPD d := DetOneSPD.congrSL Rᵀ hRt_det
  let ginv : DetOneSPD d → DetOneSPD d := DetOneSPD.congrSL R hR_det
  have hg1 : g 1 = 1 := by
    apply DetOneSPD.ext; ext : 1
    simp [g, DetOneSPD.coe_congrSL, hRRt]
  have hmem_iff (P : DetOneSPD d) :
      g P ∈ ActionFiber (R * A) (R * (B : Matrix (Fin d) (Fin m) ℝ)) ↔
        P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) := by
    simp only [mem_actionFiber_iff, actionMap_apply, g, DetOneSPD.coe_congrSL, transpose_transpose]
    constructor
    · intro h
      have h1 := congrArg (Rᵀ * ·) h
      calc ((P : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) * A
          = (Rᵀ * R) * ((P : PosDefMatrix (Fin d)).val * ((Rᵀ * R) * A)) := by
              rw [hR, Matrix.one_mul, Matrix.one_mul]
        _ = Rᵀ * ((R * (P : PosDefMatrix (Fin d)).val * Rᵀ) * (R * A)) := by
              simp only [Matrix.mul_assoc]
        _ = Rᵀ * (R * (B : Matrix (Fin d) (Fin m) ℝ)) := h1
        _ = (B : Matrix (Fin d) (Fin m) ℝ) := by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]
    · intro h
      calc (R * (P : PosDefMatrix (Fin d)).val * Rᵀ) * (R * A)
          = R * ((P : PosDefMatrix (Fin d)).val * (Rᵀ * R) * A) := by
              simp only [Matrix.mul_assoc]
        _ = R * ((P : PosDefMatrix (Fin d)).val * A) := by rw [hR, Matrix.mul_one]
        _ = R * (B : Matrix (Fin d) (Fin m) ℝ) := by rw [h]
  have hginv_g (Q : DetOneSPD d) : g (ginv Q) = Q := by
    apply DetOneSPD.ext; ext : 1
    simp only [g, ginv, DetOneSPD.coe_congrSL, transpose_transpose, Matrix.mul_assoc]
    rw [hRRt, Matrix.mul_one, ← Matrix.mul_assoc R Rᵀ, hRRt, Matrix.one_mul]
  refine (eq_canonicalController_of_dist_le hRA hlt ⟨R * B.1, hRB⟩ ?_ ?_).symm
  · exact (hmem_iff _).mpr (canonicalController_mem_fiber hA hlt B)
  · intro Q hQ
    have hQg : ginv Q ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) :=
      (hmem_iff (ginv Q)).mp (by rwa [hginv_g])
    have hd := dist_one_canonicalController_le hA hlt B hQg
    calc dist (1 : DetOneSPD d) (g (canonicalController hA hlt B))
        = dist (g 1) (g (canonicalController hA hlt B)) := by rw [hg1]
      _ = dist (1 : DetOneSPD d) (canonicalController hA hlt B) :=
          DetOneSPD.dist_congrSL Rᵀ hRt_det _ _
      _ ≤ dist (1 : DetOneSPD d) (ginv Q) := hd
      _ = dist (g 1) (g (ginv Q)) := (DetOneSPD.dist_congrSL Rᵀ hRt_det _ _).symm
      _ = dist (1 : DetOneSPD d) Q := by rw [hg1, hginv_g]

/-- Matrix form of orthogonal ambient equivariance: $s_{RA}(R B) = R s_A(B) R^\top$ for any
$R \in O(d)$. -/
theorem coe_canonicalController_orthogonal_left {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) :
    have hRA : Function.Injective (R * A).mulVec := fun x y hxy ↦ hA <| by
      have h := congrArg Rᵀ.mulVec hxy
      simpa [mulVec_mulVec, ← Matrix.mul_assoc, hR] using h
    have hRB : ((R * A)ᵀ * (R * (B : Matrix (Fin d) (Fin m) ℝ))).PosDef := by
      rw [transpose_mul, Matrix.mul_assoc Aᵀ Rᵀ, ← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul]
      exact B.posDef
    ((canonicalController hRA hlt ⟨R * (B : Matrix (Fin d) (Fin m) ℝ), hRB⟩ :
        PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) =
      R * ((canonicalController hA hlt B : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ) *
        Rᵀ := by
  intro hRA hRB
  rw [canonicalController_orthogonal_left hA hlt B hR, DetOneSPD.coe_congrSL, transpose_transpose]

/-- Cost invariance under right $\mathrm{GL}_m$ and left $O(d)$ transformations. -/
theorem canonicalCost_equivariance {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A) :
    (∀ {D : Matrix (Fin m) (Fin m) ℝ} (hD : IsUnit D),
      have hAD : Function.Injective (A * D).mulVec := fun x y hxy ↦
        mulVec_injective_of_isUnit hD (hA (by simpa [mulVec_mulVec] using hxy))
      have hBD : ((A * D)ᵀ * ((B : Matrix (Fin d) (Fin m) ℝ) * D)).PosDef := by
        rw [transpose_mul, Matrix.mul_assoc Dᵀ, ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Dᵀ]
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          B.posDef.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hD)
      canonicalCost hAD hlt ⟨(B : Matrix (Fin d) (Fin m) ℝ) * D, hBD⟩ =
        canonicalCost hA hlt B) ∧
    (∀ {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1),
      have hRA : Function.Injective (R * A).mulVec := fun x y hxy ↦ hA <| by
        have h := congrArg Rᵀ.mulVec hxy
        simpa [mulVec_mulVec, ← Matrix.mul_assoc, hR] using h
      have hRB : ((R * A)ᵀ * (R * (B : Matrix (Fin d) (Fin m) ℝ))).PosDef := by
        rw [transpose_mul, Matrix.mul_assoc Aᵀ Rᵀ, ← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul]
        exact B.posDef
      canonicalCost hRA hlt ⟨R * (B : Matrix (Fin d) (Fin m) ℝ), hRB⟩ =
        canonicalCost hA hlt B) := by
  refine ⟨fun {D} hD ↦ ?_, fun {R} hR ↦ ?_⟩
  · intro hAD hBD
    rw [canonicalCost_def, canonicalCost_def, canonicalController_mul_right hA hlt B hD]
  · intro hRA hRB
    rw [canonicalCost_def, canonicalCost_def, canonicalController_orthogonal_left hA hlt B hR]
    let g := DetOneSPD.congrSL Rᵀ (orthogonal_transpose_abs_det hR)
    have hg1 : g 1 = 1 := by
      apply DetOneSPD.ext; ext : 1
      simp [g, DetOneSPD.coe_congrSL, orthogonal_mul_transpose hR]
    calc dist (1 : DetOneSPD d) (g (canonicalController hA hlt B))
        = dist (g 1) (g (canonicalController hA hlt B)) := by rw [hg1]
      _ = dist (1 : DetOneSPD d) (canonicalController hA hlt B) :=
          DetOneSPD.dist_congrSL Rᵀ (orthogonal_transpose_abs_det hR) _ _

/-- The nearest completion in $\mathcal{P}_A(B)$ to an arbitrary determinant-one reference
controller $P_{\mathrm{ref}} \in \mathscr{P}_d$ (`06_spd_action_bundle.tex:87-93`). -/
def canonicalRefController {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (P_ref : DetOneSPD d)
    (B : ActionBase A) : DetOneSPD d :=
  Metric.catZeroProj (actionFiber_nonempty_of_actionBase hA hlt B)
    (actionFiber_isComplete A (B : Matrix (Fin d) (Fin m) ℝ))
    (actionFiber_isGeodesicallyConvex hA) P_ref

/-- Definitional equality for `canonicalRefController`. -/
theorem canonicalRefController_def {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (P_ref : DetOneSPD d)
    (B : ActionBase A) :
    canonicalRefController hA hlt P_ref B =
      Metric.catZeroProj (actionFiber_nonempty_of_actionBase hA hlt B)
        (actionFiber_isComplete A (B : Matrix (Fin d) (Fin m) ℝ))
        (actionFiber_isGeodesicallyConvex hA) P_ref := by
  rfl

/-- At the identity reference $P_{\mathrm{ref}} = I_d$, `canonicalRefController` equals
`canonicalController`. -/
@[simp]
theorem canonicalRefController_one {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (B : ActionBase A) :
    canonicalRefController hA hlt 1 B = canonicalController hA hlt B := by
  rfl

/-- **Reference congruence reduction (`06_spd_action_bundle.tex:87-93`).** For any
$P_{\mathrm{ref}} \in \mathscr{P}_d$, congruence by $P_{\mathrm{ref}}^{-1/2}$ maps the
nearest-completion problem from $P_{\mathrm{ref}}$ to the identity-reference problem with
$\widetilde{A} = P_{\mathrm{ref}}^{1/2} A$ and $\widetilde{B} = P_{\mathrm{ref}}^{-1/2} B$, giving
$s_{\mathrm{ref}}(B) = P_{\mathrm{ref}}^{1/2} s_{\widetilde{A}}(\widetilde{B})
P_{\mathrm{ref}}^{1/2}$. -/
theorem canonicalRefController_eq_congr_sqrt {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) (hlt : m < d) (P_ref : DetOneSPD d)
    (B : ActionBase A) :
    let Atilde : Matrix (Fin d) (Fin m) ℝ :=
      (P_ref.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) * A
    let Btilde : Matrix (Fin d) (Fin m) ℝ :=
      (P_ref.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ) * (B : Matrix (Fin d) (Fin m) ℝ)
    have hAtilde : Function.Injective Atilde.mulVec := fun x y hxy ↦ hA <| by
      have h := congrArg (P_ref.toPosDef.invSqrt : Matrix (Fin d) (Fin d) ℝ).mulVec hxy
      dsimp only [Atilde] at h
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, P_ref.toPosDef.invSqrt_mul_sqrt,
        Matrix.one_mul] at h
      exact h
    have hBtilde : (Atildeᵀ * Btilde).PosDef := by
      have h_eq : Atildeᵀ * Btilde = Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
        dsimp only [Atilde, Btilde]
        rw [transpose_mul, isHermitian_transpose_eq P_ref.toPosDef.sqrt.prop.1, Matrix.mul_assoc,
          ← Matrix.mul_assoc _ P_ref.toPosDef.invSqrt.val, P_ref.toPosDef.sqrt_mul_invSqrt,
          Matrix.one_mul]
      rw [h_eq]; exact B.posDef
    canonicalRefController hA hlt P_ref B =
        DetOneSPD.congrSL (P_ref.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ)
          (detOneSPD_sqrt_abs_det P_ref)
          (canonicalController hAtilde hlt ⟨Btilde, hBtilde⟩) ∧
      ((canonicalRefController hA hlt P_ref B : PosDefMatrix (Fin d)) :
          Matrix (Fin d) (Fin d) ℝ) =
        (P_ref.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) *
          ((canonicalController hAtilde hlt ⟨Btilde, hBtilde⟩ : PosDefMatrix (Fin d)) :
            Matrix (Fin d) (Fin d) ℝ) *
          (P_ref.toPosDef.sqrt : Matrix (Fin d) (Fin d) ℝ) ∧
      dist P_ref (canonicalRefController hA hlt P_ref B) =
        canonicalCost hAtilde hlt ⟨Btilde, hBtilde⟩ := by
  intro Atilde Btilde hAtilde hBtilde
  let Ph : Matrix (Fin d) (Fin d) ℝ := P_ref.toPosDef.sqrt
  let Pnh : Matrix (Fin d) (Fin d) ℝ := P_ref.toPosDef.invSqrt
  have hPh_t : Phᵀ = Ph := isHermitian_transpose_eq P_ref.toPosDef.sqrt.prop.1
  have hPnh_t : Pnhᵀ = Pnh := isHermitian_transpose_eq P_ref.toPosDef.invSqrt.prop.1
  have hPh_Pnh : Ph * Pnh = 1 := P_ref.toPosDef.sqrt_mul_invSqrt
  have hPnh_Ph : Pnh * Ph = 1 := P_ref.toPosDef.invSqrt_mul_sqrt
  let g : DetOneSPD d → DetOneSPD d := DetOneSPD.congrSL Ph (detOneSPD_sqrt_abs_det P_ref)
  let ginv : DetOneSPD d → DetOneSPD d :=
    DetOneSPD.congrSL Pnh (detOneSPD_invSqrt_abs_det P_ref)
  have hg_ginv (P : DetOneSPD d) : g (ginv P) = P := by
    apply DetOneSPD.ext; ext : 1
    calc ((g (ginv P) : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ)
        = Ph * (Pnh * (P : PosDefMatrix (Fin d)).val * Pnh) * Ph := by
            simp only [g, ginv, DetOneSPD.coe_congrSL, hPh_t, hPnh_t]
      _ = (Ph * Pnh) * (P : PosDefMatrix (Fin d)).val * (Pnh * Ph) := by
            simp only [Matrix.mul_assoc]
      _ = (P : PosDefMatrix (Fin d)).val := by rw [hPh_Pnh, hPnh_Ph, Matrix.one_mul, Matrix.mul_one]
  have hginv_g (P : DetOneSPD d) : ginv (g P) = P := by
    apply DetOneSPD.ext; ext : 1
    calc ((ginv (g P) : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ)
        = Pnh * (Ph * (P : PosDefMatrix (Fin d)).val * Ph) * Pnh := by
            simp only [g, ginv, DetOneSPD.coe_congrSL, hPh_t, hPnh_t]
      _ = (Pnh * Ph) * (P : PosDefMatrix (Fin d)).val * (Ph * Pnh) := by
            simp only [Matrix.mul_assoc]
      _ = (P : PosDefMatrix (Fin d)).val := by rw [hPnh_Ph, hPh_Pnh, Matrix.one_mul, Matrix.mul_one]
  have hginv_ref : ginv P_ref = 1 := by
    apply DetOneSPD.ext; ext : 1
    rw [DetOneSPD.coe_congrSL, hPnh_t, DetOneSPD.coe_one, PosDefMatrix.coe_one]
    have h := congrArg PosDefMatrix.val P_ref.toPosDef.congr_invSqrt_self
    rwa [PosDefMatrix.coe_congr, PosDefMatrix.coe_one, hPnh_t] at h
  have hg_one : g 1 = P_ref := by
    apply DetOneSPD.ext; ext : 1
    rw [DetOneSPD.coe_congrSL, hPh_t, DetOneSPD.coe_one, PosDefMatrix.coe_one, Matrix.mul_one,
      P_ref.toPosDef.sqrt_mul_sqrt]
  have hmem_iff (P : DetOneSPD d) :
      ginv P ∈ ActionFiber Atilde Btilde ↔ P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) := by
    simp only [mem_actionFiber_iff, actionMap_apply, ginv, DetOneSPD.coe_congrSL, hPnh_t]
    constructor
    · intro h
      calc (P : PosDefMatrix (Fin d)).val * A
          = (Ph * Pnh) * ((P : PosDefMatrix (Fin d)).val * ((Pnh * Ph) * A)) := by
              rw [hPh_Pnh, hPnh_Ph, Matrix.one_mul, Matrix.one_mul]
        _ = Ph * (Pnh * (P : PosDefMatrix (Fin d)).val * Pnh * Atilde) := by
              dsimp only [Atilde, Ph]; simp only [Matrix.mul_assoc]
        _ = Ph * Btilde := by rw [h]
        _ = (B : Matrix (Fin d) (Fin m) ℝ) := by
              dsimp only [Btilde]; rw [← Matrix.mul_assoc, hPh_Pnh, Matrix.one_mul]
    · intro h
      calc Pnh * (P : PosDefMatrix (Fin d)).val * Pnh * Atilde
          = Pnh * ((P : PosDefMatrix (Fin d)).val * ((Pnh * Ph) * A)) := by
              dsimp only [Atilde, Ph]; simp only [Matrix.mul_assoc]
        _ = Pnh * ((P : PosDefMatrix (Fin d)).val * A) := by rw [hPnh_Ph, Matrix.one_mul]
        _ = Btilde := by rw [h]
  let P_sol := g (canonicalController hAtilde hlt ⟨Btilde, hBtilde⟩)
  have hP_sol_eq : P_sol = canonicalRefController hA hlt P_ref B := by
    refine Metric.eq_catZeroProj_of_dist_le _ _ _ ?_ ?_
    · rw [← hmem_iff, hginv_g]
      exact canonicalController_mem_fiber hAtilde hlt ⟨Btilde, hBtilde⟩
    · intro Q hQ
      have hQg : ginv Q ∈ ActionFiber Atilde Btilde := (hmem_iff Q).mpr hQ
      have hd := dist_one_canonicalController_le hAtilde hlt ⟨Btilde, hBtilde⟩ hQg
      calc dist P_ref P_sol
          = dist (g 1) (g (canonicalController hAtilde hlt ⟨Btilde, hBtilde⟩)) := by rw [hg_one]
        _ = dist (1 : DetOneSPD d) (canonicalController hAtilde hlt ⟨Btilde, hBtilde⟩) :=
            DetOneSPD.dist_congrSL Ph (detOneSPD_sqrt_abs_det P_ref) _ _
        _ ≤ dist (1 : DetOneSPD d) (ginv Q) := hd
        _ = dist (ginv P_ref) (ginv Q) := by rw [hginv_ref]
        _ = dist P_ref Q := DetOneSPD.dist_congrSL Pnh (detOneSPD_invSqrt_abs_det P_ref) _ _
  refine ⟨hP_sol_eq.symm, ?_, ?_⟩
  · rw [← hP_sol_eq]; dsimp only [P_sol, g]; rw [DetOneSPD.coe_congrSL, hPh_t]
  · rw [← hP_sol_eq]
    rw [← DetOneSPD.dist_congrSL Pnh (detOneSPD_invSqrt_abs_det P_ref) P_ref P_sol]
    change dist (ginv P_ref) (ginv P_sol) = canonicalCost hAtilde hlt ⟨Btilde, hBtilde⟩
    rw [hginv_ref, hginv_g, canonicalCost_def]

end EquivarianceAndReference

/-! ### 4. Action residual, normal equation, and a posteriori certificates -/

section ResidualAndCertificates

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- The reduced action-fiber objective $f_B(\Sigma) = \frac{1}{2} d_{\mathrm{AI}}(R_0,
\mathrm{diag}(M, \rho \Sigma))^2 = \frac{1}{2} d_{\mathrm{AI}}(I_d, \Phi_A(B, \Sigma))^2$. -/
def actionFiberObj (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) : ℝ :=
  blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B) S

/-- Definitional equality for `actionFiberObj`. -/
theorem actionFiberObj_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    actionFiberObj F B S =
      blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B) S := by
  rfl

/-- Bundle half-squared-distance formula for `actionFiberObj`. -/
theorem actionFiberObj_eq_half_dist_sq (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    actionFiberObj F B S =
      (1 / 2 : ℝ) * dist (1 : DetOneSPD d) (actionBundleMap F B S) ^ 2 :=
  (actionBundle_half_dist_sq_eq_blockFiberObj F B S).symm

/-- The block residual matrix $\mathcal{R}(\Sigma) = \log(\mathcal{Q}_\Sigma^{-1/2} R_0
\mathcal{Q}_\Sigma^{-1/2})$. -/
def actionResidual (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  let Q := blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S
  cfc Real.log
    ((Q.invSqrt : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
      (coordR₀ F B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
      (Q.invSqrt : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ))

/-- Definitional equality for `actionResidual`. -/
theorem actionResidual_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    actionResidual F B S =
      let Q := blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S
      cfc Real.log
        ((Q.invSqrt : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
          (coordR₀ F B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
          (Q.invSqrt : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)) := by
  rfl

/-- The whitened trace-free hidden residual $W_B(\Sigma) = \mathcal{R}_{22}(\Sigma)^\circ$. -/
def actionWhitenedResidual (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    Matrix (Fin n) (Fin n) ℝ :=
  blockWhitenedResidual (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B) S

/-- Definitional equality for `actionWhitenedResidual`. -/
theorem actionWhitenedResidual_def (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    actionWhitenedResidual F B S =
      blockWhitenedResidual (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B) S := by
  rfl

/-- Explicit trace-free projection formula $W_B(\Sigma) = \mathcal{R}_{22}(\Sigma) -
\frac{\mathrm{tr}\,\mathcal{R}_{22}(\Sigma)}{n} I_n$. -/
theorem actionWhitenedResidual_eq_traceFree (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    actionWhitenedResidual F B S =
      (actionResidual F B S).toBlocks₂₂ -
        ((actionResidual F B S).toBlocks₂₂.trace / (n : ℝ)) •
          (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [actionWhitenedResidual_def, blockWhitenedResidual_def, actionResidual_def]

/-- `actionWhitenedResidual F B S` is symmetric (`IsHermitian`). -/
theorem isHermitian_actionWhitenedResidual (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    (actionWhitenedResidual F B S).IsHermitian :=
  isHermitian_blockWhitenedResidual _ _ _ _ S

/-- `actionWhitenedResidual F B S` has zero trace. -/
@[simp]
theorem trace_actionWhitenedResidual (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    (actionWhitenedResidual F B S).trace = 0 :=
  trace_blockWhitenedResidual _ _ _ _ S

/-- **Action normal equation.** A hidden coordinate
$\Sigma \in \mathscr{P}_n$ satisfies $\mathcal{R}_{22}(\Sigma)^\circ = 0$ if and only if
$\Sigma = \Sigma_\star(B)$. -/
theorem actionWhitenedResidual_eq_zero_iff (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    actionWhitenedResidual F B S = 0 ↔ S = actionHiddenMinimizer F B :=
  blockWhitenedResidual_eq_zero_iff _ _ _ _ S

/-- **Bundle normal equation:** $\mathcal{R}_{22}(\Sigma)^\circ = 0 \iff
\Phi_A(B, \Sigma) = s_A(B)$. -/
theorem actionWhitenedResidual_eq_zero_iff_bundle (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    actionWhitenedResidual F B S = 0 ↔
      actionBundleMap F B S = canonicalController F.mulVec_injective F.dim_lt B := by
  rw [actionWhitenedResidual_eq_zero_iff, canonicalController_eq_actionBundleMap F B]
  refine ⟨congrArg (actionBundleMap F B), fun h ↦ ?_⟩
  have h1 := congrArg (actionBundleEquiv F).symm h
  rw [← actionBundleEquiv_apply F (B, S),
    ← actionBundleEquiv_apply F (B, actionHiddenMinimizer F B),
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
  exact congrArg Prod.snd h1

/-- **A posteriori controller-distance certificate:**
$d_{\mathrm{AI}}(\Sigma, \Sigma_\star) = d_{\mathrm{AI}}(\Phi_A(B, \Sigma), s_A(B)) \le
\|W_B(\Sigma)\|_F$. -/
theorem dist_bundle_canonicalController_le (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    dist S (actionHiddenMinimizer F B) =
        dist (actionBundleMap F B S) (canonicalController F.mulVec_injective F.dim_lt B) ∧
      dist (actionBundleMap F B S) (canonicalController F.mulVec_injective F.dim_lt B) ≤
        frobNorm (actionWhitenedResidual F B S) := by
  have heq : dist S (actionHiddenMinimizer F B) =
      dist (actionBundleMap F B S) (canonicalController F.mulVec_injective F.dim_lt B) := by
    rw [canonicalController_eq_actionBundleMap F B, dist_actionBundleMap]
  refine ⟨heq, heq ▸ dist_le_frobNorm_blockWhitenedResidual _ _ _ _ S⟩

/-- **A posteriori objective-gap certificate:**
$0 \le f_B(\Sigma) - f_B(\Sigma_\star) \le \frac{1}{2} \|W_B(\Sigma)\|_F^2$. -/
theorem actionFiberObj_sub_min_bounds (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    0 ≤ actionFiberObj F B S - actionFiberObj F B (actionHiddenMinimizer F B) ∧
      actionFiberObj F B S - actionFiberObj F B (actionHiddenMinimizer F B) ≤
        (1 / 2 : ℝ) * frobNorm (actionWhitenedResidual F B S) ^ 2 :=
  blockFiberObj_sub_min_bounds _ _ _ _ S

end ResidualAndCertificates

end Papers.arxiv_2607_06723

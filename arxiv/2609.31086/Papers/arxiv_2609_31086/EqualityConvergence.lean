module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.EqualityConstraints
public import Papers.arxiv_2609_31086.SaddleMatrices
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!
# Convergence of Equality-Constrained Saddle-Point PID Dynamics

Sections 4.1 and 4.2 of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros,
*SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
`eqStateFinEquiv`, `Assumption1Eq`, `exists_unique_min_and_eqKKT_of_assumption1Eq`,
`eqAffineAlpha`, `eqAffineRate`, `eqAffineMetricP`, `riemannian_saddle_affine_contractivity`,
`riemannian_saddle_affine_infContracting`, `riemannian_saddle_affine_global_exp_convergence`,
`diagQuadObj`, `diagRectMatrix`, `diagPrimalStar`, `diagDualStar`, `diagModeFreq`,
`diag_error_first_order_odes`, `diag_error_second_order_ode`, `diagModeFreq_ratio_zero`,
`tendsto_diagModeFreq_ratio_atTop`, `soscSphere`, `soscLambda`, `soscThresholdK`,
`posDef_augmented_hessian_of_sosc`, `hasFDerivAt_eqSPPIDField_kkt`, `local_exp_stability_eq`,
`local_exp_stability_eq_full_rank`, `affine_eq_contractivity_witness_fin2_fin1`,
`local_exp_stability_nonlinear_witness_fin2_fin1`.
## Source correspondence
- `sections/eq_constraints.tex`: §4.1 (affine equality SPPID, Assumption 4.1, Theorem 4.1 and
  metric/rate definitions, diagonal oscillator ODEs) and §4.2 (Theorem 4.2).
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder RealInnerProductSpace
noncomputable section
/-! ### 1. Reindexing Bridge, `Assumption1Eq`, and Unique Global Minimizer / KKT Point -/
section AffineSetup
variable {n p : ℕ}
/-- Linear isometry identifying `EqState n p` with `EuclideanSpace ℝ (Fin (n + p))`. -/
def eqStateFinEquiv (n p : ℕ) : EqState n p ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + p)) where
  toFun z := WithLp.toLp 2 (z.ofLp ∘ finSumFinEquiv.symm)
  invFun w := WithLp.toLp 2 (w.ofLp ∘ finSumFinEquiv)
  left_inv z := by ext i; simp
  right_inv w := by ext i; simp
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' z := by
    simp only [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Equiv.sum_comp finSumFinEquiv.symm fun i ↦ ‖z.ofLp i‖ ^ 2)
theorem eqStateFinEquiv_def (z : EqState n p) : eqStateFinEquiv n p z =
    WithLp.toLp 2 (z.ofLp ∘ finSumFinEquiv.symm) := by rfl
@[simp, grind =] theorem eqStateFinEquiv_apply (z : EqState n p) (k : Fin (n + p)) :
    eqStateFinEquiv n p z k = z (finSumFinEquiv.symm k) := by rfl
@[simp, grind =] theorem eqStateFinEquiv_symm_apply (w : EuclideanSpace ℝ (Fin (n + p)))
    (i : Fin n ⊕ Fin p) : (eqStateFinEquiv n p).symm w i = w (finSumFinEquiv i) := by rfl
private lemma reindex_toEuclideanLin_eqStateFinEquiv
    (M : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) (z : EqState n p) :
    (M.reindex finSumFinEquiv finSumFinEquiv).toEuclideanLin (eqStateFinEquiv n p z) =
      eqStateFinEquiv n p (M.toEuclideanLin z) := by
  ext k; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, eqStateFinEquiv_apply,
    Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp finSumFinEquiv.symm fun j ↦ M (finSumFinEquiv.symm k) j * z j
private lemma inner_reindex_eqStateFinEquiv (M : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ)
    (u v : EqState n p) : ⟪eqStateFinEquiv n p u, (M.reindex finSumFinEquiv
      finSumFinEquiv).toEuclideanLin (eqStateFinEquiv n p v)⟫ = ⟪u, M.toEuclideanLin v⟫ := by
  rw [reindex_toEuclideanLin_eqStateFinEquiv, (eqStateFinEquiv n p).inner_map_map]
private lemma posSemidef_reindex_finSumFinEquiv {P : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ}
    (hP : P.PosSemidef) : (P.reindex finSumFinEquiv finSumFinEquiv).PosSemidef :=
  hP.submatrix finSumFinEquiv.symm
private lemma posDef_reindex_finSumFinEquiv {P : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ}
    (hP : P.PosDef) : (P.reindex finSumFinEquiv finSumFinEquiv).PosDef :=
  hP.submatrix finSumFinEquiv.symm.injective
private lemma weightedNorm_reindex_eqStateFinEquiv {P : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ}
    (hP : P.PosSemidef) (z : EqState n p) : Matrix.weightedNorm
      (P.reindex finSumFinEquiv finSumFinEquiv) (eqStateFinEquiv n p z) =
        Matrix.weightedNorm P z :=
  (sq_eq_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)).mp <| by
    rw [Matrix.weightedNorm_sq_of_posSemidef (posSemidef_reindex_finSumFinEquiv hP),
      Matrix.weightedNorm_sq_of_posSemidef hP, inner_reindex_eqStateFinEquiv]
private lemma weightedLogNorm_reindex_le_of_weightedLogNormOn_le [NeZero n] [NeZero p]
    {P S : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ} (hP : P.PosDef) {b : ℝ}
    (hle : weightedLogNormOn P S ≤ b) : have : NeZero (n + p) := ⟨by have := NeZero.ne n; omega⟩
    weightedLogNorm (P.reindex finSumFinEquiv finSumFinEquiv)
      (S.reindex finSumFinEquiv finSumFinEquiv) ≤ b := by
  have : NeZero (n + p) := ⟨by have := NeZero.ne n; omega⟩
  rw [weightedLogNorm_le_iff_lmi (posDef_reindex_finSumFinEquiv hP), Matrix.le_iff]
  convert posSemidef_reindex_finSumFinEquiv
    (Matrix.le_iff.mp ((lmi_iff_weightedLogNormOn_le hP S b).mpr hle)) using 1
  ext k l; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]; congr 1; congr 1
  · exact Equiv.sum_comp finSumFinEquiv.symm fun j ↦
      S j (finSumFinEquiv.symm k) * P j (finSumFinEquiv.symm l)
  · exact Equiv.sum_comp finSumFinEquiv.symm fun j ↦
      P (finSumFinEquiv.symm k) j * S j (finSumFinEquiv.symm l)
private lemma jacobianMatrix_conj_eqStateFinEquiv {F : EqState n p → EqState n p}
    {S : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ} {z : EqState n p}
    (hfd : HasFDerivAt F S.toEuclideanLin.toContinuousLinearMap z) :
    jacobianMatrix (fun w ↦ eqStateFinEquiv n p (F ((eqStateFinEquiv n p).symm w)))
      (eqStateFinEquiv n p z) = S.reindex finSumFinEquiv finSumFinEquiv := by
  let e := eqStateFinEquiv n p
  have hz : HasFDerivAt F S.toEuclideanLin.toContinuousLinearMap (e.symm (e z)) := by
    rwa [e.symm_apply_apply]
  have hcomp : HasFDerivAt (fun w ↦ e (F (e.symm w))) (e.toContinuousLinearMap.comp
      (S.toEuclideanLin.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)) (e z) :=
    e.hasFDerivAt.comp (e z) (hz.comp (e z) e.symm.hasFDerivAt)
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  rw [jacobianMatrix_toEuclideanLin_apply hcomp.differentiableAt, hcomp.fderiv]
  change e (S.toEuclideanLin (e.symm v)) = _
  rw [← reindex_toEuclideanLin_eqStateFinEquiv, e.apply_symm_apply]
private lemma posDef_of_smul_one_le_mat {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {a : ℝ} (ha : 0 < a) (hle : a • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M) : M.PosDef :=
  add_sub_cancel (a • (1 : Matrix (Fin d) (Fin d) ℝ)) M ▸
    (Matrix.PosDef.one.smul ha).add_posSemidef (Matrix.le_iff.mp hle)
private lemma hasFDerivAt_half_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x := by
  convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (1 / 2 : ℝ) using 1
  ext v; simp [smul_apply, smul_eq_mul]
private lemma contDiffAt_gradient {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) : ContDiffAt ℝ 1 (gradient φ) x :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
    (hφ.fderiv_right (m := 1) (by norm_num))
private lemma hasFDerivAt_gradient {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) : HasFDerivAt (gradient φ)
      (Optimization.hessianMatrix φ x).toEuclideanLin.toContinuousLinearMap x :=
  ((contDiffAt_gradient hφ).differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ (hessianMatrix_toEuclideanLin_apply hφ v).symm)
/-- Standing assumption for affine equality-constrained SPPID (Assumption 4.1). -/
def Assumption1Eq (ρ L aMin aMax : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) : Prop := IsStronglyConvex ρ f ∧ IsLSmooth L f ∧ 0 < aMin ∧
  0 < aMax ∧ aMin • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A * Aᵀ ∧
  A * Aᵀ ≤ aMax • (1 : Matrix (Fin p) (Fin p) ℝ)
theorem assumption1Eq_def (ρ L aMin aMax : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) : Assumption1Eq ρ L aMin aMax f A = (IsStronglyConvex ρ f ∧
      IsLSmooth L f ∧ 0 < aMin ∧ 0 < aMax ∧ aMin • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A * Aᵀ ∧
      A * Aᵀ ≤ aMax • (1 : Matrix (Fin p) (Fin p) ℝ)) := by rfl
@[simp, grind =] theorem assumption1Eq_iff {ρ L aMin aMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin p) (Fin n) ℝ} : Assumption1Eq ρ L aMin aMax f A ↔ IsStronglyConvex ρ f ∧
      IsLSmooth L f ∧ 0 < aMin ∧ 0 < aMax ∧ aMin • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A * Aᵀ ∧
      A * Aᵀ ≤ aMax • (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl
theorem Assumption1Eq.posDef_mul_transpose {ρ L aMin aMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin p) (Fin n) ℝ} (hA : Assumption1Eq ρ L aMin aMax f A) : (A * Aᵀ).PosDef :=
  posDef_of_smul_one_le_mat hA.2.2.1 hA.2.2.2.2.1
theorem Assumption1Eq.hasEqLICQ {ρ L aMin aMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin p) (Fin n) ℝ} (hA : Assumption1Eq ρ L aMin aMax f A)
    (b : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    HasEqLICQ (fun y ↦ A.toEuclideanLin y - b) x := by
  rw [hasEqLICQ_iff, jacobianMatrix_linear]; intro u v huv; rw [← sub_eq_zero]; by_contra hne
  have hpos := hA.posDef_mul_transpose.dotProduct_mulVec_pos hne
  have h0 : Aᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  rw [star_trivial, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos
/-- Unique global minimizer and unique KKT pair of `min {f x | A x = b}` under `Assumption1Eq`
(`eq_constraints.tex:228`). -/
theorem exists_unique_min_and_eqKKT_of_assumption1Eq {ρ L aMin aMax : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    (hA : Assumption1Eq ρ L aMin aMax f A) (b : EuclideanSpace ℝ (Fin p)) :
    let h := fun x ↦ A.toEuclideanLin x - b
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        xStar ∈ eqFeasibleManifold h ∧ IsMinOn f (eqFeasibleManifold h) xStar) ∧
      ∃! z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p), IsEqKKT f h z.1 z.2 := by
  intro h; obtain ⟨hc, hs, _, _, _, _⟩ := assumption1Eq_iff.mp hA
  have hGu := (Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_mul_transpose.isUnit
  let x₀ : EuclideanSpace ℝ (Fin n) := (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin b
  have hx₀_feas : x₀ ∈ eqFeasibleManifold h := by
    rw [mem_eqFeasibleManifold_iff]; dsimp only [h, x₀]
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (A * Aᵀ) hGu, sub_eq_zero]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  let R : ℝ := 2 * ‖gradient f x₀‖ / ρ + 1
  have hR_pos : 0 < R := by dsimp [R]; have := hc.pos; positivity
  have hM_closed : IsClosed (eqFeasibleManifold h) := by
    rw [eqFeasibleManifold_def]; exact isClosed_singleton.preimage
      (A.toEuclideanLin.toContinuousLinearMap.continuous.sub continuous_const)
  have hx₀_K : x₀ ∈ eqFeasibleManifold h ∩ Metric.closedBall x₀ R :=
    ⟨hx₀_feas, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨xStar, ⟨hxStar_M, _⟩, hxStar_minK⟩ := ((isCompact_closedBall x₀ R).inter_left
    hM_closed).exists_isMinOn ⟨x₀, hx₀_K⟩ hs.differentiable.continuous.continuousOn
  have hxStar_min : IsMinOn f (eqFeasibleManifold h) xStar := fun x hxM ↦ by
    by_cases hxB : x ∈ Metric.closedBall x₀ R
    · exact hxStar_minK ⟨hxM, hxB⟩
    · have hgt : R < ‖x - x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxB
      have hmul : 2 * ‖gradient f x₀‖ < ρ * ‖x - x₀‖ :=
        mul_comm ‖x - x₀‖ ρ ▸ (div_lt_iff₀ hc.pos).mp (by dsimp [R] at hgt; linarith)
      have h1 := hc.strongConvexOn.add_inner_add_half_le_of_hasFDerivAt (hs.hasFDerivAt x₀) x
      have h2 := (abs_le.mp (abs_real_inner_le_norm (gradient f x₀) (x - x₀))).1
      have h3 : ‖gradient f x₀‖ * ‖x - x₀‖ ≤ ρ / 2 * ‖x - x₀‖ ^ 2 := by
        nlinarith [norm_nonneg (x - x₀)]
      exact (hxStar_minK hx₀_K).trans (by linarith)
  have hM_conv : Convex ℝ (eqFeasibleManifold h) := by
    rw [← feasibleSet_zero_ineq h (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0))]
    exact convex_feasibleSet_of_convex_affine A b (fun _ ↦ rfl) (fun j ↦ Fin.elim0 j)
  have hproj0 : eqProjectedGradField f h 1 (eqPack xStar 0) = 0 := by
    let d := (eqKerProjector h xStar).toEuclideanLin (gradient f xStar)
    have hAd : A.toEuclideanLin d = 0 := by
      dsimp [d]; rw [← jacobianMatrix_linear A b xStar, ← Matrix.mul_toEuclideanLin_apply,
        jacobianMatrix_mul_eqKerProjector (hA.hasEqLICQ b xStar),
        Matrix.toEuclideanLin.map_zero, LinearMap.zero_apply]
    have hmin_t : IsLocalMin (fun t : ℝ ↦ f (xStar + t • d)) 0 := Filter.Eventually.of_forall
      fun t ↦ show f (xStar + (0 : ℝ) • d) ≤ f (xStar + t • d) by
        rw [zero_smul, add_zero]; exact hxStar_min (by
          rw [mem_eqFeasibleManifold_iff]; dsimp [h]
          rw [map_add, map_smul, hAd, smul_zero, add_zero]
          exact (mem_eqFeasibleManifold_iff h xStar).mp hxStar_M)
    have hder_t : HasDerivAt (fun t : ℝ ↦ f (xStar + t • d)) ⟪gradient f xStar, d⟫ 0 :=
      ((by simpa using hs.hasFDerivAt xStar : HasFDerivAt f (innerSL ℝ (gradient f xStar))
        (xStar + (0 : ℝ) • d)).comp_hasDerivAt 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add xStar)).congr_deriv rfl
    have hnorm : ‖d‖ ^ 2 = ⟪gradient f xStar, d⟫ := by
      dsimp [d]; rw [eqKerProjector_eq_kerProjector (hA.hasEqLICQ b xStar),
        Optimization.toEuclideanLin_kerProjector_apply, real_inner_comm]
      simpa only [RCLike.re_to_real, Submodule.starProjection_apply, Submodule.norm_coe] using
        (Submodule.re_inner_starProjection_eq_normSq
          (K := LinearMap.ker (jacobianMatrix h xStar).toEuclideanLin) (gradient f xStar)).symm
    have hd0 : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm.trans (hmin_t.hasDerivAt_eq_zero
      hder_t)))
    rw [eqProjectedGradField_eqPack, show (eqKerProjector h xStar).toEuclideanLin
      (gradient f xStar) = 0 from hd0, neg_zero, (mem_eqFeasibleManifold_iff h xStar).mp hxStar_M,
      smul_zero, eqPack_zero]
  have hkkt : IsEqKKT f h xStar (eqProjectedMultiplier f h xStar) :=
    ((kd_limit_item3 f 1 hxStar_M (hA.hasEqLICQ b xStar) 0).2 _).mpr ⟨hproj0, rfl⟩
  refine ⟨⟨xStar, ⟨hxStar_M, hxStar_min⟩, fun y ⟨hyM, hyMin⟩ ↦
      isMinOn_unique_of_strictConvexOn hc.strictConvexOn hM_conv hyM hxStar_M hyMin hxStar_min⟩,
    ⟨(xStar, eqProjectedMultiplier f h xStar), hkkt, fun ⟨x₁, ν₁⟩ hkkt₁ ↦ ?_⟩⟩
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0) := 0
  obtain ⟨hx_eq, hν_eq, _⟩ := unique_kkt_of_strictConvex_hasLICQ (g := g₀) A b (fun _ ↦ rfl)
    hc.strictConvexOn (fun j ↦ Fin.elim0 j) hs.differentiable (fun j ↦ Fin.elim0 j)
    ((isKKT_zero_ineq_iff f h g₀ xStar _ 0).mpr hkkt)
    ((isKKT_zero_ineq_iff f h g₀ x₁ ν₁ 0).mpr hkkt₁)
    ((hasLICQ_zero_ineq_iff h g₀ xStar).mpr (hA.hasEqLICQ b xStar))
  exact Prod.ext hx_eq.symm hν_eq.symm
end AffineSetup
/-! ### 2. Global Contractivity for Affine Constraints (Theorem 4.1) -/
section AffineContractivity
variable {n p : ℕ}
/-- Off-diagonal metric weight `α` (Theorem 4.1). -/
def eqAffineAlpha (ρ L aMax kPeq kIeq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (1 / (L + kPeq * aMax)) (ρ / (kIeq * aMax))
theorem eqAffineAlpha_def (ρ L aMax kPeq kIeq : ℝ) : eqAffineAlpha ρ L aMax kPeq kIeq =
    (1 / 2 : ℝ) * min (1 / (L + kPeq * aMax)) (ρ / (kIeq * aMax)) := by rfl
theorem eqAffineAlpha_eq_saddleAlpha (ρ L aMax kPeq kIeq : ℝ) : eqAffineAlpha ρ L aMax kPeq kIeq =
    saddleAlpha 1 ρ (L + kPeq * aMax) aMax kIeq := by
  rw [eqAffineAlpha_def, saddleAlpha_def]; congr 2; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring
theorem eqAffineAlpha_pos {ρ L aMax kPeq kIeq : ℝ} (hρ : 0 < ρ) (hL : 0 < L) (haMax : 0 < aMax)
    (hkP : 0 ≤ kPeq) (hkI : 0 < kIeq) : 0 < eqAffineAlpha ρ L aMax kPeq kIeq := by
  rw [eqAffineAlpha_eq_saddleAlpha]; exact saddleAlpha_pos one_pos hρ (by positivity) haMax hkI
/-- Certified contraction rate `c_eq` (Theorem 4.1). -/
def eqAffineRate (aMin aMax kIeq kDeq α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α * kIeq * (aMin / (1 + kDeq * aMax))
theorem eqAffineRate_def (aMin aMax kIeq kDeq α : ℝ) : eqAffineRate aMin aMax kIeq kDeq α =
    (1 / 2 : ℝ) * α * kIeq * (aMin / (1 + kDeq * aMax)) := by rfl
theorem eqAffineRate_eq_saddleCeq (aMin aMax kIeq kDeq α : ℝ) : eqAffineRate aMin aMax kIeq kDeq α =
    saddleCeq (1 + kDeq * aMax) aMin kIeq α := by rw [eqAffineRate_def, saddleCeq_def]
theorem eqAffineRate_pos {aMin aMax kIeq kDeq α : ℝ} (haMin : 0 < aMin) (haMax : 0 < aMax)
    (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq) (hα : 0 < α) : 0 < eqAffineRate aMin aMax kIeq kDeq α := by
  rw [eqAffineRate_eq_saddleCeq]; exact saddleCeq_pos (by positivity) haMin hkI hα
/-- Symmetric contraction metric `P` (Theorem 4.1). -/
def eqAffineMetricP (A : Matrix (Fin p) (Fin n) ℝ) (kDeq kIeq α : ℝ) :
    Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ :=
  Matrix.fromBlocks (1 + kDeq • (Aᵀ * A)) (α • Aᵀ) (α • A) (kIeq⁻¹ • 1)
theorem eqAffineMetricP_def (A : Matrix (Fin p) (Fin n) ℝ) (kDeq kIeq α : ℝ) :
    eqAffineMetricP A kDeq kIeq α =
      Matrix.fromBlocks (1 + kDeq • (Aᵀ * A)) (α • Aᵀ) (α • A) (kIeq⁻¹ • 1) := by rfl
theorem eqAffineMetricP_eq_saddleMetricP (A : Matrix (Fin p) (Fin n) ℝ) {kIeq : ℝ}
    (hkI : 0 < kIeq) (kDeq α : ℝ) : eqAffineMetricP A kDeq kIeq α =
      saddleMetricP (1 + kDeq • (Aᵀ * A)) A (kIeq • (1 : Matrix (Fin p) (Fin p) ℝ)) α := by
  let _ : Invertible kIeq := invertibleOfNonzero hkI.ne'
  rw [eqAffineMetricP_def, saddleMetricP_def,
    Matrix.inv_smul (1 : Matrix (Fin p) (Fin p) ℝ) kIeq (by simp), inv_one, invOf_eq_inv]
private lemma saddleMatrix_toEuclideanLin_eqPack (M B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) (kIeq : ℝ) (dx : EuclideanSpace ℝ (Fin n))
    (dν : EuclideanSpace ℝ (Fin p)) : (saddleMatrix M B A (kIeq • 1)).toEuclideanLin (eqPack dx dν)
      = eqPack (-M⁻¹.toEuclideanLin (B.toEuclideanLin dx + Aᵀ.toEuclideanLin dν))
        (kIeq • A.toEuclideanLin dx) := by
  have hmul : ∀ (C₁ : Matrix (Fin n) (Fin n) ℝ) (C₂ : Matrix (Fin n) (Fin p) ℝ)
      (C₃ : Matrix (Fin p) (Fin n) ℝ) (C₄ : Matrix (Fin p) (Fin p) ℝ),
      (Matrix.fromBlocks C₁ C₂ C₃ C₄).toEuclideanLin (eqPack dx dν) = eqPack
        (C₁.toEuclideanLin dx + C₂.toEuclideanLin dν) (C₃.toEuclideanLin dx + C₄.toEuclideanLin dν)
      := fun C₁ C₂ C₃ C₄ ↦ by
    ext (i | i) <;> simp [eqPack_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type]
  rw [saddleMatrix_def, hmul]; congr 1
  · rw [map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_toEuclideanLin_apply, map_add, neg_add]
  · simp [Matrix.smul_mul, Matrix.one_mul]
private lemma nonneg_smul_transpose_mul_self (A : Matrix (Fin p) (Fin n) ℝ) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ k • (Aᵀ * A) := by
  rw [Matrix.le_iff, sub_zero]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self A).smul hk
private lemma affine_saddle_bounds {ρ L aMax : ℝ} {A : Matrix (Fin p) (Fin n) ℝ} (haMax : 0 < aMax)
    (hA_hi : A * Aᵀ ≤ aMax • 1) {B : Matrix (Fin n) (Fin n) ℝ} (hB_symm : B.IsSymm)
    (hB_lo : ρ • 1 ≤ B) (hB_hi : B ≤ L • 1) {kPeq kDeq : ℝ} (hkP : 0 ≤ kPeq) (hkD : 0 ≤ kDeq) :
    (1 + kDeq • (Aᵀ * A)).IsSymm ∧ (B + kPeq • (Aᵀ * A)).IsSymm ∧
      (1 : ℝ) • 1 ≤ 1 + kDeq • (Aᵀ * A) ∧ 1 + kDeq • (Aᵀ * A) ≤ (1 + kDeq * aMax) • 1 ∧
      ρ • 1 ≤ B + kPeq • (Aᵀ * A) ∧ B + kPeq • (Aᵀ * A) ≤ (L + kPeq * aMax) • 1 := by
  have hAtA_symm : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAtA_hi := transpose_mul_self_le_smul_one_of_mul_transpose_le haMax.le hA_hi
  refine ⟨Matrix.isSymm_one.add (hAtA_symm.smul kDeq), hB_symm.add (hAtA_symm.smul kPeq),
    by simpa only [one_smul, add_zero] using add_le_add (le_rfl : (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      1) (nonneg_smul_transpose_mul_self A hkD), ?_,
    by simpa using add_le_add hB_lo (nonneg_smul_transpose_mul_self A hkP), ?_⟩
  · rw [add_smul, one_smul, ← smul_smul]; exact add_le_add le_rfl (Matrix.le_iff.mpr (by
      simpa only [smul_sub] using (Matrix.le_iff.mp hAtA_hi).smul hkD))
  · rw [add_smul, ← smul_smul]; exact add_le_add hB_hi (Matrix.le_iff.mpr (by
      simpa only [smul_sub] using (Matrix.le_iff.mp hAtA_hi).smul hkP))
theorem eqAffineMetricP_posDef {ρ L aMin aMax : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Matrix (Fin p) (Fin n) ℝ} (hA : Assumption1Eq ρ L aMin aMax f A) {kPeq kIeq kDeq : ℝ}
    (hkP : 0 ≤ kPeq) (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq) :
    (eqAffineMetricP A kDeq kIeq (eqAffineAlpha ρ L aMax kPeq kIeq)).PosDef := by
  obtain ⟨hc, hs, _, haMax, _, hA_hi⟩ := assumption1Eq_iff.mp hA
  obtain ⟨B₀, hB_symm, hB_lo, hB_hi, _⟩ := exists_symm_secant_of_isStronglyConvex_of_isLSmooth hc
    hs 0 0
  obtain ⟨_, _, hM_lo, _, hBp_lo, hBp_hi⟩ := affine_saddle_bounds haMax hA_hi hB_symm hB_lo hB_hi
    hkP hkD
  rw [eqAffineMetricP_eq_saddleMetricP A hkI, eqAffineAlpha_eq_saddleAlpha]
  exact saddleMetricP_posDef one_pos hc.pos (by linarith [hs.pos, mul_nonneg hkP haMax.le]) haMax
    hkI hkI hM_lo hBp_lo hBp_hi hA_hi le_rfl le_rfl
private lemma affine_sppid_inner_le [NeZero p] {ρ L aMin aMax : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    (hA : Assumption1Eq ρ L aMin aMax f A) (b : EuclideanSpace ℝ (Fin p)) {kPeq kIeq kDeq : ℝ}
    (hkP : 0 ≤ kPeq) (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq) (u v : EqState n p) :
    let P := eqAffineMetricP A kDeq kIeq (eqAffineAlpha ρ L aMax kPeq kIeq)
    let F := eqSPPIDField f (fun x ↦ A.toEuclideanLin x - b) kPeq kIeq kDeq
    ⟪u - v, P.toEuclideanLin (F u - F v)⟫ ≤
      -eqAffineRate aMin aMax kIeq kDeq (eqAffineAlpha ρ L aMax kPeq kIeq) *
        Matrix.weightedNorm P (u - v) ^ 2 := by
  intro P F; obtain ⟨hc, hs, haMin, haMax, hA_lo, hA_hi⟩ := assumption1Eq_iff.mp hA
  let dx := eqPrimal u - eqPrimal v; let dν := eqNu u - eqNu v
  obtain ⟨B, hB_symm, hB_lo, hB_hi, hB_sec⟩ :=
    exists_symm_secant_of_isStronglyConvex_of_isLSmooth hc hs (eqPrimal u) (eqPrimal v)
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + kDeq • (Aᵀ * A)
  let B' : Matrix (Fin n) (Fin n) ℝ := B + kPeq • (Aᵀ * A)
  have hM_eq := sppidMetricMatrix_linear A b (fun _ ↦ rfl) kDeq
  have hFu_sub : F u - F v = (saddleMatrix M B' A (kIeq • 1)).toEuclideanLin (u - v) := by
    rw [show u - v = eqPack dx dν by dsimp [dx, dν]; rw [eqPack_sub, eqPack_eta, eqPack_eta],
      saddleMatrix_toEuclideanLin_eqPack]
    conv_lhs => dsimp only [F]; rw [← eqPack_eta u, ← eqPack_eta v, eqSPPIDField_eqPack,
      eqSPPIDField_eqPack, ← eqPack_sub]
    congr 1
    · rw [eqSPPIDPrimalField_def, eqSPPIDPrimalField_def, hM_eq, hM_eq, jacobianMatrix_linear,
        jacobianMatrix_linear, neg_sub_neg, ← map_sub, ← map_neg]; congr 1; dsimp only [B', dx, dν]
      have h1 : B'.toEuclideanLin (eqPrimal u - eqPrimal v) = (gradient f (eqPrimal u) -
          gradient f (eqPrimal v)) + kPeq • Aᵀ.toEuclideanLin (A.toEuclideanLin (eqPrimal u -
            eqPrimal v)) := by
        dsimp only [B']; rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply,
          map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, hB_sec,
          Matrix.mul_toEuclideanLin_apply]
      rw [h1]; simp only [map_add, map_sub, map_smul]; module
    · rw [sppidEqDualField_def, sppidEqDualField_def]; dsimp only [dx]
      rw [← smul_sub, sub_sub_sub_cancel_right, ← map_sub]
  obtain ⟨hM_symm, hBp_symm, hM_lo, hM_hi, hBp_lo, hBp_hi⟩ :=
    affine_saddle_bounds haMax hA_hi hB_symm hB_lo hB_hi hkP hkD
  have hP_pd := eqAffineMetricP_posDef hA hkP hkI hkD
  have hsad := saddle_inner_le one_pos (by positivity : 0 < 1 + kDeq * aMax) hc.pos
    (by linarith [hs.pos, mul_nonneg hkP haMax.le]) haMin haMax hkI hkI hM_symm hBp_symm
    (Matrix.isSymm_one.smul kIeq) hM_lo hM_hi hBp_lo hBp_hi hA_lo hA_hi le_rfl le_rfl (u - v)
  rw [hFu_sub, ← Matrix.mul_toEuclideanLin_apply, Matrix.weightedNorm_sq_of_posSemidef
    hP_pd.posSemidef]
  simpa only [P, eqAffineMetricP_eq_saddleMetricP A hkI, eqAffineAlpha_eq_saddleAlpha,
    eqAffineRate_eq_saddleCeq] using hsad
/-- **Global exponential contractivity of SPPID under affine equality constraints**
(Theorem 4.1). -/
theorem riemannian_saddle_affine_contractivity [NeZero p] {ρ L aMin aMax : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    (hA : Assumption1Eq ρ L aMin aMax f A) (b : EuclideanSpace ℝ (Fin p))
    {kPeq kIeq kDeq : ℝ} (hkP : 0 ≤ kPeq) (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq) :
    let h := fun x ↦ A.toEuclideanLin x - b; let α := eqAffineAlpha ρ L aMax kPeq kIeq
    let cEq := eqAffineRate aMin aMax kIeq kDeq α; let P := eqAffineMetricP A kDeq kIeq α
    let F := eqSPPIDField f h kPeq kIeq kDeq
    P.PosDef ∧ 0 < α ∧ 0 < cEq ∧ ∀ z₁ z₂ : ℝ → EqState n p,
      (∀ t ≥ 0, HasDerivWithinAt z₁ (F (z₁ t)) (Set.Ici 0) t) →
      (∀ t ≥ 0, HasDerivWithinAt z₂ (F (z₂ t)) (Set.Ici 0) t) → ∀ t ≥ 0,
      Matrix.weightedNorm P (z₁ t - z₂ t) ≤
        Real.exp (-cEq * t) * Matrix.weightedNorm P (z₁ 0 - z₂ 0) := by
  intro h α cEq P F; obtain ⟨hc, hs, haMin, haMax, _, _⟩ := assumption1Eq_iff.mp hA
  have hα := eqAffineAlpha_pos hc.pos hs.pos haMax hkP hkI
  have hcEq := eqAffineRate_pos haMin haMax hkI hkD hα
  have hP := eqAffineMetricP_posDef hA hkP hkI hkD
  refine ⟨hP, hα, hcEq, fun z₁ z₂ hz₁ hz₂ t ht ↦ ?_⟩
  let e := eqStateFinEquiv n p; let P' := P.reindex finSumFinEquiv finSumFinEquiv
  let F' : EuclideanSpace ℝ (Fin (n + p)) → EuclideanSpace ℝ (Fin (n + p)) :=
    fun w ↦ e (F (e.symm w))
  have hz₁' : ∀ s ≥ 0, HasDerivWithinAt (fun r ↦ e (z₁ r)) (F' (e (z₁ s))) (Set.Ici 0) s :=
    fun s hs₀ ↦ (e.hasFDerivAt.comp_hasDerivWithinAt s (hz₁ s hs₀)).congr_deriv (by simp [F'])
  have hz₂' : ∀ s ≥ 0, HasDerivWithinAt (fun r ↦ e (z₂ r)) (F' (e (z₂ s))) (Set.Ici 0) s :=
    fun s hs₀ ↦ (e.hasFDerivAt.comp_hasDerivWithinAt s (hz₂ s hs₀)).congr_deriv (by simp [F'])
  have hinner' : ∀ u v, ⟪u - v, P'.toEuclideanLin (F' u - F' v)⟫ ≤
      -cEq * Matrix.weightedNorm P' (u - v) ^ 2 := fun u v ↦ by
    obtain ⟨u₀, rfl⟩ := e.surjective u; obtain ⟨v₀, rfl⟩ := e.surjective v
    simp only [F', e.symm_apply_apply, ← map_sub]
    rw [inner_reindex_eqStateFinEquiv, weightedNorm_reindex_eqStateFinEquiv hP.posSemidef]
    exact affine_sppid_inner_le hA b hkP hkI hkD u₀ v₀
  have hexp := weightedNorm_sub_le_exp_of_inner_le (posDef_reindex_finSumFinEquiv hP) cEq hz₁' hz₂'
    hinner' t ht
  rwa [← map_sub, ← map_sub, weightedNorm_reindex_eqStateFinEquiv hP.posSemidef,
    weightedNorm_reindex_eqStateFinEquiv hP.posSemidef] at hexp
/-- **`C²` logarithmic-norm form of Theorem `riemannian_saddle_affine_contractivity`**. -/
theorem riemannian_saddle_affine_infContracting [NeZero n] [NeZero p] {ρ L aMin aMax : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf₂ : ContDiff ℝ 2 f) {A : Matrix (Fin p) (Fin n) ℝ}
    (hA : Assumption1Eq ρ L aMin aMax f A) (b : EuclideanSpace ℝ (Fin p))
    {kPeq kIeq kDeq : ℝ} (hkP : 0 ≤ kPeq) (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq) :
    let h := fun x ↦ A.toEuclideanLin x - b; let α := eqAffineAlpha ρ L aMax kPeq kIeq
    let cEq := eqAffineRate aMin aMax kIeq kDeq α; let P := eqAffineMetricP A kDeq kIeq α
    let F := eqSPPIDField f h kPeq kIeq kDeq
    IsStronglyInfContractingOn (P.reindex finSumFinEquiv finSumFinEquiv) cEq Set.univ
      (fun _ w ↦ eqStateFinEquiv n p (F ((eqStateFinEquiv n p).symm w))) ∧
      ∀ z : EqState n p, weightedLogNormOn P (saddleMatrix (1 + kDeq • (Aᵀ * A))
        (Optimization.hessianMatrix f (eqPrimal z) + kPeq • (Aᵀ * A)) A (kIeq • 1)) ≤ -cEq := by
  intro h α cEq P F; obtain ⟨hc, hs, haMin, haMax, hA_lo, hA_hi⟩ := assumption1Eq_iff.mp hA
  have hα := eqAffineAlpha_pos hc.pos hs.pos haMax hkP hkI
  have hcEq := eqAffineRate_pos haMin haMax hkI hkD hα
  have hP := eqAffineMetricP_posDef hA hkP hkI hkD
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + kDeq • (Aᵀ * A)
  let Aclm := A.toEuclideanLin.toContinuousLinearMap
  let ATclm := Aᵀ.toEuclideanLin.toContinuousLinearMap
  let MinvClm := M⁻¹.toEuclideanLin.toContinuousLinearMap
  have hM_eq := sppidMetricMatrix_linear A b (fun _ ↦ rfl) kDeq
  have hgrad_cd : ContDiff ℝ 1 (gradient f) := contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_gradient hf₂.contDiffAt
  have hF_eq : F = fun y ↦ eqPackCLM n p (-MinvClm (gradient f (eqPrimal y) +
      ATclm (eqNu y + kPeq • (Aclm (eqPrimal y) - b))), kIeq • (Aclm (eqPrimal y) - b)) := by
    ext y k; dsimp only [F]; rw [eqSPPIDField_def, eqSPPIDPrimalField_def, hM_eq,
      jacobianMatrix_linear, sppidEqDualField_def, eqPackCLM_apply]; rfl
  have hh_cd : ContDiff ℝ 1 (fun y : EqState n p ↦ Aclm (eqPrimal y) - b) :=
    (Aclm.contDiff.comp eqPrimal.contDiff).sub contDiff_const
  have hF_cd : ContDiff ℝ 1 F := hF_eq ▸ (eqPackCLM n p).contDiff.comp ((MinvClm.contDiff.comp
    ((hgrad_cd.comp eqPrimal.contDiff).add (ATclm.contDiff.comp (eqNu.contDiff.add
      (hh_cd.const_smul kPeq))))).neg.prodMk (hh_cd.const_smul kIeq))
  have hF_fd : ∀ z : EqState n p, HasFDerivAt F (saddleMatrix M (Optimization.hessianMatrix f
      (eqPrimal z) + kPeq • (Aᵀ * A)) A (kIeq • 1)).toEuclideanLin.toContinuousLinearMap z :=
    fun z ↦ by
    have hh_fd : HasFDerivAt (fun y : EqState n p ↦ Aclm (eqPrimal y) - b) (Aclm.comp eqPrimal) z
        := (Aclm.hasFDerivAt.comp z eqPrimal.hasFDerivAt).sub_const b
    have hq_fd := ((hasFDerivAt_gradient hf₂.contDiffAt).comp z eqPrimal.hasFDerivAt).add
      (ATclm.hasFDerivAt.comp z (eqNu.hasFDerivAt.add (hh_fd.const_smul kPeq)))
    rw [hF_eq]; refine ((eqPackCLM n p).hasFDerivAt.comp z ((MinvClm.hasFDerivAt.comp z
      hq_fd).neg.prodMk (hh_fd.const_smul kIeq))).congr_fderiv
      (ContinuousLinearMap.ext fun dz ↦ ?_)
    conv_rhs => rw [LinearMap.coe_toContinuousLinearMap', ← eqPack_eta dz,
      saddleMatrix_toEuclideanLin_eqPack]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, eqPackCLM_apply]
    refine (eqPack_eq_iff _ _ _ _).mpr ⟨?_, rfl⟩
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, Aclm, ATclm,
      MinvClm, LinearMap.coe_toContinuousLinearMap', map_add Matrix.toEuclideanLin,
      LinearMap.add_apply, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
      Matrix.mul_toEuclideanLin_apply, map_add, map_smul]; abel
  have hlog : ∀ z : EqState n p, weightedLogNormOn P (saddleMatrix M (Optimization.hessianMatrix f
      (eqPrimal z) + kPeq • (Aᵀ * A)) A (kIeq • 1)) ≤ -cEq := fun z ↦ by
    obtain ⟨hM_symm, hBp_symm, hM_lo, hM_hi, hBp_lo, hBp_hi⟩ := affine_saddle_bounds haMax hA_hi
      (Optimization.hessianMatrix_isSymm (hf₂.contDiffAt (x := eqPrimal z)))
      (smul_one_le_hessianMatrix_of_isStronglyConvex hc hs.differentiable hf₂.contDiffAt)
      (hessianMatrix_le_smul_one_of_isLSmooth hs hf₂.contDiffAt) hkP hkD
    simpa only [P, cEq, α, eqAffineMetricP_eq_saddleMetricP A hkI, eqAffineAlpha_eq_saddleAlpha,
      eqAffineRate_eq_saddleCeq] using saddle_weightedLogNormOn_le one_pos
      (by positivity : 0 < 1 + kDeq * aMax) hc.pos (by linarith [hs.pos, mul_nonneg hkP haMax.le])
      haMin haMax hkI hkI hM_symm hBp_symm (Matrix.isSymm_one.smul kIeq) hM_lo hM_hi hBp_lo hBp_hi
      hA_lo hA_hi le_rfl le_rfl
  refine ⟨?_, hlog⟩; rw [isStronglyInfContractingOn_iff]
  refine ⟨posDef_reindex_finSumFinEquiv hP, hcEq, isOpen_univ, convex_univ,
    fun _ _ ↦ ((eqStateFinEquiv n p).contDiff.comp (hF_cd.comp
      (eqStateFinEquiv n p).symm.contDiff)).contDiffOn, fun _ _ w _ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (eqStateFinEquiv n p).surjective w
  rw [jacobianMatrix_conj_eqStateFinEquiv (hF_fd z)]
  exact weightedLogNorm_reindex_le_of_weightedLogNormOn_le hP (hlog z)
/-- **Global exponential convergence of all trajectories to the unique KKT point**
(`eq_constraints.tex:269`). -/
theorem riemannian_saddle_affine_global_exp_convergence [NeZero p] {ρ L aMin aMax : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin p) (Fin n) ℝ}
    (hA : Assumption1Eq ρ L aMin aMax f A) (b : EuclideanSpace ℝ (Fin p))
    {kPeq kIeq kDeq : ℝ} (hkP : 0 ≤ kPeq) (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq) :
    let h := fun x ↦ A.toEuclideanLin x - b; let α := eqAffineAlpha ρ L aMax kPeq kIeq
    let cEq := eqAffineRate aMin aMax kIeq kDeq α; let P := eqAffineMetricP A kDeq kIeq α
    ∃ xStar νStar, IsEqKKT f h xStar νStar ∧ ∀ z : ℝ → EqState n p,
      (∀ t ≥ 0, HasDerivWithinAt z (eqSPPIDField f h kPeq kIeq kDeq (z t)) (Set.Ici 0) t) →
      ∀ t ≥ 0, Matrix.weightedNorm P (z t - eqPack xStar νStar) ≤
        Real.exp (-cEq * t) * Matrix.weightedNorm P (z 0 - eqPack xStar νStar) := by
  intro h α cEq P
  obtain ⟨_, ⟨⟨xStar, νStar⟩, hkkt, _⟩⟩ := exists_unique_min_and_eqKKT_of_assumption1Eq hA b
  obtain ⟨hP, hα, hcEq, hcontr⟩ := riemannian_saddle_affine_contractivity hA b hkP hkI hkD
  have hF0 : eqSPPIDField f h kPeq kIeq kDeq (eqPack xStar νStar) = 0 :=
    (eqSPPIDPack_eq_zero_iff_isEqKKT f h hkI hkD xStar νStar).mpr hkkt
  exact ⟨xStar, νStar, hkkt, fun z hz t ht ↦ hcontr z (fun _ ↦ eqPack xStar νStar) hz
    (fun s _ ↦ by rw [hF0]; exact hasDerivWithinAt_const s _ _) t ht⟩
end AffineContractivity
/-! ### 3. Diagonal Quadratic Conditioning & Stiffness Compression (§4.1) -/
section DiagonalConditioning
/-- Quadratic objective `f(x) = (1/2) ‖x‖²` (`eq_constraints.tex:275`). -/
def diagQuadObj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
theorem diagQuadObj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    diagQuadObj n x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl
@[simp, grind =] theorem gradient_diagQuadObj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gradient (diagQuadObj n) x = x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_half_norm_sq x)).gradient
/-- Rectangular diagonal matrix `A ∈ ℝ^{p × n}` (`A_{i, i} = a_i`, `eq_constraints.tex:275`). -/
def diagRectMatrix {p n : ℕ} (a : Fin p → ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then a i else 0
theorem diagRectMatrix_def {p n : ℕ} (a : Fin p → ℝ) :
    diagRectMatrix (n := n) a = Matrix.of fun i j ↦ if i.1 = j.1 then a i else 0 := by rfl
@[simp, grind =] theorem diagRectMatrix_apply {p n : ℕ} (a : Fin p → ℝ) (i : Fin p) (j : Fin n) :
    diagRectMatrix a i j = if i.1 = j.1 then a i else 0 := by rfl
/-- Extended singular-value entry `â_j = a_j` for `j < p` and `0` for `j ≥ p`. -/
def diagEntry {p n : ℕ} (a : Fin p → ℝ) (j : Fin n) : ℝ := if hj : j.1 < p then a ⟨j.1, hj⟩ else 0
theorem diagEntry_def {p n : ℕ} (a : Fin p → ℝ) (j : Fin n) :
    diagEntry a j = if hj : j.1 < p then a ⟨j.1, hj⟩ else 0 := by rfl
@[simp, grind =] theorem diagEntry_lt {p n : ℕ} (a : Fin p → ℝ) {j : Fin n} (hj : j.1 < p) :
    diagEntry a j = a ⟨j.1, hj⟩ := by simp [diagEntry_def, hj]
@[simp, grind =] theorem diagEntry_ge {p n : ℕ} (a : Fin p → ℝ) {j : Fin n} (hj : p ≤ j.1) :
    diagEntry a j = 0 := by simp [diagEntry_def, not_lt.mpr hj]
/-- Diagonal metric entry `m_j = 1 + k_d^eq â_j²`. -/
def diagMetricEntry {p n : ℕ} (a : Fin p → ℝ) (kDeq : ℝ) (j : Fin n) : ℝ :=
  1 + kDeq * diagEntry a j ^ 2
theorem diagMetricEntry_def {p n : ℕ} (a : Fin p → ℝ) (kDeq : ℝ) (j : Fin n) :
    diagMetricEntry a kDeq j = 1 + kDeq * diagEntry a j ^ 2 := by rfl
/-- Closed-form primal KKT solution `x_j⋆ = b_j / a_j` (`j < p`), `0` (`j ≥ p`). -/
def diagPrimalStar {p n : ℕ} (a : Fin p → ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ if hj : j.1 < p then b ⟨j.1, hj⟩ / a ⟨j.1, hj⟩ else 0
theorem diagPrimalStar_def {p n : ℕ} (a : Fin p → ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    diagPrimalStar (n := n) a b =
      WithLp.toLp 2 fun j ↦ if hj : j.1 < p then b ⟨j.1, hj⟩ / a ⟨j.1, hj⟩ else 0 := by rfl
@[simp, grind =] theorem diagPrimalStar_apply {p n : ℕ} (a : Fin p → ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    diagPrimalStar (n := n) a b j = if hj : j.1 < p then b ⟨j.1, hj⟩ / a ⟨j.1, hj⟩ else 0 := by rfl
/-- Closed-form dual KKT multiplier `ν_i⋆ = -(b_i / a_i) / a_i = -x_i⋆ / a_i`. -/
def diagDualStar {p : ℕ} (a : Fin p → ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun i ↦ -(b i / a i) / a i
theorem diagDualStar_def {p : ℕ} (a : Fin p → ℝ) (b : EuclideanSpace ℝ (Fin p)) :
    diagDualStar a b = WithLp.toLp 2 fun i ↦ -(b i / a i) / a i := by rfl
@[simp, grind =] theorem diagDualStar_apply {p : ℕ} (a : Fin p → ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (i : Fin p) : diagDualStar a b i = -(b i / a i) / a i := by rfl
private lemma diagRectMatrix_toEuclideanLin_apply {p n : ℕ} (hp : p ≤ n) (a : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (diagRectMatrix a).toEuclideanLin x i = a i * x ⟨i.1, i.2.trans_le hp⟩ := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    diagRectMatrix_apply, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single ⟨i.1, i.2.trans_le hp⟩ fun j hj ↦ by
    simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]]; simp
private lemma diagRectMatrix_transpose_toEuclideanLin_apply {p n : ℕ} (a : Fin p → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (j : Fin n) : (diagRectMatrix (n := n) a)ᵀ.toEuclideanLin u j =
      if hj : j.1 < p then a ⟨j.1, hj⟩ * u ⟨j.1, hj⟩ else 0 := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, diagRectMatrix_apply, ite_mul, zero_mul]
  split_ifs with hj
  · rw [Fintype.sum_eq_single ⟨j.1, hj⟩ fun i hi ↦ by
      simp [show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]]; simp
  · exact Fintype.sum_eq_zero _ fun i : Fin p ↦ by simp [show i.1 ≠ j.1 from fun h ↦ hj (h ▸ i.2)]
theorem sppidMetricMatrix_diagRectMatrix {p n : ℕ} (a : Fin p → ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (kDeq : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sppidMetricMatrix (fun y ↦ (diagRectMatrix (n := n) a).toEuclideanLin y - b) kDeq x =
      Matrix.diagonal (diagMetricEntry a kDeq) := by
  rw [sppidMetricMatrix_linear (diagRectMatrix a) b (fun _ ↦ rfl)]; ext j k
  have hAtA : ((diagRectMatrix (n := n) a)ᵀ * diagRectMatrix a) j k =
      if j = k then diagEntry a j ^ 2 else 0 := by
    rw [Matrix.mul_apply]; by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, diagEntry_def]; split_ifs with hj
      · rw [Fintype.sum_eq_single ⟨j.1, hj⟩ fun i hi ↦ by
          simp [Matrix.transpose_apply, show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]]
        simp [Matrix.transpose_apply, sq]
      · rw [zero_pow two_ne_zero]; exact Fintype.sum_eq_zero _ fun i : Fin p ↦ by
          simp [Matrix.transpose_apply, show i.1 ≠ j.1 from fun h ↦ hj (h ▸ i.2)]
    · simp only [hjk, ↓reduceIte]; exact Fintype.sum_eq_zero _ fun i : Fin p ↦ by
        simp only [Matrix.transpose_apply, diagRectMatrix_apply]
        by_cases hij : i.1 = j.1
        · simp [hij, show j.1 ≠ k.1 from fun h ↦ hjk (Fin.ext h)]
        · simp [hij]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, hAtA, smul_eq_mul,
    Matrix.diagonal_apply, diagMetricEntry_def]; split_ifs <;> ring
theorem isEqKKT_diagQuad {p n : ℕ} (hp : p ≤ n) {a : Fin p → ℝ} (ha : ∀ i, a i ≠ 0)
    (b : EuclideanSpace ℝ (Fin p)) : IsEqKKT (diagQuadObj n)
      (fun x ↦ (diagRectMatrix (n := n) a).toEuclideanLin x - b)
      (diagPrimalStar a b) (diagDualStar a b) := by
  rw [isEqKKT_iff, jacobianMatrix_linear, gradient_diagQuadObj]; refine ⟨?_, ?_⟩
  · ext j; rw [PiLp.add_apply, PiLp.zero_apply, diagRectMatrix_transpose_toEuclideanLin_apply,
      diagPrimalStar_apply]; split_ifs with hj
    · rw [diagDualStar_apply]; field_simp [ha ⟨j.1, hj⟩]; ring
    · simp
  · ext i; rw [PiLp.sub_apply, PiLp.zero_apply, diagRectMatrix_toEuclideanLin_apply hp,
      diagPrimalStar_apply]; simp [i.2, mul_div_cancel₀ _ (ha i)]
/-- **Coupled first-order error ODEs of the diagonal quadratic system** (§4.1). -/
theorem diag_error_first_order_odes {p n : ℕ} (hp : p ≤ n) {a : Fin p → ℝ}
    (ha : ∀ i, a i ≠ 0) (b : EuclideanSpace ℝ (Fin p)) (kPeq kIeq : ℝ) {kDeq : ℝ}
    (hkD : 0 ≤ kDeq) {z : ℝ → EqState n p} {t : ℝ} (hz : HasDerivAt z (eqSPPIDField (diagQuadObj n)
      (fun x ↦ (diagRectMatrix (n := n) a).toEuclideanLin x - b) kPeq kIeq kDeq (z t)) t) :
    let ex : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ eqPrimal (z r) - diagPrimalStar a b
    let enu : ℝ → EuclideanSpace ℝ (Fin p) := fun r ↦ eqNu (z r) - diagDualStar a b
    (∀ i : Fin p, let j : Fin n := ⟨i.1, i.2.trans_le hp⟩
      HasDerivAt (fun r ↦ ex r j)
        (-((1 + kPeq * a i ^ 2) * ex t j + a i * enu t i) / (1 + kDeq * a i ^ 2)) t ∧
      HasDerivAt (fun r ↦ enu r i) (kIeq * a i * ex t j) t) ∧
    (∀ j : Fin n, p ≤ j.1 → HasDerivAt (fun r ↦ ex r j) (-ex t j) t) := by
  intro ex enu; let h := fun x ↦ (diagRectMatrix (n := n) a).toEuclideanLin x - b
  have hx_der : HasDerivAt (fun r ↦ eqPrimal (z r))
      (eqSPPIDPrimalField (diagQuadObj n) h kPeq kDeq (eqPrimal (z t)) (eqNu (z t))) t := by
    simpa [Function.comp_def] using eqPrimal.hasFDerivAt.comp_hasDerivAt t hz
  have hnu_der : HasDerivAt (fun r ↦ eqNu (z r)) (sppidEqDualField h kIeq (eqPrimal (z t))) t := by
    simpa [Function.comp_def] using eqNu.hasFDerivAt.comp_hasDerivAt t hz
  have hMinv : (sppidMetricMatrix h kDeq (eqPrimal (z t)))⁻¹ =
      Matrix.diagonal (fun j ↦ (diagMetricEntry a kDeq j)⁻¹) := by
    rw [sppidMetricMatrix_diagRectMatrix]; refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]; ext j k; by_cases hjk : j = k
    · subst hjk; have hm : 0 < diagMetricEntry a kDeq j := by rw [diagMetricEntry_def]; positivity
      simp [inv_mul_cancel₀ hm.ne']
    · simp [hjk]
  have hprim : ∀ j : Fin n, eqSPPIDPrimalField (diagQuadObj n) h kPeq kDeq (eqPrimal (z t))
      (eqNu (z t)) j = if hj : j.1 < p then -((1 + kPeq * a ⟨j.1, hj⟩ ^ 2) * ex t j +
        a ⟨j.1, hj⟩ * enu t ⟨j.1, hj⟩) / (1 + kDeq * a ⟨j.1, hj⟩ ^ 2) else -ex t j := fun j ↦ by
    have hdiag_app : ∀ v : EuclideanSpace ℝ (Fin n), (Matrix.diagonal fun k ↦
        (diagMetricEntry a kDeq k)⁻¹).toEuclideanLin v j = (diagMetricEntry a kDeq j)⁻¹ * v j :=
      fun v ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [eqSPPIDPrimalField_def, hMinv, jacobianMatrix_linear, gradient_diagQuadObj, PiLp.neg_apply,
      hdiag_app, PiLp.add_apply, diagRectMatrix_transpose_toEuclideanLin_apply, diagMetricEntry_def,
      diagEntry_def]
    split_ifs with hj
    · let i : Fin p := ⟨j.1, hj⟩; have hij : (⟨i.1, i.2.trans_le hp⟩ : Fin n) = j := Fin.ext rfl
      have hhi : h (eqPrimal (z t)) i = a i * ex t j := by
        dsimp only [h, ex]; rw [PiLp.sub_apply, diagRectMatrix_toEuclideanLin_apply hp, hij,
          PiLp.sub_apply, diagPrimalStar_apply]; simp only [hj, ↓reduceDIte]
        change a i * _ - b i = a i * (_ - b i / a i); field_simp [ha i]
      have hex_j : eqPrimal (z t) j = ex t j + b i / a i := by
        dsimp only [ex]; rw [PiLp.sub_apply, diagPrimalStar_apply]; simp only [hj, ↓reduceDIte]
        change _ = (_ - b i / a i) + b i / a i; ring
      have henu_i : eqNu (z t) i = enu t i - (b i / a i) / a i := by
        dsimp only [enu]; rw [PiLp.sub_apply, diagDualStar_apply]; ring
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; change -((1 + kDeq * a i ^ 2)⁻¹ *
        (eqPrimal (z t) j + a i * (eqNu (z t) i + kPeq * h (eqPrimal (z t)) i))) = _
      rw [hhi, hex_j, henu_i]; have hm : 0 < 1 + kDeq * a i ^ 2 := by positivity
      field_simp [ha i, hm.ne']; ring
    · dsimp only [ex]; rw [PiLp.sub_apply, diagPrimalStar_apply]; simp [hj]
  refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
  · intro j; have hj_lt : j.1 < p := i.2; have hij : (⟨j.1, hj_lt⟩ : Fin p) = i := Fin.ext rfl
    refine ⟨(((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hx_der).sub_const
      _).congr_deriv (by change eqSPPIDPrimalField _ h _ _ _ _ j = _; simp [hprim j, hj_lt, hij]),
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hnu_der).sub_const
        _).congr_deriv ?_⟩
    change sppidEqDualField h kIeq (eqPrimal (z t)) i = kIeq * a i * ex t j
    rw [sppidEqDualField_def, PiLp.smul_apply, smul_eq_mul]; dsimp only [h, ex, j]
    rw [PiLp.sub_apply, diagRectMatrix_toEuclideanLin_apply hp, PiLp.sub_apply,
      diagPrimalStar_apply]; simp only [i.2, ↓reduceDIte]; change kIeq * (a i * _ - b i) = _
    field_simp [ha i]
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hx_der).sub_const
      _).congr_deriv (by
        change eqSPPIDPrimalField _ h _ _ _ _ j = _; simp [hprim j, not_lt.mpr hj])
/-- **Second-order damped harmonic oscillator ODE** (`eq_constraints.tex:282–284`). -/
theorem diag_error_second_order_ode {p n : ℕ} (hp : p ≤ n) {a : Fin p → ℝ}
    (ha : ∀ i, a i ≠ 0) (b : EuclideanSpace ℝ (Fin p)) (kPeq kIeq : ℝ) {kDeq : ℝ}
    (hkD : 0 ≤ kDeq) {z : ℝ → EqState n p} (hz : ∀ t, HasDerivAt z (eqSPPIDField (diagQuadObj n)
      (fun x ↦ (diagRectMatrix (n := n) a).toEuclideanLin x - b) kPeq kIeq kDeq (z t)) t)
    (j : Fin n) (t : ℝ) :
    let exj : ℝ → ℝ := fun r ↦ (eqPrimal (z r) - diagPrimalStar (n := n) a b) j
    DifferentiableAt ℝ (deriv exj) t ∧ diagMetricEntry a kDeq j * deriv (deriv exj) t +
      (1 + kPeq * diagEntry a j ^ 2) * deriv exj t + kIeq * diagEntry a j ^ 2 * exj t = 0 := by
  intro exj; by_cases hj : j.1 < p
  · let i : Fin p := ⟨j.1, hj⟩; have hij : (⟨i.1, i.2.trans_le hp⟩ : Fin n) = j := Fin.ext rfl
    let enui : ℝ → ℝ := fun r ↦ (eqNu (z r) - diagDualStar a b) i
    have h1 : ∀ r, HasDerivAt exj
        (-((1 + kPeq * a i ^ 2) * exj r + a i * enui r) / (1 + kDeq * a i ^ 2)) r := fun r ↦ by
      simpa only [hij] using ((diag_error_first_order_odes hp ha b kPeq kIeq hkD (hz r)).1 i).1
    have h2 : HasDerivAt enui (kIeq * a i * exj t) t := by
      simpa only [hij] using ((diag_error_first_order_odes hp ha b kPeq kIeq hkD (hz t)).1 i).2
    have hm : 0 < 1 + kDeq * a i ^ 2 := by positivity
    have hd2 := ((((h1 t).const_mul (1 + kPeq * a i ^ 2)).add (h2.const_mul (a i))).neg.div_const
      (1 + kDeq * a i ^ 2)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ (h1 r).deriv)
    refine ⟨hd2.differentiableAt, ?_⟩
    rw [hd2.deriv, ← (h1 t).deriv, diagMetricEntry_def, diagEntry_lt a hj]
    change (1 + kDeq * a i ^ 2) * _ + (1 + kPeq * a i ^ 2) * deriv exj t +
      kIeq * a i ^ 2 * exj t = 0; field_simp [hm.ne']; ring
  · have hge : p ≤ j.1 := le_of_not_gt hj
    have h1 : ∀ r, HasDerivAt exj (-exj r) r := fun r ↦
      (diag_error_first_order_odes hp ha b kPeq kIeq hkD (hz r)).2 j hge
    have hd2 := (h1 t).neg.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ (h1 r).deriv)
    refine ⟨hd2.differentiableAt, ?_⟩
    rw [hd2.deriv, ← (h1 t).deriv, diagMetricEntry_def, diagEntry_ge a hge]; ring
/-- Undamped natural frequency `ω_j(k_d^eq)` (`eq_constraints.tex:287`). -/
def diagModeFreq (a kIeq kDeq : ℝ) : ℝ := a * Real.sqrt (kIeq / (1 + kDeq * a ^ 2))
theorem diagModeFreq_def (a kIeq kDeq : ℝ) :
    diagModeFreq a kIeq kDeq = a * Real.sqrt (kIeq / (1 + kDeq * a ^ 2)) := by rfl
/-- At `k_d^eq = 0`, `ω_max / ω_min = a_max / a_min` (`eq_constraints.tex:291`). -/
theorem diagModeFreq_ratio_zero {aMin aMax kIeq : ℝ} (haMin : 0 < aMin) (hkI : 0 < kIeq) :
    diagModeFreq aMax kIeq 0 / diagModeFreq aMin kIeq 0 = aMax / aMin := by
  simp only [diagModeFreq_def, zero_mul, add_zero, div_one]
  field_simp [haMin.ne', (Real.sqrt_pos.mpr hkI).ne']
theorem tendsto_sqrt_mul_diagModeFreq_atTop {a kIeq : ℝ} (ha : 0 < a) (hkI : 0 < kIeq) :
    Tendsto (fun kDeq : ℝ ↦ Real.sqrt kDeq * diagModeFreq a kIeq kDeq) atTop
      (𝓝 (Real.sqrt kIeq)) := by
  have hden : Tendsto (fun kDeq : ℝ ↦ (kDeq * a ^ 2)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_inv_atTop_zero.comp (Filter.Tendsto.atTop_mul_const (sq_pos_of_pos ha)
      tendsto_id)).add tendsto_const_nhds
  have hlim : Tendsto (fun kDeq : ℝ ↦ Real.sqrt (kIeq / ((kDeq * a ^ 2)⁻¹ + 1))) atTop
      (𝓝 (Real.sqrt (kIeq / (0 + 1)))) := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_const_nhds.div hden (by norm_num))
  rw [zero_add, div_one] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with kDeq hkD
  rw [diagModeFreq_def, show Real.sqrt kDeq * (a * Real.sqrt (kIeq / (1 + kDeq * a ^ 2))) =
    (Real.sqrt kDeq * Real.sqrt (a ^ 2)) * Real.sqrt (kIeq / (1 + kDeq * a ^ 2)) by
      rw [Real.sqrt_sq ha.le]; ring, ← Real.sqrt_mul hkD.le, ← Real.sqrt_mul (by positivity)]
  congr 1; have hka : 0 < kDeq * a ^ 2 := by positivity
  have h1ka : 0 < 1 + kDeq * a ^ 2 := by positivity
  field_simp [hka.ne', h1ka.ne']
/-- **Stiffness and frequency-spread compression as `k_d^eq → ∞`** (`eq_constraints.tex:291`). -/
theorem tendsto_diagModeFreq_ratio_atTop {aMin aMax kIeq : ℝ} (haMin : 0 < aMin)
    (haMax : 0 < aMax) (hkI : 0 < kIeq) :
    Tendsto (fun kDeq : ℝ ↦ diagModeFreq aMax kIeq kDeq / diagModeFreq aMin kIeq kDeq) atTop
      (𝓝 1) := by
  have hsq_ne : Real.sqrt kIeq ≠ 0 := (Real.sqrt_pos.mpr hkI).ne'
  have hdiv := (tendsto_sqrt_mul_diagModeFreq_atTop haMax hkI).div
    (tendsto_sqrt_mul_diagModeFreq_atTop haMin hkI) hsq_ne
  rw [div_self hsq_ne] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with kDeq hkD
  exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr hkD).ne'
end DiagonalConditioning
/-! ### 4. Local Exponential Stability for Non-Affine Constraints (Theorem 4.2) -/
section LocalExponentialStability
open scoped Matrix.Norms.L2Operator
variable {n p : ℕ}
/-- Unit sphere `{v ∈ ker J_h(x⋆) | ‖v‖ = 1}` of the linearized constraint kernel. -/
def soscSphere (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | (jacobianMatrix h xStar).toEuclideanLin v = 0 ∧ ‖v‖ = 1}
theorem soscSphere_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) : soscSphere h xStar =
      {v | (jacobianMatrix h xStar).toEuclideanLin v = 0 ∧ ‖v‖ = 1} := by rfl
@[simp, grind =] theorem mem_soscSphere_iff {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ
    (Fin p)} {xStar v : EuclideanSpace ℝ (Fin n)} :
    v ∈ soscSphere h xStar ↔ (jacobianMatrix h xStar).toEuclideanLin v = 0 ∧ ‖v‖ = 1 := by rfl
/-- Minimum SOSC curvature `λ_sosc` (`eq_constraints.tex:321`). -/
def soscLambda (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ
    (Fin p)) (xStar : EuclideanSpace ℝ (Fin n)) (νStar : EuclideanSpace ℝ (Fin p)) : ℝ :=
  @dite ℝ (soscSphere h xStar).Nonempty (Classical.propDecidable _) (fun _ ↦ sInf ((fun v ↦
    ⟪v, (eqLagrangianHessian f h xStar νStar).toEuclideanLin v⟫) '' soscSphere h xStar))
    (fun _ ↦ 0)
theorem soscLambda_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin n)) (νStar : EuclideanSpace ℝ
    (Fin p)) : soscLambda f h xStar νStar = @dite ℝ (soscSphere h xStar).Nonempty
      (Classical.propDecidable _) (fun _ ↦ sInf ((fun v ↦ ⟪v, (eqLagrangianHessian f h xStar
        νStar).toEuclideanLin v⟫) '' soscSphere h xStar)) (fun _ ↦ 0) := by rfl
theorem soscLambda_eq_sInf {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    (νStar : EuclideanSpace ℝ (Fin p)) (hne : (soscSphere h xStar).Nonempty) :
    soscLambda f h xStar νStar = sInf ((fun v ↦ ⟪v,
      (eqLagrangianHessian f h xStar νStar).toEuclideanLin v⟫) '' soscSphere h xStar) := by
  rw [soscLambda_def, dite_eq_left_of_eq_true (eq_true hne)]
theorem soscSphere_nonempty_of_lt (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (hp : p < n) : (soscSphere h xStar).Nonempty := by
  let J := (jacobianMatrix h xStar).toEuclideanLin
  have hrk := LinearMap.finrank_range_add_finrank_ker J
  have hr_le : Module.finrank ℝ (LinearMap.range J) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.finrank_le _
  rw [finrank_euclideanSpace_fin] at hrk hr_le
  have hker_ne : LinearMap.ker J ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hrk; omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  exact ⟨‖w‖⁻¹ • w, by rw [map_smul, LinearMap.mem_ker.mp hw_ker, smul_zero],
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']⟩
theorem soscLambda_pos_and_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    {νStar : EuclideanSpace ℝ (Fin p)} (hp : p < n) (hsosc : HasEqSOSC f h xStar νStar) :
    0 < soscLambda f h xStar νStar ∧ ∀ v : EuclideanSpace ℝ (Fin n),
      (jacobianMatrix h xStar).toEuclideanLin v = 0 → soscLambda f h xStar νStar * ‖v‖ ^ 2 ≤
        ⟪v, (eqLagrangianHessian f h xStar νStar).toEuclideanLin v⟫ := by
  let H := eqLagrangianHessian f h xStar νStar
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ ⟪v, H.toEuclideanLin v⟫
  have hq_cont : Continuous q :=
    continuous_id.inner H.toEuclideanLin.toContinuousLinearMap.continuous
  have hS_comp : IsCompact (soscSphere h xStar) := by
    rw [show soscSphere h xStar = ((jacobianMatrix h xStar).toEuclideanLin ⁻¹' {0}) ∩
      Metric.sphere 0 1 by ext v; simp [soscSphere_def]]
    exact (isCompact_sphere 0 1).inter_left (isClosed_singleton.preimage
      (jacobianMatrix h xStar).toEuclideanLin.toContinuousLinearMap.continuous)
  have hne := soscSphere_nonempty_of_lt h xStar hp
  obtain ⟨v₀, hv₀, hmin⟩ := hS_comp.exists_isMinOn hne hq_cont.continuousOn
  have hlam_eq : soscLambda f h xStar νStar = q v₀ := by
    rw [soscLambda_eq_sInf νStar hne]
    exact le_antisymm (csInf_le ⟨q v₀, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩ ⟨v₀, hv₀, rfl⟩)
      (le_csInf ⟨q v₀, v₀, hv₀, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmin hu))
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by have := hv₀.2; simp [h0] at this
  refine ⟨hlam_eq ▸ (hasEqSOSC_iff f h xStar νStar).mp hsosc v₀ hv₀.1 hv₀_ne, fun v hv_ker ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_mem : ‖v‖⁻¹ • v ∈ soscSphere h xStar := ⟨by simp [hv_ker],
      by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']⟩
    have hle : soscLambda f h xStar νStar ≤ q (‖v‖⁻¹ • v) := hlam_eq ▸ hmin hu_mem
    have hq_scale : q (‖v‖⁻¹ • v) = q v / ‖v‖ ^ 2 := by
      dsimp only [q]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
    rwa [hq_scale, div_mul_cancel₀ _ (sq_pos_of_pos hnv).ne'] at hmul
theorem eqLagrangianHessian_isSymm {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hh₂ : ContDiffAt ℝ 2 h xStar)
    (νStar : EuclideanSpace ℝ (Fin p)) : (eqLagrangianHessian f h xStar νStar).IsSymm := by
  rw [eqLagrangianHessian_def]; refine (Optimization.hessianMatrix_isSymm hf₂).add ?_
  rw [Matrix.IsSymm, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    have hhi : ContDiffAt ℝ 2 (fun y ↦ h y i) xStar :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp xStar hh₂
    rw [Matrix.transpose_smul]
    exact congrArg (νStar i • ·) (Optimization.hessianMatrix_isSymm hhi).eq
theorem eqLagrangianHessian_isHermitian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hh₂ : ContDiffAt ℝ 2 h xStar)
    (νStar : EuclideanSpace ℝ (Fin p)) : (eqLagrangianHessian f h xStar νStar).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (eqLagrangianHessian_isSymm hf₂ hh₂ νStar)
/-- Threshold proportional gain `k̄` (`eq_constraints.tex:322`). -/
def soscThresholdK [NeZero n] [NeZero p] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin n))
    (νStar : EuclideanSpace ℝ (Fin p)) : ℝ := let H := eqLagrangianHessian f h xStar νStar
  @dite ℝ H.IsHermitian (Classical.propDecidable _) (fun hH ↦ max 0 ((2 * ‖H‖ ^ 2 /
    soscLambda f h xStar νStar - hH.minEigenvalue) / (eqGram_isHermitian h xStar).minEigenvalue))
    (fun _ ↦ 0)
theorem soscThresholdK_def [NeZero n] [NeZero p] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin n))
    (νStar : EuclideanSpace ℝ (Fin p)) : soscThresholdK f h xStar νStar = @dite ℝ
      (eqLagrangianHessian f h xStar νStar).IsHermitian (Classical.propDecidable _) (fun hH ↦ max 0
      ((2 * ‖eqLagrangianHessian f h xStar νStar‖ ^ 2 / soscLambda f h xStar νStar -
        hH.minEigenvalue) / (eqGram_isHermitian h xStar).minEigenvalue)) (fun _ ↦ 0) := by rfl
theorem soscThresholdK_eq [NeZero n] [NeZero p] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hh₂ : ContDiffAt ℝ 2 h xStar)
    (νStar : EuclideanSpace ℝ (Fin p)) : soscThresholdK f h xStar νStar = max 0
      ((2 * ‖eqLagrangianHessian f h xStar νStar‖ ^ 2 / soscLambda f h xStar νStar -
        (eqLagrangianHessian_isHermitian hf₂ hh₂ νStar).minEigenvalue) /
        (eqGram_isHermitian h xStar).minEigenvalue) := by
  rw [soscThresholdK_def,
    dite_eq_left_of_eq_true (eq_true (eqLagrangianHessian_isHermitian hf₂ hh₂ νStar))]
private lemma posDef_eigenvalue_loewner_bounds {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM_pd : M.PosDef) : 0 < hM_pd.isHermitian.minEigenvalue ∧
      0 < hM_pd.isHermitian.maxEigenvalue ∧
      hM_pd.isHermitian.minEigenvalue • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M ∧
      M ≤ hM_pd.isHermitian.maxEigenvalue • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hM := hM_pd.isHermitian
  refine ⟨hM_pd.minEigenvalue_pos, hM_pd.minEigenvalue_pos.trans_le
    hM.minEigenvalue_le_maxEigenvalue, ?_, ?_⟩
  · rw [Matrix.le_iff_forall_inner_toEuclideanLin_le
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul _)) hM]; intro u
    rw [show (hM.minEigenvalue • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u =
        hM.minEigenvalue • u from by ext i; simp [Matrix.toEuclideanLin],
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    simpa only [RCLike.re_to_real] using hM.minEigenvalue_mul_norm_sq_le_re_inner u
  · rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hM
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul _))]; intro u
    rw [show (hM.maxEigenvalue • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u =
        hM.maxEigenvalue • u from by ext i; simp [Matrix.toEuclideanLin],
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    simpa only [RCLike.re_to_real] using hM.re_inner_le_maxEigenvalue_mul_norm_sq u
private lemma gram_minEigenvalue_mul_norm_transpose_sq_le [NeZero p] {J : Matrix (Fin p) (Fin n) ℝ}
    (hG_pd : (J * Jᵀ).PosDef) (w : EuclideanSpace ℝ (Fin p)) :
    hG_pd.isHermitian.minEigenvalue * ‖Jᵀ.toEuclideanLin w‖ ^ 2 ≤
      ‖(J * Jᵀ).toEuclideanLin w‖ ^ 2 := by
  let G := J * Jᵀ; have hG := hG_pd.isHermitian; let R := CFC.sqrt G
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG_pd.posSemidef.nonneg
  have hcongr := transpose_mul_mul_mono (posDef_eigenvalue_loewner_bounds hG_pd).2.2.1 R
  rw [hR_symm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRR,
    show R * G * R = G * G by rw [← hRR]; simp only [Matrix.mul_assoc]] at hcongr
  have hG_symm := Matrix.isHermitian_iff_isSymm.mp hG
  have hw := (Matrix.le_iff_forall_inner_toEuclideanLin_le
    (Matrix.isHermitian_iff_isSymm.mpr (hG_symm.smul _)) (Matrix.isHermitian_iff_isSymm.mpr
      (by rw [Matrix.IsSymm, Matrix.transpose_mul, hG_symm.eq]))).mp hcongr w
  have hGw : hG_pd.isHermitian.minEigenvalue * ⟪w, G.toEuclideanLin w⟫ =
      hG_pd.isHermitian.minEigenvalue * ‖Jᵀ.toEuclideanLin w‖ ^ 2 := by
    dsimp only [G]; rw [Matrix.mul_toEuclideanLin_apply,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_self_eq_norm_sq]
  have hGGw : ⟪w, (G * G).toEuclideanLin w⟫ = ‖G.toEuclideanLin w‖ ^ 2 := by
    rw [Matrix.mul_toEuclideanLin_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose, hG_symm.eq,
      real_inner_self_eq_norm_sq]
  rw [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, real_inner_smul_right] at hw
  dsimp only [G] at hw hGGw; linarith
private lemma posDef_of_symm_inner_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (hpos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪v, M.toEuclideanLin v⟫) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ M *ᵥ x = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫ from by
    rw [star_trivial, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl]
  exact hpos (WithLp.toLp 2 x) fun h0 ↦ hx (congrArg WithLp.ofLp h0)
/-- **Positive definiteness of `B⋆ = ∇²_x L(z⋆) + k_p^eq J_h(x⋆)ᵀ J_h(x⋆)` for `k_p^eq > k̄`**
(`eq_constraints.tex:337–350`). -/
theorem posDef_augmented_hessian_of_sosc [NeZero n] [NeZero p] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    {νStar : EuclideanSpace ℝ (Fin p)} (hp : p < n) (hf₂ : ContDiffAt ℝ 2 f xStar)
    (hh₂ : ContDiffAt ℝ 2 h xStar) (hlicq : HasEqLICQ h xStar) (hsosc : HasEqSOSC f h xStar νStar)
    {kPeq : ℝ} (hkP : soscThresholdK f h xStar νStar < kPeq) :
    (eqLagrangianHessian f h xStar νStar +
      kPeq • ((jacobianMatrix h xStar)ᵀ * jacobianMatrix h xStar)).PosDef := by
  let J := jacobianMatrix h xStar; let H := eqLagrangianHessian f h xStar νStar
  have hH_symm := eqLagrangianHessian_isSymm hf₂ hh₂ νStar
  have hH := eqLagrangianHessian_isHermitian hf₂ hh₂ νStar
  have hG_pd := hlicq.posDef_mul_transpose; have hG := eqGram_isHermitian h xStar
  have hGu := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
  obtain ⟨hlam_pos, hlam_le⟩ := soscLambda_pos_and_le hp hsosc
  rw [soscThresholdK_eq hf₂ hh₂ νStar, max_lt_iff] at hkP; obtain ⟨hkP_pos, hkP_gt⟩ := hkP
  have hcoef_pos : 0 < hH.minEigenvalue + kPeq * hG.minEigenvalue -
      2 * ‖H‖ ^ 2 / soscLambda f h xStar νStar := by
    have h1 := (div_lt_iff₀ hG_pd.minEigenvalue_pos).mp hkP_gt; linarith
  refine posDef_of_symm_inner_pos (hH_symm.add ((by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose] :
      (Jᵀ * J).IsSymm).smul _)) fun v hv_ne ↦ ?_
  let v₀ := (eqKerProjector h xStar).toEuclideanLin v
  let w := ((J * Jᵀ)⁻¹ * J).toEuclideanLin v; let v₁ := Jᵀ.toEuclideanLin w
  have hv_decomp : v = v₀ + v₁ := by
    dsimp only [v₀, v₁, w, J]; rw [eqKerProjector_def, map_sub Matrix.toEuclideanLin,
      LinearMap.sub_apply, ← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [h1]; abel
  have hJv₀ : J.toEuclideanLin v₀ = 0 := by
    dsimp only [v₀]; rw [← Matrix.mul_toEuclideanLin_apply,
      jacobianMatrix_mul_eqKerProjector hlicq, Matrix.toEuclideanLin.map_zero,
      LinearMap.zero_apply]
  have horth : ⟪v₀, v₁⟫ = 0 := by
    dsimp only [v₁]; rw [Matrix.inner_toEuclideanLin_eq_inner_transpose,
      Matrix.transpose_transpose, hJv₀, inner_zero_left]
  have hv_pyth : ‖v‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
    rw [hv_decomp, norm_add_sq_real, horth, mul_zero, add_zero]
  have hJv_eq : J.toEuclideanLin v = (J * Jᵀ).toEuclideanLin w := by
    dsimp only [w]; rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (J * Jᵀ) hGu, Matrix.one_mul]
  have hJ_lb : hG.minEigenvalue * ‖v₁‖ ^ 2 ≤ ⟪v, (Jᵀ * J).toEuclideanLin v⟫ := by
    rw [Matrix.mul_toEuclideanLin_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      Matrix.transpose_transpose, real_inner_self_eq_norm_sq, hJv_eq]
    exact gram_minEigenvalue_mul_norm_transpose_sq_le hG_pd w
  have hv₀_lb := hlam_le v₀ hJv₀
  have hv₁_lb : hH.minEigenvalue * ‖v₁‖ ^ 2 ≤ ⟪v₁, H.toEuclideanLin v₁⟫ := by
    simpa only [RCLike.re_to_real] using hH.minEigenvalue_mul_norm_sq_le_re_inner v₁
  have hcross : -(soscLambda f h xStar νStar / 2 * ‖v₀‖ ^ 2 +
      2 * ‖H‖ ^ 2 / soscLambda f h xStar νStar * ‖v₁‖ ^ 2) ≤ 2 * ⟪v₀, H.toEuclideanLin v₁⟫ := by
    have hcs : -2 * (‖H‖ * ‖v₀‖ * ‖v₁‖) ≤ 2 * ⟪v₀, H.toEuclideanLin v₁⟫ := by
      linarith [neg_le_of_abs_le ((abs_real_inner_le_norm v₀ _).trans
        (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le H v₁) (norm_nonneg v₀)))]
    have hy : 0 ≤ (soscLambda f h xStar νStar * ‖v₀‖ - 2 * ‖H‖ * ‖v₁‖) ^ 2 /
        (2 * soscLambda f h xStar νStar) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (soscLambda f h xStar νStar * ‖v₀‖ - 2 * ‖H‖ * ‖v₁‖) ^ 2 /
        (2 * soscLambda f h xStar νStar) = soscLambda f h xStar νStar / 2 * ‖v₀‖ ^ 2 -
          2 * (‖H‖ * ‖v₀‖ * ‖v₁‖) + 2 * ‖H‖ ^ 2 / soscLambda f h xStar νStar * ‖v₁‖ ^ 2 := by
      field_simp [hlam_pos.ne']; ring
    linarith
  have hexp : ⟪v, (H + kPeq • (Jᵀ * J)).toEuclideanLin v⟫ = ⟪v₀, H.toEuclideanLin v₀⟫ +
      2 * ⟪v₀, H.toEuclideanLin v₁⟫ + ⟪v₁, H.toEuclideanLin v₁⟫ +
      kPeq * ⟪v, (Jᵀ * J).toEuclideanLin v⟫ := by
    have hsym : ⟪v₁, H.toEuclideanLin v₀⟫ = ⟪v₀, H.toEuclideanLin v₁⟫ := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, hH_symm.eq, real_inner_comm]
    rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right,
      map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, real_inner_smul_right]
    conv_lhs => enter [1]; rw [hv_decomp]
    simp only [map_add, inner_add_left, inner_add_right, hsym]; ring
  have hv_pos : 0 < ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := hv_pyth ▸ sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hkJ := mul_le_mul_of_nonneg_left hJ_lb hkP_pos.le
  rw [hexp]; by_cases hv₁0 : ‖v₁‖ ^ 2 = 0
  · nlinarith [mul_pos (half_pos hlam_pos) (by linarith : 0 < ‖v₀‖ ^ 2)]
  · nlinarith [mul_pos hcoef_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hv₁0)), sq_nonneg ‖v₀‖]
/-- **Linearization of `eqSPPIDField` at a KKT point** (`eq_constraints.tex:328–359`). -/
theorem hasFDerivAt_eqSPPIDField_kkt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    {νStar : EuclideanSpace ℝ (Fin p)} (hf₂ : ContDiffAt ℝ 2 f xStar)
    (hh₂ : ContDiffAt ℝ 2 h xStar) (hkkt : IsEqKKT f h xStar νStar) (kPeq kIeq : ℝ)
    {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    let MStar := sppidMetricMatrix h kDeq xStar
    let BStar := eqLagrangianHessian f h xStar νStar +
      kPeq • ((jacobianMatrix h xStar)ᵀ * jacobianMatrix h xStar)
    HasFDerivAt (eqSPPIDField f h kPeq kIeq kDeq)
      (saddleMatrix MStar BStar (jacobianMatrix h xStar)
        (kIeq • 1)).toEuclideanLin.toContinuousLinearMap (eqPack xStar νStar) := by
  intro MStar BStar; let zStar := eqPack xStar νStar
  have hprim : eqPrimal zStar = xStar := eqPrimal_eqPack xStar νStar
  obtain ⟨hstat, hh0⟩ := (isEqKKT_iff f h xStar νStar).mp hkkt
  have hh_fd : HasFDerivAt h (jacobianMatrix h xStar).toEuclideanLin.toContinuousLinearMap xStar :=
    (hh₂.differentiableAt (by decide)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦
      (jacobianMatrix_toEuclideanLin_apply (hh₂.differentiableAt (by decide)) v).symm)
  have hh_fd_z : HasFDerivAt (fun z : EqState n p ↦ h (eqPrimal z))
      ((jacobianMatrix h xStar).toEuclideanLin.toContinuousLinearMap.comp eqPrimal) zStar := by
    have hh_fd' : HasFDerivAt h (jacobianMatrix h xStar).toEuclideanLin.toContinuousLinearMap
        (eqPrimal zStar) := by
      convert hh_fd using 1
    exact hh_fd'.comp zStar eqPrimal.hasFDerivAt
  let q : EqState n p → EuclideanSpace ℝ (Fin n) := fun z ↦ gradient f (eqPrimal z) +
    ∑ i : Fin p, (eqNu z i + kPeq * h (eqPrimal z) i) • gradient (fun y ↦ h y i) (eqPrimal z)
  have hq_eq : ∀ z, gradient f (eqPrimal z) + (jacobianMatrix h (eqPrimal z))ᵀ.toEuclideanLin
      (eqNu z + kPeq • h (eqPrimal z)) = q z := fun z ↦ by
    dsimp only [q]; rw [jacobianMatrix_transpose_toEuclideanLin_eq_sum]; rfl
  have hq_zero : q zStar = 0 := by
    rw [← hq_eq zStar, hprim, eqNu_eqPack, hh0, smul_zero, add_zero]; exact hstat
  let D : EqState n p →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    eqNu + kPeq • ((jacobianMatrix h xStar).toEuclideanLin.toContinuousLinearMap.comp eqPrimal)
  have hterm : ∀ i : Fin p, HasFDerivAt (fun z : EqState n p ↦ (eqNu z i + kPeq * h (eqPrimal z) i)
      • gradient (fun y ↦ h y i) (eqPrimal z))
      (νStar i • ((Optimization.hessianMatrix (fun y ↦ h y i)
        xStar).toEuclideanLin.toContinuousLinearMap.comp eqPrimal) +
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp D).smulRight (gradient (fun y ↦ h y i) xStar))
      zStar := fun i ↦ by
    have hhi : ContDiffAt ℝ 2 (fun y ↦ h y i) xStar :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp xStar hh₂
    have hsc : HasFDerivAt (fun z : EqState n p ↦ eqNu z i + kPeq * h (eqPrimal z) i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp D) zStar :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp zStar eqNu.hasFDerivAt).add
        (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp zStar hh_fd_z).const_mul
          kPeq)).congr_fderiv (by ext dz; simp [D])
    have hgr : HasFDerivAt (fun z ↦ gradient (fun y ↦ h y i) (eqPrimal z))
        ((Optimization.hessianMatrix (fun y ↦ h y i)
          xStar).toEuclideanLin.toContinuousLinearMap.comp eqPrimal) zStar :=
      (by rw [hprim]; exact hasFDerivAt_gradient hhi : HasFDerivAt (gradient fun y ↦ h y i)
        (Optimization.hessianMatrix (fun y ↦ h y i) xStar).toEuclideanLin.toContinuousLinearMap
        (eqPrimal zStar)).comp zStar eqPrimal.hasFDerivAt
    have hsm := hsc.smul hgr
    rwa [show eqNu zStar i + kPeq * h (eqPrimal zStar) i = νStar i by simp [zStar, hh0], hprim]
      at hsm
  have hgf : HasFDerivAt (fun z ↦ gradient f (eqPrimal z))
      ((Optimization.hessianMatrix f xStar).toEuclideanLin.toContinuousLinearMap.comp eqPrimal)
      zStar := (by rw [hprim]; exact hasFDerivAt_gradient hf₂ : HasFDerivAt (gradient f)
    (Optimization.hessianMatrix f xStar).toEuclideanLin.toContinuousLinearMap
    (eqPrimal zStar)).comp zStar eqPrimal.hasFDerivAt
  have hq_fd : HasFDerivAt q (BStar.toEuclideanLin.toContinuousLinearMap.comp eqPrimal +
      (jacobianMatrix h xStar)ᵀ.toEuclideanLin.toContinuousLinearMap.comp eqNu) zStar := by
    have hsum_fd := HasFDerivAt.fun_sum fun (i : Fin p) (_ : i ∈ (Finset.univ : Finset (Fin p))) ↦
      hterm i
    refine ((hgf.add hsum_fd).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
      by dsimp only [q]; simp only [Pi.add_apply])).congr_fderiv
      (ContinuousLinearMap.ext fun dz ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, LinearMap.coe_toContinuousLinearMap',
      Finset.sum_add_distrib, eqLagrangianHessian_def, BStar]
    have hs1 : ∑ i : Fin p, νStar i • (Optimization.hessianMatrix (fun y ↦ h y i)
        xStar).toEuclideanLin (eqPrimal dz) = (∑ i : Fin p, νStar i • Optimization.hessianMatrix
        (fun y ↦ h y i) xStar).toEuclideanLin (eqPrimal dz) := by
      rw [map_sum Matrix.toEuclideanLin, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul Matrix.toEuclideanLin]; rfl
    have hs2 : ∑ i : Fin p, D dz i • gradient (fun y ↦ h y i) xStar =
        (jacobianMatrix h xStar)ᵀ.toEuclideanLin (D dz) :=
      (jacobianMatrix_transpose_toEuclideanLin_eq_sum h xStar (D dz)).symm
    rw [hs1, hs2, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      map_add Matrix.toEuclideanLin, LinearMap.add_apply, map_smul Matrix.toEuclideanLin,
      LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply]
    simp only [D, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', map_add, map_smul]; abel
  let Minv : EqState n p → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (sppidMetricMatrix h kDeq (eqPrimal z))⁻¹
  have hMinv_diff : DifferentiableAt ℝ Minv zStar :=
    ((by rw [hprim]; exact (contDiffAt_toEuclideanCLM_sppidMetricMatrix_inv (m := 1) (by norm_num)
      hh₂ hkD).differentiableAt one_ne_zero : DifferentiableAt ℝ (fun x ↦ Matrix.toEuclideanCLM
      (𝕜 := ℝ) (sppidMetricMatrix h kDeq x)⁻¹) (eqPrimal zStar))).comp zStar
      eqPrimal.differentiableAt
  have hF_eq : eqSPPIDField f h kPeq kIeq kDeq = fun z ↦
      eqPackCLM n p (-(Minv z (q z)), kIeq • h (eqPrimal z)) := by
    ext z k; rw [eqSPPIDField_def, eqSPPIDPrimalField_def, ← hq_eq z, sppidEqDualField_def,
      eqPackCLM_apply]; rfl
  have hdual_fd := hh_fd_z.const_smul kIeq
  rw [hF_eq]; refine ((eqPackCLM n p).hasFDerivAt.comp zStar
    ((hMinv_diff.hasFDerivAt.clm_apply hq_fd).neg.prodMk hdual_fd)).congr_fderiv
    (ContinuousLinearMap.ext fun dz ↦ ?_)
  conv_rhs => rw [LinearMap.coe_toContinuousLinearMap', ← eqPack_eta dz,
    saddleMatrix_toEuclideanLin_eqPack]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, eqPackCLM_apply]
  refine (eqPack_eq_iff _ _ _ _).mpr ⟨?_, rfl⟩
  simp [neg_apply, add_apply, hq_zero, Minv, zStar, MStar]
private lemma contDiffOn_eqSPPIDField_nhds {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    (νStar : EuclideanSpace ℝ (Fin p)) (hf₂ : ContDiffAt ℝ 2 f xStar)
    (hh₂ : ContDiffAt ℝ 2 h xStar) (kPeq kIeq : ℝ) {kDeq : ℝ} (hkD : 0 ≤ kDeq) :
    ∃ V : Set (EqState n p), IsOpen V ∧ eqPack xStar νStar ∈ V ∧
      ContDiffOn ℝ 1 (eqSPPIDField f h kPeq kIeq kDeq) V := by
  obtain ⟨Vx, hVx_sub, hVx_open, hxStar_Vx⟩ := _root_.mem_nhds_iff.mp
    ((hf₂.eventually (by decide)).and (hh₂.eventually (by decide)))
  refine ⟨eqPrimal ⁻¹' Vx, hVx_open.preimage eqPrimal.continuous,
    by simpa using hxStar_Vx, fun z hz ↦ ?_⟩
  obtain ⟨hfz, hhz⟩ := hVx_sub hz
  have hsum : ContDiffAt ℝ 1 (fun y : EqState n p ↦ ∑ i : Fin p,
      (eqNu y i + kPeq * h (eqPrimal y) i) • gradient (fun u ↦ h u i) (eqPrimal y)) z :=
    ContDiffAt.sum fun i _ ↦ by
      have hhi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (eqPrimal z) hhz
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z
        eqNu.contDiff.contDiffAt).add (((hhi.of_le (by norm_num)).comp z
        eqPrimal.contDiff.contDiffAt).const_smul kPeq)).smul
        ((contDiffAt_gradient hhi).comp z eqPrimal.contDiff.contDiffAt)
  have hMinv : ContDiffAt ℝ 1 (fun y : EqState n p ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (sppidMetricMatrix h kDeq (eqPrimal y))⁻¹) z :=
    (contDiffAt_toEuclideanCLM_sppidMetricMatrix_inv (m := 1) (by norm_num) hhz hkD).comp z
      eqPrimal.contDiff.contDiffAt
  have hprim : ContDiffAt ℝ 1 (fun y : EqState n p ↦ eqSPPIDPrimalField f h kPeq kDeq (eqPrimal y)
      (eqNu y)) z := by
    rw [show (fun y : EqState n p ↦ eqSPPIDPrimalField f h kPeq kDeq (eqPrimal y) (eqNu y)) =
      fun y ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) (sppidMetricMatrix h kDeq (eqPrimal y))⁻¹
        (gradient f (eqPrimal y) + ∑ i : Fin p, (eqNu y i + kPeq * h (eqPrimal y) i) •
          gradient (fun u ↦ h u i) (eqPrimal y))) by
      ext y k; rw [eqSPPIDPrimalField_def, jacobianMatrix_transpose_toEuclideanLin_eq_sum]; rfl]
    exact (hMinv.clm_apply (((contDiffAt_gradient hfz).comp z eqPrimal.contDiff.contDiffAt).add
      hsum)).neg
  have hdual : ContDiffAt ℝ 1 (fun y : EqState n p ↦ sppidEqDualField h kIeq (eqPrimal y)) z :=
    ((hhz.of_le (by norm_num)).comp z eqPrimal.contDiff.contDiffAt).const_smul kIeq
  rw [show eqSPPIDField f h kPeq kIeq kDeq = fun y ↦ eqPackCLM n p
    (eqSPPIDPrimalField f h kPeq kDeq (eqPrimal y) (eqNu y),
      sppidEqDualField h kIeq (eqPrimal y)) by ext y k; rw [eqSPPIDField_def, eqPackCLM_apply]]
  exact ((eqPackCLM n p).contDiff.contDiffAt.comp z (hprim.prodMk hdual)).contDiffWithinAt
private lemma inner_sub_le_of_logNorm_ball {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (γ_rate : ℝ) {w₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_cd : ContDiffOn ℝ 1 F (Metric.ball w₀ r₀))
    (hmu : ∀ x ∈ Metric.ball w₀ r₀, weightedLogNorm P (jacobianMatrix F x) ≤ -γ_rate)
    {u : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ Metric.ball w₀ r₀) (hu : u ∈ Metric.ball w₀ r₀) :
    ⟪u - w₀, P.toEuclideanLin (F u - F w₀)⟫ ≤ -γ_rate * Matrix.weightedNorm P (u - w₀) ^ 2 := by
  let seg : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ w₀ + s • (u - w₀)
  let K : ℝ := -γ_rate * Matrix.weightedNorm P (u - w₀) ^ 2
  let ψ : ℝ → ℝ := fun s ↦ ⟪u - w₀, (Matrix.toEuclideanCLM (𝕜 := ℝ) P) (F (seg s))⟫ - K * s
  have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, seg s ∈ Metric.ball w₀ r₀ := fun s hs ↦
    (convex_ball w₀ r₀).add_smul_sub_mem hw₀ hu hs
  have hψ_der : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ
      (⟪u - w₀, (P * jacobianMatrix F (seg s)).toEuclideanLin (u - w₀)⟫ - K) s := fun s hs ↦ by
    have hseg_d : HasDerivAt seg (u - w₀) s :=
      (((hasDerivAt_id s).smul_const (u - w₀)).const_add w₀).congr_deriv (by simp)
    have hF_diff := (hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (hseg_mem s hs))).differentiableAt one_ne_zero
    refine (((hasDerivAt_const s (u - w₀)).inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ)
      P).hasFDerivAt.comp_hasDerivAt s (hF_diff.hasFDerivAt.comp_hasDerivAt s hseg_d))).sub
      ((hasDerivAt_id s).const_mul K)).congr_deriv ?_
    simp only [inner_zero_left, add_zero, Matrix.toEuclideanCLM_apply, mul_one,
      ← jacobianMatrix_toEuclideanLin_apply hF_diff, ← Matrix.mul_toEuclideanLin_apply]
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun s hs ↦ (hψ_der s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ_der s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      have h1 := (inner_toEuclideanLin_le_weightedLogNorm hP (jacobianMatrix F (seg s))
        (u - w₀)).trans (mul_le_mul_of_nonneg_right (hmu (seg s) (hseg_mem s (interior_subset hs)))
        (sq_nonneg _))
      dsimp only [K]; linarith)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [ψ, seg] at hle
  rw [zero_smul, add_zero, one_smul, add_sub_cancel, mul_zero, sub_zero, mul_one,
    Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply] at hle
  rw [map_sub, inner_sub_right]; linarith
private lemma local_exp_stability_of_posDef_augmented_hessian [NeZero n] [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {νStar : EuclideanSpace ℝ (Fin p)}
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hh₂ : ContDiffAt ℝ 2 h xStar) (hkkt : IsEqKKT f h xStar νStar)
    (hlicq : HasEqLICQ h xStar) {kPeq kIeq kDeq : ℝ} (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq)
    (hB_pd : (eqLagrangianHessian f h xStar νStar +
      kPeq • ((jacobianMatrix h xStar)ᵀ * jacobianMatrix h xStar)).PosDef) :
    have : NeZero (n + p) := ⟨by have := NeZero.ne n; omega⟩
    ∃ (PStar : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ) (c r₀ δ : ℝ), PStar.PosDef ∧ 0 < c ∧
      0 < r₀ ∧ 0 < δ ∧ IsStronglyInfContractingOn (PStar.reindex finSumFinEquiv finSumFinEquiv)
        (c / 2) (Metric.ball (eqStateFinEquiv n p (eqPack xStar νStar)) r₀) (fun _ w ↦
          eqStateFinEquiv n p (eqSPPIDField f h kPeq kIeq kDeq ((eqStateFinEquiv n p).symm w))) ∧
      (∀ z : ℝ → EqState n p,
        (∀ t ≥ 0, HasDerivWithinAt z (eqSPPIDField f h kPeq kIeq kDeq (z t)) (Set.Ici 0) t) →
        ‖z 0 - eqPack xStar νStar‖ < δ → ∀ t ≥ 0, z t ∈ Metric.ball (eqPack xStar νStar) r₀ ∧
          Matrix.weightedNorm PStar (z t - eqPack xStar νStar) ≤
            Real.exp (-(c / 2) * t) * Matrix.weightedNorm PStar (z 0 - eqPack xStar νStar)) := by
  have : NeZero (n + p) := ⟨by have := NeZero.ne n; omega⟩
  let zStar := eqPack xStar νStar; let J := jacobianMatrix h xStar
  let MStar := sppidMetricMatrix h kDeq xStar
  let BStar := eqLagrangianHessian f h xStar νStar + kPeq • (Jᵀ * J)
  obtain ⟨haMin, haMax, hA_lo, hA_hi⟩ := posDef_eigenvalue_loewner_bounds hlicq.posDef_mul_transpose
  obtain ⟨hbMin, hbMax, hB_lo, hB_hi⟩ := posDef_eigenvalue_loewner_bounds hB_pd
  have hG := eqGram_isHermitian h xStar; have hB := hB_pd.isHermitian
  have hM_lo : (1 : ℝ) • 1 ≤ MStar := by
    simpa only [one_smul] using one_le_sppidMetricMatrix h hkD xStar
  have hM_hi : MStar ≤ (1 + kDeq * hG.maxEigenvalue) • 1 :=
    sppidMetricMatrix_le_smul_one h hkD haMax.le xStar hA_hi
  let α := saddleAlpha 1 hB.minEigenvalue hB.maxEigenvalue hG.maxEigenvalue kIeq
  let mMax := 1 + kDeq * hG.maxEigenvalue; have hmMax_pos : 0 < mMax := by dsimp [mMax]; positivity
  let c := saddleCeq mMax hG.minEigenvalue kIeq α; let PStar := saddleMetricP MStar J (kIeq • 1) α
  have hc_pos : 0 < c :=
    saddleCeq_pos hmMax_pos haMin hkI (saddleAlpha_pos one_pos hbMin hbMax haMax hkI)
  have hP_pd : PStar.PosDef := saddleMetricP_posDef one_pos hbMin hbMax haMax hkI hkI hM_lo hB_lo
    hB_hi hA_hi le_rfl le_rfl
  have hlog_zStar : weightedLogNormOn PStar (saddleMatrix MStar BStar J (kIeq • 1)) ≤ -c :=
    saddle_weightedLogNormOn_le one_pos hmMax_pos hbMin hbMax haMin haMax hkI hkI
      (sppidMetricMatrix_isSymm h kDeq xStar) (Matrix.isHermitian_iff_isSymm.mp hB)
      (Matrix.isSymm_one.smul kIeq) hM_lo hM_hi hB_lo hB_hi hA_lo hA_hi le_rfl le_rfl
  let e := eqStateFinEquiv n p; let wStar := e zStar
  let P' := PStar.reindex finSumFinEquiv finSumFinEquiv
  have hP' := posDef_reindex_finSumFinEquiv hP_pd
  let F := eqSPPIDField f h kPeq kIeq kDeq; let F' := fun w ↦ e (F (e.symm w))
  obtain ⟨V, hV_open, hzStar_V, hF_cdV⟩ := contDiffOn_eqSPPIDField_nhds νStar hf₂ hh₂ kPeq kIeq hkD
  let V' := e.symm ⁻¹' V; have hV'_open : IsOpen V' := hV_open.preimage e.symm.continuous
  have hF'_cd : ContDiffOn ℝ 1 F' V' :=
    e.contDiff.comp_contDiffOn (hF_cdV.comp e.symm.contDiff.contDiffOn fun _ hw ↦ hw)
  have hlog_wStar : weightedLogNorm P' (jacobianMatrix F' wStar) ≤ -c := by
    rw [jacobianMatrix_conj_eqStateFinEquiv
      (hasFDerivAt_eqSPPIDField_kkt hf₂ hh₂ hkkt kPeq kIeq hkD)]
    exact weightedLogNorm_reindex_le_of_weightedLogNormOn_le hP_pd hlog_zStar
  have hV'_nhds : V' ∈ 𝓝 wStar := hV'_open.mem_nhds (by simpa [V', wStar, zStar] using hzStar_V)
  have hcont_mu : ContinuousOn (fun w ↦ weightedLogNorm P' (jacobianMatrix F' w)) V' :=
    (continuous_weightedLogNorm hP').comp_continuousOn
      (continuousOn_jacobianMatrix_of_contDiffOn hV'_open hF'_cd)
  obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and hV'_nhds
    ((hcont_mu.continuousAt hV'_nhds).eventually (gt_mem_nhds (by linarith :
      weightedLogNorm P' (jacobianMatrix F' wStar) < -(c / 2)))))
  have hcontr : IsStronglyInfContractingOn P' (c / 2) (Metric.ball wStar r₀) (fun _ ↦ F') := by
    rw [isStronglyInfContractingOn_iff]; exact ⟨hP', half_pos hc_pos, Metric.isOpen_ball,
      convex_ball wStar r₀, fun _ _ ↦ hF'_cd.mono fun w hw ↦ (hball hw).1,
      fun _ _ w hw ↦ by simpa only [neg_div] using (hball hw).2.le⟩
  obtain ⟨hmP, hMP, _, _⟩ := posDef_eigenvalue_loewner_bounds hP'
  let δ := Real.sqrt (hP'.isHermitian.minEigenvalue / hP'.isHermitian.maxEigenvalue) * (r₀ / 2)
  have hδ_pos : 0 < δ := mul_pos (Real.sqrt_pos.mpr (div_pos hmP hMP)) (half_pos hr₀_pos)
  have hF0 : F zStar = 0 := (eqSPPIDPack_eq_zero_iff_isEqKKT f h hkI hkD xStar νStar).mpr hkkt
  have hF'0 : F' wStar = 0 := by simp [F', wStar, hF0]
  refine ⟨PStar, c, r₀, δ, hP_pd, hc_pos, hr₀_pos, hδ_pos, hcontr, fun z hz hz0 ↦ ?_⟩
  let w : ℝ → EuclideanSpace ℝ (Fin (n + p)) := fun t ↦ e (z t)
  have hw_der : ∀ t ≥ 0, HasDerivWithinAt w (F' (w t)) (Set.Ici 0) t := fun t ht ↦
    (e.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)).congr_deriv (by simp [F', F, w])
  let R_rad := Real.sqrt hP'.isHermitian.minEigenvalue * (r₀ / 2)
  have hw0_sq : Matrix.weightedNorm P' (w 0 - wStar) ^ 2 < R_rad ^ 2 := by
    have hn0 : ‖w 0 - wStar‖ < δ := by simpa only [w, wStar, zStar, ← map_sub, e.norm_map] using hz0
    have hhi : Matrix.weightedNorm P' (w 0 - wStar) ^ 2 ≤
        hP'.isHermitian.maxEigenvalue * ‖w 0 - wStar‖ ^ 2 := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef]
      simpa only [RCLike.re_to_real] using hP'.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq _
    calc Matrix.weightedNorm P' (w 0 - wStar) ^ 2
        ≤ hP'.isHermitian.maxEigenvalue * ‖w 0 - wStar‖ ^ 2 := hhi
      _ < hP'.isHermitian.maxEigenvalue * δ ^ 2 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn0 (norm_nonneg _) (by norm_num)) hMP
      _ = R_rad ^ 2 := by
          dsimp only [δ, R_rad]; rw [mul_pow, mul_pow,
            Real.sq_sqrt (div_nonneg hmP.le hMP.le), Real.sq_sqrt hmP.le]; field_simp [hMP.ne']
  let φ : ℝ → ℝ := fun s ↦ Matrix.weightedNorm P' (w s - wStar) ^ 2
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
    rw [show φ = fun s ↦ ⟪w s - wStar, (Matrix.toEuclideanCLM (𝕜 := ℝ) P') (w s - wStar)⟫ from
      funext fun s ↦ by dsimp [φ]; rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef,
        Matrix.toEuclideanCLM_apply]]
    exact fun s hs ↦ (Continuous.inner continuous_id (Matrix.toEuclideanCLM (𝕜 := ℝ)
      P').continuous).continuousAt.comp_continuousWithinAt
      ((hw_der s hs).sub_const wStar).continuousWithinAt
  have hball_of_φ : ∀ s, φ s ≤ R_rad ^ 2 → w s ∈ Metric.ball wStar r₀ := fun s hle ↦ by
    have hlo : hP'.isHermitian.minEigenvalue * ‖w s - wStar‖ ^ 2 ≤ φ s := by
      dsimp only [φ]; rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef]
      simpa only [RCLike.re_to_real] using hP'.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner _
    have hn : ‖w s - wStar‖ ≤ r₀ / 2 := (sq_le_sq₀ (norm_nonneg _) (half_pos hr₀_pos).le).mp
      (le_of_mul_le_mul_left (hlo.trans (hle.trans_eq (by dsimp only [R_rad]; rw [mul_pow,
        Real.sq_sqrt hmP.le]))) hmP)
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hw_in_ball : ∀ t ≥ 0, w t ∈ Metric.ball wStar r₀ := fun t ht ↦ hball_of_φ t
    ((ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier hφ_cont (fun s hs ↦ by
      have hd := hasDerivWithinAt_weightedNorm_sq hP'.posSemidef
        (((hw_der s hs).sub_const wStar).mono (Set.Ici_subset_Ici.mpr hs))
      simpa only [hF'0, sub_zero] using hd) hw0_sq fun s _ hle ↦ by
      have hin := inner_sub_le_of_logNorm_ball hP' (c / 2) (hF'_cd.mono fun u hu ↦ (hball hu).1)
        (fun u hu ↦ by simpa only [neg_div] using (hball hu).2.le)
        (Metric.mem_ball_self hr₀_pos) (hball_of_φ s hle)
      rw [hF'0, sub_zero] at hin
      linarith [mul_nonneg (half_pos hc_pos).le
        (sq_nonneg (Matrix.weightedNorm P' (w s - wStar)))]).1 t ht).le
  intro t ht
  have hexp := weightedNorm_sub_le_exp_of_contracting hcontr hw_in_ball (fun _ _ ↦
    Metric.mem_ball_self hr₀_pos) hw_der (fun s _ ↦ by
      rw [hF'0]; exact hasDerivWithinAt_const s _ _) t ht
  rw [← map_sub, ← map_sub, weightedNorm_reindex_eqStateFinEquiv hP_pd.posSemidef,
    weightedNorm_reindex_eqStateFinEquiv hP_pd.posSemidef] at hexp
  have h1 := hw_in_ball t ht
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub, e.norm_map, ← dist_eq_norm, ← Metric.mem_ball] at h1
  exact ⟨h1, hexp⟩
/-- **Local exponential stability of SPPID under LICQ and SOSC (`p < n`)**
(Theorem 4.2, `eq_constraints.tex:317–364`). -/
theorem local_exp_stability_eq [NeZero n] [NeZero p] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin n)}
    {νStar : EuclideanSpace ℝ (Fin p)} (hp : p < n) (hf₂ : ContDiffAt ℝ 2 f xStar)
    (hh₂ : ContDiffAt ℝ 2 h xStar) (hkkt : IsEqKKT f h xStar νStar) (hlicq : HasEqLICQ h xStar)
    (hsosc : HasEqSOSC f h xStar νStar) {kPeq kIeq kDeq : ℝ} (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq)
    (hkP : soscThresholdK f h xStar νStar < kPeq) :
    have : NeZero (n + p) := ⟨by have := NeZero.ne n; omega⟩
    0 < soscLambda f h xStar νStar ∧ ∃ (PStar : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ)
      (c r₀ δ : ℝ), PStar.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
      IsStronglyInfContractingOn (PStar.reindex finSumFinEquiv finSumFinEquiv) (c / 2)
        (Metric.ball (eqStateFinEquiv n p (eqPack xStar νStar)) r₀) (fun _ w ↦ eqStateFinEquiv n p
          (eqSPPIDField f h kPeq kIeq kDeq ((eqStateFinEquiv n p).symm w))) ∧
      (∀ z : ℝ → EqState n p,
        (∀ t ≥ 0, HasDerivWithinAt z (eqSPPIDField f h kPeq kIeq kDeq (z t)) (Set.Ici 0) t) →
        ‖z 0 - eqPack xStar νStar‖ < δ → ∀ t ≥ 0, z t ∈ Metric.ball (eqPack xStar νStar) r₀ ∧
          Matrix.weightedNorm PStar (z t - eqPack xStar νStar) ≤
            Real.exp (-(c / 2) * t) * Matrix.weightedNorm PStar (z 0 - eqPack xStar νStar)) :=
  ⟨(soscLambda_pos_and_le hp hsosc).1, local_exp_stability_of_posDef_augmented_hessian hf₂ hh₂
    hkkt hlicq hkI hkD (posDef_augmented_hessian_of_sosc hp hf₂ hh₂ hlicq hsosc hkP)⟩
/-- **Companion full-rank case (`p = n`) of Theorem `local_exp_stability_eq`**: when `p = n` and
`HasEqLICQ h xStar`, `ker J_h(x⋆) = {0}` so SOSC holds vacuously and
`k_p^eq > max(0, -λ_min(∇²_x L(z⋆)) / σ_min²(J_h(x⋆)))` suffices for local exponential stability.
-/
theorem local_exp_stability_eq_full_rank [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar νStar : EuclideanSpace ℝ (Fin n)} (hf₂ : ContDiffAt ℝ 2 f xStar)
    (hh₂ : ContDiffAt ℝ 2 h xStar) (hkkt : IsEqKKT f h xStar νStar) (hlicq : HasEqLICQ h xStar)
    {kPeq kIeq kDeq : ℝ} (hkI : 0 < kIeq) (hkD : 0 ≤ kDeq)
    (hkP : max 0 (-(eqLagrangianHessian_isHermitian hf₂ hh₂ νStar).minEigenvalue /
      (eqGram_isHermitian h xStar).minEigenvalue) < kPeq) :
    have : NeZero (n + n) := ⟨by have := NeZero.ne n; omega⟩
    ∃ (PStar : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (c r₀ δ : ℝ), PStar.PosDef ∧ 0 < c ∧
      0 < r₀ ∧ 0 < δ ∧
      IsStronglyInfContractingOn (PStar.reindex finSumFinEquiv finSumFinEquiv) (c / 2)
        (Metric.ball (eqStateFinEquiv n n (eqPack xStar νStar)) r₀) (fun _ w ↦ eqStateFinEquiv n n
          (eqSPPIDField f h kPeq kIeq kDeq ((eqStateFinEquiv n n).symm w))) ∧
      (∀ z : ℝ → EqState n n,
        (∀ t ≥ 0, HasDerivWithinAt z (eqSPPIDField f h kPeq kIeq kDeq (z t)) (Set.Ici 0) t) →
        ‖z 0 - eqPack xStar νStar‖ < δ → ∀ t ≥ 0, z t ∈ Metric.ball (eqPack xStar νStar) r₀ ∧
          Matrix.weightedNorm PStar (z t - eqPack xStar νStar) ≤
            Real.exp (-(c / 2) * t) * Matrix.weightedNorm PStar (z 0 - eqPack xStar νStar)) := by
  let J := jacobianMatrix h xStar; let H := eqLagrangianHessian f h xStar νStar
  have hH_symm := eqLagrangianHessian_isSymm hf₂ hh₂ νStar
  have hH := eqLagrangianHessian_isHermitian hf₂ hh₂ νStar
  have hG_pd := hlicq.posDef_mul_transpose; have hG := eqGram_isHermitian h xStar
  have hGu := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
  obtain ⟨hkP_pos, hkP_gt⟩ := max_lt_iff.mp hkP
  have hcoef : 0 < hH.minEigenvalue + kPeq * hG.minEigenvalue := by
    have h1 := (div_lt_iff₀ hG_pd.minEigenvalue_pos).mp hkP_gt; linarith
  have hJ_det : IsUnit J.det := by
    have h1 : IsUnit (J * Jᵀ).det := hGu
    rw [Matrix.det_mul, Matrix.det_transpose] at h1; exact isUnit_of_mul_isUnit_left h1
  refine local_exp_stability_of_posDef_augmented_hessian hf₂ hh₂ hkkt hlicq hkI hkD
    (posDef_of_symm_inner_pos (hH_symm.add ((by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose] :
        (Jᵀ * J).IsSymm).smul _)) fun v hv_ne ↦ ?_)
  rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right,
    map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, real_inner_smul_right]
  let w := (Jᵀ)⁻¹.toEuclideanLin v
  have hJTw : Jᵀ.toEuclideanLin w = v := by
    dsimp only [w]; rw [← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv Jᵀ
      (by rwa [Matrix.det_transpose])]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hJ_lb : hG.minEigenvalue * ‖v‖ ^ 2 ≤ ⟪v, (Jᵀ * J).toEuclideanLin v⟫ := by
    have h1 := gram_minEigenvalue_mul_norm_transpose_sq_le hG_pd w
    rw [hJTw, show (J * Jᵀ).toEuclideanLin w = J.toEuclideanLin v by
      rw [Matrix.mul_toEuclideanLin_apply, hJTw]] at h1
    rwa [Matrix.mul_toEuclideanLin_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      Matrix.transpose_transpose, real_inner_self_eq_norm_sq]
  have hH_lb : hH.minEigenvalue * ‖v‖ ^ 2 ≤ ⟪v, H.toEuclideanLin v⟫ := by
    simpa only [RCLike.re_to_real] using hH.minEigenvalue_mul_norm_sq_le_re_inner v
  nlinarith [mul_le_mul_of_nonneg_left hJ_lb hkP_pos.le,
    mul_pos hcoef (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))]
end LocalExponentialStability
/-! ### 5. Concrete `Fin 2 × Fin 1` Verification Witnesses -/
section ConcreteWitnesses
private lemma hessianMatrix_eq_of_hasFDerivAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (hfd : HasFDerivAt (gradient φ) H.toEuclideanLin.toContinuousLinearMap x) :
    Optimization.hessianMatrix φ x = H := Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦
  (hessianMatrix_toEuclideanLin_apply hφ v).trans (by rw [hfd.fderiv]; rfl))
/-- Concrete affine `Fin 2 × Fin 1` contractivity witness `min (1/2)‖x‖²` s.t. `x₀ + x₁ = 2`. -/
theorem affine_eq_contractivity_witness_fin2_fin1 :
    let f := diagQuadObj 2; let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let α := eqAffineAlpha 1 1 2 1 1; let cEq := eqAffineRate 2 2 1 1 α
    let P := eqAffineMetricP A 1 1 α
    Assumption1Eq 1 1 2 2 f A ∧ P.PosDef ∧ 0 < α ∧ 0 < cEq ∧
      IsStronglyInfContractingOn (P.reindex finSumFinEquiv finSumFinEquiv) cEq Set.univ
        (fun _ w ↦ eqStateFinEquiv 2 1 (eqSPPIDField f (fun x ↦ A.toEuclideanLin x - b) 1 1 1
          ((eqStateFinEquiv 2 1).symm w))) := by
  intro f A b α cEq P
  have hc : IsStronglyConvex 1 f := by
    rw [isStronglyConvex_iff_convex_sub]; refine ⟨one_pos, ?_⟩
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 from
      funext fun x ↦ by simp [f, diagQuadObj_def]]; exact convexOn_const 0 convex_univ
  have hs : IsLSmooth 1 f := by
    rw [isLSmooth_def, TauCeti.hasLipschitzGrad_iff]
    refine ⟨one_pos, zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [f]⟩
    dsimp [f]; rw [gradient_diagQuadObj]; exact hasFDerivAt_half_norm_sq x
  have hAAt : A * Aᵀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
  have hA : Assumption1Eq 1 1 2 2 f A := ⟨hc, hs, zero_lt_two, zero_lt_two, hAAt.ge, hAAt.le⟩
  have hf₂ : ContDiff ℝ 2 f := by
    rw [show f = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) from
      funext fun x ↦ by simp [f, diagQuadObj_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]]
    exact (contDiff_const : ContDiff ℝ 2 fun _ ↦ (1 / 2 : ℝ)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  have hP := (riemannian_saddle_affine_contractivity hA b zero_le_one one_pos zero_le_one)
  exact ⟨hA, hP.1, hP.2.1, hP.2.2.1, (riemannian_saddle_affine_infContracting hf₂ hA b zero_le_one
    one_pos zero_le_one).1⟩
/-- Concrete nonlinear `Fin 2 × Fin 1` witness on the unit circle `h(x) = (1/2)(x₀² + x₁² - 1) = 0`
with objective `f(x) = x₀ + (3/2) x₁²` at `x⋆ = (1, 0)`, `ν⋆ = (-1)`: the Lagrangian Hessian
`∇²_x L(z⋆) = diag(-1, 2)` is indefinite on `ℝ²` yet strictly positive on `ker J_h(x⋆)`,
verifying `0 < soscLambda` and local exponential stability for all `k_p^eq > soscThresholdK`. -/
theorem local_exp_stability_nonlinear_witness_fin2_fin1 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + (3 / 2 : ℝ) * (x 1) ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦
      WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2 - 1)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let νStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsEqKKT f h xStar νStar ∧ HasEqLICQ h xStar ∧ HasEqSOSC f h xStar νStar ∧
      ⟪e₀, (eqLagrangianHessian f h xStar νStar).toEuclideanLin e₀⟫ < 0 ∧
      0 < soscLambda f h xStar νStar ∧
      ∃ (PStar : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (c r₀ δ : ℝ),
        PStar.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
        IsStronglyInfContractingOn (PStar.reindex finSumFinEquiv finSumFinEquiv) (c / 2)
          (Metric.ball (eqStateFinEquiv 2 1 (eqPack xStar νStar)) r₀)
          (fun _ w ↦ eqStateFinEquiv 2 1 (eqSPPIDField f h (soscThresholdK f h xStar νStar + 1) 1
            1 ((eqStateFinEquiv 2 1).symm w))) := by
  intro f h xStar νStar e₀
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf_cd : ContDiff ℝ 2 f := p₀.contDiff.add
    ((contDiff_const : ContDiff ℝ 2 fun _ ↦ (3 / 2 : ℝ)).mul (p₁.contDiff.pow 2))
  have hh_cd : ContDiff ℝ 2 h := by
    rw [show h = fun x ↦ ((1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2 - 1)) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from funext fun x ↦ by
        ext i; fin_cases i; simp [h, EuclideanSpace.single]]
    exact ((contDiff_const : ContDiff ℝ 2 fun _ ↦ (1 / 2 : ℝ)).mul
      (((p₀.contDiff.pow 2).add (p₁.contDiff.pow 2)).sub contDiff_const)).smul contDiff_const
  have hgradF : ∀ x, gradient f x = WithLp.toLp 2 ![1, 3 * x 1] := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr <| ((p₀.hasFDerivAt (x := x)).add (((p₁.hasFDerivAt
      (x := x)).pow 2).const_mul (3 / 2))).congr_fderiv <| by
        ext v; simp [p₀, p₁, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
          Fin.sum_univ_two]; ring).gradient
  have hgradH : ∀ x, gradient (fun y ↦ h y 0) x = x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr <| ((((p₀.hasFDerivAt (x := x)).pow 2 |>.add
      ((p₁.hasFDerivAt (x := x)).pow 2)).sub_const 1).const_mul (1 / 2)).congr_fderiv <| by
        ext v; simp [p₀, p₁, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
          Fin.sum_univ_two]; ring).gradient
  have hJh : jacobianMatrix h xStar = Matrix.of fun _ j ↦ xStar j := by
    ext i j; fin_cases i; simp [jacobianMatrix_apply, hgradH]
  have hkkt : IsEqKKT f h xStar νStar := by
    rw [isEqKKT_iff]; refine ⟨?_, by ext i; fin_cases i; simp [h, xStar]⟩
    ext j; rw [PiLp.add_apply, jacobianMatrix_transpose_toEuclideanLin_eq_sum, Fin.sum_univ_one,
      hgradF, hgradH]; fin_cases j <;> simp [xStar, νStar]
  have hlicq : HasEqLICQ h xStar := by
    rw [hasEqLICQ_iff_linearIndependent, Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    simpa [hgradH, xStar] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hc
  have hHf : Optimization.hessianMatrix f xStar = Matrix.of ![![0, 0], ![0, 3]] := by
    refine hessianMatrix_eq_of_hasFDerivAt hf_cd.contDiffAt ?_
    rw [show gradient f = fun x ↦ WithLp.toLp 2 ![1, 0] + (3 * x 1) • EuclideanSpace.single
      (1 : Fin 2) (1 : ℝ) from funext fun x ↦ by
        ext j; rw [hgradF]; fin_cases j <;> simp [EuclideanSpace.single]]
    refine (((p₁.hasFDerivAt (x := xStar)).const_mul 3).smul_const (EuclideanSpace.single
      (1 : Fin 2) (1 : ℝ)) |>.const_add _).congr_fderiv ?_
    ext v j; fin_cases j <;> simp [p₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
      Fin.sum_univ_two, EuclideanSpace.single]
  have hHh : Optimization.hessianMatrix (fun y ↦ h y 0) xStar = 1 :=
    hessianMatrix_eq_of_hasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 1)).contDiff.contDiffAt.comp xStar hh_cd.contDiffAt) (by
        rw [funext hgradH]; exact (hasFDerivAt_id xStar).congr_fderiv
          (by ext v j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]))
  have hHL : eqLagrangianHessian f h xStar νStar = Matrix.of ![![-1, 0], ![0, 2]] := by
    rw [eqLagrangianHessian_def, Fin.sum_univ_one, hHf, hHh]
    ext i j; fin_cases i <;> fin_cases j <;> simp [νStar]; norm_num
  have hindef : ⟪e₀, (eqLagrangianHessian f h xStar νStar).toEuclideanLin e₀⟫ < 0 := by
    rw [hHL]; norm_num [e₀, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsosc : HasEqSOSC f h xStar νStar := by
    rw [hasEqSOSC_iff]; intro v hv_ker hv_ne
    have hv0 : v 0 = 0 := by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hv_ker
      simpa [hJh, xStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using h0
    have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext j; fin_cases j <;> assumption)
    rw [hHL]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hv0, mul_zero, zero_add]
    linarith [mul_pos (sq_pos_of_ne_zero hv1_ne) two_pos]
  obtain ⟨hlam, PStar, c, r₀, δ, hP, hc_pos, hr₀, hδ, hcontr, _⟩ := local_exp_stability_eq
    (by decide : 1 < 2) hf_cd.contDiffAt hh_cd.contDiffAt hkkt hlicq hsosc one_pos zero_le_one
    (lt_add_one (soscThresholdK f h xStar νStar))
  exact ⟨hkkt, hlicq, hsosc, hindef, hlam, PStar, c, r₀, δ, hP, hc_pos, hr₀, hδ, hcontr⟩
end ConcreteWitnesses
end
end Papers.arxiv_2609_31086

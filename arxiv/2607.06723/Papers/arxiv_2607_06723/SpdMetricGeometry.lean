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

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.PositiveDefiniteHadamard
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import TauCeti.Analysis.Matrix.Exponential.Derivative
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Topology.MetricSpace.CATZero

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Rpow

/-!
# Determinant-One SPD Slice, Exponential Metric Increasing, and AIRM Curvature

This module formalizes the affine-invariant Riemannian geometry of the positive definite cone
$\mathrm{SPD}^d$ and its determinant-one slice $\mathscr{P}_d$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), establishing the Exponential Metric Increasing (EMI)
inequality, the $\mathrm{CAT}(0)$ metric structure of `Matrix.PosDefMatrix` and `DetOneSPD d`, and
the sectional curvature bounds $-1/2 \le \mathrm{sec} \le 0$ (Lemma 1) on
`Matrix.PosDefHadamard` and its totally geodesic slice $\mathscr{P}_d$.

## Main declarations

* `Papers.arxiv_2607_06723.DetOneSPD`: the determinant-one SPD slice
  $\mathscr{P}_d = \{P \in \mathrm{SPD}^d : \det P = 1\}$ with `One`, `Inv`, `MetricSpace`,
  `ProperSpace`, `CompleteSpace` (scoped), congruence action `DetOneSPD.congrSL`, and geodesics
  `DetOneSPD.geodesic`.
* `Papers.arxiv_2607_06723.isGeodesicSegment_posDefGeodesic`,
  `Papers.arxiv_2607_06723.dist_exp_ge_frobNorm`,
  `Papers.arxiv_2607_06723.instIsCATZeroSpacePosDefMatrix` (scoped),
  `Papers.arxiv_2607_06723.instIsCATZeroSpaceDetOneSPD` (scoped): Exponential Metric
  Increasing (EMI) and $\mathrm{CAT}(0)$ geometry of `Matrix.PosDefMatrix` and `DetOneSPD d`.
* `Papers.arxiv_2607_06723.airmCurvatureTensor`,
  `Papers.arxiv_2607_06723.airmSectionalCurvature`,
  `Papers.arxiv_2607_06723.airmSectionalCurvatureAt`,
  `Papers.arxiv_2607_06723.airmSectionalCurvature_nonpos`,
  `Papers.arxiv_2607_06723.neg_half_le_airmSectionalCurvature`,
  `Papers.arxiv_2607_06723.airmSectionalCurvatureAt_bounds`: coordinate-level AIRM curvature
  bounds $-1/2 \le \mathrm{sec} \le 0$ at the identity and at any SPD basepoint.
* `Papers.arxiv_2607_06723.airmCurvatureTensor_eq_posDefHadamard`,
  `Papers.arxiv_2607_06723.airmSectionalCurvatureAt_eq_posDefHadamard`,
  `Papers.arxiv_2607_06723.posDefHadamard_sectionalCurvature_bounds`: genuine Riemannian manifold
  identifications and sectional curvature bounds $-1/2 \le \mathrm{sec} \le 0$ on
  `Matrix.PosDefHadamard`.
* `Papers.arxiv_2607_06723.detOneTangent`,
  `Papers.arxiv_2607_06723.det_posDefGeodesic_eq_one_of_detOneTangent`,
  `Papers.arxiv_2607_06723.detOneTangent_curvatureTensor`,
  `Papers.arxiv_2607_06723.detOneSPD_sectionalCurvature_bounds`,
  `Papers.arxiv_2607_06723.witness_airmCurvature_neg_half_fin_two`: total geodesy,
  curvature-tensor invariance, sectional curvature bounds on $\mathscr{P}_d$, and sharp $-1/2$
  attainment witness at $I_2 \in \mathscr{P}_2$.

## Source correspondence

* `sections/06_spd_action_bundle.tex`:
  `DetOneSPD`, `DetOneSPD.congrSL`, `DetOneSPD.geodesic`, `instIsCATZeroSpaceDetOneSPD`.
* `appendix/f_solver_recovery_proofs.tex`:
   (, ambient $\mathrm{SPD}^d$
  and totally geodesic determinant-one slice $\mathscr{P}_d$; action fiber bounds are formalized in
  `ActionBundle.lean`):
  `airmCurvatureTensor`, `airmSectionalCurvature`, `airmSectionalCurvatureAt`,
  `airmSectionalCurvature_nonpos`, `neg_half_le_airmSectionalCurvature`,
  `airmSectionalCurvatureAt_bounds`, `airmCurvatureTensor_eq_posDefHadamard`,
  `airmSectionalCurvatureAt_eq_posDefHadamard`, `posDefHadamard_sectionalCurvature_bounds`,
  `detOneTangent`, `det_posDefGeodesic_eq_one_of_detOneTangent`,
  `detOneTangent_curvatureTensor`, `detOneSPD_sectionalCurvature_bounds`,
  `witness_airmCurvature_neg_half_fin_two`.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open scoped ContDiff ENNReal MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open scoped Papers.arxiv_2607_06723
open Matrix.PosDefMatrix (frobNorm)
open NormedSpace (exp)

/-! ### Shared matrix exponential and Frobenius helpers -/

section Helpers

private lemma isHermitian_transpose_eq {n : Type*} {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

open scoped Matrix.Norms.L2Operator in
private lemma exp_mem_eball {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    M ∈ Metric.eball (0 : Matrix n n ℝ) (NormedSpace.expSeries ℝ (Matrix n n ℝ)).radius := by
  rw [Metric.mem_eball, NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

open scoped Matrix.Norms.L2Operator in
private lemma contDiff_matrix_exp {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ∞ω} :
    ContDiff ℝ k (exp : Matrix n n ℝ → Matrix n n ℝ) :=
  (contDiff_iff_contDiffAt.mpr fun M ↦
    (NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ) M (exp_mem_eball M)).contDiffAt).of_le le_top

private lemma hasDerivAt_comp_add_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Differentiable ℝ f) (t s : ℝ) :
    HasDerivAt (fun u ↦ f (t + u)) (deriv f (t + s)) s := by
  simpa [Function.comp_def, one_smul] using
    (hf (t + s)).hasDerivAt.scomp s ((hasDerivAt_id s).const_add t)

private lemma isHermitian_smul_real {n : Type*} {H : Matrix n n ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (c • H).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]

private lemma isHermitian_cfc_log {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma eigenvectorUnitary_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hH.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hH.eigenvectorUnitary

private lemma eigenvectorUnitary_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℝ) * (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 :=
  mul_eq_one_comm.mp (eigenvectorUnitary_transpose_mul hH)

private lemma exp_add_smul {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (a b : ℝ) :
    exp (a • H) * exp (b • H) = exp ((a + b) • H) := by
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _), ← add_smul]

private lemma frobNorm_sq_eq_sum {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    frobNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_def]

open scoped Matrix.Norms.L2Operator in
private lemma exp_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hUtU : Uᵀ * U = 1) (hUU : U * Uᵀ = 1) (M : Matrix n n ℝ) :
    U * exp M * Uᵀ = exp (U * M * Uᵀ) := by
  let e : Matrix n n ℝ ≃ₐ[ℝ] Matrix n n ℝ :=
    { toFun := fun A ↦ U * A * Uᵀ
      invFun := fun A ↦ Uᵀ * A * U
      left_inv := fun A ↦ by
        simp only [Matrix.mul_assoc]
        rw [hUtU, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
      right_inv := fun A ↦ by
        simp only [Matrix.mul_assoc]
        rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc U Uᵀ, hUU, Matrix.one_mul]
      map_mul' := fun _ _ ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one, hUU] }
  let f : Matrix n n ℝ →A[ℝ] Matrix n n ℝ :=
    { e.toAlgHom with cont := (continuous_const.mul continuous_id).mul continuous_const }
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f f.continuous M (exp_mem_eball M)

open scoped Matrix.Norms.L2Operator in
private lemma conj_eigenvectorUnitary_exp {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ * exp (c • H) *
        (hH.eigenvectorUnitary : Matrix n n ℝ) =
      diagonal (fun i ↦ Real.exp (c * hH.eigenvalues i)) := by
  let U : Matrix.unitaryGroup n ℝ := hH.eigenvectorUnitary
  have hconj := exp_conj_orthogonal (U := (U : Matrix n n ℝ)ᵀ)
    (by simpa [transpose_transpose] using eigenvectorUnitary_mul_transpose hH)
    (by simpa [transpose_transpose] using eigenvectorUnitary_transpose_mul hH) (c • H)
  rw [transpose_transpose] at hconj
  rw [hconj]
  have hdiag : (U : Matrix n n ℝ)ᵀ * (c • H) * (U : Matrix n n ℝ) =
      diagonal (fun i ↦ c * hH.eigenvalues i) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, show (U : Matrix n n ℝ)ᵀ * H * (U : Matrix n n ℝ) =
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) by
        simpa [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
          hH.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j
    simp [diagonal_apply]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]

private lemma frobNorm_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U * Uᵀ = 1) (M : Matrix n n ℝ) :
    frobNorm (Uᵀ * M * U) = frobNorm M := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNorm_def,
    PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
    PosDefMatrix.frobNormSq_eq_trace_transpose_mul]
  congr 1
  calc ((Uᵀ * M * U)ᵀ * (Uᵀ * M * U)).trace = (Uᵀ * (Mᵀ * M) * U).trace := by
        congr 1
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᵀ, hU, Matrix.one_mul]
    _ = (Mᵀ * M).trace := by rw [trace_mul_cycle, hU, Matrix.one_mul]

private lemma frobNorm_sub_sq_add_frobNorm_add_sq {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobNorm (A - B) ^ 2 + frobNorm (A + B) ^ 2 = 2 * frobNorm A ^ 2 + 2 * frobNorm B ^ 2 := by
  simp only [frobNorm_sq_eq_sum, Matrix.sub_apply, Matrix.add_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For any real symmetric matrix $H$, $\det(\exp H) = \exp(\mathrm{tr}\, H)$. -/
theorem det_exp_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) : (exp H).det = Real.exp H.trace := by
  let U : Matrix.unitaryGroup n ℝ := hH.eigenvectorUnitary
  have hU_det_sq : (U : Matrix n n ℝ).det ^ 2 = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] using
      congrArg Matrix.det (eigenvectorUnitary_transpose_mul hH)
  have hd := congrArg Matrix.det (by simpa [U] using conj_eigenvectorUnitary_exp hH 1)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
  rw [show (exp H).det = ∏ i, Real.exp (hH.eigenvalues i) by
    calc (exp H).det = (U : Matrix n n ℝ).det ^ 2 * (exp H).det := by rw [hU_det_sq, one_mul]
      _ = (U : Matrix n n ℝ).det * (exp H).det * (U : Matrix n n ℝ).det := by ring
      _ = ∏ i, Real.exp (hH.eigenvalues i) := hd,
    ← Real.exp_sum, hH.trace_eq_sum_eigenvalues]
  simp

end Helpers

/-! ### 1. Determinant-one SPD slice `DetOneSPD d` -/

section DetOneSPD

/-- The determinant-one slice $\mathscr{P}_d = \{P \in \mathrm{SPD}^d : \det P = 1\}$ of real
symmetric positive definite $d \times d$ matrices. -/
@[ext]
structure DetOneSPD (d : ℕ) where
  /-- The underlying symmetric positive definite matrix. -/
  toPosDef : PosDefMatrix (Fin d)
  /-- Unit-determinant condition $\det P = 1$. -/
  det_eq_one : (toPosDef : Matrix (Fin d) (Fin d) ℝ).det = 1

/-- Coercion from `DetOneSPD d` to `Matrix.PosDefMatrix (Fin d)`. -/
scoped instance instCoeOutDetOneSPD {d : ℕ} : CoeOut (DetOneSPD d) (PosDefMatrix (Fin d)) :=
  ⟨DetOneSPD.toPosDef⟩

/-- The identity matrix as an element of `DetOneSPD d`. -/
scoped instance instOneDetOneSPD {d : ℕ} : One (DetOneSPD d) := ⟨⟨1, by simp⟩⟩

/-- Matrix inversion on `DetOneSPD d`. -/
scoped instance instInvDetOneSPD {d : ℕ} : Inv (DetOneSPD d) :=
  ⟨fun P ↦ ⟨P.toPosDef⁻¹, by simp [Matrix.det_nonsing_inv, P.det_eq_one]⟩⟩

/-- Affine-invariant metric space structure on `DetOneSPD d`. -/
scoped instance instMetricSpaceDetOneSPD {d : ℕ} : MetricSpace (DetOneSPD d) :=
  MetricSpace.induced DetOneSPD.toPosDef (fun _ _ h ↦ DetOneSPD.ext h) inferInstance

namespace DetOneSPD

@[simp]
theorem coe_mk {d : ℕ} (P : PosDefMatrix (Fin d))
    (hP : (P : Matrix (Fin d) (Fin d) ℝ).det = 1) :
    ((⟨P, hP⟩ : DetOneSPD d) : PosDefMatrix (Fin d)) = P := rfl

/-- Injectivity of `DetOneSPD.toPosDef`. -/
theorem toPosDef_injective {d : ℕ} :
    Function.Injective (DetOneSPD.toPosDef : DetOneSPD d → PosDefMatrix (Fin d)) :=
  fun _ _ h ↦ DetOneSPD.ext h

@[simp]
theorem coe_one {d : ℕ} : ((1 : DetOneSPD d) : PosDefMatrix (Fin d)) = 1 := rfl

@[simp]
theorem coe_inv {d : ℕ} (P : DetOneSPD d) :
    ((P⁻¹ : DetOneSPD d) : PosDefMatrix (Fin d)) = P.toPosDef⁻¹ := rfl

@[simp]
theorem dist_def {d : ℕ} (P Q : DetOneSPD d) : dist P Q = dist P.toPosDef Q.toPosDef := rfl

/-- The canonical inclusion `DetOneSPD d → Matrix.PosDefMatrix (Fin d)` is an isometry. -/
theorem isometry_toPosDef {d : ℕ} :
    Isometry (DetOneSPD.toPosDef : DetOneSPD d → PosDefMatrix (Fin d)) :=
  isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

/-- The image of `DetOneSPD d` in `Matrix.PosDefMatrix (Fin d)` is closed. -/
theorem isClosed_range_toPosDef {d : ℕ} :
    IsClosed (Set.range (DetOneSPD.toPosDef : DetOneSPD d → PosDefMatrix (Fin d))) := by
  rw [show Set.range (DetOneSPD.toPosDef : DetOneSPD d → PosDefMatrix (Fin d)) =
      {P : PosDefMatrix (Fin d) | (P : Matrix (Fin d) (Fin d) ℝ).det = 1} by
    ext P
    exact ⟨by rintro ⟨Q, rfl⟩; exact Q.det_eq_one, fun hP ↦ ⟨⟨P, hP⟩, rfl⟩⟩]
  exact isClosed_singleton.preimage (Continuous.matrix_det continuous_induced_dom)

end DetOneSPD

/-- `DetOneSPD d` is a proper metric space. -/
scoped instance instProperSpaceDetOneSPD {d : ℕ} : ProperSpace (DetOneSPD d) where
  isCompact_closedBall P r := by
    rw [← show DetOneSPD.toPosDef ⁻¹' Metric.closedBall P.toPosDef r = Metric.closedBall P r by
      ext Q; simp [Metric.mem_closedBall, DetOneSPD.dist_def]]
    exact ({ toIsEmbedding := DetOneSPD.isometry_toPosDef.isEmbedding
             isClosed_range := DetOneSPD.isClosed_range_toPosDef } :
      Topology.IsClosedEmbedding DetOneSPD.toPosDef).isProperMap.isCompact_preimage
      (isCompact_closedBall P.toPosDef r)

/-- `DetOneSPD d` is a complete metric space. -/
scoped instance instCompleteSpaceDetOneSPD {d : ℕ} : CompleteSpace (DetOneSPD d) :=
  @complete_of_proper (DetOneSPD d) _ inferInstance

namespace DetOneSPD

/-- Congruence action $P \mapsto G^\top P G$ on $\mathscr{P}_d$ by a matrix $G$ with
$|\det G| = 1$ (covering $\mathrm{SL}_d$ and $O(d)$). -/
def congrSL {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : |G.det| = 1)
    (P : DetOneSPD d) : DetOneSPD d :=
  ⟨PosDefMatrix.congr G ((Matrix.isUnit_iff_isUnit_det G).mpr
    (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hG)) P.toPosDef, by
    rw [PosDefMatrix.coe_congr]
    calc (Gᵀ * (P.toPosDef : Matrix (Fin d) (Fin d) ℝ) * G).det
        = |G.det| ^ 2 * (P.toPosDef : Matrix (Fin d) (Fin d) ℝ).det := by
          simp [Matrix.det_mul, Matrix.det_transpose, sq_abs]
          ring
      _ = 1 := by rw [hG, P.det_eq_one]; norm_num⟩

@[simp]
theorem coe_congrSL {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : |G.det| = 1)
    (P : DetOneSPD d) :
    ((congrSL G hG P : DetOneSPD d) : Matrix (Fin d) (Fin d) ℝ) =
      Gᵀ * (P.toPosDef : Matrix (Fin d) (Fin d) ℝ) * G := by
  simp [congrSL, PosDefMatrix.coe_congr]

/-- Congruence by a unit-modulus-determinant matrix is an isometry of `DetOneSPD d`. -/
theorem dist_congrSL {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : |G.det| = 1)
    (P Q : DetOneSPD d) : dist (congrSL G hG P) (congrSL G hG Q) = dist P Q :=
  PosDefMatrix.dist_congr G
    ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hG))
    P.toPosDef Q.toPosDef

/-- Matrix inversion is an isometry of `DetOneSPD d`. -/
theorem dist_inv {d : ℕ} (P Q : DetOneSPD d) : dist P⁻¹ Q⁻¹ = dist P Q :=
  PosDefMatrix.dist_inv P.toPosDef Q.toPosDef

/-- Along the ambient AIRM geodesic joining two unit-determinant SPD matrices, the determinant
remains identically equal to `1`. -/
theorem det_geodesic_toPosDef {d : ℕ} (P Q : DetOneSPD d) (t : ℝ) :
    ((PosDefMatrix.geodesic P.toPosDef Q.toPosDef t : PosDefMatrix (Fin d)) :
      Matrix (Fin d) (Fin d) ℝ).det = 1 := by
  let Pm : Matrix (Fin d) (Fin d) ℝ := P.toPosDef
  let Qm : Matrix (Fin d) (Fin d) ℝ := Q.toPosDef
  let M : Matrix (Fin d) (Fin d) ℝ := Pm ^ (-(1 / 2 : ℝ)) * Qm * Pm ^ (-(1 / 2 : ℝ))
  have hPhalf_det : (Pm ^ (1 / 2 : ℝ)).det = 1 := by
    rw [P.toPosDef.prop.posSemidef.det_rpow]
    simp [P.det_eq_one]
  have hPnhalf_det : (Pm ^ (-(1 / 2 : ℝ))).det = 1 := by
    rw [P.toPosDef.prop.posSemidef.det_rpow]
    simp [P.det_eq_one]
  have hM_pos : M.PosDef := by
    have hPnh := P.toPosDef.invSqrt.prop
    rw [PosDefMatrix.coe_invSqrt] at hPnh
    simpa only [M, Pm, ← conjTranspose_eq_transpose_of_trivial, hPnh.1.eq] using
      Q.toPosDef.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hPnh.isUnit)
  have htr : (cfc Real.log M).trace = 0 := Real.exp_injective <| by
    rw [← det_exp_of_isHermitian (isHermitian_cfc_log M), hM_pos.exp_cfc_log,
      (by simp only [M, Qm, Matrix.det_mul, hPnhalf_det, one_mul, mul_one]
          exact Q.det_eq_one : M.det = 1),
      Real.exp_zero]
  rw [PosDefMatrix.coe_geodesic]
  change (Pm ^ (1 / 2 : ℝ) * exp (t • cfc Real.log M) * Pm ^ (1 / 2 : ℝ)).det = 1
  rw [Matrix.det_mul, Matrix.det_mul,
    det_exp_of_isHermitian (isHermitian_smul_real (isHermitian_cfc_log M) t),
    Matrix.trace_smul, smul_eq_mul, htr, mul_zero, Real.exp_zero, hPhalf_det, one_mul, mul_one]

/-- The affine-invariant geodesic joining `P` and `Q` in `DetOneSPD d`. -/
def geodesic {d : ℕ} (P Q : DetOneSPD d) (t : ℝ) : DetOneSPD d :=
  ⟨PosDefMatrix.geodesic P.toPosDef Q.toPosDef t, det_geodesic_toPosDef P Q t⟩

@[simp]
theorem coe_geodesic {d : ℕ} (P Q : DetOneSPD d) (t : ℝ) :
    (geodesic P Q t : PosDefMatrix (Fin d)) = PosDefMatrix.geodesic P.toPosDef Q.toPosDef t := by
  rfl

@[simp]
theorem geodesic_zero {d : ℕ} (P Q : DetOneSPD d) : geodesic P Q 0 = P :=
  DetOneSPD.ext (PosDefMatrix.geodesic_zero P.toPosDef Q.toPosDef)

@[simp]
theorem geodesic_one {d : ℕ} (P Q : DetOneSPD d) : geodesic P Q 1 = Q :=
  DetOneSPD.ext (PosDefMatrix.geodesic_one P.toPosDef Q.toPosDef)

end DetOneSPD

end DetOneSPD

/-! ### 2. Exponential Metric Increasing (EMI) and `CAT(0)` structure -/

section EMIAndCATZero

private lemma one_le_dslope_exp_mul_exp_neg_midpoint (a b : ℝ) :
    1 ≤ dslope Real.exp a b * Real.exp (-(a + b) / 2) := by
  by_cases hab : b = a
  · subst hab
    simp [dslope_same, ← Real.exp_add]
  · rw [dslope_of_ne Real.exp hab, slope_def_field]
    set u : ℝ := (b - a) / 2
    have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero
    rw [div_mul_eq_mul_div,
      show (Real.exp b - Real.exp a) * Real.exp (-(a + b) / 2) = 2 * Real.sinh u by
        rw [Real.sinh_eq, sub_mul, ← Real.exp_add, ← Real.exp_add,
          show b + -(a + b) / 2 = u by dsimp [u]; ring,
          show a + -(a + b) / 2 = -u by dsimp [u]; ring]
        ring,
      show b - a = 2 * u by dsimp [u]; ring,
      mul_div_mul_left _ _ two_ne_zero]
    have hmono : MonotoneOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun t _ ↦ ((Real.hasDerivAt_sinh t).sub
          (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
        fun t _ ↦ by
          have hd : deriv (fun r : ℝ ↦ Real.sinh r - r) t = Real.cosh t - 1 :=
            ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv
          rw [hd]
          linarith [Real.one_le_cosh t]
    rcases Ne.lt_or_gt hu with hneg | hpos
    · have hle : 0 ≤ Real.sinh (-u) - (-u) := by
        simpa using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
          (neg_nonneg.mpr hneg.le) (neg_nonneg.mpr hneg.le)
      rw [Real.sinh_neg] at hle
      exact (one_le_div_of_neg hneg).mpr (by linarith)
    · have hle : 0 ≤ Real.sinh u - u := by
        simpa using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hpos.le hpos.le
      exact (one_le_div hpos).mpr (by linarith)

open scoped Matrix.Norms.L2Operator in
private lemma frobNorm_le_frobNorm_invSqrt_expFDeriv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (W : Matrix n n ℝ) :
    frobNorm W ≤ frobNorm
      ((exp A) ^ (-(1 / 2 : ℝ)) * TauCeti.expFDeriv ℝ A W * (exp A) ^ (-(1 / 2 : ℝ))) := by
  let U : Matrix.unitaryGroup n ℝ := hA.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star U)
  have he_apply (M : Matrix n n ℝ) : e M = (U : Matrix n n ℝ)ᵀ * M * (U : Matrix n n ℝ) := by
    change ((Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star U)) M) = _
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have hfrob_e (M : Matrix n n ℝ) : frobNorm (e M) = frobNorm M := by
    rw [he_apply]
    exact frobNorm_conj_orthogonal (eigenvectorUnitary_mul_transpose hA) M
  have he_invSqrt : e ((exp A) ^ (-(1 / 2 : ℝ))) =
      diagonal (fun i ↦ Real.exp (-(1 / 2 : ℝ) * hA.eigenvalues i)) := by
    rw [hA.posDef_exp.rpow_eq_exp_smul_cfc_log, hA.cfc_log_exp, he_apply]
    exact conj_eigenvectorUnitary_exp hA (-(1 / 2 : ℝ))
  have he_prod : e ((exp A) ^ (-(1 / 2 : ℝ)) * TauCeti.expFDeriv ℝ A W * (exp A) ^ (-(1 / 2 : ℝ))) =
      Matrix.of (fun i j ↦ (dslope Real.exp (hA.eigenvalues i) (hA.eigenvalues j) *
        Real.exp (-(hA.eigenvalues i + hA.eigenvalues j) / 2)) * (e W) i j) := by
    rw [map_mul, map_mul, he_invSqrt, hA.expFDeriv_eigenbasis W]
    ext i j
    simp only [diagonal_mul, mul_diagonal, Matrix.of_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [show Real.exp (-(1 / 2 : ℝ) * hA.eigenvalues i) * (dslope Real.exp (hA.eigenvalues i)
        (hA.eigenvalues j) * e W i j) * Real.exp (-(1 / 2 : ℝ) * hA.eigenvalues j) =
      dslope Real.exp (hA.eigenvalues i) (hA.eigenvalues j) *
        (Real.exp (-(1 / 2 : ℝ) * hA.eigenvalues i) *
          Real.exp (-(1 / 2 : ℝ) * hA.eigenvalues j)) * e W i j by ring,
      ← Real.exp_add,
      show -(1 / 2 : ℝ) * hA.eigenvalues i + -(1 / 2 : ℝ) * hA.eigenvalues j =
        -(hA.eigenvalues i + hA.eigenvalues j) / 2 by ring]
  rw [← hfrob_e W, ← hfrob_e (_ * _ * _), he_prod, PosDefMatrix.frobNorm_def,
    PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [Matrix.of_apply]
  simpa only [one_mul, mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right
      (one_le_dslope_exp_mul_exp_neg_midpoint (hA.eigenvalues i) (hA.eigenvalues j))
      (abs_nonneg ((e W) i j))) 2

open scoped Matrix.Norms.L2Operator in
private lemma frobNorm_le_card_mul_norm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : frobNorm M ≤ (Fintype.card n : ℝ) * ‖M‖ := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
  calc √(∑ i : n, ∑ j : n, M i j ^ 2) ≤ √(∑ _i : n, ∑ _j : n, ‖M‖ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M i j) 2)
    _ = (Fintype.card n : ℝ) * ‖M‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * ‖M‖ ^ 2) =
          ((Fintype.card n : ℝ) * ‖M‖) ^ 2 by ring,
          Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]

private lemma frobNorm_add_le {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let toE (M : Matrix n n ℝ) : EuclideanSpace ℝ (n × n) :=
    (WithLp.equiv 2 (n × n → ℝ)).symm fun p ↦ M p.1 p.2
  have hfrob_eucl (M : Matrix n n ℝ) : frobNorm M = ‖toE M‖ := by
    rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def,
      EuclideanSpace.norm_eq (toE M), Fintype.sum_prod_type]
    simp [toE, Real.norm_eq_abs, sq_abs]
  rw [hfrob_eucl (A + B), hfrob_eucl A, hfrob_eucl B]
  exact norm_add_le (toE A) (toE B)

private lemma frobNorm_smul_of_nonneg {n : Type*} [Fintype n] {h : ℝ} (hh : 0 ≤ h)
    (M : Matrix n n ℝ) : frobNorm (h • M) = h * frobNorm M := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def,
    PosDefMatrix.frobNormSq_def,
    show (∑ i, ∑ j, (h • M) i j ^ 2) = h ^ 2 * ∑ i, ∑ j, M i j ^ 2 by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum],
    Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]

open scoped Matrix.Norms.L2Operator in
private lemma frobNorm_diff_le_of_mvt {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → Matrix n n ℝ} (hf : Differentiable ℝ f) {a b M : ℝ}
    (hbound : ∀ s ∈ uIcc a b, ‖deriv f s - deriv f a‖ ≤ M) :
    frobNorm (f b - f a) ≤ |b - a| * frobNorm (deriv f a) + (Fintype.card n : ℝ) * M * |b - a| ∧
      |b - a| * frobNorm (deriv f a) ≤
        frobNorm (f b - f a) + (Fintype.card n : ℝ) * M * |b - a| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ ((hf s).hasDerivAt.sub ((hasDerivAt_id s).smul_const (deriv f a))).hasDerivWithinAt)
    (fun s hs ↦ by simpa using hbound s hs) (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at hmvt
  rw [show (f b - b • deriv f a) - (f a - a • deriv f a) = f b - f a - (b - a) • deriv f a by
    rw [sub_smul]; abel] at hmvt
  have herr := (frobNorm_le_card_mul_norm (f b - f a - (b - a) • deriv f a)).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmvt (Nat.cast_nonneg _))
  have hsm : frobNorm ((b - a) • deriv f a) = |b - a| * frobNorm (deriv f a) := by
    rcases le_total 0 (b - a) with h | h
    · rw [frobNorm_smul_of_nonneg h, abs_of_nonneg h]
    · rw [show (b - a) • deriv f a = (-(b - a)) • (-deriv f a) by
          rw [neg_smul, smul_neg, neg_neg],
        frobNorm_smul_of_nonneg (neg_nonneg.mpr h), PosDefMatrix.frobNorm_neg, abs_of_nonpos h]
  have htri1 := frobNorm_add_le ((b - a) • deriv f a) (f b - f a - (b - a) • deriv f a)
  rw [add_sub_cancel] at htri1
  have htri2 := frobNorm_add_le (f b - f a) (-(f b - f a - (b - a) • deriv f a))
  rw [PosDefMatrix.frobNorm_neg, ← sub_eq_add_neg, sub_sub_cancel] at htri2
  exact ⟨by linarith, by linarith⟩

/-- Every `Matrix.PosDefMatrix.geodesic P Q` is a constant-speed minimizing geodesic segment. -/
theorem isGeodesicSegment_posDefGeodesic {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : PosDefMatrix n) : TauCeti.IsGeodesicSegment (PosDefMatrix.geodesic P Q) P Q where
  source := PosDefMatrix.geodesic_zero P Q
  target := PosDefMatrix.geodesic_one P Q
  dist_eq s _ t _ := by
    let Pnh : Matrix n n ℝ := P.invSqrt
    let H := cfc Real.log (Pnh * (Q : Matrix n n ℝ) * Pnh)
    have hH := isHermitian_cfc_log (Pnh * (Q : Matrix n n ℝ) * Pnh)
    have hPnh_unit : IsUnit Pnh := P.invSqrt.prop.isUnit
    have hcongr (r : ℝ) : PosDefMatrix.congr Pnh hPnh_unit (PosDefMatrix.geodesic P Q r) =
        ⟨exp (r • H), (isHermitian_smul_real hH r).posDef_exp⟩ := by
      ext : 1
      dsimp only [Pnh, H]
      rw [PosDefMatrix.coe_congr, PosDefMatrix.coe_geodesic,
        ← conjTranspose_eq_transpose_of_trivial, P.invSqrt.prop.1.eq,
        ← PosDefMatrix.coe_sqrt, ← PosDefMatrix.coe_invSqrt]
      simp only [← Matrix.mul_assoc]
      rw [P.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_assoc, P.sqrt_mul_invSqrt, Matrix.mul_one]
    rw [← PosDefMatrix.dist_congr _ hPnh_unit, hcongr s, hcongr t, PosDefMatrix.dist_def,
      PosDefMatrix.dist_def P Q, ← show Pnh = (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) from
        PosDefMatrix.coe_invSqrt P,
      show (exp (s • H)) ^ (-(1 / 2 : ℝ)) = exp ((-(1 / 2 : ℝ) * s) • H) by
        rw [(isHermitian_smul_real hH s).posDef_exp.rpow_eq_exp_smul_cfc_log,
          (isHermitian_smul_real hH s).cfc_log_exp, smul_smul],
      exp_add_smul, exp_add_smul,
      show -(1 / 2 : ℝ) * s + t + -(1 / 2 : ℝ) * s = t - s by ring,
      (isHermitian_smul_real hH (t - s)).cfc_log_exp, PosDefMatrix.frobNorm_def,
      PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_def,
      show (∑ i, ∑ j, ((t - s) • H) i j ^ 2) = (t - s) ^ 2 * ∑ i, ∑ j, H i j ^ 2 by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_sub_comm]

/-- **Exponential Metric Increasing (EMI) inequality** on `Matrix.PosDefMatrix n`: for any real
symmetric matrices $X, Y$, $\|X - Y\|_F \le d_{\mathrm{AI}}(\exp X, \exp Y)$. -/
theorem dist_exp_ge_frobNorm {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    frobNorm (X - Y) ≤ dist (⟨exp X, hX.posDef_exp⟩ : PosDefMatrix n) ⟨exp Y, hY.posDef_exp⟩ := by
  open scoped Matrix.Norms.L2Operator in
  let P : PosDefMatrix n := ⟨exp X, hX.posDef_exp⟩
  let Q : PosDefMatrix n := ⟨exp Y, hY.posDef_exp⟩
  rw [show frobNorm (X - Y) = frobNorm (Y - X) by rw [← PosDefMatrix.frobNorm_neg]; congr 1; abel]
  let γ : ℝ → PosDefMatrix n := PosDefMatrix.geodesic P Q
  let A : ℝ → Matrix n n ℝ := fun t ↦ cfc Real.log (γ t : Matrix n n ℝ)
  have hA_herm (t : ℝ) := isHermitian_cfc_log (γ t : Matrix n n ℝ)
  have hexpA (t : ℝ) := (γ t).prop.exp_cfc_log
  have hA0 : A 0 = X := by dsimp [A, γ]; rw [PosDefMatrix.geodesic_zero]; exact hX.cfc_log_exp
  have hA1 : A 1 = Y := by dsimp [A, γ]; rw [PosDefMatrix.geodesic_one]; exact hY.cfc_log_exp
  have hγ_coe_sm : ContDiff ℝ ∞ (fun t : ℝ ↦ (γ t : Matrix n n ℝ)) := by
    rw [show (fun t : ℝ ↦ (γ t : Matrix n n ℝ)) = fun t ↦ (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) *
      exp (t • cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
        (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))) * (P : Matrix n n ℝ) ^ (1 / 2 : ℝ) from
      funext fun t ↦ PosDefMatrix.coe_geodesic P Q t]
    exact (contDiff_const.mul
      ((contDiff_matrix_exp (n := n) (k := ∞)).comp (contDiff_id.smul contDiff_const))).mul
      contDiff_const
  have hA_sm : ContDiff ℝ ∞ A := contDiffOn_univ.mp
    (Matrix.contDiffOn_cfc_log.comp hγ_coe_sm.contDiffOn fun t _ ↦ (γ t).prop)
  let W : ℝ → Matrix n n ℝ := fun t ↦ deriv A t
  let Pnh : ℝ → Matrix n n ℝ := fun t ↦ (γ t : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  let M_map : ℝ × ℝ → Matrix n n ℝ := fun p ↦ Pnh p.1 * (γ (p.1 + p.2) : Matrix n n ℝ) * Pnh p.1
  let g : ℝ × ℝ → Matrix n n ℝ := fun p ↦ cfc Real.log (M_map p)
  have hM_pos (t h : ℝ) : (M_map (t, h)).PosDef := by
    have hPnh_pos := (γ t).invSqrt.prop
    rw [PosDefMatrix.coe_invSqrt] at hPnh_pos
    simpa only [M_map, Pnh, ← conjTranspose_eq_transpose_of_trivial, hPnh_pos.1.eq] using
      (γ (t + h)).prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hPnh_pos.isUnit)
  have hg_zero (t : ℝ) : g (t, 0) = 0 := by
    have hPnh_self : Pnh t * (γ t : Matrix n n ℝ) * Pnh t = 1 := by
      have h := congrArg PosDefMatrix.val (γ t).congr_invSqrt_self
      rwa [PosDefMatrix.coe_congr, PosDefMatrix.coe_one, ← conjTranspose_eq_transpose_of_trivial,
        (γ t).invSqrt.prop.1.eq, PosDefMatrix.coe_invSqrt] at h
    dsimp [g, M_map]
    rw [add_zero, hPnh_self, ← NormedSpace.exp_zero]
    exact (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian).cfc_log_exp
  let V : ℝ → Matrix n n ℝ := fun t ↦ Pnh t * deriv (fun s ↦ (γ s : Matrix n n ℝ)) t * Pnh t
  have hW_le_V (t : ℝ) : frobNorm (W t) ≤ frobNorm (V t) := by
    have hexp_deriv := (TauCeti.hasFDerivAt_exp (A t)).comp_hasDerivAt t
      ((hA_sm.differentiable (by simp)) t).hasDerivAt
    rw [show exp ∘ A = fun s ↦ (γ s : Matrix n n ℝ) from funext hexpA] at hexp_deriv
    have h := frobNorm_le_frobNorm_invSqrt_expFDeriv (hA_herm t) (W t)
    rwa [hexpA t, ← show V t = Pnh t * TauCeti.expFDeriv ℝ (A t) (W t) * Pnh t by
      dsimp [V]
      rw [hexp_deriv.unique ((hγ_coe_sm.differentiable (by simp)) t).hasDerivAt]] at h
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hP_sm : ContDiff ℝ ∞ Pnh := by
      rw [show Pnh = fun t ↦ exp ((-(1 / 2 : ℝ)) • A t) from funext fun t ↦ by
        dsimp [Pnh]
        rw [← hexpA t, (hA_herm t).posDef_exp.rpow_eq_exp_smul_cfc_log,
          (hA_herm t).cfc_log_exp]]
      exact (contDiff_matrix_exp (n := n) (k := ∞)).comp
        ((contDiff_const (c := (-(1 / 2 : ℝ)))).smul hA_sm)
    exact contDiffOn_univ.mp (Matrix.contDiffOn_cfc_log.comp
      (((hP_sm.comp contDiff_fst).mul (hγ_coe_sm.comp (contDiff_fst.add contDiff_snd))).mul
        (hP_sm.comp contDiff_fst)).contDiffOn fun p _ ↦ hM_pos p.1 p.2)
  have hline (p : ℝ × ℝ) : HasDerivAt (fun h : ℝ ↦ (p.1, h)) (0, 1) p.2 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      ext <;> simp [inv_mul_cancel₀ hh])
  have hderiv_g0 (t : ℝ) : deriv (fun h ↦ g (t, h)) 0 = V t := by
    have hd_g0 : HasDerivAt (fun h ↦ g (t, h)) (fderiv ℝ g (t, 0) (0, 1)) 0 :=
      ((hg_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
        (hline (t, 0))
    have hexp_g : HasDerivAt (fun h : ℝ ↦ exp (g (t, h)))
        (TauCeti.expFDeriv ℝ (0 : Matrix n n ℝ) (deriv (fun h ↦ g (t, h)) 0)) 0 := by
      rw [hd_g0.deriv]
      have h0 := (TauCeti.hasFDerivAt_exp (g (t, 0))).comp_hasDerivAt 0 hd_g0
      rwa [hg_zero t] at h0
    have hid0 : TauCeti.expFDeriv ℝ (0 : Matrix n n ℝ) =
        ContinuousLinearMap.id ℝ (Matrix n n ℝ) := by
      ext M i j
      rw [ContinuousLinearMap.id_apply,
        (by ext a b; simp : (0 : Matrix n n ℝ) = diagonal (fun _ : n ↦ RCLike.ofReal (0 : ℝ))),
        Matrix.expFDeriv_diagonal]
      simp [dslope_same]
    rw [hid0, ContinuousLinearMap.id_apply,
      show (fun h : ℝ ↦ exp (g (t, h))) = fun h ↦ M_map (t, h) from
        funext fun h ↦ (hM_pos t h).exp_cfc_log] at hexp_g
    exact hexp_g.unique (by
      simpa [M_map, V] using
        ((by simpa using hasDerivAt_comp_add_left (hγ_coe_sm.differentiable (by simp)) t 0 :
          HasDerivAt (fun h : ℝ ↦ (γ (t + h) : Matrix n n ℝ))
            (deriv (fun s ↦ (γ s : Matrix n n ℝ)) t) 0).const_mul (Pnh t)).mul_const (Pnh t))
  by_cases hn : Fintype.card n = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
    simp [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
  have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hW_bound : ∀ t ∈ Icc (0 : ℝ) 1, frobNorm (W t) ≤ dist P Q := by
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hg_part_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun h ↦ g (p.1, h)) p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun h ↦ g (p.1, h)) p.2) =
            fun p ↦ fderiv ℝ g p (0, 1) from funext fun p ↦ by
          have hfd : HasDerivAt (fun h ↦ g (p.1, h)) (fderiv ℝ g p (0, 1)) p.2 :=
            ((hg_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
              p.2 (hline p)
          exact hfd.deriv]
      exact ((hg_smooth.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
        hg_part_cont.continuousOn) (ε / Fintype.card n) (div_pos hε hcard_pos)
    set r : ℝ := min (1 / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
    have hr_le : r ≤ 1 / 2 := min_le_left _ _
    have hstep_dir (h : ℝ) (hh_abs : |h| = r) (hth : t + h ∈ Icc (0 : ℝ) 1) :
        r * frobNorm (W t) ≤ r * dist P Q + ε * r := by
      have hmvt := (frobNorm_diff_le_of_mvt (f := fun u ↦ g (t, u))
        (fun u ↦ ((hg_smooth.differentiable (by simp)).differentiableAt).comp u
          ((differentiableAt_const t).prodMk differentiableAt_id)) (a := 0) (b := h)
        (M := ε / Fintype.card n) fun s hs ↦ by
          have hs_abs : |s| ≤ r := by
            change s ∈ Icc (min 0 h) (max 0 h) at hs
            rcases le_total 0 h with hh0 | hh0
            · rw [min_eq_left hh0, max_eq_right hh0] at hs
              rw [abs_of_nonneg hs.1]
              exact hs.2.trans_eq ((abs_of_nonneg hh0).symm.trans hh_abs)
            · rw [min_eq_right hh0, max_eq_left hh0] at hs
              rw [abs_of_nonpos hs.2, neg_le]
              linarith [hs.1, (abs_of_nonpos hh0).symm.trans hh_abs]
          have hs_r := abs_le.mp hs_abs
          rw [← dist_eq_norm]
          exact (hδ (t, s) ⟨ht, ⟨by linarith, by linarith⟩⟩
            (t, 0) ⟨ht, ⟨by norm_num, by norm_num⟩⟩ (by
              rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
              exact max_lt hδ_pos (hs_abs.trans_lt ((min_le_right _ _).trans_lt
                (half_lt_self hδ_pos))))).le).2
      have hdist_eq : frobNorm (g (t, h)) = r * dist P Q := by
        have hd2 := (isGeodesicSegment_posDefGeodesic P Q).dist_eq t ht (t + h) hth
        rw [PosDefMatrix.dist_def] at hd2
        rw [hd2, abs_sub_comm, add_sub_cancel_left, hh_abs]
      simp only [sub_zero, hg_zero t, hderiv_g0 t, hh_abs, mul_div_cancel₀ _ hcard_pos.ne',
        hdist_eq] at hmvt
      have h1 := mul_le_mul_of_nonneg_left (hW_le_V t) hr_pos.le
      linarith
    rcases le_total t (1 / 2) with ht_le | ht_ge
    · have h1 := hstep_dir r (abs_of_pos hr_pos) ⟨by linarith [ht.1], by linarith⟩
      exact le_of_mul_le_mul_left (by linarith) hr_pos
    · have h1 := hstep_dir (-r) (by rw [abs_neg, abs_of_pos hr_pos])
        ⟨by linarith, by linarith [ht.2]⟩
      exact le_of_mul_le_mul_left (by linarith) hr_pos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      (hA_sm.continuous_deriv (by simp)).continuousOn) (ε / Fintype.card n) (div_pos hε hcard_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / δ))
  have hN_pos : (0 : ℝ) < N := (lt_max_of_lt_left zero_lt_one).trans hN
  have hstep_pos : 0 < 1 / (N : ℝ) := div_pos zero_lt_one hN_pos
  have hstep_lt_δ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos, mul_comm, ← div_lt_iff₀ hδ_pos]
    exact (le_max_right 1 (1 / δ)).trans_lt hN
  have hlocal (k : ℕ) (hk : k < N) :
      frobNorm (A (((k : ℝ) + 1) / (N : ℝ)) - A ((k : ℝ) / (N : ℝ))) ≤
        (1 / (N : ℝ)) * (dist P Q + ε) := by
    set t : ℝ := (k : ℝ) / (N : ℝ)
    set h : ℝ := 1 / (N : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hN_pos.le
    have hth1 : t + h ≤ 1 := by
      have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      calc t + h = ((k : ℝ) + 1) / N := by dsimp [t, h]; ring
        _ ≤ (N : ℝ) / N := div_le_div_of_nonneg_right hk1 hN_pos.le
        _ = 1 := div_self hN_pos.ne'
    have hmvt := (frobNorm_diff_le_of_mvt (hA_sm.differentiable (by simp)) (a := t) (b := t + h)
      (M := ε / Fintype.card n) fun s hs ↦ by
        rw [uIcc_of_le (by linarith)] at hs
        rw [← dist_eq_norm]
        exact (hδ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ⟨ht0, by linarith⟩ (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2])).le).1
    simp only [add_sub_cancel_left, abs_of_nonneg hstep_pos.le,
      mul_div_cancel₀ _ hcard_pos.ne'] at hmvt
    rw [show ((k : ℝ) + 1) / (N : ℝ) = t + h by dsimp [t, h]; ring]
    have h1 := mul_le_mul_of_nonneg_left (hW_bound t ⟨ht0, by linarith⟩) hstep_pos.le
    dsimp only [W] at h1
    linarith
  have htel : ∀ m ≤ N,
      frobNorm (A ((m : ℝ) / (N : ℝ)) - A 0) ≤ (m : ℝ) * ((1 / (N : ℝ)) * (dist P Q + ε)) := by
    intro m hm
    induction m with
    | zero => simp [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
    | succ m ih =>
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hlocal m (Nat.lt_of_succ_le hm)
      rw [show (((m + 1 : ℕ) : ℝ)) / (N : ℝ) = ((m : ℝ) + 1) / (N : ℝ) by push_cast; rfl]
      have htri : frobNorm (A (((m : ℝ) + 1) / (N : ℝ)) - A 0) ≤
          frobNorm (A ((m : ℝ) / (N : ℝ)) - A 0) +
            frobNorm (A (((m : ℝ) + 1) / (N : ℝ)) - A ((m : ℝ) / (N : ℝ))) := by
        rw [show A (((m : ℝ) + 1) / (N : ℝ)) - A 0 = (A ((m : ℝ) / (N : ℝ)) - A 0) +
          (A (((m : ℝ) + 1) / (N : ℝ)) - A ((m : ℝ) / (N : ℝ))) by abel]
        exact frobNorm_add_le _ _
      rw [show ((m + 1 : ℕ) : ℝ) * ((1 / (N : ℝ)) * (dist P Q + ε)) =
        (m : ℝ) * ((1 / (N : ℝ)) * (dist P Q + ε)) + (1 / (N : ℝ)) * (dist P Q + ε) by
          push_cast; ring]
      linarith only [h1, h2, htri]
  have hfinal := htel N le_rfl
  rwa [div_self hN_pos.ne', hA0, hA1, ← mul_assoc, mul_one_div,
    div_self hN_pos.ne', one_mul] at hfinal

private lemma catZero_midpoint_ineq {n : Type*} [Fintype n] [DecidableEq n]
    (P Q W₀ : PosDefMatrix n) :
    let m₀ := PosDefMatrix.geodesic P Q (1 / 2)
    dist W₀ m₀ ^ 2 ≤ (dist W₀ P ^ 2 + dist W₀ Q ^ 2) / 2 - dist P Q ^ 2 / 4 := by
  dsimp only
  set m₀ : PosDefMatrix n := PosDefMatrix.geodesic P Q (1 / 2) with hm₀_def
  let Ph : Matrix n n ℝ := P.sqrt
  let Pnh : Matrix n n ℝ := P.invSqrt
  let mnh : Matrix n n ℝ := m₀.invSqrt
  let H := cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  have hH := isHermitian_cfc_log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  have hmnh_unit : IsUnit mnh := m₀.invSqrt.prop.isUnit
  let U : Matrix n n ℝ := mnh * Ph * exp ((1 / 4 : ℝ) • H)
  have hPh_t : Phᵀ = Ph := isHermitian_transpose_eq P.sqrt.prop.1
  have hmnh_t : mnhᵀ = mnh := isHermitian_transpose_eq m₀.invSqrt.prop.1
  have hexp_t (c : ℝ) : (exp (c • H))ᵀ = exp (c • H) :=
    isHermitian_transpose_eq (isHermitian_smul_real hH c).posDef_exp.1
  have hP1 : Ph * Pnh = 1 := P.sqrt_mul_invSqrt
  have hP2 : Pnh * Ph = 1 := P.invSqrt_mul_sqrt
  have hm₀_inv : mnh * mnh = Pnh * exp (-(1 / 2 : ℝ) • H) * Pnh := by
    rw [show mnh * mnh = (m₀ : Matrix n n ℝ)⁻¹ by
      rw [show mnh = (m₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) from PosDefMatrix.coe_invSqrt m₀,
        m₀.prop.rpow_eq_exp_smul_cfc_log, exp_add_smul,
        show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul, Matrix.exp_neg,
        m₀.prop.exp_cfc_log]]
    refine Matrix.inv_eq_right_inv ?_
    rw [hm₀_def, PosDefMatrix.coe_geodesic]
    change ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * exp ((1 / 2 : ℝ) • H) *
      (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) * _ = 1
    rw [← PosDefMatrix.coe_sqrt, ← show Ph = (P.sqrt : Matrix n n ℝ) from rfl]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ph Pnh, hP1, Matrix.one_mul,
      ← Matrix.mul_assoc (exp ((1 / 2 : ℝ) • H)), exp_add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, Matrix.one_mul, hP1]
  have hUtU : Uᵀ * U = 1 := by
    have hUt : Uᵀ = exp ((1 / 4 : ℝ) • H) * Ph * mnh := by
      dsimp [U]
      rw [transpose_mul, transpose_mul, hexp_t, hPh_t, hmnh_t, Matrix.mul_assoc]
    rw [hUt]
    calc exp ((1 / 4 : ℝ) • H) * Ph * mnh * U
        = exp ((1 / 4 : ℝ) • H) * ((Ph * Pnh) * exp (-(1 / 2 : ℝ) • H) * (Pnh * Ph)) *
            exp ((1 / 4 : ℝ) • H) := by
          dsimp [U]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc mnh mnh, hm₀_inv]
          simp only [Matrix.mul_assoc]
      _ = exp ((1 / 4 : ℝ) • H) * exp (-(1 / 2 : ℝ) • H) * exp ((1 / 4 : ℝ) • H) := by
          rw [hP1, hP2, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := by
          rw [exp_add_smul, exp_add_smul,
            show (1 / 4 : ℝ) + -(1 / 2 : ℝ) + (1 / 4 : ℝ) = 0 by norm_num,
            zero_smul, NormedSpace.exp_zero]
  let X : Matrix n n ℝ := -(1 / 2 : ℝ) • (U * H * Uᵀ)
  have hX_herm : X.IsHermitian := by
    have hUHUt : ∀ M : Matrix n n ℝ, (M * H * Mᵀ)ᵀ = M * H * Mᵀ := fun M ↦ by
      rw [transpose_mul, transpose_mul, transpose_transpose, isHermitian_transpose_eq hH,
        ← Matrix.mul_assoc]
    dsimp only [X]
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_eq_transpose_of_trivial,
      hUHUt U]
  have hmP : mnh * Ph = U * exp (-(1 / 4 : ℝ) • H) := by
    dsimp [U]
    rw [Matrix.mul_assoc, exp_add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, Matrix.mul_one]
  have hPm : Ph * mnh = exp (-(1 / 4 : ℝ) • H) * Uᵀ := by
    have ht := congrArg Matrix.transpose hmP
    rwa [transpose_mul, transpose_mul, hPh_t, hmnh_t, hexp_t] at ht
  have hmap_exp (c : ℝ) := exp_conj_orthogonal hUtU (mul_eq_one_comm.mp hUtU) (c • H)
  have hP_congr : PosDefMatrix.congr mnh hmnh_unit P = ⟨exp X, hX_herm.posDef_exp⟩ := by
    ext : 1
    rw [PosDefMatrix.coe_congr, hmnh_t, ← P.sqrt_mul_sqrt,
      ← show Ph = (P.sqrt : Matrix n n ℝ) from rfl,
      ← Matrix.mul_assoc, hmP, Matrix.mul_assoc, hPm, ← Matrix.mul_assoc,
      Matrix.mul_assoc U, exp_add_smul,
      show -(1 / 4 : ℝ) + -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      hmap_exp (-(1 / 2 : ℝ))]
    congr 1
    dsimp [X]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hQ_congr : PosDefMatrix.congr mnh hmnh_unit Q = ⟨exp (-X), hX_herm.neg.posDef_exp⟩ := by
    ext : 1
    rw [PosDefMatrix.coe_congr, hmnh_t,
      show (Q : Matrix n n ℝ) = Ph * exp H * Ph by
        have h1 := congrArg PosDefMatrix.val (isGeodesicSegment_posDefGeodesic P Q).target.symm
        rwa [PosDefMatrix.coe_geodesic, one_smul, ← PosDefMatrix.coe_sqrt] at h1,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmP, Matrix.mul_assoc, hPm,
      ← Matrix.mul_assoc, Matrix.mul_assoc U,
      show exp (-(1 / 4 : ℝ) • H) * exp H = exp ((3 / 4 : ℝ) • H) by
        conv_lhs => arg 2; rw [← one_smul ℝ H]
        rw [exp_add_smul]; congr 1; norm_num,
      Matrix.mul_assoc U, exp_add_smul,
      show (3 / 4 : ℝ) + -(1 / 4 : ℝ) = 1 / 2 by norm_num,
      hmap_exp (1 / 2 : ℝ)]
    congr 1
    dsimp [X]
    rw [Matrix.mul_smul, Matrix.smul_mul, neg_smul, neg_neg]
  have hm₀_self : PosDefMatrix.congr mnh hmnh_unit m₀ = 1 := m₀.congr_invSqrt_self
  set W' : PosDefMatrix n := PosDefMatrix.congr mnh hmnh_unit W₀ with hW'_def
  let Y : Matrix n n ℝ := cfc Real.log (W' : Matrix n n ℝ)
  have hY_herm := isHermitian_cfc_log (W' : Matrix n n ℝ)
  have hW'_eq : W' = ⟨exp Y, hY_herm.posDef_exp⟩ := by ext : 1; exact W'.prop.exp_cfc_log.symm
  have hdist_W₀m₀ : dist W₀ m₀ = frobNorm Y := by
    rw [← PosDefMatrix.dist_congr mnh hmnh_unit W₀ m₀, ← hW'_def, hm₀_self,
      PosDefMatrix.dist_one_right_eq_frobNorm]
  have hdist_PQ : dist P Q = 2 * frobNorm X := by
    have hP1' : dist P m₀ = frobNorm X := by
      rw [← PosDefMatrix.dist_congr mnh hmnh_unit P m₀, hm₀_self, hP_congr,
        PosDefMatrix.dist_one_right_eq_frobNorm, PosDefMatrix.coe_mk, hX_herm.cfc_log_exp]
    have hm₀_seg := (isGeodesicSegment_posDefGeodesic P Q).dist_source_apply
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← hm₀_def] at hm₀_seg
    linarith only [hP1', hm₀_seg]
  have hsq1 : frobNorm (Y - X) ^ 2 ≤ dist W₀ P ^ 2 := by
    refine pow_le_pow_left₀ (PosDefMatrix.frobNorm_nonneg _) ?_ 2
    rw [← PosDefMatrix.dist_congr mnh hmnh_unit W₀ P, ← hW'_def, hW'_eq, hP_congr]
    exact dist_exp_ge_frobNorm hY_herm hX_herm
  have hsq2 : frobNorm (Y + X) ^ 2 ≤ dist W₀ Q ^ 2 := by
    refine pow_le_pow_left₀ (PosDefMatrix.frobNorm_nonneg _) ?_ 2
    rw [← PosDefMatrix.dist_congr mnh hmnh_unit W₀ Q, ← hW'_def, hW'_eq, hQ_congr,
      show Y + X = Y - (-X) by abel]
    exact dist_exp_ge_frobNorm hY_herm hX_herm.neg
  rw [hdist_W₀m₀, hdist_PQ]
  linarith only [frobNorm_sub_sq_add_frobNorm_add_sq Y X, hsq1, hsq2]

/-- The positive definite cone `Matrix.PosDefMatrix n` is a $\mathrm{CAT}(0)$ space under the
affine-invariant Riemannian metric. -/
scoped instance instIsCATZeroSpacePosDefMatrix {n : Type*} [Fintype n] [DecidableEq n] :
    TauCeti.IsCATZeroSpace (PosDefMatrix n) where
  exists_isGeodesicSegment P Q :=
    ⟨PosDefMatrix.geodesic P Q, isGeodesicSegment_posDefGeodesic P Q⟩
  dist_sq_le_of_dist_eq_half {P Q M} hx hy Z := by
    have hMm₀_eq : M = PosDefMatrix.geodesic P Q (1 / 2) := by
      have hM := catZero_midpoint_ineq P Q M
      rw [dist_comm M P, hx, hy] at hM
      have h0 : dist M (PosDefMatrix.geodesic P Q (1 / 2)) ^ 2 ≤ 0 := by linarith only [hM, hx]
      have hd_nn : 0 ≤ dist M (PosDefMatrix.geodesic P Q (1 / 2)) := dist_nonneg
      exact dist_eq_zero.mp (by nlinarith only [h0, hd_nn])
    rw [hMm₀_eq]
    exact catZero_midpoint_ineq P Q Z

/-- `DetOneSPD.geodesic P Q` is a constant-speed minimizing geodesic segment in `DetOneSPD d`. -/
theorem DetOneSPD.isGeodesicSegment_geodesic {d : ℕ} (P Q : DetOneSPD d) :
    TauCeti.IsGeodesicSegment (DetOneSPD.geodesic P Q) P Q where
  source := DetOneSPD.geodesic_zero P Q
  target := DetOneSPD.geodesic_one P Q
  dist_eq s hs t ht := (isGeodesicSegment_posDefGeodesic P.toPosDef Q.toPosDef).dist_eq s hs t ht

/-- Distance along `DetOneSPD.geodesic P Q` scales linearly with parameter difference. -/
theorem DetOneSPD.dist_geodesic {d : ℕ} (P Q : DetOneSPD d) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (DetOneSPD.geodesic P Q s) (DetOneSPD.geodesic P Q t) = |t - s| * dist P Q := by
  rw [(DetOneSPD.isGeodesicSegment_geodesic P Q).dist_eq s hs t ht, abs_sub_comm]

/-- The determinant-one SPD slice `DetOneSPD d` ($\mathscr{P}_d$) is a $\mathrm{CAT}(0)$ space. -/
scoped instance instIsCATZeroSpaceDetOneSPD {d : ℕ} : TauCeti.IsCATZeroSpace (DetOneSPD d) :=
  let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin d)) :=
    Papers.arxiv_2607_06723.instIsCATZeroSpacePosDefMatrix
  let _ : TauCeti.IsGeodesicSpace (DetOneSPD d) :=
    ⟨fun P Q ↦ ⟨DetOneSPD.geodesic P Q, DetOneSPD.isGeodesicSegment_geodesic P Q⟩⟩
  TauCeti.IsCATZeroSpace.of_isometry DetOneSPD.isometry_toPosDef

/-- The image of `DetOneSPD d` is geodesically convex in `Matrix.PosDefMatrix (Fin d)`. -/
theorem DetOneSPD.isGeodesicallyConvex_range_toPosDef {d : ℕ} :
    Metric.IsGeodesicallyConvex
      (Set.range (DetOneSPD.toPosDef : DetOneSPD d → PosDefMatrix (Fin d))) := by
  let _ : TauCeti.IsCATZeroSpace (PosDefMatrix (Fin d)) :=
    Papers.arxiv_2607_06723.instIsCATZeroSpacePosDefMatrix
  rw [Metric.isGeodesicallyConvex_def]
  rintro γ x y hγ ⟨P, rfl⟩ ⟨Q, rfl⟩ t ht
  exact ⟨DetOneSPD.geodesic P Q t,
    (hγ.eqOn (isGeodesicSegment_posDefGeodesic P.toPosDef Q.toPosDef) ht).symm⟩

end EMIAndCATZero

/-! ### 3. AIRM curvature tensor and sectional curvature bounds (Lemma 1) -/

section AIRMCurvature

/-- The affine-invariant Riemannian curvature tensor at the identity:
$R(X, Y)Z = -\frac{1}{4}[[X, Y], Z]$. -/
def airmCurvatureTensor {n : Type*} [Fintype n]
    (X Y Z : Matrix n n ℝ) : Matrix n n ℝ :=
  -(1 / 4 : ℝ) • ((X * Y - Y * X) * Z - Z * (X * Y - Y * X))

/-- Definitional equality for `airmCurvatureTensor`. -/
theorem airmCurvatureTensor_def {n : Type*} [Fintype n]
    (X Y Z : Matrix n n ℝ) :
    airmCurvatureTensor X Y Z = -(1 / 4 : ℝ) • ((X * Y - Y * X) * Z - Z * (X * Y - Y * X)) := by
  rfl

/-- The affine-invariant sectional curvature at the identity of the plane spanned by `X, Y`:
$\mathrm{sec}(X, Y) = -\frac{1}{4}\frac{\|[X, Y]\|_F^2}{\|X\|_F^2 \|Y\|_F^2 -
\langle X, Y\rangle_F^2}$. -/
def airmSectionalCurvature {n : Type*} [Fintype n] (X Y : Matrix n n ℝ) : ℝ :=
  -(1 / 4 : ℝ) * (frobNorm (X * Y - Y * X) ^ 2 /
    (frobNorm X ^ 2 * frobNorm Y ^ 2 - ((Xᵀ * Y).trace) ^ 2))

/-- Definitional equality for `airmSectionalCurvature`. -/
theorem airmSectionalCurvature_def {n : Type*} [Fintype n] (X Y : Matrix n n ℝ) :
    airmSectionalCurvature X Y = -(1 / 4 : ℝ) * (frobNorm (X * Y - Y * X) ^ 2 /
      (frobNorm X ^ 2 * frobNorm Y ^ 2 - ((Xᵀ * Y).trace) ^ 2)) := by
  rfl

/-- Upper bound $\mathrm{sec}(X, Y) \le 0$ for linearly independent tangent
matrices $X, Y$. -/
theorem airmSectionalCurvature_nonpos {n : Type*} [Fintype n] {X Y : Matrix n n ℝ}
    (hdenom : 0 < frobNorm X ^ 2 * frobNorm Y ^ 2 - ((Xᵀ * Y).trace) ^ 2) :
    airmSectionalCurvature X Y ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hdenom.le)

/-- Sharp lower bound $-\frac{1}{2} \le \mathrm{sec}(X, Y)$ for symmetric tangent matrices
$X, Y$ spanning a nondegenerate $2$-plane. -/
theorem neg_half_le_airmSectionalCurvature {n : Type*} [Fintype n]
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hdenom : 0 < frobNorm X ^ 2 * frobNorm Y ^ 2 - ((Xᵀ * Y).trace) ^ 2) :
    -(1 / 2 : ℝ) ≤ airmSectionalCurvature X Y := by
  classical
  have hX_sq_pos : 0 < frobNorm X ^ 2 := by
    nlinarith [sq_nonneg (Xᵀ * Y).trace, sq_nonneg (frobNorm Y)]
  have hX_sq_ne : frobNorm X ^ 2 ≠ 0 := hX_sq_pos.ne'
  let c : ℝ := (Xᵀ * Y).trace / frobNorm X ^ 2
  let Y' : Matrix n n ℝ := Y - c • X
  have hXt : Xᵀ = X := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hX.eq
  have hYt : Yᵀ = Y := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hY.eq
  have hY't : Y'ᵀ = Y' := by simp [Y', hXt, hYt]
  have hcomm_eq : X * Y' - Y' * X = X * Y - Y * X := by
    dsimp [Y']
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have hdenom_eq : frobNorm X ^ 2 * frobNorm Y' ^ 2 =
      frobNorm X ^ 2 * frobNorm Y ^ 2 - ((Xᵀ * Y).trace) ^ 2 := by
    have hYX_tr : (Y * X).trace = (X * Y).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, hXt, hYt]
    have hY_sq : (Y * Y).trace = frobNorm Y ^ 2 := by
      rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hYt]
    have hX_sq : (X * X).trace = frobNorm X ^ 2 := by
      rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hXt]
    rw [PosDefMatrix.frobNorm_sq Y', PosDefMatrix.frobNormSq_eq_trace_transpose_mul Y', hY't]
    have hX_ne : frobNorm X ≠ 0 := fun h ↦ hX_sq_ne (by simp [h])
    dsimp [Y', c]
    simp only [Matrix.sub_mul, mul_sub, Matrix.smul_mul, mul_smul_comm,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hY_sq, hX_sq, hXt, hYX_tr]
    field_simp [hX_ne]
    ring
  let U : Matrix.unitaryGroup n ℝ := hX.eigenvectorUnitary
  let ev := hX.eigenvalues
  let D : Matrix n n ℝ := diagonal ev
  let Z : Matrix n n ℝ := (U : Matrix n n ℝ)ᵀ * Y' * (U : Matrix n n ℝ)
  have hU := eigenvectorUnitary_mul_transpose hX
  have hfrob_orth (M : Matrix n n ℝ) := frobNorm_conj_orthogonal hU M
  have hD_eq : (U : Matrix n n ℝ)ᵀ * X * (U : Matrix n n ℝ) = D := by
    simpa [D, ev, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hX.conjStarAlgAut_star_eigenvectorUnitary
  have hDZ_conj : (U : Matrix n n ℝ)ᵀ * (X * Y' - Y' * X) * (U : Matrix n n ℝ) =
      D * Z - Z * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hD_eq]
    dsimp [Z]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix n n ℝ) (U : Matrix n n ℝ)ᵀ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc (U : Matrix n n ℝ) (U : Matrix n n ℝ)ᵀ, hU, Matrix.one_mul]
  have hZt : Zᵀ = Z := by
    simp only [Z, transpose_mul, transpose_transpose, hY't, Matrix.mul_assoc]
  have hD_sq : frobNorm D ^ 2 = ∑ i : n, ev i ^ 2 := by
    rw [frobNorm_sq_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [D, Matrix.diagonal_apply_ne _ hj.symm])
      (by simp)]
    simp [D]
  let er (i : n) := Finset.univ.erase i
  have hcomm_bound : frobNorm (D * Z - Z * D) ^ 2 ≤ 2 * frobNorm D ^ 2 * frobNorm Z ^ 2 := by
    rw [frobNorm_sq_eq_sum, hD_sq]
    simp_rw [show ∀ i j : n, ((D * Z - Z * D) i j) ^ 2 = (ev i - ev j) ^ 2 * Z i j ^ 2 by
      intro i j; simp only [Matrix.sub_apply, D, diagonal_mul, mul_diagonal]; ring]
    have h2' : (∑ i : n, ∑ j ∈ er i, ev j ^ 2 * Z i j ^ 2) =
        ∑ i : n, ev i ^ 2 * ∑ j ∈ er i, Z i j ^ 2 := by
      have h2 : (∑ i : n, ∑ j ∈ er i, ev j ^ 2 * Z i j ^ 2) =
          ∑ j : n, ∑ i ∈ er j, ev j ^ 2 * Z i j ^ 2 := by
        simp_rw [er, Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
      rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]
      exact congrArg (ev j ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ by
        rw [show Z i j = Z j i by simpa using congrFun (congrFun hZt j) i])
    have hoff_half (i : n) : 2 * ∑ j ∈ er i, Z i j ^ 2 ≤ frobNorm Z ^ 2 := by
      rw [frobNorm_sq_eq_sum,
        ← Finset.add_sum_erase Finset.univ (fun a ↦ ∑ b : n, Z a b ^ 2) (Finset.mem_univ i)]
      have hr1 : ∑ j ∈ er i, Z i j ^ 2 ≤ ∑ b : n, Z i b ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
      have hr2 : ∑ j ∈ er i, Z i j ^ 2 ≤ ∑ a ∈ er i, ∑ b : n, Z a b ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ by
          rw [show Z i a = Z a i by simpa using congrFun (congrFun hZt a) i]
          exact Finset.single_le_sum (fun b _ ↦ sq_nonneg (Z a b)) (Finset.mem_univ i)
      linarith
    calc ∑ i : n, ∑ j : n, (ev i - ev j) ^ 2 * Z i j ^ 2
        = ∑ i : n, ∑ j ∈ er i, (ev i - ev j) ^ 2 * Z i j ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (ev i - ev j) ^ 2 * Z i j ^ 2)
              (Finset.mem_univ i), sub_self, zero_pow two_ne_zero, zero_mul, zero_add]
      _ ≤ ∑ i : n, (2 * ev i ^ 2 * ∑ j ∈ er i, Z i j ^ 2 +
            2 * ∑ j ∈ er i, ev j ^ 2 * Z i j ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsq : (ev i - ev j) ^ 2 ≤ 2 * (ev i ^ 2 + ev j ^ 2) := by
            nlinarith [sq_nonneg (ev i + ev j)]
          linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (Z i j))]
      _ = 2 * ∑ i : n, ev i ^ 2 * (2 * ∑ j ∈ er i, Z i j ^ 2) := by
          rw [Finset.sum_add_distrib]
          simp_rw [mul_assoc (2 : ℝ), ← Finset.mul_sum]
          rw [h2', ← two_mul, Finset.mul_sum]
          exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      _ ≤ 2 * ∑ i : n, ev i ^ 2 * frobNorm Z ^ 2 := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hoff_half i) (sq_nonneg _))
            zero_le_two
      _ = 2 * (∑ i : n, ev i ^ 2) * frobNorm Z ^ 2 := by
          rw [← Finset.sum_mul]
          simp only [mul_assoc]
  have hcomm_final : frobNorm (X * Y - Y * X) ^ 2 ≤
      2 * (frobNorm X ^ 2 * frobNorm Y ^ 2 - ((Xᵀ * Y).trace) ^ 2) := by
    calc frobNorm (X * Y - Y * X) ^ 2 = frobNorm (D * Z - Z * D) ^ 2 := by
          rw [← hcomm_eq, ← hfrob_orth (X * Y' - Y' * X), hDZ_conj]
      _ ≤ 2 * frobNorm D ^ 2 * frobNorm Z ^ 2 := hcomm_bound
      _ = 2 * (frobNorm X ^ 2 * frobNorm Y' ^ 2) := by
          rw [← hD_eq, hfrob_orth]; dsimp [Z]; rw [hfrob_orth, mul_assoc]
      _ = 2 * (frobNorm X ^ 2 * frobNorm Y ^ 2 - ((Xᵀ * Y).trace) ^ 2) := by rw [hdenom_eq]
  rw [airmSectionalCurvature]
  have hdiv := (div_le_iff₀ hdenom).mpr hcomm_final
  linarith

/-- Affine-invariant sectional curvature at an arbitrary basepoint $P \in \mathrm{SPD}^n$ of the
plane spanned by symmetric tangent matrices $U, V$, obtained by whitening
$\widetilde{U} = P^{-1/2} U P^{-1/2}$, $\widetilde{V} = P^{-1/2} V P^{-1/2}$ under congruence
invariance. -/
def airmSectionalCurvatureAt {n : Type*} [Fintype n] [DecidableEq n]
    (P : PosDefMatrix n) (U V : Matrix n n ℝ) : ℝ :=
  airmSectionalCurvature ((P.invSqrt : Matrix n n ℝ) * U * (P.invSqrt : Matrix n n ℝ))
    ((P.invSqrt : Matrix n n ℝ) * V * (P.invSqrt : Matrix n n ℝ))

/-- Definitional equality for `airmSectionalCurvatureAt`. -/
theorem airmSectionalCurvatureAt_def {n : Type*} [Fintype n] [DecidableEq n]
    (P : PosDefMatrix n) (U V : Matrix n n ℝ) :
    airmSectionalCurvatureAt P U V =
      airmSectionalCurvature ((P.invSqrt : Matrix n n ℝ) * U * (P.invSqrt : Matrix n n ℝ))
        ((P.invSqrt : Matrix n n ℝ) * V * (P.invSqrt : Matrix n n ℝ)) := by
  rfl

/-- **Lemma 1.** At every
basepoint $P \in \mathrm{SPD}^n$ (and hence on $\mathrm{SPD}^d$, its totally geodesic
determinant-one slice $\mathscr{P}_d$, and every totally geodesic submanifold), every nondegenerate
$2$-plane spanned by symmetric tangent vectors $U, V$ satisfies
$-\frac{1}{2} \le \mathrm{sec}_P(U, V) \le 0$. -/
theorem airmSectionalCurvatureAt_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (P : PosDefMatrix n) {U V : Matrix n n ℝ} (hU : U.IsHermitian) (hV : V.IsHermitian)
    (hdenom : 0 < PosDefMatrix.traceMetric P U U * PosDefMatrix.traceMetric P V V -
      PosDefMatrix.traceMetric P U V ^ 2) :
    -(1 / 2 : ℝ) ≤ airmSectionalCurvatureAt P U V ∧ airmSectionalCurvatureAt P U V ≤ 0 := by
  let S : Matrix n n ℝ := P.invSqrt
  have hS_t : Sᵀ = S := isHermitian_transpose_eq P.invSqrt.prop.1
  have hSS : S * S = (P : Matrix n n ℝ)⁻¹ := by
    rw [show S = (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) from PosDefMatrix.coe_invSqrt P,
      P.prop.rpow_eq_exp_smul_cfc_log, exp_add_smul,
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul, Matrix.exp_neg,
      P.prop.exp_cfc_log]
  let X : Matrix n n ℝ := S * U * S
  let Y : Matrix n n ℝ := S * V * S
  have hX : X.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    dsimp [X]
    rw [transpose_mul, transpose_mul, hS_t, isHermitian_transpose_eq hU, Matrix.mul_assoc]
  have hY : Y.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    dsimp [Y]
    rw [transpose_mul, transpose_mul, hS_t, isHermitian_transpose_eq hV, Matrix.mul_assoc]
  have htr_eq {A B : Matrix n n ℝ} (hAt : Aᵀ = A) :
      ((S * A * S)ᵀ * (S * B * S)).trace = PosDefMatrix.traceMetric P A B := by
    rw [PosDefMatrix.traceMetric_def]
    calc ((S * A * S)ᵀ * (S * B * S)).trace
        = ((S * A * (S * S) * B) * S).trace := by
          rw [transpose_mul, transpose_mul, hS_t, hAt]
          simp only [Matrix.mul_assoc]
      _ = (S * (S * A * (S * S) * B)).trace := Matrix.trace_mul_comm _ S
      _ = ((S * S) * A * (S * S) * B).trace := by simp only [Matrix.mul_assoc]
      _ = ((P : Matrix n n ℝ)⁻¹ * A * (P : Matrix n n ℝ)⁻¹ * B).trace := by rw [hSS]
  have hX_norm : frobNorm X ^ 2 = PosDefMatrix.traceMetric P U U := by
    rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_eq_trace_transpose_mul]
    exact htr_eq (isHermitian_transpose_eq hU)
  have hY_norm : frobNorm Y ^ 2 = PosDefMatrix.traceMetric P V V := by
    rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_eq_trace_transpose_mul]
    exact htr_eq (isHermitian_transpose_eq hV)
  have hXY_tr : (Xᵀ * Y).trace = PosDefMatrix.traceMetric P U V :=
    htr_eq (isHermitian_transpose_eq hU)
  have hdenom' : 0 < frobNorm X ^ 2 * frobNorm Y ^ 2 - ((Xᵀ * Y).trace) ^ 2 := by
    rwa [hX_norm, hY_norm, hXY_tr]
  exact ⟨neg_half_le_airmSectionalCurvature hX hY hdenom', airmSectionalCurvature_nonpos hdenom'⟩

section ManifoldBridge

open scoped Bundle Manifold

private lemma invSqrt_mul_invSqrt_eq_inv {n : Type*} [Fintype n] [DecidableEq n]
    (P : PosDefMatrix n) :
    (P.invSqrt : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ) = (P : Matrix n n ℝ)⁻¹ := by
  have hS : (P.invSqrt : Matrix n n ℝ) = (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) :=
    PosDefMatrix.coe_invSqrt P
  rw [hS, P.prop.rpow_eq_exp_smul_cfc_log, exp_add_smul,
    show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul, Matrix.exp_neg,
    P.prop.exp_cfc_log]

private lemma trace_invSqrt_conj {n : Type*} [Fintype n] [DecidableEq n]
    (P : PosDefMatrix n) {A B : Matrix n n ℝ} (hAt : Aᵀ = A) :
    (((P.invSqrt : Matrix n n ℝ) * A * (P.invSqrt : Matrix n n ℝ))ᵀ *
      ((P.invSqrt : Matrix n n ℝ) * B * (P.invSqrt : Matrix n n ℝ))).trace =
      ((P : Matrix n n ℝ)⁻¹ * A * (P : Matrix n n ℝ)⁻¹ * B).trace := by
  let S : Matrix n n ℝ := P.invSqrt
  have hS_t : Sᵀ = S := isHermitian_transpose_eq P.invSqrt.prop.1
  calc ((S * A * S)ᵀ * (S * B * S)).trace
      = ((S * A * (S * S) * B) * S).trace := by
        rw [transpose_mul, transpose_mul, hS_t, hAt]
        simp only [Matrix.mul_assoc]
    _ = (S * (S * A * (S * S) * B)).trace := Matrix.trace_mul_comm _ S
    _ = ((S * S) * A * (S * S) * B).trace := by simp only [Matrix.mul_assoc]
    _ = ((P : Matrix n n ℝ)⁻¹ * A * (P : Matrix n n ℝ)⁻¹ * B).trace := by
        rw [invSqrt_mul_invSqrt_eq_inv P]

/-- At the identity `1 : PosDefHadamard n`, the Riemannian curvature tensor of
`Matrix.PosDefHadamard n` agrees with `airmCurvatureTensor`. -/
theorem airmCurvatureTensor_eq_posDefHadamard {n : Type*} [Fintype n] [DecidableEq n]
    (U V W : TangentSpace 𝓘(ℝ, SymMatrix n) (1 : PosDefHadamard n)) :
    (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) (1 : PosDefHadamard n)
        ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SymMatrix n)
          (PosDefHadamard n)).curvatureTensor 1 U V W)).val =
      airmCurvatureTensor
        (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) (1 : PosDefHadamard n) U).val
        (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) (1 : PosDefHadamard n) V).val
        (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) (1 : PosDefHadamard n) W).val := by
  rw [Matrix.curvatureTensor_posDefHadamard_eq, airmCurvatureTensor_def]
  simp only [Matrix.PosDefHadamard.mat_one, inv_one, Matrix.mul_one]
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- At any basepoint `P : PosDefHadamard n`, the Riemannian sectional curvature of
`Matrix.PosDefHadamard n` equals `airmSectionalCurvatureAt`. -/
theorem airmSectionalCurvatureAt_eq_posDefHadamard {n : Type*} [Fintype n] [DecidableEq n]
    (P : PosDefHadamard n) (U V : TangentSpace 𝓘(ℝ, SymMatrix n) P) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SymMatrix n)
        (PosDefHadamard n)).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection
          𝓘(ℝ, SymMatrix n) (M := PosDefHadamard n)) P U V =
      airmSectionalCurvatureAt (Matrix.posDefHadamardEquivPosDefMatrix P)
        (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P U).val
        (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P V).val := by
  let Ppd := Matrix.posDefHadamardEquivPosDefMatrix P
  let u := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P U).val
  let v := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P V).val
  let S : Matrix n n ℝ := Ppd.invSqrt
  have hU_sym : uᵀ = u := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P U).isSymm.eq
  have hV_sym : vᵀ = v := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P V).isSymm.eq
  have hgram : (Matrix.gram ℝ ![U, V]).det =
      frobNorm (S * u * S) ^ 2 * frobNorm (S * v * S) ^ 2 -
        ((S * u * S)ᵀ * (S * v * S)).trace ^ 2 := by
    rw [Matrix.real_det_gram_fin_two, Matrix.inner_posDefHadamard P U U,
      Matrix.inner_posDefHadamard P V V, Matrix.inner_posDefHadamard P U V,
      PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNorm_sq,
      PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
      PosDefMatrix.frobNormSq_eq_trace_transpose_mul,
      trace_invSqrt_conj Ppd hU_sym, trace_invSqrt_conj Ppd hV_sym,
      trace_invSqrt_conj Ppd hU_sym]
    dsimp only [Ppd]
    rw [Matrix.posDefHadamardEquivPosDefMatrix_apply]
  rw [CovariantDerivative.sectionalCurvature_apply,
    Matrix.inner_curvatureTensor_posDefHadamard_eq, hgram,
    ← PosDefMatrix.frobNorm_sq, airmSectionalCurvatureAt_def, airmSectionalCurvature_def,
    mul_div_assoc]

/-- Sectional curvature bounds $-\frac{1}{2} \le \mathrm{sec}_P(U, V) \le 0$ on the Riemannian
manifold `Matrix.PosDefHadamard n`. -/
theorem posDefHadamard_sectionalCurvature_bounds {n : Type*} [Fintype n] [DecidableEq n]
    (P : PosDefHadamard n) {U V : TangentSpace 𝓘(ℝ, SymMatrix n) P}
    (hUV : LinearIndependent ℝ ![U, V]) :
    -(1 / 2 : ℝ) ≤
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SymMatrix n)
          (PosDefHadamard n)).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection
            𝓘(ℝ, SymMatrix n) (M := PosDefHadamard n)) P U V ∧
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SymMatrix n)
          (PosDefHadamard n)).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection
            𝓘(ℝ, SymMatrix n) (M := PosDefHadamard n)) P U V ≤ 0 := by
  let u := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P U).val
  let v := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P V).val
  have hu : u.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P U).isSymm
  have hv : v.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (tangentSpaceCastModel 𝓘(ℝ, SymMatrix n) P V).isSymm
  have hdenom : 0 <
      PosDefMatrix.traceMetric (Matrix.posDefHadamardEquivPosDefMatrix P) u u *
        PosDefMatrix.traceMetric (Matrix.posDefHadamardEquivPosDefMatrix P) v v -
      PosDefMatrix.traceMetric (Matrix.posDefHadamardEquivPosDefMatrix P) u v ^ 2 := by
    have hgram := (Matrix.posDef_gram_of_linearIndependent hUV).det_pos
    rw [Matrix.real_det_gram_fin_two, Matrix.inner_posDefHadamard P U U,
      Matrix.inner_posDefHadamard P V V, Matrix.inner_posDefHadamard P U V] at hgram
    simp only [PosDefMatrix.traceMetric_def, Matrix.posDefHadamardEquivPosDefMatrix_apply]
    exact hgram
  rw [airmSectionalCurvatureAt_eq_posDefHadamard]
  exact airmSectionalCurvatureAt_bounds (Matrix.posDefHadamardEquivPosDefMatrix P) hu hv hdenom

/-- Tangent space predicate $T_P \mathscr{P}_d = \{U \in T_P \mathrm{SPD}^d :
\mathrm{tr}(P^{-1} U) = 0\}$ for the determinant-one slice $\mathscr{P}_d$ inside
`Matrix.PosDefHadamard (Fin d)`. -/
def detOneTangent {d : ℕ} (P : PosDefHadamard (Fin d))
    (U : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P) : Prop :=
  (P.mat⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val).trace = 0

/-- Definitional equality for `detOneTangent`. -/
theorem detOneTangent_def {d : ℕ} (P : PosDefHadamard (Fin d))
    (U : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P) :
    detOneTangent P U =
      ((P.mat⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val).trace = 0) := by
  rw [detOneTangent]

/-- Characterization of `detOneTangent` as vanishing of $\mathrm{tr}(P^{-1} U)$. -/
@[simp]
theorem detOneTangent_iff {d : ℕ} (P : PosDefHadamard (Fin d))
    (U : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P) :
    detOneTangent P U ↔
      (P.mat⁻¹ * (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val).trace = 0 := by
  rw [detOneTangent]

/-- **Total geodesy of $\mathscr{P}_d$:** any geodesic of `Matrix.PosDefHadamard (Fin d)`
starting at `P` with $\det P = 1$ and initial velocity `U` in $T_P \mathscr{P}_d$ stays in
$\mathscr{P}_d$ for all time `t : ℝ`. -/
theorem det_posDefGeodesic_eq_one_of_detOneTangent {d : ℕ} (P : PosDefHadamard (Fin d))
    {U : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P}
    (hP : P.mat.det = 1) (hU : detOneTangent P U) (t : ℝ) :
    (Matrix.posDefGeodesic P U t).mat.det = 1 := by
  let Ppd := Matrix.posDefHadamardEquivPosDefMatrix P
  let u := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val
  let H := Ppd.invSqrt.val * u * Ppd.invSqrt.val
  have hH_symm : H.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      isHermitian_transpose_eq Ppd.invSqrt.prop.1,
      (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).isSymm.eq, ← Matrix.mul_assoc]
  have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH_symm
  have hsqrt_det : Ppd.sqrt.val.det = 1 := by
    have hsq : Ppd.sqrt.val.det ^ 2 = 1 := by
      rw [sq, ← Matrix.det_mul, Ppd.sqrt_mul_sqrt,
        Matrix.posDefHadamardEquivPosDefMatrix_apply, hP]
    nlinarith [Ppd.sqrt.prop.det_pos]
  have hH_tr : H.trace = 0 := by
    dsimp only [H]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, invSqrt_mul_invSqrt_eq_inv Ppd,
      Matrix.posDefHadamardEquivPosDefMatrix_apply]
    exact hU
  rw [Matrix.posDefGeodesic_mat, Matrix.det_mul, Matrix.det_mul,
    det_exp_of_isHermitian (isHermitian_smul_real hH_herm t),
    Matrix.trace_smul, smul_eq_mul, hH_tr, mul_zero, Real.exp_zero, hsqrt_det, one_mul, mul_one]

/-- **Curvature-tensor invariance on $\mathscr{P}_d$:** for any tangent vectors
`U V W`, the ambient Levi-Civita curvature tensor of `Matrix.PosDefHadamard (Fin d)` takes values
in $T_P \mathscr{P}_d$ (since $\mathrm{tr}(P^{-1} R(U, V) W) = 0$ identically, restricting the
curvature tensor to $T_P \mathscr{P}_d$). -/
theorem detOneTangent_curvatureTensor {d : ℕ} (P : PosDefHadamard (Fin d))
    (U V W : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P) :
    detOneTangent P ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SymMatrix (Fin d))
      (PosDefHadamard (Fin d))).curvatureTensor P U V W) := by
  rw [detOneTangent_iff, Matrix.curvatureTensor_posDefHadamard_eq]
  let u := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val
  let v := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P V).val
  let w := (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P W).val
  change (P.mat⁻¹ * (-(1 / 4 : ℝ) •
    (u * P.mat⁻¹ * v * P.mat⁻¹ * w - v * P.mat⁻¹ * u * P.mat⁻¹ * w +
      w * P.mat⁻¹ * v * P.mat⁻¹ * u - w * P.mat⁻¹ * u * P.mat⁻¹ * v))).trace = 0
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub]
  simp only [← Matrix.mul_assoc]
  have h1 : (P.mat⁻¹ * w * P.mat⁻¹ * v * P.mat⁻¹ * u).trace =
      (P.mat⁻¹ * v * P.mat⁻¹ * u * P.mat⁻¹ * w).trace := by
    calc (P.mat⁻¹ * w * P.mat⁻¹ * v * P.mat⁻¹ * u).trace
        = ((P.mat⁻¹ * w) * (P.mat⁻¹ * v * P.mat⁻¹ * u)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P.mat⁻¹ * v * P.mat⁻¹ * u) * (P.mat⁻¹ * w)).trace := Matrix.trace_mul_comm _ _
      _ = (P.mat⁻¹ * v * P.mat⁻¹ * u * P.mat⁻¹ * w).trace := by simp only [Matrix.mul_assoc]
  have h2 : (P.mat⁻¹ * w * P.mat⁻¹ * u * P.mat⁻¹ * v).trace =
      (P.mat⁻¹ * u * P.mat⁻¹ * v * P.mat⁻¹ * w).trace := by
    calc (P.mat⁻¹ * w * P.mat⁻¹ * u * P.mat⁻¹ * v).trace
        = ((P.mat⁻¹ * w) * (P.mat⁻¹ * u * P.mat⁻¹ * v)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P.mat⁻¹ * u * P.mat⁻¹ * v) * (P.mat⁻¹ * w)).trace := Matrix.trace_mul_comm _ _
      _ = (P.mat⁻¹ * u * P.mat⁻¹ * v * P.mat⁻¹ * w).trace := by simp only [Matrix.mul_assoc]
  rw [h1, h2]
  ring

/-- **Sectional curvature bounds on $\mathscr{P}_d$:**
for every $P \in \mathscr{P}_d$ (`P.mat.det = 1`) and linearly independent tangent vectors
$U, V \in T_P \mathscr{P}_d$, the geodesics with initial velocities $U, V$ stay in $\mathscr{P}_d$
and the restricted sectional curvature satisfies $-\frac{1}{2} \le \mathrm{sec}_P(U, V) \le 0$. -/
theorem detOneSPD_sectionalCurvature_bounds {d : ℕ} (P : PosDefHadamard (Fin d))
    (hP : P.mat.det = 1) {U V : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P}
    (hU : detOneTangent P U) (hV : detOneTangent P V)
    (hUV : LinearIndependent ℝ ![U, V]) :
    (∀ t : ℝ, (Matrix.posDefGeodesic P U t).mat.det = 1) ∧
      (∀ t : ℝ, (Matrix.posDefGeodesic P V t).mat.det = 1) ∧
      -(1 / 2 : ℝ) ≤
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SymMatrix (Fin d))
            (PosDefHadamard (Fin d))).sectionalCurvature
            (CovariantDerivative.isMetricCompatible_leviCivitaConnection
              𝓘(ℝ, SymMatrix (Fin d)) (M := PosDefHadamard (Fin d))) P U V ∧
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, SymMatrix (Fin d))
            (PosDefHadamard (Fin d))).sectionalCurvature
            (CovariantDerivative.isMetricCompatible_leviCivitaConnection
              𝓘(ℝ, SymMatrix (Fin d)) (M := PosDefHadamard (Fin d))) P U V ≤ 0 :=
  ⟨det_posDefGeodesic_eq_one_of_detOneTangent P hP hU,
    det_posDefGeodesic_eq_one_of_detOneTangent P hP hV,
    posDefHadamard_sectionalCurvature_bounds P hUV⟩

/-- **Sharpness witness at $I_2 \in \mathscr{P}_2$:** for the trace-free symmetric matrices
$X = \mathrm{diag}(1, -1)$ and $Y = \frac{1}{\sqrt{2}}(e_{01} + e_{10})$ in $T_{I_2}\mathscr{P}_2$,
the sectional curvature attains the exact lower bound $\mathrm{sec}_{I_2}(X, Y) = -\frac{1}{2}$. -/
theorem witness_airmCurvature_neg_half_fin_two :
    let J₂ := 𝓘(ℝ, SymMatrix (Fin 2))
    let P₁ : PosDefHadamard (Fin 2) := 1
    let X : TangentSpace J₂ P₁ :=
      (tangentSpaceCastModel J₂ P₁).symm
        ⟨Matrix.diagonal ![1, -1], Matrix.isSymm_diagonal _⟩
    let Y : TangentSpace J₂ P₁ :=
      (tangentSpaceCastModel J₂ P₁).symm
        ⟨Matrix.of (fun i j : Fin 2 ↦ if i ≠ j then 1 / Real.sqrt 2 else 0), by
          ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, ne_comm]⟩
    P₁.mat.det = 1 ∧
      detOneTangent P₁ X ∧
      detOneTangent P₁ Y ∧
      LinearIndependent ℝ ![X, Y] ∧
      (CovariantDerivative.leviCivitaConnection J₂ (PosDefHadamard (Fin 2))).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J₂
          (M := PosDefHadamard (Fin 2))) P₁ X Y = -(1 / 2 : ℝ) := by
  intro J₂ P₁ X Y
  have hP1 : P₁.mat.det = 1 := by simp [P₁]
  have hX_tan : detOneTangent P₁ X := by
    rw [detOneTangent_iff]
    dsimp [P₁, X, J₂]
    simp [Matrix.trace, Matrix.diag_apply]
  have hY_tan : detOneTangent P₁ Y := by
    rw [detOneTangent_iff]
    dsimp [P₁, Y, J₂]
    simp [Matrix.trace, Matrix.diag_apply]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hgram : Matrix.gram ℝ ![X, Y] = Matrix.diagonal ![2, 1] := by
    ext i j
    rw [Matrix.gram_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j
    all_goals
      dsimp [P₁, X, Y, J₂]
      rw [Matrix.inner_posDefHadamard]
      simp only [Matrix.PosDefHadamard.mat_one, inv_one, Matrix.one_mul,
        ContinuousLinearEquiv.apply_symm_apply, Matrix.trace, Matrix.diag_apply,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, one_div,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ite_not, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
      norm_num
    · rw [hsq]
      norm_num
  have hgram_det : (Matrix.gram ℝ ![X, Y]).det = 2 := by
    rw [hgram, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hli : LinearIndependent ℝ ![X, Y] := Matrix.det_gram_ne_zero_iff_linearIndependent.mp
    (by rw [hgram_det]; norm_num)
  have hinv1 : (Matrix.posDefHadamardEquivPosDefMatrix P₁).invSqrt = 1 := by
    ext i j
    open scoped Matrix.Norms.L2Operator in
    simp [P₁, PosDefMatrix.coe_invSqrt, Matrix.PosDefHadamard.mat_one, CFC.one_rpow]
  have hinner_num : inner ℝ ((CovariantDerivative.leviCivitaConnection J₂
        (PosDefHadamard (Fin 2))).curvatureTensor P₁ X Y Y) X = -1 := by
    rw [Matrix.inner_curvatureTensor_posDefHadamard_eq, hinv1]
    dsimp only [X, Y, J₂]
    simp only [PosDefMatrix.coe_one, Matrix.one_mul, Matrix.mul_one,
      ContinuousLinearEquiv.apply_symm_apply, PosDefMatrix.frobNormSq_def,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    norm_num
    ring_nf
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hP1, hX_tan, hY_tan, hli, ?_⟩
  rw [CovariantDerivative.sectionalCurvature_apply, hinner_num, hgram_det]
  norm_num

end ManifoldBridge

end AIRMCurvature

end Papers.arxiv_2607_06723

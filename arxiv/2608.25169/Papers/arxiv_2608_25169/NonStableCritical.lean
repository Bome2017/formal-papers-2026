module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazushi Ahara, "ChatGPT solved the dynamic
   construction problem of Malfatti circles", arXiv:2608.25169,
   https://arxiv.org/abs/2608.25169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25169.MalfattiSystem

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Full Regular Linearization and Non-Stable Critical Configurations of the Malfatti System

This module formalizes the exact second-order linearization of the nine-module Malfatti iteration
on the entire open regular configuration domain `malfattiRegularSet T`, constructs the concrete
equilateral benchmark triangle `A = (0, 2)`, `B = (-√3, -1)`, `C = (√3, -1)`, and establishes the
existence, non-tangency, criticality, mirror symmetry, and nonlinear Lyapunov instability of the
explicit non-Malfatti critical configurations, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_25169.perpVec2D`, `Papers.arxiv_2608_25169.sysCCPerpVec`,
  `Papers.arxiv_2608_25169.malfattiFullHessian`,
  `Papers.arxiv_2608_25169.isHermitian_malfattiFullHessian`,
  `Papers.arxiv_2608_25169.inner_toEuclideanLin_malfattiFullHessian`,
  `Papers.arxiv_2608_25169.hasFDerivAt_malfattiUpdate_of_mem_regularSet`:
  planar quarter-turn rotation, transverse circle-circle curvature vectors, the full `9 × 9`
  symmetric Hessian matrix of `malfattiEnergyF T` on `malfattiRegularSet T` (incorporating the
  circle-circle curvature terms `(c_e / ‖P_j - P_i‖) h_{⊥,e} h_{⊥,e}ᵀ`), its quadratic form, and
  the exact Fréchet derivative `I - (1 - q) H_full(X)` of `malfattiUpdate T q`.
* `Papers.arxiv_2608_25169.aharaVertexA`, `Papers.arxiv_2608_25169.aharaVertexB`,
  `Papers.arxiv_2608_25169.aharaVertexC`, `Papers.arxiv_2608_25169.aharaTriangle`:
  the concrete equilateral planar triangle with vertices `(0, 2)`, `(-√3, -1)`, `(√3, -1)`, side
  lengths `2 √3`, and explicit inward unit normals.
* `Papers.arxiv_2608_25169.aharaNonStableConfig`,
  `Papers.arxiv_2608_25169.aharaMirrorNonStableConfig`,
  `Papers.arxiv_2608_25169.aharaReflectConfig`,
  `Papers.arxiv_2608_25169.circleRotationPerturbation`:
  the explicit overlapping critical configuration (`r_i = 3 / 4`, `c_{ij} = -3 / 4`) and its
  vertical-axis reflection, exact non-vanishing of all nine contact errors, vanishing of `∇F` and
  `∇E_q`, fixed-point property for all `q`, negative Hessian Rayleigh value `-3 / 16` along the
  infinitesimal rigid rotation mode, and nonlinear Lyapunov instability for all `q < 1`.
* `Papers.arxiv_2608_25169.aharaTriangle_coexistence_stable_and_unstable_fixedPts`:
  concrete intended-domain verification on `aharaTriangle` at `q = 9 / 10` exhibiting simultaneous
  local geometric convergence and asymptotic stability of `malfattiConfig aharaTriangle` alongside
  distinct unstable critical fixed points.

## Source correspondence

* Full gradient-descent Hessian structure `∇²(l_k²) = 2 (∇l_k ∇l_kᵀ + l_k ∇²l_k)` and
  `∇²(c_{ij}²) = 2 (∇c_{ij} ∇c_{ij}ᵀ + c_{ij} ∇²c_{ij})`: Section 2.1 (`malfatti_2026.tex`,
  lines 285–329) of `arXiv:2608.25169`.
* Explicit non-Malfatti critical configuration on `A = (0, 2)`, `B = (-√3, -1)`, `C = (√3, -1)`,
  contact errors `c_{12} = c_{23} = c_{13} = -3 / 4`, instability, and mirror-image critical
  configuration: Section 3.4.2 (`malfatti_2026.tex`, lines 877–917) of `arXiv:2608.25169`.
-/

public section

noncomputable section

open EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2608_25169

/-! ### 1. Planar Quarter-Turn Rotation and Full Regular Linearization -/

/-- Counterclockwise quarter-turn rotation `(x, y) ↦ (-y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
def perpVec2D (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(u 1), u 0]

theorem perpVec2D_def (u : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D u = WithLp.toLp 2 ![-(u 1), u 0] := by rfl

@[simp] theorem perpVec2D_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D u 0 = -(u 1) := by rfl
@[simp] theorem perpVec2D_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D u 1 = u 0 := by rfl

@[simp] theorem perpVec2D_zero : perpVec2D 0 = 0 := by ext i; fin_cases i <;> simp

theorem perpVec2D_add (u v : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D (u + v) = perpVec2D u + perpVec2D v := by
  ext i; fin_cases i
  · simp; ring
  · simp

theorem perpVec2D_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D (u - v) = perpVec2D u - perpVec2D v := by
  ext i; fin_cases i
  · simp; ring
  · simp

theorem perpVec2D_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D (c • u) = c • perpVec2D u := by ext i; fin_cases i <;> simp

@[simp] theorem norm_perpVec2D (u : EuclideanSpace ℝ (Fin 2)) : ‖perpVec2D u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [perpVec2D_apply_zero, perpVec2D_apply_one, Real.norm_eq_abs, sq_abs]; ring

@[simp] theorem inner_self_perpVec2D (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, perpVec2D u⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, perpVec2D_apply_zero, perpVec2D_apply_one]; ring

@[simp] theorem inner_perpVec2D_self (u : EuclideanSpace ℝ (Fin 2)) : ⟪perpVec2D u, u⟫ = 0 := by
  rw [real_inner_comm, inner_self_perpVec2D]

@[simp] theorem inner_perpVec2D_perpVec2D (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpVec2D u, perpVec2D v⟫ = ⟪u, v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, perpVec2D_apply_zero, perpVec2D_apply_one]; ring

/-- Orthogonal-complement projection identity in `ℝ²`: for any unit vector `u`, subtracting the
component along `u` projects onto the rotated unit vector `perpVec2D u`. -/
theorem sub_inner_smul_eq_perpVec2D {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w - ⟪u, w⟫ • u = ⟪perpVec2D u, w⟫ • perpVec2D u := by
  have hperp : ‖perpVec2D u‖ = 1 := by simp [hu]
  exact sub_eq_of_eq_add'
    (eq_inner_smul_add_inner_smul_of_orthonormal hu hperp (inner_self_perpVec2D u) w)

/-- Transverse state-space vector `circleCenterEmbed N e.2 u_⊥ - circleCenterEmbed N e.1 u_⊥`
associated with circle-circle pair `e` at configuration `X`, where `u_⊥ = perpVec2D u` is the
quarter-turn rotation of `ccUnitDir P_{e.1} P_{e.2}`. -/
def sysCCPerpVec {N : ℕ} (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) : EuclideanSpace ℝ (Fin (3 * N)) :=
  let u := ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)
  circleCenterEmbed N e.2 (perpVec2D u) - circleCenterEmbed N e.1 (perpVec2D u)

theorem sysCCPerpVec_def {N : ℕ} (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysCCPerpVec e X =
      circleCenterEmbed N e.2
        (perpVec2D (ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X))) -
      circleCenterEmbed N e.1
        (perpVec2D (ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X))) := by rfl

/-- Inner product of `sysCCPerpVec e X` with a perturbation vector `v`. -/
theorem inner_sysCCPerpVec {N : ℕ} (e : Fin N × Fin N)
    (X v : EuclideanSpace ℝ (Fin (3 * N))) :
    ⟪sysCCPerpVec e X, v⟫ =
      ⟪perpVec2D (ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)),
        circleCenterProj N e.2 v - circleCenterProj N e.1 v⟫ := by
  rw [sysCCPerpVec_def, inner_sub_left, inner_circleCenterEmbed_left,
    inner_circleCenterEmbed_left, inner_sub_right]

/-- Exact `9 × 9` symmetric Hessian matrix of the unweighted Malfatti contact-error functional
`malfattiEnergyF T` on `malfattiRegularSet T`. In addition to the Gauss–Newton constraint Gram
matrix `lcccMatrixM`, each circle-circle constraint `e = (i, j)` contributes the curvature term
`(1 / 4) (c_e(X) / ‖P_j - P_i‖) h_{⊥,e} h_{⊥,e}ᵀ`, where `‖P_j - P_i‖ > 0` for every regular
configuration (and totalized division by zero vanishes at coincident centers). -/
def malfattiFullHessian (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 9)) : Matrix (Fin 9) (Fin 9) ℝ :=
  lcccMatrixM (malfattiLCList T) malfattiCCList X +
    (1 / 4 : ℝ) • (malfattiCCList.map (fun e ↦
      (sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) •
        Matrix.vecMulVec (sysCCPerpVec e X).ofLp (sysCCPerpVec e X).ofLp)).sum

theorem malfattiFullHessian_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiFullHessian T X =
      lcccMatrixM (malfattiLCList T) malfattiCCList X +
        (1 / 4 : ℝ) • (malfattiCCList.map (fun e ↦
          (sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) •
            Matrix.vecMulVec (sysCCPerpVec e X).ofLp (sysCCPerpVec e X).ofLp)).sum := by rfl

/-- At `malfattiConfig T`, all circle-circle contact errors vanish and `malfattiFullHessian T`
reduces identically to the Gauss–Newton Gram matrix `malfattiMatrixM T`. -/
@[simp] theorem malfattiFullHessian_malfattiConfig
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    malfattiFullHessian T (malfattiConfig T) = malfattiMatrixM T := by
  rw [malfattiFullHessian_def, ← malfattiMatrixM_def]
  have hzero : (malfattiCCList.map (fun e ↦
      (sysCCError e (malfattiConfig T) /
        ‖circleCenterProj 3 e.2 (malfattiConfig T) -
          circleCenterProj 3 e.1 (malfattiConfig T)‖) •
        Matrix.vecMulVec (sysCCPerpVec e (malfattiConfig T)).ofLp
          (sysCCPerpVec e (malfattiConfig T)).ofLp)).sum = 0 := by
    apply List.sum_eq_zero; intro A hA
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hA
    rw [sysCCError_malfattiConfig_eq_zero T e he, zero_div, zero_smul]
  rw [hzero, smul_zero, add_zero]

/-- The full Malfatti Hessian matrix `malfattiFullHessian T X` is real symmetric (`IsHermitian`)
for every triangle `T` and state `X`. -/
theorem isHermitian_malfattiFullHessian (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 9)) :
    (malfattiFullHessian T X).IsHermitian := by
  rw [malfattiFullHessian_def]
  have hcurv : (malfattiCCList.map (fun e ↦
      (sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) •
        Matrix.vecMulVec (sysCCPerpVec e X).ofLp (sysCCPerpVec e X).ofLp)).sum.IsHermitian :=
    isHermitian_list_sum _ fun A hA ↦ by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hA
      exact (isHermitian_vecMulVec_real _).smul (IsSelfAdjoint.all _)
  exact (isHermitian_lcccMatrixM (malfattiLCList T) malfattiCCList X).add
    (hcurv.smul (IsSelfAdjoint.all (1 / 4 : ℝ)))

/-- Action of `(malfattiFullHessian T X).toEuclideanLin` on a vector `v ∈ ℝ⁹`. -/
theorem toEuclideanLin_malfattiFullHessian (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X v : EuclideanSpace ℝ (Fin 9)) :
    (malfattiFullHessian T X).toEuclideanLin v =
      (1 / 2 : ℝ) •
        ((malfattiLCList T).map (fun e ↦ ⟪sysLCGradVec e X, v⟫ • sysLCGradVec e X)).sum +
      (1 / 4 : ℝ) • (malfattiCCList.map (fun e ↦ ⟪sysCCGradVec e X, v⟫ • sysCCGradVec e X)).sum +
      (1 / 4 : ℝ) • (malfattiCCList.map (fun e ↦
        ((sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) *
          ⟪sysCCPerpVec e X, v⟫) • sysCCPerpVec e X)).sum := by
  have hM := toEuclideanLin_lcccMatrixM (malfattiLCList T) malfattiCCList X v
  rw [malfattiFullHessian_def, map_add, LinearMap.add_apply, hM,
    map_smul, LinearMap.smul_apply, toEuclideanLin_list_sum, List.map_map]
  congr 2; congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  rw [Function.comp_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec, smul_smul]

/-- Exact quadratic form of `malfattiFullHessian T X` on `EuclideanSpace ℝ (Fin 9)`. -/
theorem inner_toEuclideanLin_malfattiFullHessian
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X v : EuclideanSpace ℝ (Fin 9)) :
    ⟪v, (malfattiFullHessian T X).toEuclideanLin v⟫ =
      (1 / 2 : ℝ) * ((malfattiLCList T).map (fun e ↦ ⟪sysLCGradVec e X, v⟫ ^ 2)).sum +
      (1 / 4 : ℝ) * (malfattiCCList.map (fun e ↦ ⟪sysCCGradVec e X, v⟫ ^ 2)).sum +
      (1 / 4 : ℝ) * (malfattiCCList.map (fun e ↦
        (sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) *
          ⟪sysCCPerpVec e X, v⟫ ^ 2)).sum := by
  have hM := inner_toEuclideanLin_lcccMatrixM (malfattiLCList T) malfattiCCList X v
  rw [malfattiFullHessian_def, map_add, LinearMap.add_apply, inner_add_right, hM,
    map_smul, LinearMap.smul_apply, real_inner_smul_right,
    toEuclideanLin_list_sum, inner_list_sum_right, List.map_map, List.map_map]
  congr 2; congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  simp only [Function.comp_apply]
  rw [map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm _ v]
  ring

private lemma malfattiLCList_finrank_direction (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∀ e ∈ malfattiLCList T, Module.finrank ℝ e.2.direction = 1 := by
  rw [malfattiLCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨finrank_direction_lineAB T, finrank_direction_lineCA T, finrank_direction_lineAB T,
    finrank_direction_lineBC T, finrank_direction_lineBC T, finrank_direction_lineCA T⟩

private lemma eventuallyEq_sysLCGradVec_of_finrank_one {N : ℕ}
    {e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hdim : Module.finrank ℝ e.2.direction = 1)
    {X : EuclideanSpace ℝ (Fin (3 * N))} (hP : circleCenterProj N e.1 X ∉ e.2) :
    sysLCGradVec e =ᶠ[nhds X] fun _ ↦ sysLCGradVec e X := by
  obtain ⟨q₀, hq₀⟩ := hL
  set P₀ := circleCenterProj N e.1 X
  set u₀ := lineUnitNormal e.2 P₀
  have hu₀_norm : ‖u₀‖ = 1 := norm_lineUnitNormal ⟨q₀, hq₀⟩ hP
  have hu₀_orth : u₀ ∈ e.2.directionᗮ := lineUnitNormal_mem_orthogonal e.2 P₀
  have hd_pos : 0 < linePointDist e.2 P₀ := (linePointDist_pos_iff ⟨q₀, hq₀⟩).mpr hP
  have hvec1 : lineNormalVec e.2 P₀ = ⟪u₀, P₀ - q₀⟫ • u₀ :=
    lineNormalVec_eq_inner_smul hq₀ hu₀_norm hu₀_orth hdim
  have hvec2 : lineNormalVec e.2 P₀ = linePointDist e.2 P₀ • u₀ :=
    (linePointDist_smul_lineUnitNormal e.2 P₀).symm
  have hpos₀ : 0 < ⟪u₀, P₀ - q₀⟫ := by
    have hip := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪u₀, w⟫) (hvec1.symm.trans hvec2)
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm] at hip
    linarith
  have hcont : Continuous (fun Y : EuclideanSpace ℝ (Fin (3 * N)) ↦
      ⟪u₀, circleCenterProj N e.1 Y - q₀⟫) :=
    continuous_const.inner ((circleCenterProj N e.1).continuous.sub continuous_const)
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos₀)] with Y hY
  rw [sysLCGradVec_def, sysLCGradVec_def,
    lineUnitNormal_eq_of_inner_pos hq₀ hu₀_norm hu₀_orth hdim hY]

private lemma hasFDerivAt_sysLCError_smul_grad {N : ℕ}
    {e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hdim : Module.finrank ℝ e.2.direction = 1)
    {X : EuclideanSpace ℝ (Fin (3 * N))} (hP : circleCenterProj N e.1 X ∉ e.2) :
    HasFDerivAt (fun Y ↦ sysLCError e Y • sysLCGradVec e Y)
      (rankOneCLM (sysLCGradVec e X) (sysLCGradVec e X)) X := by
  have hconst : HasFDerivAt (fun Y ↦ sysLCError e Y • sysLCGradVec e X)
      (rankOneCLM (sysLCGradVec e X) (sysLCGradVec e X)) X :=
    ((hasGradientAt_sysLCError hL hP).hasFDerivAt.smul_const (sysLCGradVec e X)).congr_fderiv
      (by ext v; simp [rankOneCLM_apply])
  refine hconst.congr_of_eventuallyEq ?_
  filter_upwards [eventuallyEq_sysLCGradVec_of_finrank_one hL hdim hP] with Y hY
  exact congrArg (sysLCError e Y • ·) hY

private lemma hasFDerivAt_normalize_2D {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasFDerivAt (NormedSpace.normalize : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (‖z‖⁻¹ • rankOneCLM (perpVec2D (NormedSpace.normalize z))
        (perpVec2D (NormedSpace.normalize z))) z := by
  set u := NormedSpace.normalize z
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hu_norm : ‖u‖ = 1 := NormedSpace.norm_normalize hz
  have hn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) u) z := by
    simpa [sub_zero] using
      (hasGradientAt_norm_sub (P := z) (Q := 0) (by simpa using hz)).hasFDerivAt
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖)⁻¹)
      ((-(‖z‖ ^ 2)⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) u) z :=
    (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt z hn
  have heq : (NormedSpace.normalize : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun y ↦ (‖y‖)⁻¹ • y := by ext y i; rfl
  rw [heq]
  refine (hinv.smul (hasFDerivAt_id z)).congr_fderiv ?_
  ext w i
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, rankOneCLM_apply]
  have h1 : (-(‖z‖ ^ 2)⁻¹ * ⟪u, w⟫) • z = (-(‖z‖⁻¹ * ⟪u, w⟫)) • u := by
    calc (-(‖z‖ ^ 2)⁻¹ * ⟪u, w⟫) • z
      _ = (-(‖z‖ ^ 2)⁻¹ * ⟪u, w⟫) • (‖z‖ • u) :=
          congrArg ((-(‖z‖ ^ 2)⁻¹ * ⟪u, w⟫) • ·) (NormedSpace.norm_smul_normalize z).symm
      _ = (-(‖z‖ ^ 2)⁻¹ * ⟪u, w⟫ * ‖z‖) • u := smul_smul _ _ _
      _ = (-(‖z‖⁻¹ * ⟪u, w⟫)) • u := by congr 1; field_simp [hnorm_ne]
  have hvec : ‖z‖⁻¹ • w + (-(‖z‖ ^ 2)⁻¹ * ⟪u, w⟫) • z =
      ‖z‖⁻¹ • (⟪perpVec2D u, w⟫ • perpVec2D u) := by
    rw [h1, neg_smul, ← sub_eq_add_neg, ← smul_smul, ← smul_sub,
      sub_inner_smul_eq_perpVec2D hu_norm w]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hvec

private lemma hasFDerivAt_sysCCGradVec {N : ℕ} {e : Fin N × Fin N}
    {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hX : circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X) :
    HasFDerivAt (sysCCGradVec e)
      (‖circleCenterProj N e.2 X - circleCenterProj N e.1 X‖⁻¹ •
        rankOneCLM (sysCCPerpVec e X) (sysCCPerpVec e X)) X := by
  set d := circleCenterProj N e.2 X - circleCenterProj N e.1 X
  have hd : d ≠ 0 := sub_ne_zero.mpr hX.symm
  set u := ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)
  have hu_eq : NormedSpace.normalize d = u := (ccUnitDir_def _ _).symm
  have hnorm_d : HasFDerivAt
      (NormedSpace.normalize : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (‖d‖⁻¹ • rankOneCLM (perpVec2D u) (perpVec2D u)) d := by
    simpa [hu_eq] using hasFDerivAt_normalize_2D hd
  have hu_dir : HasFDerivAt
      (fun Y ↦ ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y))
      ((‖d‖⁻¹ • rankOneCLM (perpVec2D u) (perpVec2D u)).comp
        (circleCenterProj N e.2 - circleCenterProj N e.1)) X := by
    have hfun : (fun Y ↦ ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) =
        NormedSpace.normalize ∘ (fun Y ↦ circleCenterProj N e.2 Y - circleCenterProj N e.1 Y) :=
      funext fun Y ↦ ccUnitDir_def _ _
    rw [hfun]
    exact hnorm_d.comp X (circleCenterProj N e.2 - circleCenterProj N e.1).hasFDerivAt
  have heq : sysCCGradVec e = fun Y ↦
      (circleCenterEmbed N e.1
          (-ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) -
        circleRadiusEmbed N e.1 1) +
      (circleCenterEmbed N e.2
          (ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) -
        circleRadiusEmbed N e.2 1) :=
    funext fun Y ↦ sysCCGradVec_def e Y
  rw [heq]
  have hleft := ((circleCenterEmbed N e.1).hasFDerivAt.comp X hu_dir.neg).sub_const
    (circleRadiusEmbed N e.1 1)
  have hright := ((circleCenterEmbed N e.2).hasFDerivAt.comp X hu_dir).sub_const
    (circleRadiusEmbed N e.2 1)
  refine (hleft.add hright).congr_fderiv ?_
  ext v k
  simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply, sub_apply,
    map_neg, rankOneCLM_apply, inner_sysCCPerpVec]
  have hvec : -(circleCenterEmbed N e.1
        (‖d‖⁻¹ • ⟪perpVec2D u, circleCenterProj N e.2 v - circleCenterProj N e.1 v⟫ •
          perpVec2D u)) +
      circleCenterEmbed N e.2
        (‖d‖⁻¹ • ⟪perpVec2D u, circleCenterProj N e.2 v - circleCenterProj N e.1 v⟫ •
          perpVec2D u) =
      ‖d‖⁻¹ • ⟪perpVec2D u, circleCenterProj N e.2 v - circleCenterProj N e.1 v⟫ •
        sysCCPerpVec e X := by
    rw [map_smul, map_smul, map_smul, map_smul, sysCCPerpVec_def, smul_sub, smul_sub]; abel
  exact congrArg (fun w : EuclideanSpace ℝ (Fin (3 * N)) ↦ w k) hvec

private lemma hasFDerivAt_sysCCError_smul_grad {N : ℕ} {e : Fin N × Fin N}
    {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hX : circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X) :
    HasFDerivAt (fun Y ↦ sysCCError e Y • sysCCGradVec e Y)
      (rankOneCLM (sysCCGradVec e X) (sysCCGradVec e X) +
        (sysCCError e X / ‖circleCenterProj N e.2 X - circleCenterProj N e.1 X‖) •
          rankOneCLM (sysCCPerpVec e X) (sysCCPerpVec e X)) X := by
  refine ((hasGradientAt_sysCCError hX).hasFDerivAt.smul
    (hasFDerivAt_sysCCGradVec hX)).congr_fderiv ?_
  ext v k
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, rankOneCLM_apply, div_eq_mul_inv, mul_smul]
  exact congrArg (fun w : EuclideanSpace ℝ (Fin (3 * N)) ↦ w k) (add_comm _ _)

/-- Exact Fréchet derivative of `malfattiGradF T` at any regular configuration
`X ∈ malfattiRegularSet T`, given by `malfattiFullHessian T X`. -/
theorem hasFDerivAt_malfattiGradF_of_mem_regularSet
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) :
    HasFDerivAt (malfattiGradF T)
      (malfattiFullHessian T X).toEuclideanLin.toContinuousLinearMap X := by
  rw [malfattiRegularSet_def, mem_lcccRegularSet_iff] at hX
  have heq : malfattiGradF T = fun Y ↦
      (1 / 2 : ℝ) • ((malfattiLCList T).map (fun e ↦ sysLCError e Y • sysLCGradVec e Y)).sum +
        (1 / 4 : ℝ) • (malfattiCCList.map (fun e ↦ sysCCError e Y • sysCCGradVec e Y)).sum :=
    funext fun Y ↦ by rw [malfattiGradF_def, lcccGradF_def]
  rw [heq]
  have h1 := hasFDerivAt_list_sum (malfattiLCList T)
    (fun e Y ↦ sysLCError e Y • sysLCGradVec e Y)
    (fun e ↦ rankOneCLM (sysLCGradVec e X) (sysLCGradVec e X)) X fun e he ↦
      hasFDerivAt_sysLCError_smul_grad (malfattiLCList_nonempty T e he)
        (malfattiLCList_finrank_direction T e he) (hX.1 e he)
  have h2 := hasFDerivAt_list_sum malfattiCCList
    (fun e Y ↦ sysCCError e Y • sysCCGradVec e Y)
    (fun e ↦ rankOneCLM (sysCCGradVec e X) (sysCCGradVec e X) +
      (sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) •
        rankOneCLM (sysCCPerpVec e X) (sysCCPerpVec e X)) X fun e he ↦
      hasFDerivAt_sysCCError_smul_grad (hX.2 e he)
  refine ((h1.const_smul (1 / 2 : ℝ)).add (h2.const_smul (1 / 4 : ℝ))).congr_fderiv ?_
  ext (v : EuclideanSpace ℝ (Fin 9)) k
  have hsplit : ∀ l : List (Fin 3 × Fin 3),
      (l.map (fun e ↦ rankOneCLM (sysCCGradVec e X) (sysCCGradVec e X) +
        (sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) •
          rankOneCLM (sysCCPerpVec e X) (sysCCPerpVec e X))).sum v =
      (l.map (fun e ↦ ⟪sysCCGradVec e X, v⟫ • sysCCGradVec e X)).sum +
      (l.map (fun e ↦
        ((sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) *
          ⟪sysCCPerpVec e X, v⟫) • sysCCPerpVec e X)).sum := by
    intro l; induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, add_apply, smul_apply, rankOneCLM_apply, ih,
        mul_smul]; abel
  have hH := toEuclideanLin_malfattiFullHessian T X v
  simp only [add_apply, smul_apply, LinearMap.coe_toContinuousLinearMap', hH,
    list_sum_rankOneCLM_apply, hsplit, smul_add]
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 9) ↦ w k) (add_assoc _ _ _).symm

/-- Exact Fréchet derivative `I - (1 - q) H_full(X)` of the simultaneous Malfatti update map
`malfattiUpdate T q` at any configuration `X ∈ malfattiRegularSet T`. -/
theorem hasFDerivAt_malfattiUpdate_of_mem_regularSet
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) (q : ℝ) :
    HasFDerivAt (malfattiUpdate T q)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 9)) -
        (1 - q) • (malfattiFullHessian T X).toEuclideanLin.toContinuousLinearMap) X := by
  have heq : malfattiUpdate T q = fun Y ↦ Y - (1 - q) • malfattiGradF T Y :=
    funext fun Y ↦ malfattiUpdate_eq_sub_smul_malfattiGradF T q Y
  rw [heq]
  exact (hasFDerivAt_id X).sub
    ((hasFDerivAt_malfattiGradF_of_mem_regularSet hX).const_smul (1 - q))

/-! ### 2. Concrete Equilateral Benchmark Triangle `aharaTriangle` -/

private lemma sq_sqrt_two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt_three : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt_six : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private lemma fourth_sqrt_three : (√3 : ℝ) ^ 4 = 9 := by
  calc (√3 : ℝ) ^ 4 = ((√3 : ℝ) ^ 2) ^ 2 := by ring
    _ = 9 := by rw [sq_sqrt_three]; norm_num

private lemma sqrt_six_eq : (√6 : ℝ) = √2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma sqrt_two_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_three_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_six_pos : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_six_lt_three : (√6 : ℝ) < 3 := by
  have hlt : (√6 : ℝ) ^ 2 < 3 ^ 2 := by rw [sq_sqrt_six]; norm_num
  nlinarith [sqrt_six_pos]

private lemma norm_eq_of_coord_sq {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) (h : v 0 ^ 2 + v 1 ^ 2 = r ^ 2) : ‖v‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg v) hr).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma eq_of_unit_orth_pos {n u v w : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hv : v ≠ 0)
    (hnv : ⟪n, v⟫ = 0) (huv : ⟪u, v⟫ = 0)
    (hnw : 0 < ⟪n, w⟫) (huw : 0 < ⟪u, w⟫) : n = u := by
  have hpu : ‖perpVec2D u‖ = 1 := by simp [hu]
  have hv_exp := eq_inner_smul_add_inner_smul_of_orthonormal hu hpu (inner_self_perpVec2D u) v
  rw [huv, zero_smul, zero_add] at hv_exp
  have hpv_ne : ⟪perpVec2D u, v⟫ ≠ 0 := fun h0 ↦ hv (by rw [hv_exp, h0, zero_smul])
  have hnpu : ⟪perpVec2D u, n⟫ = 0 := by
    have hip : ⟪n, v⟫ = ⟪perpVec2D u, v⟫ * ⟪n, perpVec2D u⟫ := by
      conv_lhs => rw [hv_exp]
      rw [real_inner_smul_right]
    rw [hnv] at hip; rw [real_inner_comm]
    exact (mul_eq_zero.mp hip.symm).resolve_left hpv_ne
  have hn_exp := eq_inner_smul_add_inner_smul_of_orthonormal hu hpu (inner_self_perpVec2D u) n
  rw [hnpu, zero_smul, add_zero] at hn_exp
  set c := ⟪u, n⟫
  have hc_abs : |c| = 1 := by
    have hnorm := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) hn_exp
    simpa [norm_smul, Real.norm_eq_abs, hu, hn] using hnorm.symm
  have hc_pos : 0 < c := by
    have hip : ⟪n, w⟫ = c * ⟪u, w⟫ := by
      conv_lhs => rw [hn_exp]
      rw [real_inner_smul_left]
    rw [hip] at hnw; nlinarith
  have hc_one : c = 1 := by rwa [abs_of_pos hc_pos] at hc_abs
  rw [hn_exp, hc_one, one_smul]

/-- First vertex `A = (0, 2)` of the equilateral benchmark triangle. -/
def aharaVertexA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]

/-- Second vertex `B = (-√3, -1)` of the equilateral benchmark triangle. -/
def aharaVertexB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-√3, -1]

/-- Third vertex `C = (√3, -1)` of the equilateral benchmark triangle. -/
def aharaVertexC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![√3, -1]

theorem aharaVertexA_def : aharaVertexA = WithLp.toLp 2 ![0, 2] := by rfl
theorem aharaVertexB_def : aharaVertexB = WithLp.toLp 2 ![-√3, -1] := by rfl
theorem aharaVertexC_def : aharaVertexC = WithLp.toLp 2 ![√3, -1] := by rfl

@[simp] theorem aharaVertexA_zero : aharaVertexA 0 = 0 := by rfl
@[simp] theorem aharaVertexA_one : aharaVertexA 1 = 2 := by rfl
@[simp] theorem aharaVertexB_zero : aharaVertexB 0 = -√3 := by rfl
@[simp] theorem aharaVertexB_one : aharaVertexB 1 = -1 := by rfl
@[simp] theorem aharaVertexC_zero : aharaVertexC 0 = √3 := by rfl
@[simp] theorem aharaVertexC_one : aharaVertexC 1 = -1 := by rfl

/-- The three vertices `aharaVertexA`, `aharaVertexB`, `aharaVertexC` are affinely independent
over `ℝ`. -/
theorem affineIndependent_aharaVertices :
    AffineIndependent ℝ ![aharaVertexA, aharaVertexB, aharaVertexC] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
    Fintype.linearIndependent_iff]
  intro g hg i
  let i₁ : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
  let i₂ : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) = {i₁, i₂} := by
    ext ⟨j, hj⟩; fin_cases j <;> [exact absurd rfl hj; simp [i₁, i₂]; simp [i₁, i₂]]
  rw [huniv, Finset.sum_pair (by decide : i₁ ≠ i₂)] at hg
  have hg0 : g i₁ * (-√3) + g i₂ * √3 = 0 := by
    simpa [i₁, i₂] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hg1 : g i₁ * (-1 - 2) + g i₂ * (-1 - 2) = 0 := by
    simpa [i₁, i₂] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  have hsub : (-g i₁ + g i₂) * √3 = 0 := by linarith
  have heq12 : g i₁ = g i₂ := by
    have h := (mul_eq_zero.mp hsub).resolve_right sqrt_three_pos.ne'
    linarith
  rcases i with ⟨j, hj⟩
  fin_cases j
  · exact absurd rfl hj
  · change g i₁ = 0; linarith
  · change g i₂ = 0; linarith

/-- Concrete equilateral planar triangle with vertices `A = (0, 2)`, `B = (-√3, -1)`, and
`C = (√3, -1)`. -/
def aharaTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![aharaVertexA, aharaVertexB, aharaVertexC], affineIndependent_aharaVertices⟩

theorem aharaTriangle_def :
    aharaTriangle =
      ⟨![aharaVertexA, aharaVertexB, aharaVertexC], affineIndependent_aharaVertices⟩ := by rfl

@[simp] theorem aharaTriangle_points_zero : aharaTriangle.points 0 = aharaVertexA := by rfl
@[simp] theorem aharaTriangle_points_one : aharaTriangle.points 1 = aharaVertexB := by rfl
@[simp] theorem aharaTriangle_points_two : aharaTriangle.points 2 = aharaVertexC := by rfl

/-- Side length `AB` of `aharaTriangle` equals `2 √3`. -/
@[simp] theorem sideAB_aharaTriangle : sideAB aharaTriangle = 2 * √3 := by
  rw [sideAB_def, dist_eq_norm]
  refine norm_eq_of_coord_sq (by positivity) ?_
  simp only [aharaTriangle_points_zero, aharaTriangle_points_one, PiLp.sub_apply,
    aharaVertexA_zero, aharaVertexA_one, aharaVertexB_zero, aharaVertexB_one]
  ring_nf; rw [sq_sqrt_three]; ring

/-- Side length `BC` of `aharaTriangle` equals `2 √3`. -/
@[simp] theorem sideBC_aharaTriangle : sideBC aharaTriangle = 2 * √3 := by
  rw [sideBC_def, dist_eq_norm]
  refine norm_eq_of_coord_sq (by positivity) ?_
  simp only [aharaTriangle_points_one, aharaTriangle_points_two, PiLp.sub_apply,
    aharaVertexB_zero, aharaVertexB_one, aharaVertexC_zero, aharaVertexC_one]; ring

/-- Side length `CA` of `aharaTriangle` equals `2 √3`. -/
@[simp] theorem sideCA_aharaTriangle : sideCA aharaTriangle = 2 * √3 := by
  rw [sideCA_def, dist_eq_norm]
  refine norm_eq_of_coord_sq (by positivity) ?_
  simp only [aharaTriangle_points_two, aharaTriangle_points_zero, PiLp.sub_apply,
    aharaVertexC_zero, aharaVertexC_one, aharaVertexA_zero, aharaVertexA_one]
  ring_nf; rw [sq_sqrt_three]; ring

/-- Inward unit normal to side `AB` of `aharaTriangle` equals `(√3 / 2, -1 / 2)`. -/
@[simp] theorem inwardNormalAB_aharaTriangle :
    inwardNormalAB aharaTriangle = WithLp.toLp 2 ![√3 / 2, -1 / 2] := by
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![√3 / 2, -1 / 2]
  have hu : ‖u‖ = 1 := norm_eq_of_coord_sq zero_le_one (by
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf; rw [sq_sqrt_three]; ring)
  have hv : aharaTriangle.points 1 - aharaTriangle.points 0 ≠ 0 :=
    sub_ne_zero.mpr (aharaTriangle.independent.injective.ne (by decide))
  have huv : ⟪u, aharaTriangle.points 1 - aharaTriangle.points 0⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply, aharaTriangle_points_zero, aharaTriangle_points_one,
      aharaVertexA_zero, aharaVertexA_one, aharaVertexB_zero, aharaVertexB_one]
    ring_nf; rw [sq_sqrt_three]; ring
  have huw : 0 < ⟪u, aharaTriangle.points 2 - aharaTriangle.points 0⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply, aharaTriangle_points_zero, aharaTriangle_points_two,
      aharaVertexA_zero, aharaVertexA_one, aharaVertexC_zero, aharaVertexC_one]
    nlinarith [sq_sqrt_three]
  exact eq_of_unit_orth_pos (norm_inwardNormalAB aharaTriangle) hu hv
    (inner_inwardNormalAB_sub_eq_zero aharaTriangle) huv
    (inner_inwardNormalAB_opp_pos aharaTriangle) huw

/-- Inward unit normal to side `BC` of `aharaTriangle` equals `(0, 1)`. -/
@[simp] theorem inwardNormalBC_aharaTriangle :
    inwardNormalBC aharaTriangle = WithLp.toLp 2 ![0, 1] := by
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu : ‖u‖ = 1 := norm_eq_of_coord_sq zero_le_one (by simp [u])
  have hv : aharaTriangle.points 2 - aharaTriangle.points 1 ≠ 0 :=
    sub_ne_zero.mpr (aharaTriangle.independent.injective.ne (by decide))
  have huv : ⟪u, aharaTriangle.points 2 - aharaTriangle.points 1⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u]
  have huw : 0 < ⟪u, aharaTriangle.points 0 - aharaTriangle.points 1⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply, aharaTriangle_points_zero, aharaTriangle_points_one,
      aharaVertexA_zero, aharaVertexA_one, aharaVertexB_zero, aharaVertexB_one]; norm_num
  exact eq_of_unit_orth_pos (norm_inwardNormalBC aharaTriangle) hu hv
    (inner_inwardNormalBC_sub_eq_zero aharaTriangle) huv
    (inner_inwardNormalBC_opp_pos aharaTriangle) huw

/-- Inward unit normal to side `CA` of `aharaTriangle` equals `(-√3 / 2, -1 / 2)`. -/
@[simp] theorem inwardNormalCA_aharaTriangle :
    inwardNormalCA aharaTriangle = WithLp.toLp 2 ![-√3 / 2, -1 / 2] := by
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-√3 / 2, -1 / 2]
  have hu : ‖u‖ = 1 := norm_eq_of_coord_sq zero_le_one (by
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf; rw [sq_sqrt_three]; ring)
  have hv : aharaTriangle.points 0 - aharaTriangle.points 2 ≠ 0 :=
    sub_ne_zero.mpr (aharaTriangle.independent.injective.ne (by decide))
  have huv : ⟪u, aharaTriangle.points 0 - aharaTriangle.points 2⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply, aharaTriangle_points_zero, aharaTriangle_points_two,
      aharaVertexA_zero, aharaVertexA_one, aharaVertexC_zero, aharaVertexC_one]
    ring_nf; rw [sq_sqrt_three]; ring
  have huw : 0 < ⟪u, aharaTriangle.points 1 - aharaTriangle.points 2⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply, aharaTriangle_points_one, aharaTriangle_points_two,
      aharaVertexB_zero, aharaVertexB_one, aharaVertexC_zero, aharaVertexC_one]
    nlinarith [sq_sqrt_three]
  exact eq_of_unit_orth_pos (norm_inwardNormalCA aharaTriangle) hu hv
    (inner_inwardNormalCA_sub_eq_zero aharaTriangle) huv
    (inner_inwardNormalCA_opp_pos aharaTriangle) huw

/-! ### 3. Explicit Non-Stable Critical Configuration and Mirror-Image Configuration -/

/-- Circle centers `(P₀, P₁, P₂)` of the overlapping non-Malfatti critical configuration on
`aharaTriangle`. -/
def aharaNonStableCenter : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![√2 / 4, -1 / 4]
  | 1 => WithLp.toLp 2 ![(√3 - √2) / 8, (1 + √6) / 8]
  | 2 => WithLp.toLp 2 ![-(√3 + √2) / 8, (1 - √6) / 8]

theorem aharaNonStableCenter_def (i : Fin 3) :
    aharaNonStableCenter i = match i with
      | 0 => WithLp.toLp 2 ![√2 / 4, -1 / 4]
      | 1 => WithLp.toLp 2 ![(√3 - √2) / 8, (1 + √6) / 8]
      | 2 => WithLp.toLp 2 ![-(√3 + √2) / 8, (1 - √6) / 8] := by rfl

@[simp] theorem aharaNonStableCenter_zero :
    aharaNonStableCenter 0 = WithLp.toLp 2 ![√2 / 4, -1 / 4] := by rfl
@[simp] theorem aharaNonStableCenter_one :
    aharaNonStableCenter 1 = WithLp.toLp 2 ![(√3 - √2) / 8, (1 + √6) / 8] := by rfl
@[simp] theorem aharaNonStableCenter_two :
    aharaNonStableCenter 2 = WithLp.toLp 2 ![-(√3 + √2) / 8, (1 - √6) / 8] := by rfl

/-- Nine-dimensional state vector of the overlapping non-Malfatti critical configuration on
`aharaTriangle`, with equal radii `r₀ = r₁ = r₂ = 3 / 4` and centers `aharaNonStableCenter`. -/
def aharaNonStableConfig : EuclideanSpace ℝ (Fin 9) :=
  mkCircleSystemState (N := 3) aharaNonStableCenter (fun _ ↦ 3 / 4)

theorem aharaNonStableConfig_def :
    aharaNonStableConfig = mkCircleSystemState (N := 3) aharaNonStableCenter (fun _ ↦ 3 / 4) := by
  rfl

@[simp] theorem circleCenterProj_aharaNonStableConfig (i : Fin 3) :
    circleCenterProj 3 i aharaNonStableConfig = aharaNonStableCenter i := by
  rw [aharaNonStableConfig_def]
  exact circleCenterProj_mkCircleSystemState aharaNonStableCenter (fun _ ↦ 3 / 4) i

@[simp] theorem circleRadiusProj_aharaNonStableConfig (i : Fin 3) :
    circleRadiusProj 3 i aharaNonStableConfig = 3 / 4 := by
  rw [aharaNonStableConfig_def]
  exact circleRadiusProj_mkCircleSystemState aharaNonStableCenter (fun _ ↦ 3 / 4) i

/-- Circle centers `(P₀', P₁', P₂')` of the mirror-image non-Malfatti critical configuration on
`aharaTriangle`, obtained by reflecting `aharaNonStableCenter` across the vertical symmetry axis
`(x, y) ↦ (-x, y)` and swapping circles `1` and `2`. -/
def aharaMirrorNonStableCenter : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-√2 / 4, -1 / 4]
  | 1 => WithLp.toLp 2 ![(√3 + √2) / 8, (1 - √6) / 8]
  | 2 => WithLp.toLp 2 ![(-√3 + √2) / 8, (1 + √6) / 8]

theorem aharaMirrorNonStableCenter_def (i : Fin 3) :
    aharaMirrorNonStableCenter i = match i with
      | 0 => WithLp.toLp 2 ![-√2 / 4, -1 / 4]
      | 1 => WithLp.toLp 2 ![(√3 + √2) / 8, (1 - √6) / 8]
      | 2 => WithLp.toLp 2 ![(-√3 + √2) / 8, (1 + √6) / 8] := by rfl

@[simp] theorem aharaMirrorNonStableCenter_zero :
    aharaMirrorNonStableCenter 0 = WithLp.toLp 2 ![-√2 / 4, -1 / 4] := by rfl
@[simp] theorem aharaMirrorNonStableCenter_one :
    aharaMirrorNonStableCenter 1 = WithLp.toLp 2 ![(√3 + √2) / 8, (1 - √6) / 8] := by rfl
@[simp] theorem aharaMirrorNonStableCenter_two :
    aharaMirrorNonStableCenter 2 = WithLp.toLp 2 ![(-√3 + √2) / 8, (1 + √6) / 8] := by rfl

/-- Nine-dimensional state vector of the mirror-image overlapping critical configuration on
`aharaTriangle`, with equal radii `r₀ = r₁ = r₂ = 3 / 4` and centers
`aharaMirrorNonStableCenter`. -/
def aharaMirrorNonStableConfig : EuclideanSpace ℝ (Fin 9) :=
  mkCircleSystemState (N := 3) aharaMirrorNonStableCenter (fun _ ↦ 3 / 4)

theorem aharaMirrorNonStableConfig_def :
    aharaMirrorNonStableConfig =
      mkCircleSystemState (N := 3) aharaMirrorNonStableCenter (fun _ ↦ 3 / 4) := by rfl

@[simp] theorem circleCenterProj_aharaMirrorNonStableConfig (i : Fin 3) :
    circleCenterProj 3 i aharaMirrorNonStableConfig = aharaMirrorNonStableCenter i := by
  rw [aharaMirrorNonStableConfig_def]
  exact circleCenterProj_mkCircleSystemState aharaMirrorNonStableCenter (fun _ ↦ 3 / 4) i

@[simp] theorem circleRadiusProj_aharaMirrorNonStableConfig (i : Fin 3) :
    circleRadiusProj 3 i aharaMirrorNonStableConfig = 3 / 4 := by
  rw [aharaMirrorNonStableConfig_def]
  exact circleRadiusProj_mkCircleSystemState aharaMirrorNonStableCenter (fun _ ↦ 3 / 4) i

/-- Circle-index swap `(0, 1, 2) ↦ (0, 2, 1)` induced by reflection across the vertical axis of
`aharaTriangle`. -/
def aharaMirrorIndex : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1

theorem aharaMirrorIndex_def (i : Fin 3) :
    aharaMirrorIndex i = match i with | 0 => 0 | 1 => 2 | 2 => 1 := by rfl

@[simp] theorem aharaMirrorIndex_zero : aharaMirrorIndex 0 = 0 := by rfl
@[simp] theorem aharaMirrorIndex_one : aharaMirrorIndex 1 = 2 := by rfl
@[simp] theorem aharaMirrorIndex_two : aharaMirrorIndex 2 = 1 := by rfl

/-- State-space reflection involution across the vertical symmetry axis `(x, y) ↦ (-x, y)` of
`aharaTriangle`, fixing circle `0` and swapping circles `1` and `2`. -/
def aharaReflectConfig (X : EuclideanSpace ℝ (Fin 9)) : EuclideanSpace ℝ (Fin 9) :=
  mkCircleSystemState (N := 3)
    (fun i ↦ WithLp.toLp 2
      ![-(circleCenterProj 3 (aharaMirrorIndex i) X 0),
        circleCenterProj 3 (aharaMirrorIndex i) X 1])
    (fun i ↦ circleRadiusProj 3 (aharaMirrorIndex i) X)

theorem aharaReflectConfig_def (X : EuclideanSpace ℝ (Fin 9)) :
    aharaReflectConfig X =
      mkCircleSystemState (N := 3)
        (fun i ↦ WithLp.toLp 2
          ![-(circleCenterProj 3 (aharaMirrorIndex i) X 0),
            circleCenterProj 3 (aharaMirrorIndex i) X 1])
        (fun i ↦ circleRadiusProj 3 (aharaMirrorIndex i) X) := by rfl

/-- Reflecting `aharaNonStableConfig` across the vertical symmetry axis produces
`aharaMirrorNonStableConfig`. -/
theorem aharaReflectConfig_aharaNonStableConfig :
    aharaReflectConfig aharaNonStableConfig = aharaMirrorNonStableConfig := by
  rw [circleSystem_ext_iff (N := 3)]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [aharaReflectConfig_def, circleCenterProj_mkCircleSystemState,
      circleCenterProj_aharaMirrorNonStableConfig]
    fin_cases i <;>
    · ext a; fin_cases a
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, aharaMirrorIndex_zero,
          aharaMirrorIndex_one, aharaMirrorIndex_two, circleCenterProj_aharaNonStableConfig,
          aharaNonStableCenter_zero, aharaNonStableCenter_one, aharaNonStableCenter_two,
          aharaMirrorNonStableCenter_zero, aharaMirrorNonStableCenter_one,
          aharaMirrorNonStableCenter_two, Matrix.cons_val_zero]; ring
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, aharaMirrorIndex_zero,
          aharaMirrorIndex_one, aharaMirrorIndex_two, circleCenterProj_aharaNonStableConfig,
          aharaNonStableCenter_zero, aharaNonStableCenter_one, aharaNonStableCenter_two,
          aharaMirrorNonStableCenter_zero, aharaMirrorNonStableCenter_one,
          aharaMirrorNonStableCenter_two, Matrix.cons_val_one, Matrix.cons_val_zero]
  · rw [aharaReflectConfig_def, circleRadiusProj_mkCircleSystemState,
      circleRadiusProj_aharaMirrorNonStableConfig]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, aharaMirrorIndex_zero,
        aharaMirrorIndex_one, aharaMirrorIndex_two, circleRadiusProj_aharaNonStableConfig]

/-- `aharaNonStableConfig` and `aharaMirrorNonStableConfig` are distinct states in `ℝ⁹`. -/
theorem aharaNonStableConfig_ne_mirror :
    aharaNonStableConfig ≠ aharaMirrorNonStableConfig := by
  intro heq
  have h0 := congrArg (fun X : EuclideanSpace ℝ (Fin 9) ↦ circleCenterProj 3 0 X 0) heq
  simp only [circleCenterProj_aharaNonStableConfig, circleCenterProj_aharaMirrorNonStableConfig,
    aharaNonStableCenter_zero, aharaMirrorNonStableCenter_zero, Matrix.cons_val_zero] at h0
  linarith [sqrt_two_pos]

private lemma norm_sub_eq_of_pairs {P : Fin 3 → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h01 : ‖P 1 - P 0‖ = r) (h12 : ‖P 2 - P 1‖ = r) (h02 : ‖P 2 - P 0‖ = r)
    {i j : Fin 3} (hij : i ≠ j) : ‖P j - P i‖ = r := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · rw [norm_sub_rev]; exact h01
  · exact absurd rfl hij
  · exact h12
  · rw [norm_sub_rev]; exact h02
  · rw [norm_sub_rev]; exact h12
  · exact absurd rfl hij

/-- Every pair of distinct centers in `aharaNonStableCenter` lies at Euclidean distance `3 / 4`. -/
theorem norm_aharaNonStableCenter_sub {i j : Fin 3} (hij : i ≠ j) :
    ‖aharaNonStableCenter j - aharaNonStableCenter i‖ = 3 / 4 := by
  refine norm_sub_eq_of_pairs ?_ ?_ ?_ hij <;>
  · refine norm_eq_of_coord_sq (by norm_num) ?_
    simp only [aharaNonStableCenter_zero, aharaNonStableCenter_one, aharaNonStableCenter_two,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_six_eq]
    ring_nf; rw [sq_sqrt_two, sq_sqrt_three]; ring

/-- Every pair of distinct centers in `aharaMirrorNonStableCenter` lies at Euclidean distance
`3 / 4`. -/
theorem norm_aharaMirrorNonStableCenter_sub {i j : Fin 3} (hij : i ≠ j) :
    ‖aharaMirrorNonStableCenter j - aharaMirrorNonStableCenter i‖ = 3 / 4 := by
  refine norm_sub_eq_of_pairs ?_ ?_ ?_ hij <;>
  · refine norm_eq_of_coord_sq (by norm_num) ?_
    simp only [aharaMirrorNonStableCenter_zero, aharaMirrorNonStableCenter_one,
      aharaMirrorNonStableCenter_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sqrt_six_eq]
    ring_nf; rw [sq_sqrt_two, sq_sqrt_three]; ring

private lemma aharaNonStableCenter_ne {i j : Fin 3} (hij : i ≠ j) :
    aharaNonStableCenter i ≠ aharaNonStableCenter j := by
  intro heq; have hn := norm_aharaNonStableCenter_sub hij
  rw [heq, sub_self, norm_zero] at hn; norm_num at hn

private lemma aharaMirrorNonStableCenter_ne {i j : Fin 3} (hij : i ≠ j) :
    aharaMirrorNonStableCenter i ≠ aharaMirrorNonStableCenter j := by
  intro heq; have hn := norm_aharaMirrorNonStableCenter_sub hij
  rw [heq, sub_self, norm_zero] at hn; norm_num at hn

/-- All three circle-circle contact errors of `aharaNonStableConfig` equal `-3 / 4`. -/
@[simp] theorem malfattiCCError_aharaNonStableConfig (m : Fin 3) :
    malfattiCCError m aharaNonStableConfig = -3 / 4 := by
  fin_cases m <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      malfattiCCError_zero, malfattiCCError_one, malfattiCCError_two, sysCCError_def,
      ccContactError_def, circleCenterProj_aharaNonStableConfig,
      circleRadiusProj_aharaNonStableConfig]
    rw [norm_aharaNonStableCenter_sub (by decide)]; ring

/-- All three circle-circle contact errors of `aharaMirrorNonStableConfig` equal `-3 / 4`. -/
@[simp] theorem malfattiCCError_aharaMirrorNonStableConfig (m : Fin 3) :
    malfattiCCError m aharaMirrorNonStableConfig = -3 / 4 := by
  fin_cases m <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      malfattiCCError_zero, malfattiCCError_one, malfattiCCError_two, sysCCError_def,
      ccContactError_def, circleCenterProj_aharaMirrorNonStableConfig,
      circleRadiusProj_aharaMirrorNonStableConfig]
    rw [norm_aharaMirrorNonStableCenter_sub (by decide)]; ring

/-- `aharaNonStableConfig` is distinct from `malfattiConfig aharaTriangle`. -/
theorem aharaNonStableConfig_ne_malfattiConfig :
    aharaNonStableConfig ≠ malfattiConfig aharaTriangle := by
  intro heq; have h := congrArg (malfattiCCError 0) heq
  rw [malfattiCCError_aharaNonStableConfig, malfattiCCError_malfattiConfig] at h; norm_num at h

/-- `aharaMirrorNonStableConfig` is distinct from `malfattiConfig aharaTriangle`. -/
theorem aharaMirrorNonStableConfig_ne_malfattiConfig :
    aharaMirrorNonStableConfig ≠ malfattiConfig aharaTriangle := by
  intro heq; have h := congrArg (malfattiCCError 0) heq
  rw [malfattiCCError_aharaMirrorNonStableConfig, malfattiCCError_malfattiConfig] at h
  norm_num at h

private def lcData (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : Prop :=
  linePointDist L P = d ∧ lineUnitNormal L P = u ∧ P ∉ L

private lemma ahara_line_dist_normal_notMem
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P q u : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hq : q ∈ L) (hu_norm : ‖u‖ = 1) (hu_orth : u ∈ L.directionᗮ)
    (hdim : Module.finrank ℝ L.direction = 1) (hinner : ⟪u, P - q⟫ = d) (hd : 0 < d) :
    lcData L P d u := by
  have hpos : 0 < ⟪u, P - q⟫ := hinner ▸ hd
  have hdist : linePointDist L P = d :=
    (linePointDist_eq_inner_of_pos hq hu_norm hu_orth hdim hpos).trans hinner
  exact ⟨hdist, lineUnitNormal_eq_of_inner_pos hq hu_norm hu_orth hdim hpos,
    (linePointDist_pos_iff ⟨q, hq⟩).mp (hdist ▸ hd)⟩

private lemma ahara_AB_data {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 < d)
    (h : (P 0 - aharaVertexA 0) * (√3 / 2) + (P 1 - aharaVertexA 1) * (-1 / 2) = d) :
    lcData (lineAB aharaTriangle) P d (inwardNormalAB aharaTriangle) := by
  refine ahara_line_dist_normal_notMem (q := aharaVertexA)
    (by rw [lineAB_def]; exact mem_affineSpan ℝ (by simp))
    (norm_inwardNormalAB aharaTriangle) (inwardNormalAB_mem_direction_orthogonal aharaTriangle)
    (finrank_direction_lineAB aharaTriangle) ?_ hd
  rw [inwardNormalAB_aharaTriangle, PiLp.inner_apply, Fin.sum_univ_two]
  simpa only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.sub_apply] using h

private lemma ahara_BC_data {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 < d)
    (h : P 1 - aharaVertexB 1 = d) :
    lcData (lineBC aharaTriangle) P d (inwardNormalBC aharaTriangle) := by
  refine ahara_line_dist_normal_notMem (q := aharaVertexB)
    (by rw [lineBC_def]; exact mem_affineSpan ℝ (by simp))
    (norm_inwardNormalBC aharaTriangle) (inwardNormalBC_mem_direction_orthogonal aharaTriangle)
    (finrank_direction_lineBC aharaTriangle) ?_ hd
  rw [inwardNormalBC_aharaTriangle, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.sub_apply]; linarith

private lemma ahara_CA_data {P : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 < d)
    (h : (P 0 - aharaVertexC 0) * (-√3 / 2) + (P 1 - aharaVertexC 1) * (-1 / 2) = d) :
    lcData (lineCA aharaTriangle) P d (inwardNormalCA aharaTriangle) := by
  refine ahara_line_dist_normal_notMem (q := aharaVertexC)
    (by rw [lineCA_def]; exact mem_affineSpan ℝ (by simp))
    (norm_inwardNormalCA aharaTriangle) (inwardNormalCA_mem_direction_orthogonal aharaTriangle)
    (finrank_direction_lineCA aharaTriangle) ?_ hd
  rw [inwardNormalCA_aharaTriangle, PiLp.inner_apply, Fin.sum_univ_two]
  simpa only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.sub_apply] using h

private lemma pos_nine_add_sqrt_six_div_eight : (0 : ℝ) < (9 + √6) / 8 := by linarith [sqrt_six_pos]
private lemma pos_nine_sub_sqrt_six_div_eight : (0 : ℝ) < (9 - √6) / 8 := by
  linarith [sqrt_six_lt_three]

private lemma nonStable_lc0 : lcData (lineAB aharaTriangle) (aharaNonStableCenter 0)
    ((9 + √6) / 8) (inwardNormalAB aharaTriangle) :=
  ahara_AB_data pos_nine_add_sqrt_six_div_eight (by simp [sqrt_six_eq]; ring)

private lemma nonStable_lc1 : lcData (lineCA aharaTriangle) (aharaNonStableCenter 0)
    ((9 - √6) / 8) (inwardNormalCA aharaTriangle) :=
  ahara_CA_data pos_nine_sub_sqrt_six_div_eight (by
    simp only [aharaNonStableCenter_zero, aharaVertexC_zero, aharaVertexC_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_six_eq]; ring_nf; rw [sq_sqrt_three]; ring)

private lemma nonStable_lc2 : lcData (lineAB aharaTriangle) (aharaNonStableCenter 1)
    ((9 - √6) / 8) (inwardNormalAB aharaTriangle) :=
  ahara_AB_data pos_nine_sub_sqrt_six_div_eight (by
    simp only [aharaNonStableCenter_one, aharaVertexA_zero, aharaVertexA_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_six_eq]; ring_nf; rw [sq_sqrt_three]; ring)

private lemma nonStable_lc3 : lcData (lineBC aharaTriangle) (aharaNonStableCenter 1)
    ((9 + √6) / 8) (inwardNormalBC aharaTriangle) :=
  ahara_BC_data pos_nine_add_sqrt_six_div_eight (by simp; ring)

private lemma nonStable_lc4 : lcData (lineBC aharaTriangle) (aharaNonStableCenter 2)
    ((9 - √6) / 8) (inwardNormalBC aharaTriangle) :=
  ahara_BC_data pos_nine_sub_sqrt_six_div_eight (by simp; ring)

private lemma nonStable_lc5 : lcData (lineCA aharaTriangle) (aharaNonStableCenter 2)
    ((9 + √6) / 8) (inwardNormalCA aharaTriangle) :=
  ahara_CA_data pos_nine_add_sqrt_six_div_eight (by
    simp only [aharaNonStableCenter_two, aharaVertexC_zero, aharaVertexC_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_six_eq]; ring_nf; rw [sq_sqrt_three]; ring)

private lemma mirror_lc0 : lcData (lineAB aharaTriangle) (aharaMirrorNonStableCenter 0)
    ((9 - √6) / 8) (inwardNormalAB aharaTriangle) :=
  ahara_AB_data pos_nine_sub_sqrt_six_div_eight (by simp [sqrt_six_eq]; ring)

private lemma mirror_lc1 : lcData (lineCA aharaTriangle) (aharaMirrorNonStableCenter 0)
    ((9 + √6) / 8) (inwardNormalCA aharaTriangle) :=
  ahara_CA_data pos_nine_add_sqrt_six_div_eight (by
    simp only [aharaMirrorNonStableCenter_zero, aharaVertexC_zero, aharaVertexC_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_six_eq]; ring_nf; rw [sq_sqrt_three]; ring)

private lemma mirror_lc2 : lcData (lineAB aharaTriangle) (aharaMirrorNonStableCenter 1)
    ((9 + √6) / 8) (inwardNormalAB aharaTriangle) :=
  ahara_AB_data pos_nine_add_sqrt_six_div_eight (by
    simp only [aharaMirrorNonStableCenter_one, aharaVertexA_zero, aharaVertexA_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_six_eq]; ring_nf; rw [sq_sqrt_three]; ring)

private lemma mirror_lc3 : lcData (lineBC aharaTriangle) (aharaMirrorNonStableCenter 1)
    ((9 - √6) / 8) (inwardNormalBC aharaTriangle) :=
  ahara_BC_data pos_nine_sub_sqrt_six_div_eight (by simp; ring)

private lemma mirror_lc4 : lcData (lineBC aharaTriangle) (aharaMirrorNonStableCenter 2)
    ((9 + √6) / 8) (inwardNormalBC aharaTriangle) :=
  ahara_BC_data pos_nine_add_sqrt_six_div_eight (by simp; ring)

private lemma mirror_lc5 : lcData (lineCA aharaTriangle) (aharaMirrorNonStableCenter 2)
    ((9 - √6) / 8) (inwardNormalCA aharaTriangle) :=
  ahara_CA_data pos_nine_sub_sqrt_six_div_eight (by
    simp only [aharaMirrorNonStableCenter_two, aharaVertexC_zero, aharaVertexC_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_six_eq]; ring_nf; rw [sq_sqrt_three]; ring)

/-- `aharaNonStableConfig` belongs to the open regular configuration set
`malfattiRegularSet aharaTriangle`. -/
theorem aharaNonStableConfig_mem_regularSet :
    aharaNonStableConfig ∈ malfattiRegularSet aharaTriangle := by
  rw [malfattiRegularSet_def, mem_lcccRegularSet_iff, malfattiLCList_def, malfattiCCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    circleCenterProj_aharaNonStableConfig]
  exact ⟨⟨nonStable_lc0.2.2, nonStable_lc1.2.2, nonStable_lc2.2.2,
    nonStable_lc3.2.2, nonStable_lc4.2.2, nonStable_lc5.2.2⟩,
    aharaNonStableCenter_ne (by decide), aharaNonStableCenter_ne (by decide),
    aharaNonStableCenter_ne (by decide)⟩

/-- `aharaMirrorNonStableConfig` belongs to the open regular configuration set
`malfattiRegularSet aharaTriangle`. -/
theorem aharaMirrorNonStableConfig_mem_regularSet :
    aharaMirrorNonStableConfig ∈ malfattiRegularSet aharaTriangle := by
  rw [malfattiRegularSet_def, mem_lcccRegularSet_iff, malfattiLCList_def, malfattiCCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    circleCenterProj_aharaMirrorNonStableConfig]
  exact ⟨⟨mirror_lc0.2.2, mirror_lc1.2.2, mirror_lc2.2.2,
    mirror_lc3.2.2, mirror_lc4.2.2, mirror_lc5.2.2⟩,
    aharaMirrorNonStableCenter_ne (by decide), aharaMirrorNonStableCenter_ne (by decide),
    aharaMirrorNonStableCenter_ne (by decide)⟩

/-- All six line-circle contact errors of `aharaNonStableConfig` are strictly negative. -/
theorem malfattiLCError_aharaNonStableConfig_neg (k : Fin 6) :
    malfattiLCError aharaTriangle k aharaNonStableConfig < 0 := by
  have hpos := sqrt_six_pos; have hlt := sqrt_six_lt_three
  fin_cases k <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      malfattiLCError_zero, malfattiLCError_one, malfattiLCError_two,
      malfattiLCError_three, malfattiLCError_four, malfattiLCError_five,
      sysLCError_def, lcContactError_def, circleCenterProj_aharaNonStableConfig,
      circleRadiusProj_aharaNonStableConfig,
      nonStable_lc0.1, nonStable_lc1.1, nonStable_lc2.1,
      nonStable_lc3.1, nonStable_lc4.1, nonStable_lc5.1]
    linarith

/-- None of the six line-circle tangency conditions is satisfied at `aharaNonStableConfig`. -/
theorem malfattiLCError_aharaNonStableConfig_ne_zero (k : Fin 6) :
    malfattiLCError aharaTriangle k aharaNonStableConfig ≠ 0 :=
  (malfattiLCError_aharaNonStableConfig_neg k).ne

/-- All six line-circle contact errors of `aharaMirrorNonStableConfig` are strictly negative. -/
theorem malfattiLCError_aharaMirrorNonStableConfig_neg (k : Fin 6) :
    malfattiLCError aharaTriangle k aharaMirrorNonStableConfig < 0 := by
  have hpos := sqrt_six_pos; have hlt := sqrt_six_lt_three
  fin_cases k <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      malfattiLCError_zero, malfattiLCError_one, malfattiLCError_two,
      malfattiLCError_three, malfattiLCError_four, malfattiLCError_five,
      sysLCError_def, lcContactError_def, circleCenterProj_aharaMirrorNonStableConfig,
      circleRadiusProj_aharaMirrorNonStableConfig,
      mirror_lc0.1, mirror_lc1.1, mirror_lc2.1, mirror_lc3.1, mirror_lc4.1, mirror_lc5.1]
    linarith

/-- None of the six line-circle tangency conditions is satisfied at
`aharaMirrorNonStableConfig`. -/
theorem malfattiLCError_aharaMirrorNonStableConfig_ne_zero (k : Fin 6) :
    malfattiLCError aharaTriangle k aharaMirrorNonStableConfig ≠ 0 :=
  (malfattiLCError_aharaMirrorNonStableConfig_neg k).ne

private lemma sysLCError_smul_grad_eq {i : Fin 3}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {X : EuclideanSpace ℝ (Fin 9)} {P n : EuclideanSpace ℝ (Fin 2)} {d r : ℝ}
    (hP : circleCenterProj 3 i X = P) (hlc : lcData L P d n) (hr : circleRadiusProj 3 i X = r) :
    sysLCError (i, L) X • sysLCGradVec (i, L) X =
      circleCenterEmbed 3 i (-((r - d) • n)) + circleRadiusEmbed 3 i (r - d) := by
  rw [sysLCError_def, lcContactError_def, sysLCGradVec_def, hP, hlc.1, hlc.2.1, hr,
    smul_add, ← (circleCenterEmbed 3 i).map_smul, ← (circleRadiusEmbed 3 i).map_smul,
    smul_neg, smul_eq_mul, mul_one]

private lemma sysCCError_smul_grad_eq_three_fourths {i j : Fin 3}
    {X : EuclideanSpace ℝ (Fin 9)} {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hP₁ : circleCenterProj 3 i X = P₁) (hP₂ : circleCenterProj 3 j X = P₂)
    (hdist : ‖P₂ - P₁‖ = 3 / 4)
    (hri : circleRadiusProj 3 i X = 3 / 4) (hrj : circleRadiusProj 3 j X = 3 / 4) :
    sysCCError (i, j) X • sysCCGradVec (i, j) X =
      (circleCenterEmbed 3 i (P₂ - P₁) + circleRadiusEmbed 3 i (3 / 4)) +
      (circleCenterEmbed 3 j (P₁ - P₂) + circleRadiusEmbed 3 j (3 / 4)) := by
  have hc : sysCCError (i, j) X = -3 / 4 := by
    rw [sysCCError_def, ccContactError_def, hP₁, hP₂, hdist, hri, hrj]; ring
  have hu : ccUnitDir P₁ P₂ = (4 / 3 : ℝ) • (P₂ - P₁) := by
    have h1 := norm_sub_smul_ccUnitDir P₁ P₂; rw [hdist] at h1
    calc ccUnitDir P₁ P₂ = (4 / 3 : ℝ) • ((3 / 4 : ℝ) • ccUnitDir P₁ P₂) := by
          rw [smul_smul]; norm_num
      _ = (4 / 3 : ℝ) • (P₂ - P₁) := by rw [h1]
  rw [hc, sysCCGradVec_def]
  change (-3 / 4 : ℝ) •
      ((circleCenterEmbed 3 i (-ccUnitDir (circleCenterProj 3 i X) (circleCenterProj 3 j X)) -
        circleRadiusEmbed 3 i 1) +
      (circleCenterEmbed 3 j (ccUnitDir (circleCenterProj 3 i X) (circleCenterProj 3 j X)) -
        circleRadiusEmbed 3 j 1)) = _
  rw [hP₁, hP₂, smul_add, smul_sub, smul_sub, ← (circleCenterEmbed 3 i).map_smul,
    ← (circleRadiusEmbed 3 i).map_smul, ← (circleCenterEmbed 3 j).map_smul,
    ← (circleRadiusEmbed 3 j).map_smul, hu]
  have h1 : (-3 / 4 : ℝ) • -((4 / 3 : ℝ) • (P₂ - P₁)) = P₂ - P₁ := by module
  have h2 : (-3 / 4 : ℝ) • ((4 / 3 : ℝ) • (P₂ - P₁)) = P₁ - P₂ := by module
  have h3 : (-3 / 4 : ℝ) • (1 : ℝ) = -(3 / 4 : ℝ) := by norm_num
  rw [h1, h2, h3, map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add]

private lemma malfattiGradF_eq_zero_of_equilateral
    {X : EuclideanSpace ℝ (Fin 9)} {P : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {d₀ d₁ d₂ d₃ d₄ d₅ : ℝ}
    (hP : ∀ i, circleCenterProj 3 i X = P i) (hr : ∀ i, circleRadiusProj 3 i X = 3 / 4)
    (hdist : ∀ {i j : Fin 3}, i ≠ j → ‖P j - P i‖ = 3 / 4)
    (hl0 : lcData (lineAB aharaTriangle) (P 0) d₀ (inwardNormalAB aharaTriangle))
    (hl1 : lcData (lineCA aharaTriangle) (P 0) d₁ (inwardNormalCA aharaTriangle))
    (hl2 : lcData (lineAB aharaTriangle) (P 1) d₂ (inwardNormalAB aharaTriangle))
    (hl3 : lcData (lineBC aharaTriangle) (P 1) d₃ (inwardNormalBC aharaTriangle))
    (hl4 : lcData (lineBC aharaTriangle) (P 2) d₄ (inwardNormalBC aharaTriangle))
    (hl5 : lcData (lineCA aharaTriangle) (P 2) d₅ (inwardNormalCA aharaTriangle))
    (hs0 : (1 / 2 : ℝ) * ((3 / 4 - d₀) + (3 / 4 - d₁)) + (1 / 4 : ℝ) * (3 / 4 + 3 / 4) = 0)
    (hs1 : (1 / 2 : ℝ) * ((3 / 4 - d₂) + (3 / 4 - d₃)) + (1 / 4 : ℝ) * (3 / 4 + 3 / 4) = 0)
    (hs2 : (1 / 2 : ℝ) * ((3 / 4 - d₄) + (3 / 4 - d₅)) + (1 / 4 : ℝ) * (3 / 4 + 3 / 4) = 0)
    (hc0 : (1 / 2 : ℝ) • (-((3 / 4 - d₀) • inwardNormalAB aharaTriangle) +
        -((3 / 4 - d₁) • inwardNormalCA aharaTriangle)) +
        (1 / 4 : ℝ) • ((P 1 - P 0) + (P 2 - P 0)) = 0)
    (hc1 : (1 / 2 : ℝ) • (-((3 / 4 - d₂) • inwardNormalAB aharaTriangle) +
        -((3 / 4 - d₃) • inwardNormalBC aharaTriangle)) +
        (1 / 4 : ℝ) • ((P 0 - P 1) + (P 2 - P 1)) = 0)
    (hc2 : (1 / 2 : ℝ) • (-((3 / 4 - d₄) • inwardNormalBC aharaTriangle) +
        -((3 / 4 - d₅) • inwardNormalCA aharaTriangle)) +
        (1 / 4 : ℝ) • ((P 1 - P 2) + (P 0 - P 2)) = 0) :
    malfattiGradF aharaTriangle X = 0 := by
  rw [malfattiGradF_def, lcccGradF_def, malfattiLCList_def, malfattiCCList_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [sysLCError_smul_grad_eq (hP 0) hl0 (hr 0), sysLCError_smul_grad_eq (hP 0) hl1 (hr 0),
    sysLCError_smul_grad_eq (hP 1) hl2 (hr 1), sysLCError_smul_grad_eq (hP 1) hl3 (hr 1),
    sysLCError_smul_grad_eq (hP 2) hl4 (hr 2), sysLCError_smul_grad_eq (hP 2) hl5 (hr 2),
    sysCCError_smul_grad_eq_three_fourths (hP 0) (hP 1) (hdist (by decide)) (hr 0) (hr 1),
    sysCCError_smul_grad_eq_three_fourths (hP 1) (hP 2) (hdist (by decide)) (hr 1) (hr 2),
    sysCCError_smul_grad_eq_three_fourths (hP 0) (hP 2) (hdist (by decide)) (hr 0) (hr 2)]
  set v₀ := -((3 / 4 - d₀) • inwardNormalAB aharaTriangle)
  set v₁ := -((3 / 4 - d₁) • inwardNormalCA aharaTriangle)
  set v₂ := -((3 / 4 - d₂) • inwardNormalAB aharaTriangle)
  set v₃ := -((3 / 4 - d₃) • inwardNormalBC aharaTriangle)
  set v₄ := -((3 / 4 - d₄) • inwardNormalBC aharaTriangle)
  set v₅ := -((3 / 4 - d₅) • inwardNormalCA aharaTriangle)
  trans (circleCenterEmbed 3 0
        ((1 / 2 : ℝ) • (v₀ + v₁) + (1 / 4 : ℝ) • ((P 1 - P 0) + (P 2 - P 0))) +
      circleCenterEmbed 3 1
        ((1 / 2 : ℝ) • (v₂ + v₃) + (1 / 4 : ℝ) • ((P 0 - P 1) + (P 2 - P 1))) +
      circleCenterEmbed 3 2
        ((1 / 2 : ℝ) • (v₄ + v₅) + (1 / 4 : ℝ) • ((P 1 - P 2) + (P 0 - P 2)))) +
    (circleRadiusEmbed 3 0 ((1 / 2 : ℝ) • ((3 / 4 - d₀) + (3 / 4 - d₁)) +
        (1 / 4 : ℝ) • ((3 / 4 : ℝ) + 3 / 4)) +
      circleRadiusEmbed 3 1 ((1 / 2 : ℝ) • ((3 / 4 - d₂) + (3 / 4 - d₃)) +
        (1 / 4 : ℝ) • ((3 / 4 : ℝ) + 3 / 4)) +
      circleRadiusEmbed 3 2 ((1 / 2 : ℝ) • ((3 / 4 - d₄) + (3 / 4 - d₅)) +
        (1 / 4 : ℝ) • ((3 / 4 : ℝ) + 3 / 4)))
  · simp only [map_add, map_smul]; module
  · rw [hc0, hc1, hc2]; simp only [smul_eq_mul, hs0, hs1, hs2, map_zero, add_zero]

/-- The explicit state-space gradient `malfattiGradF aharaTriangle` vanishes at
`aharaNonStableConfig`. -/
@[simp] theorem malfattiGradF_aharaNonStableConfig :
    malfattiGradF aharaTriangle aharaNonStableConfig = 0 := by
  refine malfattiGradF_eq_zero_of_equilateral circleCenterProj_aharaNonStableConfig
    circleRadiusProj_aharaNonStableConfig norm_aharaNonStableCenter_sub
    nonStable_lc0 nonStable_lc1 nonStable_lc2 nonStable_lc3 nonStable_lc4 nonStable_lc5
    (by ring) (by ring) (by ring) ?_ ?_ ?_ <;>
  · ext a; fin_cases a <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, inwardNormalAB_aharaTriangle,
        inwardNormalBC_aharaTriangle, inwardNormalCA_aharaTriangle, aharaNonStableCenter_zero,
        aharaNonStableCenter_one, aharaNonStableCenter_two, PiLp.add_apply, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, sqrt_six_eq]
      nlinarith [sq_sqrt_three, sqrt_two_pos]

/-- The explicit state-space gradient `malfattiGradF aharaTriangle` vanishes at
`aharaMirrorNonStableConfig`. -/
@[simp] theorem malfattiGradF_aharaMirrorNonStableConfig :
    malfattiGradF aharaTriangle aharaMirrorNonStableConfig = 0 := by
  refine malfattiGradF_eq_zero_of_equilateral circleCenterProj_aharaMirrorNonStableConfig
    circleRadiusProj_aharaMirrorNonStableConfig norm_aharaMirrorNonStableCenter_sub
    mirror_lc0 mirror_lc1 mirror_lc2 mirror_lc3 mirror_lc4 mirror_lc5
    (by ring) (by ring) (by ring) ?_ ?_ ?_ <;>
  · ext a; fin_cases a <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, inwardNormalAB_aharaTriangle,
        inwardNormalBC_aharaTriangle, inwardNormalCA_aharaTriangle, aharaMirrorNonStableCenter_zero,
        aharaMirrorNonStableCenter_one, aharaMirrorNonStableCenter_two, PiLp.add_apply,
        PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, sqrt_six_eq]
      nlinarith [sq_sqrt_three, sqrt_two_pos]

/-- `aharaNonStableConfig` is a critical point of `malfattiEnergyF aharaTriangle`. -/
theorem gradient_malfattiEnergyF_aharaNonStableConfig :
    gradient (malfattiEnergyF aharaTriangle) aharaNonStableConfig = 0 := by
  rw [gradient_malfattiEnergyF aharaTriangle aharaNonStableConfig_mem_regularSet,
    malfattiGradF_aharaNonStableConfig]

/-- `aharaNonStableConfig` is a critical point of `malfattiEnergyEq aharaTriangle q` for every
`q : ℝ`. -/
theorem gradient_malfattiEnergyEq_aharaNonStableConfig (q : ℝ) :
    gradient (malfattiEnergyEq aharaTriangle q) aharaNonStableConfig = 0 := by
  rw [(hasGradientAt_malfattiEnergyEq aharaTriangle q
    aharaNonStableConfig_mem_regularSet).gradient, malfattiGradF_aharaNonStableConfig, smul_zero]

/-- At `q = 9 / 10`, `aharaNonStableConfig` is a critical point of
`malfattiEnergyEq aharaTriangle (9 / 10)`. -/
theorem gradient_malfattiEnergyEq_nine_tenths_aharaNonStableConfig :
    gradient (malfattiEnergyEq aharaTriangle (9 / 10)) aharaNonStableConfig = 0 :=
  gradient_malfattiEnergyEq_aharaNonStableConfig (9 / 10)

/-- `aharaNonStableConfig` is a fixed point of `malfattiUpdate aharaTriangle q` for every
parameter `q : ℝ`. -/
theorem isFixedPt_malfattiUpdate_aharaNonStableConfig (q : ℝ) :
    Function.IsFixedPt (malfattiUpdate aharaTriangle q) aharaNonStableConfig := by
  change malfattiUpdate aharaTriangle q aharaNonStableConfig = aharaNonStableConfig
  rw [malfattiUpdate_eq_sub_smul_malfattiGradF, malfattiGradF_aharaNonStableConfig, smul_zero,
    sub_zero]

/-- `aharaMirrorNonStableConfig` is a critical point of `malfattiEnergyF aharaTriangle`. -/
theorem gradient_malfattiEnergyF_aharaMirrorNonStableConfig :
    gradient (malfattiEnergyF aharaTriangle) aharaMirrorNonStableConfig = 0 := by
  rw [gradient_malfattiEnergyF aharaTriangle aharaMirrorNonStableConfig_mem_regularSet,
    malfattiGradF_aharaMirrorNonStableConfig]

/-- `aharaMirrorNonStableConfig` is a critical point of `malfattiEnergyEq aharaTriangle q` for
every `q : ℝ`. -/
theorem gradient_malfattiEnergyEq_aharaMirrorNonStableConfig (q : ℝ) :
    gradient (malfattiEnergyEq aharaTriangle q) aharaMirrorNonStableConfig = 0 := by
  rw [(hasGradientAt_malfattiEnergyEq aharaTriangle q
    aharaMirrorNonStableConfig_mem_regularSet).gradient,
    malfattiGradF_aharaMirrorNonStableConfig, smul_zero]

/-- At `q = 9 / 10`, `aharaMirrorNonStableConfig` is a critical point of
`malfattiEnergyEq aharaTriangle (9 / 10)`. -/
theorem gradient_malfattiEnergyEq_nine_tenths_aharaMirrorNonStableConfig :
    gradient (malfattiEnergyEq aharaTriangle (9 / 10)) aharaMirrorNonStableConfig = 0 :=
  gradient_malfattiEnergyEq_aharaMirrorNonStableConfig (9 / 10)

/-- `aharaMirrorNonStableConfig` is a fixed point of `malfattiUpdate aharaTriangle q` for every
`q : ℝ`. -/
theorem isFixedPt_malfattiUpdate_aharaMirrorNonStableConfig (q : ℝ) :
    Function.IsFixedPt (malfattiUpdate aharaTriangle q) aharaMirrorNonStableConfig := by
  change malfattiUpdate aharaTriangle q aharaMirrorNonStableConfig = aharaMirrorNonStableConfig
  rw [malfattiUpdate_eq_sub_smul_malfattiGradF, malfattiGradF_aharaMirrorNonStableConfig,
    smul_zero, sub_zero]

/-! ### 4. Infinitesimal Rigid Rotation Mode and Nonlinear Lyapunov Instability -/

/-- Infinitesimal rigid planar rotation perturbation around the origin, sending each circle center
`P_i` to `perpVec2D P_i = (-P_{i,1}, P_{i,0})` and keeping all three radii fixed (`0`). -/
def circleRotationPerturbation (X : EuclideanSpace ℝ (Fin 9)) : EuclideanSpace ℝ (Fin 9) :=
  mkCircleSystemState (N := 3) (fun i ↦ perpVec2D (circleCenterProj 3 i X)) (fun _ ↦ 0)

theorem circleRotationPerturbation_def (X : EuclideanSpace ℝ (Fin 9)) :
    circleRotationPerturbation X =
      mkCircleSystemState (N := 3) (fun i ↦ perpVec2D (circleCenterProj 3 i X)) (fun _ ↦ 0) := by
  rfl

@[simp] theorem circleCenterProj_circleRotationPerturbation (i : Fin 3)
    (X : EuclideanSpace ℝ (Fin 9)) :
    circleCenterProj 3 i (circleRotationPerturbation X) = perpVec2D (circleCenterProj 3 i X) := by
  rw [circleRotationPerturbation_def]
  exact circleCenterProj_mkCircleSystemState _ _ i

@[simp] theorem circleRadiusProj_circleRotationPerturbation (i : Fin 3)
    (X : EuclideanSpace ℝ (Fin 9)) :
    circleRadiusProj 3 i (circleRotationPerturbation X) = 0 := by
  rw [circleRotationPerturbation_def]
  exact circleRadiusProj_mkCircleSystemState _ _ i

/-- Infinitesimal rigid rotation preserves all pairwise circle-circle distances to first order, so
every circle-circle constraint gradient is orthogonal to `circleRotationPerturbation X`. -/
theorem inner_sysCCGradVec_circleRotationPerturbation (e : Fin 3 × Fin 3)
    (X : EuclideanSpace ℝ (Fin 9)) :
    ⟪sysCCGradVec e X, circleRotationPerturbation X⟫ = 0 := by
  have h := inner_sysCCGradVec (N := 3) e X (circleRotationPerturbation X)
  rw [h, circleCenterProj_circleRotationPerturbation, circleCenterProj_circleRotationPerturbation,
    circleRadiusProj_circleRotationPerturbation, circleRadiusProj_circleRotationPerturbation,
    sub_zero, sub_zero, ← perpVec2D_sub]
  set d := circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X
  by_cases hd : d = 0
  · simp [d, hd]
  · have hnorm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    have h1 := norm_sub_smul_ccUnitDir (circleCenterProj 3 e.1 X) (circleCenterProj 3 e.2 X)
    change ‖d‖ • ccUnitDir (circleCenterProj 3 e.1 X) (circleCenterProj 3 e.2 X) = d at h1
    have hip : ‖d‖ * ⟪ccUnitDir (circleCenterProj 3 e.1 X) (circleCenterProj 3 e.2 X),
        perpVec2D d⟫ = 0 := by
      rw [← real_inner_smul_left, h1, inner_self_perpVec2D]
    exact (mul_eq_zero.mp hip).resolve_left hnorm

/-- Along `circleRotationPerturbation X`, the transverse circle-circle pairing
`⟪sysCCPerpVec e X, circleRotationPerturbation X⟫` equals `‖P_{e.2} - P_{e.1}‖` whenever
`P_{e.1} ≠ P_{e.2}`. -/
theorem inner_sysCCPerpVec_circleRotationPerturbation {e : Fin 3 × Fin 3}
    {X : EuclideanSpace ℝ (Fin 9)}
    (hX : circleCenterProj 3 e.1 X ≠ circleCenterProj 3 e.2 X) :
    ⟪sysCCPerpVec e X, circleRotationPerturbation X⟫ =
      ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖ := by
  have h := inner_sysCCPerpVec (N := 3) e X (circleRotationPerturbation X)
  rw [h, circleCenterProj_circleRotationPerturbation, circleCenterProj_circleRotationPerturbation,
    ← perpVec2D_sub, inner_perpVec2D_perpVec2D]
  set d := circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X
  have hnorm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hX.symm)
  have h1 := norm_sub_smul_ccUnitDir (circleCenterProj 3 e.1 X) (circleCenterProj 3 e.2 X)
  change ‖d‖ • ccUnitDir (circleCenterProj 3 e.1 X) (circleCenterProj 3 e.2 X) = d at h1
  apply mul_left_cancel₀ hnorm
  rw [← real_inner_smul_left, h1, real_inner_self_eq_norm_sq, sq]

/-- Closed-form Rayleigh evaluation of `malfattiFullHessian T X` along
`circleRotationPerturbation X` for any regular configuration `X ∈ malfattiRegularSet T`. -/
theorem inner_malfattiFullHessian_circleRotationPerturbation
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) :
    ⟪circleRotationPerturbation X,
      (malfattiFullHessian T X).toEuclideanLin (circleRotationPerturbation X)⟫ =
      (1 / 2 : ℝ) * ((malfattiLCList T).map (fun e ↦
        ⟪lineUnitNormal e.2 (circleCenterProj 3 e.1 X),
          perpVec2D (circleCenterProj 3 e.1 X)⟫ ^ 2)).sum +
      (1 / 4 : ℝ) * (malfattiCCList.map (fun e ↦
        sysCCError e X * ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖)).sum := by
  rw [malfattiRegularSet_def, mem_lcccRegularSet_iff] at hX
  rw [inner_toEuclideanLin_malfattiFullHessian]
  have hcc0 : (malfattiCCList.map (fun e ↦
      ⟪sysCCGradVec e X, circleRotationPerturbation X⟫ ^ 2)).sum = 0 := by
    apply List.sum_eq_zero; intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
    rw [inner_sysCCGradVec_circleRotationPerturbation]; ring
  have hlc_eq : (malfattiLCList T).map (fun e ↦
        ⟪sysLCGradVec e X, circleRotationPerturbation X⟫ ^ 2) =
      (malfattiLCList T).map (fun e ↦
        ⟪lineUnitNormal e.2 (circleCenterProj 3 e.1 X),
          perpVec2D (circleCenterProj 3 e.1 X)⟫ ^ 2) := by
    refine List.map_congr_left fun e _ ↦ ?_
    have h := inner_sysLCGradVec (N := 3) e X (circleRotationPerturbation X)
    rw [h, circleCenterProj_circleRotationPerturbation,
      circleRadiusProj_circleRotationPerturbation]; ring
  have hcc_curv : malfattiCCList.map (fun e ↦
        (sysCCError e X / ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) *
          ⟪sysCCPerpVec e X, circleRotationPerturbation X⟫ ^ 2) =
      malfattiCCList.map (fun e ↦
        sysCCError e X * ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖) := by
    refine List.map_congr_left fun e he ↦ ?_
    have hne : ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hX.2 e he).symm)
    rw [inner_sysCCPerpVec_circleRotationPerturbation (hX.2 e he)]; field_simp [hne]
  rw [hcc0, hlc_eq, hcc_curv]; ring

/-- Exact Rayleigh quadratic-form evaluation of `malfattiFullHessian` at `aharaNonStableConfig`
along `circleRotationPerturbation aharaNonStableConfig`: the positive LC contribution `15 / 64` is
outweighed by the negative CC overlap curvature `-27 / 64`, yielding `-3 / 16 < 0`. -/
theorem inner_malfattiFullHessian_aharaNonStableConfig_rot :
    ⟪circleRotationPerturbation aharaNonStableConfig,
      (malfattiFullHessian aharaTriangle aharaNonStableConfig).toEuclideanLin
        (circleRotationPerturbation aharaNonStableConfig)⟫ = -3 / 16 := by
  rw [inner_malfattiFullHessian_circleRotationPerturbation aharaNonStableConfig_mem_regularSet,
    malfattiLCList_def, malfattiCCList_def]
  have hc01 := malfattiCCError_aharaNonStableConfig 0
  have hc12 := malfattiCCError_aharaNonStableConfig 1
  have hc02 := malfattiCCError_aharaNonStableConfig 2
  rw [malfattiCCError_zero] at hc01
  rw [malfattiCCError_one] at hc12
  rw [malfattiCCError_two] at hc02
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    circleCenterProj_aharaNonStableConfig, hc01, hc12, hc02,
    nonStable_lc0.2.1, nonStable_lc1.2.1, nonStable_lc2.2.1,
    nonStable_lc3.2.1, nonStable_lc4.2.1, nonStable_lc5.2.1,
    norm_aharaNonStableCenter_sub (by decide : (0 : Fin 3) ≠ 1),
    norm_aharaNonStableCenter_sub (by decide : (1 : Fin 3) ≠ 2),
    norm_aharaNonStableCenter_sub (by decide : (0 : Fin 3) ≠ 2)]
  simp only [inwardNormalAB_aharaTriangle, inwardNormalBC_aharaTriangle,
    inwardNormalCA_aharaTriangle, aharaNonStableCenter_zero, aharaNonStableCenter_one,
    aharaNonStableCenter_two, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    perpVec2D_apply_zero, perpVec2D_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    sqrt_six_eq]
  ring_nf; rw [sq_sqrt_two, sq_sqrt_three, fourth_sqrt_three]; ring

/-- Exact Rayleigh quadratic-form evaluation of `malfattiFullHessian` at
`aharaMirrorNonStableConfig` along `circleRotationPerturbation aharaMirrorNonStableConfig`, equal
to `-3 / 16 < 0`. -/
theorem inner_malfattiFullHessian_aharaMirrorNonStableConfig_rot :
    ⟪circleRotationPerturbation aharaMirrorNonStableConfig,
      (malfattiFullHessian aharaTriangle aharaMirrorNonStableConfig).toEuclideanLin
        (circleRotationPerturbation aharaMirrorNonStableConfig)⟫ = -3 / 16 := by
  rw [inner_malfattiFullHessian_circleRotationPerturbation
    aharaMirrorNonStableConfig_mem_regularSet, malfattiLCList_def, malfattiCCList_def]
  have hc01 := malfattiCCError_aharaMirrorNonStableConfig 0
  have hc12 := malfattiCCError_aharaMirrorNonStableConfig 1
  have hc02 := malfattiCCError_aharaMirrorNonStableConfig 2
  rw [malfattiCCError_zero] at hc01
  rw [malfattiCCError_one] at hc12
  rw [malfattiCCError_two] at hc02
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    circleCenterProj_aharaMirrorNonStableConfig, hc01, hc12, hc02,
    mirror_lc0.2.1, mirror_lc1.2.1, mirror_lc2.2.1,
    mirror_lc3.2.1, mirror_lc4.2.1, mirror_lc5.2.1,
    norm_aharaMirrorNonStableCenter_sub (by decide : (0 : Fin 3) ≠ 1),
    norm_aharaMirrorNonStableCenter_sub (by decide : (1 : Fin 3) ≠ 2),
    norm_aharaMirrorNonStableCenter_sub (by decide : (0 : Fin 3) ≠ 2)]
  simp only [inwardNormalAB_aharaTriangle, inwardNormalBC_aharaTriangle,
    inwardNormalCA_aharaTriangle, aharaMirrorNonStableCenter_zero, aharaMirrorNonStableCenter_one,
    aharaMirrorNonStableCenter_two, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, perpVec2D_apply_zero, perpVec2D_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, sqrt_six_eq]
  ring_nf; rw [sq_sqrt_two, sq_sqrt_three, fourth_sqrt_three]; ring

/-- The smallest eigenvalue of `malfattiFullHessian aharaTriangle aharaNonStableConfig` is strictly
negative, certifying that `aharaNonStableConfig` is not a local minimizer of `malfattiEnergyF`. -/
theorem symmMinEigenvalue_malfattiFullHessian_aharaNonStableConfig_neg :
    symmMinEigenvalue (malfattiFullHessian aharaTriangle aharaNonStableConfig)
      (isHermitian_malfattiFullHessian aharaTriangle aharaNonStableConfig) < 0 := by
  refine symmMinEigenvalue_neg_of_inner_neg _ _
    (v := circleRotationPerturbation aharaNonStableConfig) ?_
  rw [inner_malfattiFullHessian_aharaNonStableConfig_rot]; norm_num

/-- The smallest eigenvalue of `malfattiFullHessian aharaTriangle aharaMirrorNonStableConfig` is
strictly negative. -/
theorem symmMinEigenvalue_malfattiFullHessian_aharaMirrorNonStableConfig_neg :
    symmMinEigenvalue (malfattiFullHessian aharaTriangle aharaMirrorNonStableConfig)
      (isHermitian_malfattiFullHessian aharaTriangle aharaMirrorNonStableConfig) < 0 := by
  refine symmMinEigenvalue_neg_of_inner_neg _ _
    (v := circleRotationPerturbation aharaMirrorNonStableConfig) ?_
  rw [inner_malfattiFullHessian_aharaMirrorNonStableConfig_rot]; norm_num

/-- **Nonlinear Lyapunov Instability of `aharaNonStableConfig`**: for every contraction parameter
`q < 1`, the critical fixed point `aharaNonStableConfig` is not locally asymptotically stable under
`malfattiUpdate aharaTriangle q`. -/
theorem aharaNonStableConfig_unstable {q : ℝ} (hq : q < 1) :
    ¬ IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate aharaTriangle q)
      aharaNonStableConfig := by
  refine not_isLocallyAsymptoticallyStableFixedPt_of_hessian_inner_neg
    (isHermitian_malfattiFullHessian aharaTriangle aharaNonStableConfig) hq
    (isFixedPt_malfattiUpdate_aharaNonStableConfig q)
    (hasFDerivAt_malfattiUpdate_of_mem_regularSet aharaNonStableConfig_mem_regularSet q)
    ⟨circleRotationPerturbation aharaNonStableConfig, ?_⟩
  rw [inner_malfattiFullHessian_aharaNonStableConfig_rot]; norm_num

/-- At `q = 9 / 10`, `aharaNonStableConfig` is not locally asymptotically stable under
`malfattiUpdate aharaTriangle (9 / 10)`. -/
theorem aharaNonStableConfig_unstable_nine_tenths :
    ¬ IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate aharaTriangle (9 / 10))
      aharaNonStableConfig :=
  aharaNonStableConfig_unstable (by norm_num)

/-- **Nonlinear Lyapunov Instability of `aharaMirrorNonStableConfig`**: for every contraction
parameter `q < 1`, the mirror-image critical fixed point `aharaMirrorNonStableConfig` is not
locally asymptotically stable under `malfattiUpdate aharaTriangle q`. -/
theorem aharaMirrorNonStableConfig_unstable {q : ℝ} (hq : q < 1) :
    ¬ IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate aharaTriangle q)
      aharaMirrorNonStableConfig := by
  refine not_isLocallyAsymptoticallyStableFixedPt_of_hessian_inner_neg
    (isHermitian_malfattiFullHessian aharaTriangle aharaMirrorNonStableConfig) hq
    (isFixedPt_malfattiUpdate_aharaMirrorNonStableConfig q)
    (hasFDerivAt_malfattiUpdate_of_mem_regularSet aharaMirrorNonStableConfig_mem_regularSet q)
    ⟨circleRotationPerturbation aharaMirrorNonStableConfig, ?_⟩
  rw [inner_malfattiFullHessian_aharaMirrorNonStableConfig_rot]; norm_num

/-- At `q = 9 / 10`, `aharaMirrorNonStableConfig` is not locally asymptotically stable under
`malfattiUpdate aharaTriangle (9 / 10)`. -/
theorem aharaMirrorNonStableConfig_unstable_nine_tenths :
    ¬ IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate aharaTriangle (9 / 10))
      aharaMirrorNonStableConfig :=
  aharaMirrorNonStableConfig_unstable (by norm_num)

/-! ### 5. Concrete Intended-Domain Joint Non-Vacuity Verification -/

/-- On the concrete nondegenerate equilateral triangle `aharaTriangle` at `q = 9 / 10`, the
simultaneous nine-module Malfatti iteration `malfattiUpdate aharaTriangle (9 / 10)` simultaneously
admits local geometric convergence and local asymptotic stability at the canonical Malfatti
configuration `malfattiConfig aharaTriangle` together with two distinct non-Malfatti critical fixed
points `aharaNonStableConfig` and `aharaMirrorNonStableConfig` that are nonlinearly Lyapunov
unstable. -/
theorem aharaTriangle_coexistence_stable_and_unstable_fixedPts :
    HasLocalGeometricConvergence (malfattiUpdate aharaTriangle (9 / 10))
      (malfattiConfig aharaTriangle) ∧
    IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate aharaTriangle (9 / 10))
      (malfattiConfig aharaTriangle) ∧
    Function.IsFixedPt (malfattiUpdate aharaTriangle (9 / 10)) aharaNonStableConfig ∧
    ¬ IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate aharaTriangle (9 / 10))
      aharaNonStableConfig ∧
    Function.IsFixedPt (malfattiUpdate aharaTriangle (9 / 10)) aharaMirrorNonStableConfig ∧
    ¬ IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate aharaTriangle (9 / 10))
      aharaMirrorNonStableConfig ∧
    aharaNonStableConfig ≠ malfattiConfig aharaTriangle ∧
    aharaMirrorNonStableConfig ≠ malfattiConfig aharaTriangle ∧
    aharaNonStableConfig ≠ aharaMirrorNonStableConfig :=
  ⟨malfatti_hasLocalGeometricConvergence_nine_tenths aharaTriangle,
   malfatti_isLocallyAsymptoticallyStable_nine_tenths aharaTriangle,
   isFixedPt_malfattiUpdate_aharaNonStableConfig (9 / 10),
   aharaNonStableConfig_unstable_nine_tenths,
   isFixedPt_malfattiUpdate_aharaMirrorNonStableConfig (9 / 10),
   aharaMirrorNonStableConfig_unstable_nine_tenths,
   aharaNonStableConfig_ne_malfattiConfig,
   aharaMirrorNonStableConfig_ne_malfattiConfig,
   aharaNonStableConfig_ne_mirror⟩

end Papers.arxiv_2608_25169

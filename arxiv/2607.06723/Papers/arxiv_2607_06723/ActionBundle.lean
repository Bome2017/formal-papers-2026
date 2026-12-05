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

public import Papers.arxiv_2607_06723.ActionFrame
public import Papers.arxiv_2607_06723.BlockFiberCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# SPD Action Bundle, Global Real-Analytic Chart, and Fiber Convexity

This module formalizes the global SPD action bundle trivialization $\Psi_A : \mathcal{B}_A \times
\mathscr{P}_n \to \mathscr{P}_d$ (Theorem 5 and Appendix B of `arXiv:2607.06723`), the global
base diffeomorphism $\mathcal{B}_A \simeq \mathrm{SPD}^m \times \mathbb{R}^{n \times m}$,
real-analyticity (`ContDiff ℝ ω`) of both the forward bundle chart and its global inverse,
geodesic convexity and isometric fiber parametrization of $\mathcal{P}_A(B)$, and the exact
half-squared-distance congruence reducing fiber optimization to `blockFiberObj` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_06723.coordM`, `Papers.arxiv_2607_06723.coordN`,
  `Papers.arxiv_2607_06723.coordT`, `Papers.arxiv_2607_06723.coordL`,
  `Papers.arxiv_2607_06723.coordRho`, `Papers.arxiv_2607_06723.coordR₀`: action-bundle
  coordinates $(M, N, T, L, \rho, R_0)$ relative to an orthonormal `ActionFrame`.
* `Papers.arxiv_2607_06723.actionBaseSymEquiv`,
  `Papers.arxiv_2607_06723.actionBaseEquiv`: global continuous linear isomorphism of ambient
  symmetric targets and base bijection $\mathcal{B}_A \simeq \mathrm{SPD}^m \times
  \mathbb{R}^{n \times m}$.
* `Papers.arxiv_2607_06723.actionBundleMap`, `Papers.arxiv_2607_06723.actionBundleInv`,
  `Papers.arxiv_2607_06723.actionBundleEquiv`,
  `Papers.arxiv_2607_06723.contDiffOn_actionBundleChartForward`,
  `Papers.arxiv_2607_06723.contDiff_actionBundleChartInv`: global SPD action bundle
  trivialization, explicit Schur-complement inverse, and global real-analyticity in exponential
  coordinates.
* `Papers.arxiv_2607_06723.actionFiber_isGeodesicallyConvex`,
  `Papers.arxiv_2607_06723.isometry_actionBundleMap`,
  `Papers.arxiv_2607_06723.actionBundle_half_dist_sq_eq_blockFiberObj`: fiber completeness,
  geodesic convexity, isometric parametrization, and reduction of
  $\frac{1}{2} d_{\mathrm{AI}}(I_d, \Psi_A(B, S))^2$ to `blockFiberObj`.
* `Papers.arxiv_2607_06723.actionFiberTangent`,
  `Papers.arxiv_2607_06723.posDefGeodesic_mem_actionFiber_of_actionFiberTangent`,
  `Papers.arxiv_2607_06723.actionFiberTangent_curvatureTensor`,
  `Papers.arxiv_2607_06723.actionFiber_sectionalCurvature_bounds`,
  `Papers.arxiv_2607_06723.witness_actionFiber_neg_half_fin_three`: action-fiber total geodesy,
  curvature invariance, sectional curvature bounds, and sharp $-1/2$ witness.

## Source correspondence

* `sections/06_spd_action_bundle.tex`:
  –.
* `appendix/b_action_bundle.tex`:
  –.
* `appendix/f_solver_recovery_proofs.tex`:
   (, action fibers).
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open NormedSpace (exp)
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2607_06723

/-! ### Private matrix, block, and L2-operator `ContDiff` helpers -/

section Helpers

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

private lemma isHermitian_of_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]

private lemma isHermitian_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma Q_mul_conj_Qt {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (F : ActionFrame (n := n) A) (Y : Matrix (Fin d) (Fin d) ℝ) :
    F.Q * (F.Qᵀ * Y * F.Q) * F.Qᵀ = Y := by
  simp only [Matrix.mul_assoc]
  rw [F.Q_mul_transpose_Q, Matrix.mul_one, ← Matrix.mul_assoc F.Q F.Qᵀ,
    F.Q_mul_transpose_Q, Matrix.one_mul]

private lemma Qt_mul_conj_Q {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (F : ActionFrame (n := n) A) (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    F.Qᵀ * (F.Q * X * F.Qᵀ) * F.Q = X := by
  simp only [Matrix.mul_assoc]
  rw [F.transpose_Q_mul_Q, Matrix.mul_one, ← Matrix.mul_assoc F.Qᵀ F.Q,
    F.transpose_Q_mul_Q, Matrix.one_mul]

private lemma exp_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hUtU : Uᵀ * U = 1) (hUU : U * Uᵀ = 1) (M : Matrix ι ι ℝ) :
    U * exp M * Uᵀ = exp (U * M * Uᵀ) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := TauCeti.normedAlgebraRatOfReal
  exact (NormedSpace.exp_units_conj ⟨U, Uᵀ, hUU, hUtU⟩ M).symm

private lemma cfc_log_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hUtU : Uᵀ * U = 1) (hUU : U * Uᵀ = 1) {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    cfc Real.log (U * M * Uᵀ) = U * cfc Real.log M * Uᵀ := by
  have hh : (U * cfc Real.log M * Uᵀ).IsHermitian := by
    refine isHermitian_of_transpose_eq ?_
    simp [transpose_mul, isHermitian_transpose_eq (isHermitian_cfc_log M), Matrix.mul_assoc]
  conv_lhs => rw [← hM.exp_cfc_log, exp_conj_orthogonal hUtU hUU]
  exact hh.cfc_log_exp

private lemma posDef_congr_geodesic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsUnit A) (P Q : PosDefMatrix ι) (t : ℝ) :
    PosDefMatrix.congr A hA (PosDefMatrix.geodesic P Q t) =
      PosDefMatrix.geodesic (PosDefMatrix.congr A hA P) (PosDefMatrix.congr A hA Q) t := by
  let P' := PosDefMatrix.congr A hA P
  let Q' := PosDefMatrix.congr A hA Q
  let Ph : Matrix ι ι ℝ := P.sqrt
  let Pnh : Matrix ι ι ℝ := P.invSqrt
  let P'h : Matrix ι ι ℝ := P'.sqrt
  let P'nh : Matrix ι ι ℝ := P'.invSqrt
  let M : Matrix ι ι ℝ := Pnh * (Q : Matrix ι ι ℝ) * Pnh
  let M' : Matrix ι ι ℝ := P'nh * (Q' : Matrix ι ι ℝ) * P'nh
  let U : Matrix ι ι ℝ := Ph * A * P'nh
  have hPh_t : Phᵀ = Ph := isHermitian_transpose_eq P.sqrt.prop.1
  have hPnh_t : Pnhᵀ = Pnh := isHermitian_transpose_eq P.invSqrt.prop.1
  have hP'nh_t : P'nhᵀ = P'nh := isHermitian_transpose_eq P'.invSqrt.prop.1
  have hUt : Uᵀ = P'nh * Aᵀ * Ph := by
    simp only [U, transpose_mul, hPh_t, hP'nh_t, Matrix.mul_assoc]
  have hUtU : Uᵀ * U = 1 := by
    rw [hUt]
    calc P'nh * Aᵀ * Ph * (Ph * A * P'nh)
        = P'nh * (Aᵀ * (Ph * Ph) * A) * P'nh := by simp only [Matrix.mul_assoc]
      _ = P'nh * (P' : Matrix ι ι ℝ) * P'nh := by
          rw [show Ph * Ph = (P : Matrix ι ι ℝ) from P.sqrt_mul_sqrt]; rfl
      _ = 1 := by
          have h := congrArg PosDefMatrix.val P'.congr_invSqrt_self
          rwa [PosDefMatrix.coe_congr, PosDefMatrix.coe_one, hP'nh_t] at h
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hAtPh : Aᵀ * Ph = P'h * Uᵀ := by
    calc Aᵀ * Ph = 1 * (Aᵀ * Ph) := (Matrix.one_mul _).symm
      _ = (P'h * P'nh) * (Aᵀ * Ph) := by rw [P'.sqrt_mul_invSqrt]
      _ = P'h * Uᵀ := by rw [hUt]; simp only [Matrix.mul_assoc]
  have hPhA : Ph * A = U * P'h := by
    calc Ph * A = (Ph * A) * 1 := (Matrix.mul_one _).symm
      _ = (Ph * A) * (P'nh * P'h) := by rw [P'.invSqrt_mul_sqrt]
      _ = U * P'h := by dsimp only [U]; simp only [Matrix.mul_assoc]
  have hM_conj : Uᵀ * M * U = M' := by
    calc Uᵀ * M * U
        = P'nh * (Aᵀ * (Ph * Pnh) * (Q : Matrix ι ι ℝ) * (Pnh * Ph) * A) * P'nh := by
          rw [hUt]; dsimp only [M, U]; simp only [Matrix.mul_assoc]
      _ = P'nh * (Aᵀ * (Q : Matrix ι ι ℝ) * A) * P'nh := by
          rw [P.sqrt_mul_invSqrt, Matrix.mul_one, P.invSqrt_mul_sqrt, Matrix.mul_one]
      _ = M' := by dsimp only [M', Q']; rw [PosDefMatrix.coe_congr]
  have hM_pos : M.PosDef := by
    have hnh := P.invSqrt.prop
    simpa only [M, Pnh, ← conjTranspose_eq_transpose_of_trivial, hnh.1.eq] using
      Q.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hnh.isUnit)
  ext : 1
  rw [PosDefMatrix.coe_congr, PosDefMatrix.coe_geodesic, PosDefMatrix.coe_geodesic,
    ← PosDefMatrix.coe_sqrt P, ← PosDefMatrix.coe_invSqrt P,
    ← PosDefMatrix.coe_sqrt P', ← PosDefMatrix.coe_invSqrt P']
  change Aᵀ * (Ph * exp (t • cfc Real.log M) * Ph) * A =
    P'h * exp (t • cfc Real.log M') * P'h
  calc Aᵀ * (Ph * exp (t • cfc Real.log M) * Ph) * A
      = (Aᵀ * Ph) * exp (t • cfc Real.log M) * (Ph * A) := by simp only [Matrix.mul_assoc]
    _ = (P'h * Uᵀ) * exp (t • cfc Real.log M) * (U * P'h) := by rw [hAtPh, hPhA]
    _ = P'h * (Uᵀ * exp (t • cfc Real.log M) * U) * P'h := by simp only [Matrix.mul_assoc]
    _ = P'h * exp (t • cfc Real.log M') * P'h := by
        have hexp : Uᵀ * exp (t • cfc Real.log M) * U =
            exp (Uᵀ * (t • cfc Real.log M) * U) := by
          simpa only [transpose_transpose] using
            exp_conj_orthogonal (U := Uᵀ) (by simpa [transpose_transpose] using hUU)
              (by simpa [transpose_transpose] using hUtU) (t • cfc Real.log M)
        have hlog : cfc Real.log M' = Uᵀ * cfc Real.log M * U := by
          rw [← hM_conj]
          simpa only [transpose_transpose] using
            cfc_log_conj_orthogonal (U := Uᵀ) (by simpa [transpose_transpose] using hUU)
              (by simpa [transpose_transpose] using hUtU) hM_pos
        rw [hexp, Matrix.mul_smul, Matrix.smul_mul, hlog]

private lemma contDiff_matEntry {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (i : r) (j : c) :
    ContDiff ℝ ω (fun M : Matrix r c ℝ ↦ M i j) :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun M : Matrix r c ℝ ↦ M i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix r c ℝ →ₗ[ℝ] ℝ)).contDiff

private lemma contDiff_matrixMul {r c p : Type*} [Fintype r] [Fintype c] [Fintype p]
    [DecidableEq c] [DecidableEq p] :
    ContDiff ℝ ω (fun q : Matrix r c ℝ × Matrix c p ℝ ↦ q.1 * q.2) :=
  IsBoundedBilinearMap.contDiff
    { add_left := fun _ _ _ ↦ Matrix.add_mul _ _ _
      smul_left := fun _ _ _ ↦ Matrix.smul_mul _ _ _
      add_right := fun _ _ _ ↦ Matrix.mul_add _ _ _
      smul_right := fun _ _ _ ↦ Matrix.mul_smul _ _ _
      bound := ⟨1, zero_lt_one, fun A B ↦ by simpa using Matrix.l2_opNorm_mul A B⟩ }

private lemma contDiff_det_l2Op {k : Type*} [Fintype k] [DecidableEq k] :
    ContDiff ℝ ω (Matrix.det : Matrix k k ℝ → ℝ) := by
  have h_eq : (Matrix.det : Matrix k k ℝ → ℝ) =
      fun A ↦ ∑ σ : Equiv.Perm k, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : k, A (σ i) i := by
    ext A
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h_eq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact contDiff_matEntry (σ i) i

private lemma contDiffOn_inv_isUnit_l2Op {k : Type*} [Fintype k] [DecidableEq k] :
    ContDiffOn ℝ ω (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) {A | IsUnit A} := by
  have : CompleteSpace (Matrix k k ℝ) := FiniteDimensional.completeSpace ℝ _
  intro A hA
  have hAt : ContDiffAt ℝ ω Ring.inverse A :=
    contDiffAt_ringInverse (n := ω) (𝕜 := ℝ) hA.unit
  exact (hAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun M ↦
    Matrix.nonsing_inv_eq_ringInverse (A := M))).contDiffWithinAt

private lemma contDiff_submodule_mk {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (p : Submodule ℝ M) {f : E → p} {g : E → M}
    (hg : ContDiff ℝ ω g) (hfg : ∀ x, (f x : M) = g x) :
    ContDiff ℝ ω f := by
  obtain ⟨q, hpq⟩ := p.exists_isCompl
  let π : M →L[ℝ] p := (p.projectionOnto q hpq).toContinuousLinearMap
  have h_eq : f = π ∘ g := by
    ext1 x
    change f x = p.projectionOnto q hpq (g x)
    rw [← hfg x, Submodule.projectionOnto_apply_left hpq (f x)]
  rw [h_eq]
  exact π.contDiff.comp hg

private lemma contDiffOn_submodule_mk {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (p : Submodule ℝ M) {f : E → p} {g : E → M} {s : Set E}
    (hg : ContDiffOn ℝ ω g s) (hfg : ∀ x ∈ s, (f x : M) = g x) :
    ContDiffOn ℝ ω f s := by
  obtain ⟨q, hpq⟩ := p.exists_isCompl
  let π : M →L[ℝ] p := (p.projectionOnto q hpq).toContinuousLinearMap
  refine (π.contDiff.comp_contDiffOn hg).congr fun x hx ↦ ?_
  change f x = p.projectionOnto q hpq (g x)
  rw [← hfg x hx, Submodule.projectionOnto_apply_left hpq (f x)]

end Helpers

/-! ### 1. Action-bundle coordinates `(M, N, T, L, rho, R0)` -/

section Coordinates

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- The visible block coordinate $M(B) = C^{-\top} (A^\top B) C^{-1} \in \mathrm{SPD}^m$. -/
def coordM (F : ActionFrame (n := n) A) (B : ActionBase A) : PosDefMatrix (Fin m) :=
  PosDefMatrix.congr F.C⁻¹ F.isUnit_C_inv
    ⟨Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ), B.posDef⟩

/-- Definitional equality for `coordM`. -/
theorem coordM_def (F : ActionFrame (n := n) A) (B : ActionBase A) :
    coordM F B = PosDefMatrix.congr F.C⁻¹ F.isUnit_C_inv
      ⟨Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ), B.posDef⟩ := by
  rfl

/-- Matrix formula for `coordM F B` in terms of $A^\top B$. -/
theorem coe_coordM (F : ActionFrame (n := n) A) (B : ActionBase A) :
    (coordM F B : Matrix (Fin m) (Fin m) ℝ) =
      F.C⁻¹ᵀ * (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)) * F.C⁻¹ := by
  rfl

/-- Matrix formula for `coordM F B` in terms of the orthonormal column frame $U = A C^{-1}$. -/
theorem coe_coordM_eq_U (F : ActionFrame (n := n) A) (B : ActionBase A) :
    (coordM F B : Matrix (Fin m) (Fin m) ℝ) =
      F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹ := by
  rw [coe_coordM, ← Matrix.mul_assoc, ← transpose_mul, F.A_mul_C_inv]

/-- The mixed off-diagonal coordinate $N(B) = V^\top B C^{-1} \in \mathbb{R}^{n \times m}$. -/
def coordN (F : ActionFrame (n := n) A) (B : ActionBase A) : Matrix (Fin n) (Fin m) ℝ :=
  F.Vᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹

/-- Definitional equality for `coordN`. -/
theorem coordN_def (F : ActionFrame (n := n) A) (B : ActionBase A) :
    coordN F B = F.Vᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹ := by
  rfl

/-- The shear block $T(B) = N(B) M(B)^{-1} \in \mathbb{R}^{n \times m}$. -/
def coordT (F : ActionFrame (n := n) A) (B : ActionBase A) : Matrix (Fin n) (Fin m) ℝ :=
  coordN F B * ((coordM F B : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ)⁻¹

/-- Definitional equality for `coordT`. -/
theorem coordT_def (F : ActionFrame (n := n) A) (B : ActionBase A) :
    coordT F B = coordN F B *
      ((coordM F B : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
  rfl

/-- The lower unitriangular block shear $L(B) = \mathrm{blockLowerShear}(T(B))$. -/
def coordL (F : ActionFrame (n := n) A) (B : ActionBase A) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.blockLowerShear (coordT F B)

/-- Definitional equality for `coordL`. -/
theorem coordL_def (F : ActionFrame (n := n) A) (B : ActionBase A) :
    coordL F B = Matrix.blockLowerShear (coordT F B) := by
  rfl

/-- Invertibility of the block shear `coordL F B`. -/
theorem isUnit_coordL (F : ActionFrame (n := n) A) (B : ActionBase A) :
    IsUnit (coordL F B) :=
  (Matrix.blockLowerShearUnit (coordT F B)).isUnit

/-- Explicit inverse `(coordL F B)⁻¹ = Matrix.blockLowerShear (-coordT F B)`. -/
theorem coordL_inv_eq (F : ActionFrame (n := n) A) (B : ActionBase A) :
    (coordL F B)⁻¹ = Matrix.blockLowerShear (-coordT F B) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [coordL_def, ← Matrix.blockLowerShear_add, add_neg_cancel, Matrix.blockLowerShear_zero]

/-- Unit determinant `(coordL F B).det = 1`. -/
theorem det_coordL (F : ActionFrame (n := n) A) (B : ActionBase A) :
    (coordL F B).det = 1 :=
  Matrix.det_blockLowerShear (coordT F B)

/-- The determinant-compensation scalar $\rho(B) = (\det M(B))^{-1/n} > 0$. -/
def coordRho (F : ActionFrame (n := n) A) (B : ActionBase A) : ℝ :=
  ((coordM F B : Matrix (Fin m) (Fin m) ℝ).det) ^ (-(1 / (n : ℝ)))

/-- Definitional equality for `coordRho`. -/
theorem coordRho_def (F : ActionFrame (n := n) A) (B : ActionBase A) :
    coordRho F B = ((coordM F B : Matrix (Fin m) (Fin m) ℝ).det) ^ (-(1 / (n : ℝ))) := by
  rfl

/-- Positivity $\rho(B) > 0$. -/
theorem coordRho_pos (F : ActionFrame (n := n) A) (B : ActionBase A) :
    0 < coordRho F B :=
  Real.rpow_pos_of_pos (coordM F B).prop.det_pos _

/-- Determinant-compensation identity $\rho(B)^n \det M(B) = 1$. -/
theorem coordRho_pow_n_mul_det (F : ActionFrame (n := n) A) (B : ActionBase A) :
    coordRho F B ^ n * (coordM F B : Matrix (Fin m) (Fin m) ℝ).det = 1 := by
  have hdet : 0 < (coordM F B : Matrix (Fin m) (Fin m) ℝ).det := (coordM F B).prop.det_pos
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr F.hn_pos.ne'
  rw [coordRho_def, ← Real.rpow_natCast, ← Real.rpow_mul hdet.le,
    show -(1 / (n : ℝ)) * (n : ℝ) = -1 by field_simp [hn], Real.rpow_neg_one,
    inv_mul_cancel₀ hdet.ne']

/-- Reciprocal formula $\rho(B)^{-1} = (\det M(B))^{1/n}$. -/
theorem inv_coordRho_eq (F : ActionFrame (n := n) A) (B : ActionBase A) :
    (coordRho F B)⁻¹ = ((coordM F B : Matrix (Fin m) (Fin m) ℝ).det) ^ (1 / (n : ℝ)) := by
  have hdet : 0 ≤ (coordM F B : Matrix (Fin m) (Fin m) ℝ).det := (coordM F B).prop.det_pos.le
  rw [coordRho_def, ← Real.rpow_neg hdet, neg_neg]

/-- Invertibility of the transpose `(coordL F B)ᵀ`. -/
theorem isUnit_transpose_coordL (F : ActionFrame (n := n) A) (B : ActionBase A) :
    IsUnit (coordL F B)ᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose, det_coordL]
    exact isUnit_one

/-- Invertibility of the transpose of the inverse block shear `(coordL F B)⁻¹ᵀ`. -/
theorem isUnit_transpose_inv_coordL (F : ActionFrame (n := n) A) (B : ActionBase A) :
    IsUnit (Matrix.blockLowerShear (-coordT F B))ᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose, Matrix.det_blockLowerShear]
    exact isUnit_one

/-- The reference SPD matrix $R_0(B) = L(B)^{-1} L(B)^{-\top} \in \mathrm{SPD}^{m+n}$. -/
def coordR₀ (F : ActionFrame (n := n) A) (B : ActionBase A) : PosDefMatrix (Fin m ⊕ Fin n) :=
  PosDefMatrix.congr (Matrix.blockLowerShear (-coordT F B))ᵀ
    (isUnit_transpose_inv_coordL F B) 1

/-- Definitional equality for `coordR₀`. -/
theorem coordR₀_def (F : ActionFrame (n := n) A) (B : ActionBase A) :
    coordR₀ F B = PosDefMatrix.congr (Matrix.blockLowerShear (-coordT F B))ᵀ
      (isUnit_transpose_inv_coordL F B) 1 := by
  rfl

/-- Explicit congruence factorization `coordR₀ F B = L(B)⁻¹ L(B)⁻¹ᵀ`. -/
theorem coe_coordR₀ (F : ActionFrame (n := n) A) (B : ActionBase A) :
    (coordR₀ F B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) =
      Matrix.blockLowerShear (-coordT F B) * (Matrix.blockLowerShear (-coordT F B))ᵀ := by
  rw [coordR₀_def, PosDefMatrix.coe_congr, transpose_transpose, PosDefMatrix.coe_one,
    Matrix.mul_one]

end Coordinates

/-! ### 2. Global base diffeomorphism `B_A ≃ SPD^m × R^{n × m}` -/

section BaseDiffeomorphism

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

private lemma coord_sym_mem (F : ActionFrame (n := n) A) (B : ActionSymSubspace A) :
    F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹ ∈ symSubspace m := by
  rw [mem_symSubspace]
  refine isHermitian_of_transpose_eq ?_
  have hUC : F.C⁻¹ᵀ * Aᵀ = F.Uᵀ := by rw [← transpose_mul, F.A_mul_C_inv]
  have hBsym : (B : Matrix (Fin d) (Fin m) ℝ)ᵀ * A = Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
    simpa [transpose_mul, transpose_transpose] using mem_actionSymSubspace_iff.mp B.2
  calc (F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹)ᵀ
      = F.C⁻¹ᵀ * ((B : Matrix (Fin d) (Fin m) ℝ)ᵀ * F.U) := by
        rw [transpose_mul, transpose_mul, transpose_transpose]
    _ = F.C⁻¹ᵀ * ((B : Matrix (Fin d) (Fin m) ℝ)ᵀ * A * F.C⁻¹) := by
        rw [← F.A_mul_C_inv, Matrix.mul_assoc]
    _ = F.C⁻¹ᵀ * (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹) := by rw [hBsym]
    _ = F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹ := by
        simp only [← hUC, Matrix.mul_assoc]

private lemma inv_coord_sym_mem (F : ActionFrame (n := n) A) (M : symSubspace m)
    (N : Matrix (Fin n) (Fin m) ℝ) :
    (F.U * (M : Matrix (Fin m) (Fin m) ℝ) + F.V * N) * F.C ∈ ActionSymSubspace A := by
  rw [mem_actionSymSubspace_iff]
  have hAt : Aᵀ * ((F.U * (M : Matrix (Fin m) (Fin m) ℝ) + F.V * N) * F.C) =
      F.Cᵀ * (M : Matrix (Fin m) (Fin m) ℝ) * F.C := by
    rw [show Aᵀ = (F.U * F.C)ᵀ from congrArg Matrix.transpose F.fac_A.symm,
      transpose_mul, Matrix.mul_assoc F.Cᵀ, ← Matrix.mul_assoc F.Uᵀ,
      Matrix.mul_add, ← Matrix.mul_assoc F.Uᵀ F.U, F.orth_U, Matrix.one_mul,
      ← Matrix.mul_assoc F.Uᵀ F.V, F.orth_UV, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
  rw [hAt, transpose_mul, transpose_mul, transpose_transpose,
    isHermitian_transpose_eq (mem_symSubspace.mp M.prop), Matrix.mul_assoc]

private def actionBaseSymLinearEquiv (F : ActionFrame (n := n) A) :
    ActionSymSubspace A ≃ₗ[ℝ] (symSubspace m × Matrix (Fin n) (Fin m) ℝ) where
  toFun B :=
    (⟨F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹, coord_sym_mem F B⟩,
     F.Vᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹)
  invFun p :=
    ⟨(F.U * (p.1 : Matrix (Fin m) (Fin m) ℝ) + F.V * p.2) * F.C,
      inv_coord_sym_mem F p.1 p.2⟩
  map_add' _ _ := by
    ext <;> simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by
    ext <;> simp [Matrix.mul_smul, Matrix.smul_mul]
  left_inv B := by
    ext1
    change (F.U * (F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹) +
        F.V * (F.Vᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹)) * F.C = B.1
    calc (F.U * (F.Uᵀ * B.1 * F.C⁻¹) + F.V * (F.Vᵀ * B.1 * F.C⁻¹)) * F.C
        = ((F.U * F.Uᵀ + F.V * F.Vᵀ) * B.1) * (F.C⁻¹ * F.C) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = B.1 := by rw [F.proj_sum, F.C_inv_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv p := by
    rcases p with ⟨M, N⟩
    ext1
    · ext1
      change F.Uᵀ * ((F.U * (M : Matrix (Fin m) (Fin m) ℝ) + F.V * N) * F.C) * F.C⁻¹ = M.1
      rw [Matrix.mul_assoc F.Uᵀ, Matrix.mul_assoc _ F.C, F.mul_C_inv, Matrix.mul_one,
        Matrix.mul_add, ← Matrix.mul_assoc F.Uᵀ F.U, F.orth_U, Matrix.one_mul,
        ← Matrix.mul_assoc F.Uᵀ F.V, F.orth_UV, Matrix.zero_mul, add_zero]
    · change F.Vᵀ * ((F.U * (M : Matrix (Fin m) (Fin m) ℝ) + F.V * N) * F.C) * F.C⁻¹ = N
      rw [Matrix.mul_assoc F.Vᵀ, Matrix.mul_assoc _ F.C, F.mul_C_inv, Matrix.mul_one,
        Matrix.mul_add, ← Matrix.mul_assoc F.Vᵀ F.U, F.orth_VU, Matrix.zero_mul, zero_add,
        ← Matrix.mul_assoc F.Vᵀ F.V, F.orth_V, Matrix.one_mul]

/-- Global continuous linear isomorphism between `ActionSymSubspace A` and
`symSubspace m × Matrix (Fin n) (Fin m) ℝ`. -/
def actionBaseSymEquiv (F : ActionFrame (n := n) A) :
    ActionSymSubspace A ≃L[ℝ] (symSubspace m × Matrix (Fin n) (Fin m) ℝ) :=
  (actionBaseSymLinearEquiv F).toContinuousLinearEquiv

@[simp]
theorem actionBaseSymEquiv_apply (F : ActionFrame (n := n) A) (B : ActionSymSubspace A) :
    actionBaseSymEquiv F B =
      (⟨F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹, by
          rw [mem_symSubspace]
          refine isHermitian_of_transpose_eq ?_
          have hUC : F.C⁻¹ᵀ * Aᵀ = F.Uᵀ := by rw [← transpose_mul, F.A_mul_C_inv]
          have hBsym : (B : Matrix (Fin d) (Fin m) ℝ)ᵀ * A =
              Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
            simpa [transpose_mul, transpose_transpose] using mem_actionSymSubspace_iff.mp B.2
          calc (F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹)ᵀ
              = F.C⁻¹ᵀ * ((B : Matrix (Fin d) (Fin m) ℝ)ᵀ * F.U) := by
                rw [transpose_mul, transpose_mul, transpose_transpose]
            _ = F.C⁻¹ᵀ * ((B : Matrix (Fin d) (Fin m) ℝ)ᵀ * A * F.C⁻¹) := by
                rw [← F.A_mul_C_inv, Matrix.mul_assoc]
            _ = F.C⁻¹ᵀ * (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹) := by rw [hBsym]
            _ = F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹ := by
                simp only [← hUC, Matrix.mul_assoc]⟩,
       F.Vᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹) := by
  rfl

@[simp]
theorem actionBaseSymEquiv_symm_apply (F : ActionFrame (n := n) A)
    (p : symSubspace m × Matrix (Fin n) (Fin m) ℝ) :
    (actionBaseSymEquiv F).symm p =
      ⟨(F.U * (p.1 : Matrix (Fin m) (Fin m) ℝ) + F.V * p.2) * F.C, by
        rw [mem_actionSymSubspace_iff]
        have hAt : Aᵀ * ((F.U * (p.1 : Matrix (Fin m) (Fin m) ℝ) + F.V * p.2) * F.C) =
            F.Cᵀ * (p.1 : Matrix (Fin m) (Fin m) ℝ) * F.C := by
          rw [show Aᵀ = (F.U * F.C)ᵀ from congrArg Matrix.transpose F.fac_A.symm,
            transpose_mul, Matrix.mul_assoc F.Cᵀ, ← Matrix.mul_assoc F.Uᵀ,
            Matrix.mul_add, ← Matrix.mul_assoc F.Uᵀ F.U, F.orth_U, Matrix.one_mul,
            ← Matrix.mul_assoc F.Uᵀ F.V, F.orth_UV, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
        rw [hAt, transpose_mul, transpose_mul, transpose_transpose,
          isHermitian_transpose_eq (mem_symSubspace.mp p.1.prop), Matrix.mul_assoc]⟩ := by
  rfl

/-- Positivity of $U^\top B C^{-1}$ is equivalent to $A^\top B \in \mathrm{SPD}^m$. -/
theorem actionBaseSymEquiv_fst_posDef_iff (F : ActionFrame (n := n) A) (B : ActionSymSubspace A) :
    ((actionBaseSymEquiv F B).1 : Matrix (Fin m) (Fin m) ℝ).PosDef ↔
      (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := by
  have hUC : F.C⁻¹ᵀ * Aᵀ = F.Uᵀ := by rw [← transpose_mul, F.A_mul_C_inv]
  have hM_eq : ((actionBaseSymEquiv F B).1 : Matrix (Fin m) (Fin m) ℝ) =
      F.C⁻¹ᵀ * (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)) * F.C⁻¹ := by
    rw [actionBaseSymEquiv_apply]
    dsimp only
    rw [← hUC]
    simp only [Matrix.mul_assoc]
  constructor
  · intro hM
    have h1 : (F.Cᵀ * ((actionBaseSymEquiv F B).1 : Matrix (Fin m) (Fin m) ℝ) * F.C).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hM.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit F.isUnit_C)
    have h_eq : F.Cᵀ * (F.C⁻¹ᵀ * (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)) * F.C⁻¹) * F.C =
        Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
      calc F.Cᵀ * (F.C⁻¹ᵀ * (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)) * F.C⁻¹) * F.C
          = (F.C⁻¹ * F.C)ᵀ * (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)) * (F.C⁻¹ * F.C) := by
            rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
            rw [F.C_inv_mul, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hM_eq, h_eq] at h1
  · intro hAB
    rw [hM_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hAB.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit F.isUnit_C_inv)

/-- The continuous linear isomorphism `actionBaseSymEquiv` restricts to a homeomorphism and
analytic diffeomorphism between the admissible base cone $\mathcal{B}_A$ and
$\mathrm{SPD}^m \times \mathbb{R}^{n \times m}$. -/
theorem actionBaseSymEquiv_preimage_posDef (F : ActionFrame (n := n) A) :
    actionBaseSymEquiv F ⁻¹'
        ({M : symSubspace m | (M : Matrix (Fin m) (Fin m) ℝ).PosDef} ×ˢ Set.univ) =
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  ext B
  simpa [Set.mem_prod] using actionBaseSymEquiv_fst_posDef_iff F B

/-- Global bijection `ActionBase A ≃ PosDefMatrix (Fin m) × Matrix (Fin n) (Fin m) ℝ`
given by $B \mapsto (M(B), N(B))$. -/
def actionBaseEquiv (F : ActionFrame (n := n) A) :
    ActionBase A ≃ PosDefMatrix (Fin m) × Matrix (Fin n) (Fin m) ℝ where
  toFun B := (coordM F B, coordN F B)
  invFun p :=
    ⟨(F.U * (p.1 : Matrix (Fin m) (Fin m) ℝ) + F.V * p.2) * F.C, by
      have hAt : Aᵀ * ((F.U * (p.1 : Matrix (Fin m) (Fin m) ℝ) + F.V * p.2) * F.C) =
          F.Cᵀ * (p.1 : Matrix (Fin m) (Fin m) ℝ) * F.C := by
        rw [show Aᵀ = (F.U * F.C)ᵀ from congrArg Matrix.transpose F.fac_A.symm,
          transpose_mul, Matrix.mul_assoc F.Cᵀ, ← Matrix.mul_assoc F.Uᵀ,
          Matrix.mul_add, ← Matrix.mul_assoc F.Uᵀ F.U, F.orth_U, Matrix.one_mul,
          ← Matrix.mul_assoc F.Uᵀ F.V, F.orth_UV, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
      rw [hAt]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        p.1.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit F.isUnit_C)⟩
  left_inv B := by
    apply ActionBase.ext
    have h := congrArg Subtype.val
      ((actionBaseSymEquiv F).left_inv ⟨(B : Matrix (Fin d) (Fin m) ℝ), B.mem_actionSymSubspace⟩)
    simpa [coe_coordM_eq_U, coordN_def] using h
  right_inv p := by
    rcases p with ⟨M, N⟩
    refine Prod.ext (PosDefMatrix.ext ?_) ?_
    · change (coordM F _ : Matrix (Fin m) (Fin m) ℝ) = M.val
      rw [coe_coordM_eq_U]
      change F.Uᵀ * ((F.U * (M : Matrix (Fin m) (Fin m) ℝ) + F.V * N) * F.C) * F.C⁻¹ = M.val
      rw [Matrix.mul_assoc F.Uᵀ, Matrix.mul_assoc _ F.C, F.mul_C_inv, Matrix.mul_one,
        Matrix.mul_add, ← Matrix.mul_assoc F.Uᵀ F.U, F.orth_U, Matrix.one_mul,
        ← Matrix.mul_assoc F.Uᵀ F.V, F.orth_UV, Matrix.zero_mul, add_zero]
    · change coordN F _ = N
      rw [coordN_def]
      change F.Vᵀ * ((F.U * (M : Matrix (Fin m) (Fin m) ℝ) + F.V * N) * F.C) * F.C⁻¹ = N
      rw [Matrix.mul_assoc F.Vᵀ, Matrix.mul_assoc _ F.C, F.mul_C_inv, Matrix.mul_one,
        Matrix.mul_add, ← Matrix.mul_assoc F.Vᵀ F.U, F.orth_VU, Matrix.zero_mul, zero_add,
        ← Matrix.mul_assoc F.Vᵀ F.V, F.orth_V, Matrix.one_mul]

@[simp]
theorem actionBaseEquiv_apply (F : ActionFrame (n := n) A) (B : ActionBase A) :
    actionBaseEquiv F B = (coordM F B, coordN F B) := by
  rfl

@[simp]
theorem actionBaseEquiv_symm_apply (F : ActionFrame (n := n) A)
    (p : PosDefMatrix (Fin m) × Matrix (Fin n) (Fin m) ℝ) :
    ((actionBaseEquiv F).symm p : ActionBase A) =
      ⟨(F.U * (p.1 : Matrix (Fin m) (Fin m) ℝ) + F.V * p.2) * F.C,
        (by
          have hAt : Aᵀ * ((F.U * (p.1 : Matrix (Fin m) (Fin m) ℝ) + F.V * p.2) * F.C) =
              F.Cᵀ * (p.1 : Matrix (Fin m) (Fin m) ℝ) * F.C := by
            rw [show Aᵀ = (F.U * F.C)ᵀ from congrArg Matrix.transpose F.fac_A.symm,
              transpose_mul, Matrix.mul_assoc F.Cᵀ, ← Matrix.mul_assoc F.Uᵀ,
              Matrix.mul_add, ← Matrix.mul_assoc F.Uᵀ F.U, F.orth_U, Matrix.one_mul,
              ← Matrix.mul_assoc F.Uᵀ F.V, F.orth_UV, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
          rw [hAt]
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            p.1.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit F.isUnit_C))⟩ := by
  rfl

end BaseDiffeomorphism

/-! ### 3. Global SPD action bundle map, Schur-complement inverse, and analyticity -/

section ActionBundle

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

private lemma coordL_congr_blockDiag (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    coordL F B *
        (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S :
          Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
        (coordL F B)ᵀ =
      fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) (coordN F B)ᵀ (coordN F B)
        (coordN F B * (coordM F B : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (coordN F B)ᵀ +
          coordRho F B • (S : Matrix (Fin n) (Fin n) ℝ)) := by
  let M : Matrix (Fin m) (Fin m) ℝ := coordM F B
  let N : Matrix (Fin n) (Fin m) ℝ := coordN F B
  let T : Matrix (Fin n) (Fin m) ℝ := coordT F B
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (coordM F B).prop.isUnit
  have hMt : Mᵀ = M := isHermitian_transpose_eq (coordM F B).prop.1
  have hTM : T * M = N := by
    dsimp only [T, coordT]
    rw [Matrix.mul_assoc, nonsing_inv_mul M hM_unit, Matrix.mul_one]
  have hMTt : M * Tᵀ = Nᵀ := by
    dsimp only [T, coordT]
    rw [transpose_mul, transpose_nonsing_inv, hMt, ← Matrix.mul_assoc, mul_nonsing_inv M hM_unit,
      Matrix.one_mul]
  have hTMTt : T * M * Tᵀ = N * M⁻¹ * Nᵀ := by
    rw [hTM]
    dsimp only [T, coordT]
    rw [transpose_mul, transpose_nonsing_inv, hMt, Matrix.mul_assoc]
  rw [coordL_def, coe_blockDiagSPD, Matrix.blockLowerShear_def,
    show (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 T 1)ᵀ =
      Matrix.fromBlocks 1 Tᵀ 0 1 by simp [fromBlocks_transpose]]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [hTMTt, hTM, hMTt]

/-- The global SPD action bundle trivialization $\Psi_A : \mathcal{B}_A \times \mathscr{P}_n \to
\mathscr{P}_d$ defined by $\Psi_A(B, S) = Q (L(B) \mathrm{diag}(M(B), \rho(B)S)
L(B)^\top) Q^\top$. -/
def actionBundleMap (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    DetOneSPD d :=
  ⟨F.congrQ (PosDefMatrix.congr (coordL F B)ᵀ (isUnit_transpose_coordL F B)
      (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S)), by
    rw [F.coe_congrQ, PosDefMatrix.coe_congr, transpose_transpose, F.det_conj_Q,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_coordL, one_mul, mul_one,
      coe_blockDiagSPD, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin,
      S.det_eq_one, mul_one, mul_comm, coordRho_pow_n_mul_det]⟩

/-- Definitional equality for `actionBundleMap`. -/
theorem actionBundleMap_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    ((actionBundleMap F B S : DetOneSPD d) : Matrix (Fin d) (Fin d) ℝ) =
      F.Q * (coordL F B *
        (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S :
          Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) * (coordL F B)ᵀ) * F.Qᵀ := by
  dsimp only [actionBundleMap]
  rw [F.coe_congrQ, PosDefMatrix.coe_congr, transpose_transpose]

/-- Explicit matrix formula for `actionBundleMap F B S`. -/
theorem coe_actionBundleMap (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    ((actionBundleMap F B S : DetOneSPD d) : Matrix (Fin d) (Fin d) ℝ) =
      F.Q * (coordL F B *
        (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S :
          Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) * (coordL F B)ᵀ) * F.Qᵀ := by
  dsimp only [actionBundleMap]
  rw [F.coe_congrQ, PosDefMatrix.coe_congr, transpose_transpose]

/-- The action bundle map projects onto the visible base coordinate: $\pi_A(\Psi_A(B, S)) =
B$. -/
theorem actionMap_actionBundleMap (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    actionMap A (actionBundleMap F B S) = (B : Matrix (Fin d) (Fin m) ℝ) := by
  rw [actionMap_apply, coe_actionBundleMap, coordL_congr_blockDiag]
  let M : Matrix (Fin m) (Fin m) ℝ := coordM F B
  let N : Matrix (Fin n) (Fin m) ℝ := coordN F B
  have hQ_eq : F.Q = Matrix.fromCols F.U F.V := by
    ext i (j | k) <;> simp [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
  have hQtA_eq : F.Qᵀ * A = Matrix.fromRows F.C (0 : Matrix (Fin n) (Fin m) ℝ) := by
    ext (j | k) c
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, F.Q_apply_inl,
        Matrix.fromRows_apply_inl]
      simpa [Matrix.mul_apply] using congrFun (congrFun F.transpose_U_mul_A j) c
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, F.Q_apply_inr,
        Matrix.fromRows_apply_inr, Matrix.zero_apply]
      simpa [Matrix.mul_apply] using congrFun (congrFun F.transpose_V_mul_A k) c
  simp only [Matrix.mul_assoc]
  rw [hQtA_eq, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_zero,
    add_zero, hQ_eq, Matrix.fromCols_mul_fromRows]
  have hMC : M * F.C = F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
    dsimp only [M]
    rw [coe_coordM_eq_U, Matrix.mul_assoc, F.C_inv_mul, Matrix.mul_one]
  have hNC : N * F.C = F.Vᵀ * (B : Matrix (Fin d) (Fin m) ℝ) := by
    dsimp only [N, coordN]
    rw [Matrix.mul_assoc, F.C_inv_mul, Matrix.mul_one]
  rw [hMC, hNC, ← Matrix.mul_assoc F.U, ← Matrix.mul_assoc F.V, ← Matrix.add_mul, F.proj_sum,
    Matrix.one_mul]

private lemma inv_coordL_congr_Phat (F : ActionFrame (n := n) A) (P : DetOneSPD d) :
    let B : ActionBase A := ⟨actionMap A P, by
      rw [actionMap_apply, ← Matrix.mul_assoc]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        P.toPosDef.prop.conjTranspose_mul_mul_same F.mulVec_injective⟩
    let Phat : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
      F.Qᵀ * (P : Matrix (Fin d) (Fin d) ℝ) * F.Q
    let D := Phat.toBlocks₂₂
    let S := D - coordN F B * (coordM F B : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (coordN F B)ᵀ
    Matrix.blockLowerShear (-coordT F B) * Phat * (Matrix.blockLowerShear (-coordT F B))ᵀ =
        fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) 0 0 S ∧
      Phat = fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) (coordN F B)ᵀ
        (coordN F B) D := by
  intro B Phat D S
  have hM_eq : Phat.toBlocks₁₁ = (coordM F B : Matrix (Fin m) (Fin m) ℝ) := by
    rw [coe_coordM_eq_U]
    have hB : (B : Matrix (Fin d) (Fin m) ℝ) = (P : Matrix (Fin d) (Fin d) ℝ) * A :=
      actionMap_apply A P
    rw [hB, Matrix.mul_assoc F.Uᵀ, Matrix.mul_assoc _ A F.C⁻¹, F.A_mul_C_inv,
      ← Matrix.mul_assoc F.Uᵀ]
    ext i j
    simp [Phat, Matrix.toBlocks₁₁, Matrix.mul_apply]
  have hN_eq : Phat.toBlocks₂₁ = coordN F B := by
    rw [coordN_def]
    have hB : (B : Matrix (Fin d) (Fin m) ℝ) = (P : Matrix (Fin d) (Fin d) ℝ) * A :=
      actionMap_apply A P
    rw [hB, Matrix.mul_assoc F.Vᵀ, Matrix.mul_assoc _ A F.C⁻¹, F.A_mul_C_inv,
      ← Matrix.mul_assoc F.Vᵀ]
    ext i j
    simp [Phat, Matrix.toBlocks₂₁, Matrix.mul_apply]
  have hPhat_symm : Phatᵀ = Phat := by
    dsimp only [Phat]
    rw [transpose_mul, transpose_mul, transpose_transpose,
      isHermitian_transpose_eq P.toPosDef.prop.1, Matrix.mul_assoc]
  have hNt_eq : Phat.toBlocks₁₂ = (coordN F B)ᵀ := by
    rw [← hN_eq]
    ext i j
    simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using
      congrFun (congrFun hPhat_symm (Sum.inr j)) (Sum.inl i)
  have hPhat_fb : Phat = fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) (coordN F B)ᵀ
      (coordN F B) D := by
    conv_lhs => rw [← fromBlocks_toBlocks Phat, hM_eq, hNt_eq, hN_eq]
  have hM_unit : IsUnit (coordM F B : Matrix (Fin m) (Fin m) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (coordM F B).prop.isUnit
  have hMt : (coordM F B : Matrix (Fin m) (Fin m) ℝ)ᵀ =
      (coordM F B : Matrix (Fin m) (Fin m) ℝ) :=
    isHermitian_transpose_eq (coordM F B).prop.1
  have hTM : coordT F B * (coordM F B : Matrix (Fin m) (Fin m) ℝ) = coordN F B := by
    rw [coordT_def, Matrix.mul_assoc, nonsing_inv_mul _ hM_unit, Matrix.mul_one]
  have hMTt : (coordM F B : Matrix (Fin m) (Fin m) ℝ) * (coordT F B)ᵀ = (coordN F B)ᵀ := by
    rw [coordT_def, transpose_mul, transpose_nonsing_inv, hMt, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hM_unit, Matrix.one_mul]
  have hTNt : coordT F B * (coordN F B)ᵀ =
      coordN F B * (coordM F B : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (coordN F B)ᵀ :=
    rfl
  refine ⟨?_, hPhat_fb⟩
  conv_lhs => rw [hPhat_fb]
  rw [Matrix.blockLowerShear_def,
    show (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (-coordT F B) 1)ᵀ =
      Matrix.fromBlocks 1 (-(coordT F B)ᵀ) 0 1 by simp [fromBlocks_transpose],
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.neg_mul, Matrix.mul_neg]
  rw [hTM, hMTt, neg_add_cancel, neg_add_cancel, Matrix.zero_mul, hTNt]
  simp [S, sub_eq_add_neg, add_comm]

private lemma schur_inv_posDef_and_det (F : ActionFrame (n := n) A) (P : DetOneSPD d) :
    let B : ActionBase A := ⟨actionMap A P, by
      rw [actionMap_apply, ← Matrix.mul_assoc]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        P.toPosDef.prop.conjTranspose_mul_mul_same F.mulVec_injective⟩
    let Phat : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
      F.Qᵀ * (P : Matrix (Fin d) (Fin d) ℝ) * F.Q
    let S := Phat.toBlocks₂₂ -
      coordN F B * (coordM F B : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (coordN F B)ᵀ
    ((coordRho F B)⁻¹ • S).PosDef ∧ ((coordRho F B)⁻¹ • S).det = 1 := by
  intro B Phat S
  have hQ_inj : Function.Injective F.Q.mulVec := fun u v huv ↦ by
    have := congrArg F.Qᵀ.mulVec huv
    simpa [mulVec_mulVec, F.transpose_Q_mul_Q] using this
  have hPhat_pos : Phat.PosDef := by
    simpa only [Phat, conjTranspose_eq_transpose_of_trivial] using
      P.toPosDef.prop.conjTranspose_mul_mul_same hQ_inj
  have hL_inj : Function.Injective (Matrix.blockLowerShear (-coordT F B))ᵀ.mulVec :=
    mulVec_injective_of_isUnit (isUnit_transpose_inv_coordL F B)
  have hdiag_eq := (inv_coordL_congr_Phat F P).1
  have hdiag_pos : (fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) 0 0 S).PosDef := by
    rw [← hdiag_eq]
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hPhat_pos.conjTranspose_mul_mul_same hL_inj
  have hS_pos : S.PosDef := by
    have hsub : (fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) 0 0 S).submatrix
        Sum.inr Sum.inr = S := by
      ext; rfl
    exact hsub ▸ hdiag_pos.submatrix Sum.inr_injective
  have hS_scaled : ((coordRho F B)⁻¹ • S).PosDef :=
    hS_pos.smul (inv_pos.mpr (coordRho_pos F B))
  have hPhat_det : Phat.det = 1 := by
    have hP_eq : F.Q * Phat * F.Qᵀ = (P : Matrix (Fin d) (Fin d) ℝ) := Q_mul_conj_Qt F _
    rw [← F.det_conj_Q Phat, hP_eq, P.det_eq_one]
  have hMS_det : (coordM F B : Matrix (Fin m) (Fin m) ℝ).det * S.det = 1 := by
    have h1 := congrArg Matrix.det hdiag_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_blockLowerShear,
      one_mul, mul_one, hPhat_det, Matrix.det_fromBlocks_zero₂₁] at h1
    exact h1.symm
  have hrho_n_inv : (coordRho F B)⁻¹ ^ n = (coordM F B : Matrix (Fin m) (Fin m) ℝ).det := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (coordRho_pow_n_mul_det F B)
  refine ⟨hS_scaled, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, hrho_n_inv, hMS_det]

/-- Explicit inverse `actionBundleInv F : DetOneSPD d → ActionBase A × DetOneSPD n` sending
$P$ to $(P A, \rho(PA)^{-1} (\widehat{P}_{22} - N M^{-1} N^\top))$. -/
def actionBundleInv (F : ActionFrame (n := n) A) (P : DetOneSPD d) :
    ActionBase A × DetOneSPD n :=
  let B : ActionBase A := ⟨actionMap A P, by
    rw [actionMap_apply, ← Matrix.mul_assoc]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      P.toPosDef.prop.conjTranspose_mul_mul_same F.mulVec_injective⟩
  let Phat : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    F.Qᵀ * (P : Matrix (Fin d) (Fin d) ℝ) * F.Q
  let S := Phat.toBlocks₂₂ -
    coordN F B * (coordM F B : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (coordN F B)ᵀ
  (B, ⟨⟨(coordRho F B)⁻¹ • S, (schur_inv_posDef_and_det F P).1⟩,
    (schur_inv_posDef_and_det F P).2⟩)

/-- Definitional coordinate characterization for `actionBundleInv`. -/
theorem actionBundleInv_def (F : ActionFrame (n := n) A) (P : DetOneSPD d) :
    ((actionBundleInv F P).1 : Matrix (Fin d) (Fin m) ℝ) = actionMap A P ∧
      ((actionBundleInv F P).2 : Matrix (Fin n) (Fin n) ℝ) =
        (coordRho F (actionBundleInv F P).1)⁻¹ •
          ((F.Qᵀ * (P : Matrix (Fin d) (Fin d) ℝ) * F.Q).toBlocks₂₂ -
            coordN F (actionBundleInv F P).1 *
              (coordM F (actionBundleInv F P).1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
              (coordN F (actionBundleInv F P).1)ᵀ) :=
  ⟨rfl, rfl⟩

/-- The visible component of `actionBundleInv F P` is `actionMap A P`. -/
@[simp]
theorem actionBundleInv_fst (F : ActionFrame (n := n) A) (P : DetOneSPD d) :
    ((actionBundleInv F P).1 : Matrix (Fin d) (Fin m) ℝ) = actionMap A P := by
  rfl

/-- Global bijection `ActionBase A × DetOneSPD n ≃ DetOneSPD d` establishing the SPD action
bundle trivialization. -/
def actionBundleEquiv (F : ActionFrame (n := n) A) :
    ActionBase A × DetOneSPD n ≃ DetOneSPD d where
  toFun p := actionBundleMap F p.1 p.2
  invFun P := actionBundleInv F P
  left_inv p := by
    rcases p with ⟨B, S⟩
    have hB : (actionBundleInv F (actionBundleMap F B S)).1 = B :=
      ActionBase.ext (actionMap_actionBundleMap F B S)
    have hP_eq : ((actionBundleMap F B S : DetOneSPD d) : Matrix (Fin d) (Fin d) ℝ) =
        F.Q * (coordL F B *
          (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S :
            Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) *
          (coordL F B)ᵀ) * F.Qᵀ :=
      coe_actionBundleMap F B S
    have hPhat : F.Qᵀ * ((actionBundleMap F B S : DetOneSPD d) : Matrix (Fin d) (Fin d) ℝ) *
        F.Q =
        fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) (coordN F B)ᵀ (coordN F B)
          (coordN F B * (coordM F B : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (coordN F B)ᵀ +
            coordRho F B • (S : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [hP_eq, ← coordL_congr_blockDiag F B S]
      exact Qt_mul_conj_Q F _
    refine Prod.ext hB ?_
    apply DetOneSPD.ext; ext : 1
    rw [(actionBundleInv_def F _).2, hB, hPhat, toBlocks_fromBlocks₂₂, add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ (coordRho_pos F B).ne', one_smul]
  right_inv P := by
    apply DetOneSPD.ext; ext : 1
    let r := actionBundleInv F P
    let B := r.1
    let Phat := F.Qᵀ * (P : Matrix (Fin d) (Fin d) ℝ) * F.Q
    have hPhat : Phat = fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) (coordN F B)ᵀ
        (coordN F B) Phat.toBlocks₂₂ :=
      (inv_coordL_congr_Phat F P).2
    rw [coe_actionBundleMap, coordL_congr_blockDiag]
    change F.Q * fromBlocks (coordM F B : Matrix (Fin m) (Fin m) ℝ) (coordN F B)ᵀ (coordN F B)
        (coordN F B * (coordM F B : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (coordN F B)ᵀ +
          coordRho F B • ((r.2 : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) * F.Qᵀ =
      (P : Matrix (Fin d) (Fin d) ℝ)
    rw [(actionBundleInv_def F P).2, smul_smul, mul_inv_cancel₀ (coordRho_pos F B).ne', one_smul,
      add_sub_cancel, ← hPhat]
    exact Q_mul_conj_Qt F _

@[simp]
theorem actionBundleEquiv_apply (F : ActionFrame (n := n) A) (p : ActionBase A × DetOneSPD n) :
    actionBundleEquiv F p = actionBundleMap F p.1 p.2 := by
  rfl

@[simp]
theorem actionBundleEquiv_symm_apply (F : ActionFrame (n := n) A) (P : DetOneSPD d) :
    (actionBundleEquiv F).symm P = actionBundleInv F P := by
  rfl

/-- Exponential chart forward map
`ActionSymSubspace A × slSymSubspace n → slSymSubspace d` sending `(B, X)` on the admissible
cone `{B | (Aᵀ * B).PosDef}` to `detOneLog (actionBundleMap F ⟨B, hB⟩ (detOneExp X))`. -/
def actionBundleChartForward (F : ActionFrame (n := n) A) :
    ActionSymSubspace A × slSymSubspace n → slSymSubspace d := by
  classical
  exact fun p ↦
    if hB : (Aᵀ * (p.1 : Matrix (Fin d) (Fin m) ℝ)).PosDef then
      detOneLog (actionBundleMap F ⟨p.1.1, hB⟩ (detOneExp p.2))
    else 0

/-- Definitional equality for `actionBundleChartForward`. -/
theorem actionBundleChartForward_def (F : ActionFrame (n := n) A) :
    actionBundleChartForward F = fun p ↦
      let _ := Classical.propDecidable
      if hB : (Aᵀ * (p.1 : Matrix (Fin d) (Fin m) ℝ)).PosDef then
        detOneLog (actionBundleMap F ⟨p.1.1, hB⟩ (detOneExp p.2))
      else 0 := by
  rfl

/-- Evaluation of `actionBundleChartForward F` on the admissible base cone. -/
@[simp]
theorem actionBundleChartForward_apply_posDef (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    (X : slSymSubspace n) :
    actionBundleChartForward F (B, X) =
      detOneLog (actionBundleMap F ⟨B.1, hB⟩ (detOneExp X)) := by
  classical
  simp only [actionBundleChartForward, hB, ↓reduceDIte]

/-- Global exponential chart inverse `slSymSubspace d → ActionSymSubspace A × slSymSubspace n`
sending `Y` to `(r.1, detOneLog r.2)` where `r = actionBundleInv F (detOneExp Y)`. -/
def actionBundleChartInv (F : ActionFrame (n := n) A) :
    slSymSubspace d → ActionSymSubspace A × slSymSubspace n :=
  fun Y ↦
    let r := actionBundleInv F (detOneExp Y)
    (⟨(r.1 : Matrix (Fin d) (Fin m) ℝ), r.1.mem_actionSymSubspace⟩, detOneLog r.2)

/-- Definitional equality for `actionBundleChartInv`. -/
theorem actionBundleChartInv_def (F : ActionFrame (n := n) A) :
    actionBundleChartInv F = fun Y ↦
      let r := actionBundleInv F (detOneExp Y)
      (⟨(r.1 : Matrix (Fin d) (Fin m) ℝ), r.1.mem_actionSymSubspace⟩, detOneLog r.2) := by
  rfl

/-- Every point in the image of `actionBundleChartInv F` lies in the open admissible base
cone. -/
theorem actionBundleChartInv_mem_posDef (F : ActionFrame (n := n) A) (Y : slSymSubspace d) :
    (actionBundleChartInv F Y).1 ∈
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} :=
  (actionBundleInv F (detOneExp Y)).1.posDef

/-- Real-analyticity (`ContDiffOn ℝ ω`) of the forward action bundle chart
`actionBundleChartForward F` on the open domain `{B | (Aᵀ * B).PosDef} ×ˢ Set.univ`. -/
theorem contDiffOn_actionBundleChartForward (F : ActionFrame (n := n) A) :
    ContDiffOn ℝ ω (actionBundleChartForward F)
      ({B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} ×ˢ Set.univ) := by
  let U₀ : Set (ActionSymSubspace A × slSymSubspace n) :=
    {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} ×ˢ Set.univ
  let Bmat : ActionSymSubspace A × slSymSubspace n → Matrix (Fin d) (Fin m) ℝ :=
    fun p ↦ (p.1 : Matrix (Fin d) (Fin m) ℝ)
  have hBmat : ContDiff ℝ ω Bmat :=
    (ActionSymSubspace A).subtypeL.contDiff.comp contDiff_fst
  let Mmat : ActionSymSubspace A × slSymSubspace n → Matrix (Fin m) (Fin m) ℝ :=
    fun p ↦ F.Uᵀ * Bmat p * F.C⁻¹
  have hMmat : ContDiff ℝ ω Mmat :=
    contDiff_matrixMul.comp ((contDiff_matrixMul.comp (contDiff_const.prodMk hBmat)).prodMk
      contDiff_const)
  let Nmat : ActionSymSubspace A × slSymSubspace n → Matrix (Fin n) (Fin m) ℝ :=
    fun p ↦ F.Vᵀ * Bmat p * F.C⁻¹
  have hNmat : ContDiff ℝ ω Nmat :=
    contDiff_matrixMul.comp ((contDiff_matrixMul.comp (contDiff_const.prodMk hBmat)).prodMk
      contDiff_const)
  have hM_pos (p) (hp : p ∈ U₀) : (Mmat p).PosDef := by
    have hmem : Mmat p = (coordM F ⟨p.1.1, hp.1⟩ : Matrix (Fin m) (Fin m) ℝ) := by
      rw [coe_coordM_eq_U]
    rw [hmem]
    exact (coordM F ⟨p.1.1, hp.1⟩).prop
  let Tmat : ActionSymSubspace A × slSymSubspace n → Matrix (Fin n) (Fin m) ℝ :=
    fun p ↦ Nmat p * (Mmat p)⁻¹
  have hM_inv : ContDiffOn ℝ ω (fun p ↦ (Mmat p)⁻¹) U₀ :=
    contDiffOn_inv_isUnit_l2Op.comp hMmat.contDiffOn fun p hp ↦ (hM_pos p hp).isUnit
  have hTmat : ContDiffOn ℝ ω Tmat U₀ :=
    contDiff_matrixMul.comp_contDiffOn (hNmat.contDiffOn.prodMk hM_inv)
  let shearCLM :
      Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun T ↦ fromBlocks 0 0 T 0
        map_add' := fun T₁ T₂ ↦ by ext (i | i) (j | j) <;> simp
        map_smul' := fun c T ↦ by ext (i | i) (j | j) <;> simp }
  let Lmat : ActionSymSubspace A × slSymSubspace n →
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fun p ↦ (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) + shearCLM (Tmat p)
  have hLmat : ContDiffOn ℝ ω Lmat U₀ :=
    contDiffOn_const.add (shearCLM.contDiff.comp_contDiffOn hTmat)
  let transCLM :
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ →L[ℝ]
        Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun _ _ ↦ transpose_add _ _
        map_smul' := fun _ _ ↦ transpose_smul _ _ }
  have hLtmat : ContDiffOn ℝ ω (fun p ↦ (Lmat p)ᵀ) U₀ := transCLM.contDiff.comp_contDiffOn hLmat
  let rhomat : ActionSymSubspace A × slSymSubspace n → ℝ :=
    fun p ↦ (Mmat p).det ^ (-(1 / (n : ℝ)))
  have hrho : ContDiffOn ℝ ω rhomat U₀ := fun p hp ↦ by
    have hdet_ne : (Mmat p).det ≠ 0 := (hM_pos p hp).det_pos.ne'
    exact ((Real.contDiffAt_rpow_const_of_ne (n := ω) hdet_ne).comp p
      (contDiff_det_l2Op.comp hMmat).contDiffAt).contDiffWithinAt
  let Smat : ActionSymSubspace A × slSymSubspace n → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ ((detOneExp p.2 : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)
  have hSmat : ContDiff ℝ ω Smat := contDiff_detOneExp.comp contDiff_snd
  let blockDiagCLM :
      Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ →L[ℝ]
        Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ fromBlocks q.1 0 0 q.2
        map_add' := fun q₁ q₂ ↦ by ext (i | i) (j | j) <;> simp
        map_smul' := fun c q ↦ by ext (i | i) (j | j) <;> simp }
  let Dmat : ActionSymSubspace A × slSymSubspace n →
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fun p ↦ blockDiagCLM (Mmat p, rhomat p • Smat p)
  have hDmat : ContDiffOn ℝ ω Dmat U₀ :=
    blockDiagCLM.contDiff.comp_contDiffOn
      (hMmat.contDiffOn.prodMk (hrho.smul hSmat.contDiffOn))
  let Pmat : ActionSymSubspace A × slSymSubspace n → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ F.Q * (Lmat p * Dmat p * (Lmat p)ᵀ) * F.Qᵀ
  have hPmat : ContDiffOn ℝ ω Pmat U₀ :=
    contDiff_matrixMul.comp_contDiffOn
      ((contDiff_matrixMul.comp_contDiffOn (contDiffOn_const.prodMk
        (contDiff_matrixMul.comp_contDiffOn
          ((contDiff_matrixMul.comp_contDiffOn (hLmat.prodMk hDmat)).prodMk hLtmat)))).prodMk
        contDiffOn_const)
  have hP_eq (p) (hp : p ∈ U₀) :
      Pmat p = ((actionBundleMap F ⟨p.1.1, hp.1⟩ (detOneExp p.2) : DetOneSPD d) :
        Matrix (Fin d) (Fin d) ℝ) := by
    have hL_eq : Lmat p = coordL F ⟨p.1.1, hp.1⟩ := by
      rw [coordL_def, Matrix.blockLowerShear_def]
      ext (i | i) (j | j) <;>
        simp [Lmat, shearCLM, Tmat, coordT_def, coordN_def, Mmat, Nmat, Bmat, coe_coordM_eq_U,
          Matrix.one_apply]
    have hD_eq : Dmat p = (blockDiagSPD (coordM F ⟨p.1.1, hp.1⟩)
        (coordRho F ⟨p.1.1, hp.1⟩) (coordRho_pos F ⟨p.1.1, hp.1⟩) (detOneExp p.2) :
        Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
      rw [coe_blockDiagSPD]
      have hM_eq : Mmat p = (coordM F ⟨p.1.1, hp.1⟩ : Matrix (Fin m) (Fin m) ℝ) := by
        rw [coe_coordM_eq_U]
      have hrho_eq : rhomat p = coordRho F ⟨p.1.1, hp.1⟩ := by
        dsimp only [rhomat]; rw [coordRho_def, hM_eq]
      rw [← hM_eq, ← hrho_eq]
      rfl
    rw [coe_actionBundleMap, ← hL_eq, ← hD_eq]
  have hlog : ContDiffOn ℝ ω (fun p ↦ cfc Real.log (Pmat p)) U₀ :=
    contDiffOn_detOneLog.comp hPmat fun p hp ↦ by
      rw [hP_eq p hp]
      exact (actionBundleMap F ⟨p.1.1, hp.1⟩ (detOneExp p.2)).toPosDef.prop
  refine contDiffOn_submodule_mk (slSymSubspace d) hlog fun p hp ↦ ?_
  rw [actionBundleChartForward_apply_posDef F hp.1, coe_detOneLog, hP_eq p hp]

/-- Global real-analyticity (`ContDiff ℝ ω`) of the inverse bundle chart
`actionBundleChartInv F` on the entire trace-free symmetric space `slSymSubspace d`. -/
theorem contDiff_actionBundleChartInv (F : ActionFrame (n := n) A) :
    ContDiff ℝ ω (actionBundleChartInv F) := by
  let Pmat : slSymSubspace d → Matrix (Fin d) (Fin d) ℝ :=
    fun Y ↦ ((detOneExp Y : DetOneSPD d) : Matrix (Fin d) (Fin d) ℝ)
  have hPmat : ContDiff ℝ ω Pmat := contDiff_detOneExp
  let Bmat : slSymSubspace d → Matrix (Fin d) (Fin m) ℝ := fun Y ↦ Pmat Y * A
  have hBmat : ContDiff ℝ ω Bmat :=
    contDiff_matrixMul.comp (hPmat.prodMk contDiff_const)
  let Mmat : slSymSubspace d → Matrix (Fin m) (Fin m) ℝ := fun Y ↦ F.Uᵀ * Bmat Y * F.C⁻¹
  have hMmat : ContDiff ℝ ω Mmat :=
    contDiff_matrixMul.comp ((contDiff_matrixMul.comp (contDiff_const.prodMk hBmat)).prodMk
      contDiff_const)
  let Nmat : slSymSubspace d → Matrix (Fin n) (Fin m) ℝ := fun Y ↦ F.Vᵀ * Bmat Y * F.C⁻¹
  have hNmat : ContDiff ℝ ω Nmat :=
    contDiff_matrixMul.comp ((contDiff_matrixMul.comp (contDiff_const.prodMk hBmat)).prodMk
      contDiff_const)
  have hB_eq (Y : slSymSubspace d) :
      Bmat Y = ((actionBundleInv F (detOneExp Y)).1 : Matrix (Fin d) (Fin m) ℝ) := by
    rw [actionBundleInv_fst, actionMap_apply]
  have hM_eq (Y : slSymSubspace d) :
      Mmat Y = (coordM F (actionBundleInv F (detOneExp Y)).1 : Matrix (Fin m) (Fin m) ℝ) := by
    dsimp only [Mmat]
    rw [coe_coordM_eq_U, hB_eq Y]
  have hN_eq (Y : slSymSubspace d) :
      Nmat Y = coordN F (actionBundleInv F (detOneExp Y)).1 := by
    dsimp only [Nmat]
    rw [coordN_def, hB_eq Y]
  have hM_pos (Y : slSymSubspace d) : (Mmat Y).PosDef := by
    rw [hM_eq Y]; exact (coordM F (actionBundleInv F (detOneExp Y)).1).prop
  have hM_inv : ContDiff ℝ ω (fun Y ↦ (Mmat Y)⁻¹) :=
    contDiffOn_inv_isUnit_l2Op.comp_contDiff hMmat fun Y ↦ (hM_pos Y).isUnit
  let Phat : slSymSubspace d → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fun Y ↦ F.Qᵀ * Pmat Y * F.Q
  have hPhat : ContDiff ℝ ω Phat :=
    contDiff_matrixMul.comp ((contDiff_matrixMul.comp (contDiff_const.prodMk hPmat)).prodMk
      contDiff_const)
  let toBlocks₂₂CLM :
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.toBlocks₂₂
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let Dmat : slSymSubspace d → Matrix (Fin n) (Fin n) ℝ := fun Y ↦ toBlocks₂₂CLM (Phat Y)
  have hDmat : ContDiff ℝ ω Dmat := toBlocks₂₂CLM.contDiff.comp hPhat
  let transNMCLM : Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun _ _ ↦ transpose_add _ _
        map_smul' := fun _ _ ↦ transpose_smul _ _ }
  let Smat : slSymSubspace d → Matrix (Fin n) (Fin n) ℝ :=
    fun Y ↦ Dmat Y - Nmat Y * (Mmat Y)⁻¹ * transNMCLM (Nmat Y)
  have hSmat : ContDiff ℝ ω Smat :=
    hDmat.sub (contDiff_matrixMul.comp
      ((contDiff_matrixMul.comp (hNmat.prodMk hM_inv)).prodMk (transNMCLM.contDiff.comp hNmat)))
  let invRhomat : slSymSubspace d → ℝ := fun Y ↦ (Mmat Y).det ^ (1 / (n : ℝ))
  have hinvRho : ContDiff ℝ ω invRhomat :=
    contDiff_iff_contDiffAt.mpr fun Y ↦ by
      have hdet_ne : (Mmat Y).det ≠ 0 := (hM_pos Y).det_pos.ne'
      exact (Real.contDiffAt_rpow_const_of_ne (n := ω) hdet_ne).comp Y
        (contDiff_det_l2Op.comp hMmat).contDiffAt
  let Sigmamat : slSymSubspace d → Matrix (Fin n) (Fin n) ℝ :=
    fun Y ↦ invRhomat Y • Smat Y
  have hSigmamat : ContDiff ℝ ω Sigmamat := hinvRho.smul hSmat
  have hSigma_eq (Y : slSymSubspace d) :
      Sigmamat Y = ((actionBundleInv F (detOneExp Y)).2 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [Sigmamat, invRhomat, Smat, Dmat, toBlocks₂₂CLM, Phat, Pmat, transNMCLM]
    change (Mmat Y).det ^ (1 / (n : ℝ)) •
        ((F.Qᵀ * ((detOneExp Y : DetOneSPD d) : Matrix (Fin d) (Fin d) ℝ) * F.Q).toBlocks₂₂ -
          Nmat Y * (Mmat Y)⁻¹ * (Nmat Y)ᵀ) =
      ((actionBundleInv F (detOneExp Y)).2 : Matrix (Fin n) (Fin n) ℝ)
    rw [hM_eq Y, ← inv_coordRho_eq F (actionBundleInv F (detOneExp Y)).1, hN_eq Y,
      (actionBundleInv_def F (detOneExp Y)).2]
  have hXmat : ContDiff ℝ ω (fun Y ↦ cfc Real.log (Sigmamat Y)) :=
    contDiffOn_detOneLog.comp_contDiff hSigmamat fun Y ↦ by
      rw [hSigma_eq Y]
      exact (actionBundleInv F (detOneExp Y)).2.toPosDef.prop
  have h1 : ContDiff ℝ ω (fun Y ↦ (actionBundleChartInv F Y).1) :=
    contDiff_submodule_mk (ActionSymSubspace A) hBmat fun Y ↦ (hB_eq Y).symm
  have h2 : ContDiff ℝ ω (fun Y ↦ (actionBundleChartInv F Y).2) :=
    contDiff_submodule_mk (slSymSubspace n) hXmat fun Y ↦ by
      rw [actionBundleChartInv_def]; dsimp only; rw [coe_detOneLog, hSigma_eq Y]
  exact h1.prodMk h2

/-- Left inverse identity for the exponential action bundle charts on the admissible domain. -/
theorem actionBundleChartInv_forward (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} {X : slSymSubspace n}
    (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    actionBundleChartInv F (actionBundleChartForward F (B, X)) = (B, X) := by
  dsimp only [actionBundleChartInv]
  simp only [actionBundleChartForward_apply_posDef F hB, detOneExp_detOneLog]
  have hinv : actionBundleInv F (actionBundleMap F ⟨B.1, hB⟩ (detOneExp X)) =
      (⟨B.1, hB⟩, detOneExp X) := by
    simpa [actionBundleEquiv_apply, actionBundleEquiv_symm_apply] using
      (actionBundleEquiv F).left_inv (⟨B.1, hB⟩, detOneExp X)
  have h1 : (actionBundleInv F (actionBundleMap F ⟨B.1, hB⟩ (detOneExp X))).1 = ⟨B.1, hB⟩ :=
    congrArg Prod.fst hinv
  have h2 : (actionBundleInv F (actionBundleMap F ⟨B.1, hB⟩ (detOneExp X))).2 = detOneExp X :=
    congrArg Prod.snd hinv
  refine Prod.ext ?_ ?_
  · exact Subtype.ext (congrArg ActionBase.val h1)
  · rw [h2, detOneLog_detOneExp]

/-- Right inverse identity for the exponential action bundle charts on `slSymSubspace d`. -/
theorem actionBundleChartForward_inv (F : ActionFrame (n := n) A) (Y : slSymSubspace d) :
    actionBundleChartForward F (actionBundleChartInv F Y) = Y := by
  dsimp only [actionBundleChartInv]
  have hB : (Aᵀ * ((actionBundleInv F (detOneExp Y)).1 : Matrix (Fin d) (Fin m) ℝ)).PosDef :=
    (actionBundleInv F (detOneExp Y)).1.posDef
  rw [actionBundleChartForward_apply_posDef F hB, detOneExp_detOneLog]
  have hright : actionBundleMap F (actionBundleInv F (detOneExp Y)).1
      (actionBundleInv F (detOneExp Y)).2 = detOneExp Y := by
    simpa [actionBundleEquiv_apply, actionBundleEquiv_symm_apply] using
      (actionBundleEquiv F).right_inv (detOneExp Y)
  rw [hright, detOneLog_detOneExp]

end ActionBundle

/-! ### 4. Fiber geometry, geodesic convexity, and objective congruence -/

section FiberGeometry

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Bundle parametrization of the action fiber $\mathcal{P}_A(B)$: $P \in \mathcal{P}_A(B)$ if
and only if $P = \Psi_A(B, S)$ for some $S \in \mathscr{P}_n$. -/
theorem actionFiber_mem_iff_exists (F : ActionFrame (n := n) A) (B : ActionBase A)
    (P : DetOneSPD d) :
    P ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) ↔
      ∃ S : DetOneSPD n, actionBundleMap F B S = P := by
  constructor
  · intro hP
    rw [mem_actionFiber_iff] at hP
    refine ⟨(actionBundleInv F P).2, ?_⟩
    have hB : (actionBundleInv F P).1 = B := ActionBase.ext hP
    have hright : actionBundleMap F (actionBundleInv F P).1 (actionBundleInv F P).2 = P := by
      simpa [actionBundleEquiv_apply, actionBundleEquiv_symm_apply] using
        (actionBundleEquiv F).right_inv P
    rwa [hB] at hright
  · rintro ⟨S, rfl⟩
    exact mem_actionFiber_iff.mpr (actionMap_actionBundleMap F B S)

/-- Every admissible fiber $\mathcal{P}_A(B)$ over $B \in \mathcal{B}_A$ is nonempty when
$m < d$. -/
theorem actionFiber_nonempty (F : ActionFrame (n := n) A) (B : ActionBase A) :
    (ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ)).Nonempty :=
  ⟨actionBundleMap F B 1, mem_actionFiber_iff.mpr (actionMap_actionBundleMap F B 1)⟩

/-- Every action fiber $\mathcal{P}_A(B) \subseteq \mathscr{P}_d$ is closed. -/
theorem actionFiber_isClosed (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    IsClosed (ActionFiber A B_mat) := by
  have hcont : Continuous (fun P : DetOneSPD d ↦ actionMap A P) := by
    simp_rw [actionMap_apply]
    exact (PosDefMatrix.isEmbedding_coe.continuous.comp
      DetOneSPD.isometry_toPosDef.continuous).matrix_mul continuous_const
  rw [actionFiber_def]
  exact isClosed_singleton.preimage hcont

/-- Every action fiber $\mathcal{P}_A(B) \subseteq \mathscr{P}_d$ is complete. -/
theorem actionFiber_isComplete (A B_mat : Matrix (Fin d) (Fin m) ℝ) :
    IsComplete (ActionFiber A B_mat) :=
  (actionFiber_isClosed A B_mat).isComplete

/-- `actionBundleMap F B` commutes with affine-invariant geodesics for all $t \in \mathbb{R}$. -/
theorem actionBundleMap_geodesic (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₁ S₂ : DetOneSPD n) (t : ℝ) :
    actionBundleMap F B (DetOneSPD.geodesic S₁ S₂ t) =
      DetOneSPD.geodesic (actionBundleMap F B S₁) (actionBundleMap F B S₂) t := by
  apply DetOneSPD.ext
  rw [DetOneSPD.coe_geodesic]
  change F.congrQ (PosDefMatrix.congr (coordL F B)ᵀ (isUnit_transpose_coordL F B)
      (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B)
        (DetOneSPD.geodesic S₁ S₂ t))) =
    PosDefMatrix.geodesic (actionBundleMap F B S₁).toPosDef (actionBundleMap F B S₂).toPosDef t
  rw [blockDiagSPD_geodesic, posDef_congr_geodesic, F.congrQ_geodesic]
  rfl

/-- For full-column-rank $A$, every action fiber $\mathcal{P}_A(B)$ is closed under full
geodesic lines `DetOneSPD.geodesic P₀ P₁ t` for all $t \in \mathbb{R}$. -/
theorem actionFiber_geodesic_mem {B_mat : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) {P₀ P₁ : DetOneSPD d}
    (h₀ : P₀ ∈ ActionFiber A B_mat) (h₁ : P₁ ∈ ActionFiber A B_mat) (t : ℝ) :
    DetOneSPD.geodesic P₀ P₁ t ∈ ActionFiber A B_mat := by
  have h₀' : actionMap A P₀ = B_mat := mem_actionFiber_iff.mp h₀
  have h₁' : actionMap A P₁ = B_mat := mem_actionFiber_iff.mp h₁
  rw [mem_actionFiber_iff]
  have hm_le : m ≤ d := by
    simpa [Module.finrank_fin_fun] using
      LinearMap.finrank_le_finrank_of_injective (show Function.Injective A.mulVecLin from hA)
  rcases Nat.eq_or_lt_of_le hm_le with rfl | hlt
  · have hA_unit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hA
    have hP_eq : P₀ = P₁ := by
      apply DetOneSPD.ext; ext : 1
      rw [actionMap_apply] at h₀' h₁'
      calc ((P₀ : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ)
          = ((P₀ : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ) * (A * A⁻¹) := by
            rw [mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit), Matrix.mul_one]
        _ = (B_mat * A⁻¹) := by rw [← Matrix.mul_assoc, h₀']
        _ = ((P₁ : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ) * A * A⁻¹ := by rw [h₁']
        _ = ((P₁ : PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ) := by
            rw [Matrix.mul_assoc, mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit),
              Matrix.mul_one]
    subst hP_eq
    have hself : DetOneSPD.geodesic P₀ P₀ t = P₀ := by
      apply DetOneSPD.ext; ext : 1
      rw [DetOneSPD.coe_geodesic, PosDefMatrix.coe_geodesic]
      have h1 : (P₀.toPosDef : Matrix (Fin m) (Fin m) ℝ) ^ (-(1 / 2 : ℝ)) *
          (P₀.toPosDef : Matrix (Fin m) (Fin m) ℝ) *
          (P₀.toPosDef : Matrix (Fin m) (Fin m) ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        have h := congrArg PosDefMatrix.val P₀.toPosDef.congr_invSqrt_self
        rwa [PosDefMatrix.coe_congr, PosDefMatrix.coe_one,
          isHermitian_transpose_eq P₀.toPosDef.invSqrt.prop.1,
          PosDefMatrix.coe_invSqrt] at h
      have hlog1 : cfc Real.log (1 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
        rw [show (1 : Matrix (Fin m) (Fin m) ℝ) = exp (0 : Matrix (Fin m) (Fin m) ℝ) by simp,
          (isHermitian_zero : (0 : Matrix (Fin m) (Fin m) ℝ).IsHermitian).cfc_log_exp]
      rw [h1, hlog1, smul_zero, NormedSpace.exp_zero, Matrix.mul_one,
        ← PosDefMatrix.coe_sqrt P₀.toPosDef, P₀.toPosDef.sqrt_mul_sqrt]
    rwa [hself]
  · obtain ⟨F⟩ := exists_actionFrame hA (Nat.add_sub_of_le hlt.le) (Nat.sub_pos_of_lt hlt)
    have hB_pos : (Aᵀ * B_mat).PosDef := by
      rw [← h₀', actionMap_apply, ← Matrix.mul_assoc]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        P₀.toPosDef.prop.conjTranspose_mul_mul_same hA
    let B : ActionBase A := ⟨B_mat, hB_pos⟩
    obtain ⟨S₀, rfl⟩ := (actionFiber_mem_iff_exists F B P₀).mp h₀
    obtain ⟨S₁, rfl⟩ := (actionFiber_mem_iff_exists F B P₁).mp h₁
    rw [← actionBundleMap_geodesic]
    exact actionMap_actionBundleMap F B _

/-- For full-column-rank $A$, every action fiber $\mathcal{P}_A(B) \subseteq \mathscr{P}_d$ is
geodesically convex in the $\mathrm{CAT}(0)$ AIRM metric. -/
theorem actionFiber_isGeodesicallyConvex {B_mat : Matrix (Fin d) (Fin m) ℝ}
    (hA : Function.Injective A.mulVec) :
    Metric.IsGeodesicallyConvex (ActionFiber A B_mat) := by
  rw [Metric.isGeodesicallyConvex_def]
  rintro γ P₀ P₁ hγ h₀ h₁ t ht
  rw [hγ.eqOn (DetOneSPD.isGeodesicSegment_geodesic P₀ P₁) ht]
  exact actionFiber_geodesic_mem hA h₀ h₁ t

/-- `actionBundleMap F B` preserves affine-invariant Riemannian distances. -/
theorem dist_actionBundleMap (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₁ S₂ : DetOneSPD n) :
    dist (actionBundleMap F B S₁) (actionBundleMap F B S₂) = dist S₁ S₂ := by
  rw [DetOneSPD.dist_def]
  change dist (F.congrQ _) (F.congrQ _) = dist S₁ S₂
  rw [F.dist_congrQ, PosDefMatrix.dist_congr, dist_blockDiagSPD]

/-- `actionBundleMap F B : DetOneSPD n → DetOneSPD d` is an isometric embedding onto the
action fiber $\mathcal{P}_A(B)$. -/
theorem isometry_actionBundleMap (F : ActionFrame (n := n) A) (B : ActionBase A) :
    Isometry (actionBundleMap F B) :=
  isometry_iff_dist_eq.mpr (dist_actionBundleMap F B)

/-- **Objective congruence identity (Appendix B Step 4):** along the bundle fiber
$\Psi_A(B, S)$, half the squared AIRM distance from the identity $I_d$ equals the
block-diagonal fiber objective `blockFiberObj (coordM F B) (coordRho F B) _ (coordR₀ F B) S`. -/
theorem actionBundle_half_dist_sq_eq_blockFiberObj (F : ActionFrame (n := n) A)
    (B : ActionBase A) (S : DetOneSPD n) :
    (1 / 2 : ℝ) * dist (1 : DetOneSPD d) (actionBundleMap F B S) ^ 2 =
      blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B) (coordR₀ F B) S := by
  let Linv : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.blockLowerShear (-coordT F B)
  have hLinv_t : IsUnit Linvᵀ := isUnit_transpose_inv_coordL F B
  have h_congr_cancel :
      PosDefMatrix.congr Linvᵀ hLinv_t
          (PosDefMatrix.congr (coordL F B)ᵀ (isUnit_transpose_coordL F B)
            (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S)) =
        blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S := by
    ext : 1
    rw [PosDefMatrix.coe_congr, PosDefMatrix.coe_congr, transpose_transpose, transpose_transpose]
    have h1 : Linv * coordL F B = 1 := by
      dsimp only [Linv]; rw [coordL_def, ← Matrix.blockLowerShear_add, neg_add_cancel,
        Matrix.blockLowerShear_zero]
    have h2 : (coordL F B)ᵀ * Linvᵀ = 1 := by
      rw [← transpose_mul, h1, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (coordL F B), h2, Matrix.mul_one, ← Matrix.mul_assoc Linv (coordL F B),
      h1, Matrix.one_mul]
  rw [DetOneSPD.dist_def, DetOneSPD.coe_one, ← F.congrQ_one]
  change (1 / 2 : ℝ) * dist (F.congrQ 1) (F.congrQ _) ^ 2 = _
  rw [F.dist_congrQ, ← PosDefMatrix.dist_congr Linvᵀ hLinv_t, h_congr_cancel, blockFiberObj_apply,
    show PosDefMatrix.congr Linvᵀ hLinv_t 1 = coordR₀ F B from by
      ext : 1
      simp [Linv, coe_coordR₀, PosDefMatrix.coe_congr]]

end FiberGeometry

/-! ### 5. Action-fiber total geodesy, curvature invariance, and bounds -/

section ActionFiberCurvature

open CovariantDerivative
open scoped Bundle Manifold

/-- Tangent space $T_P \mathscr{F}_A(B) = \{U \in T_P \mathscr{P}_d : U A = 0\}$. -/
def actionFiberTangent {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (P : PosDefHadamard (Fin d))
    (U : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P) : Prop :=
  detOneTangent P U ∧ (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val * A = 0

/-- Definitional equality for `actionFiberTangent`. -/
theorem actionFiberTangent_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (P : PosDefHadamard (Fin d)) (U : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P) :
    actionFiberTangent A P U = (detOneTangent P U ∧
      (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val * A = 0) := by
  rw [actionFiberTangent]

/-- Characterization of `actionFiberTangent` as `detOneTangent P U` and $U A = 0$. -/
@[simp] theorem actionFiberTangent_iff {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (P : PosDefHadamard (Fin d)) (U : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P) :
    actionFiberTangent A P U ↔ detOneTangent P U ∧
      (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val * A = 0 := by
  rw [actionFiberTangent]

/-- Total geodesy of $\mathscr{F}_A(B)$ along `posDefGeodesic`. -/
theorem posDefGeodesic_mem_actionFiber_of_actionFiberTangent {d m : ℕ}
    {A B_mat : Matrix (Fin d) (Fin m) ℝ} (P : PosDefHadamard (Fin d))
    {U : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P} (hP_det : P.mat.det = 1)
    (hPA : P.mat * A = B_mat) (hU : actionFiberTangent A P U) (t : ℝ) :
    (posDefGeodesic P U t).mat.det = 1 ∧ (posDefGeodesic P U t).mat * A = B_mat := by
  refine ⟨det_posDefGeodesic_eq_one_of_detOneTangent P hP_det hU.1 t, ?_⟩
  let Ppd := posDefHadamardEquivPosDefMatrix P; let v := Ppd.sqrt.val * A
  let H := Ppd.invSqrt.val * (tangentSpaceCastModel 𝓘(ℝ, SymMatrix (Fin d)) P U).val *
    Ppd.invSqrt.val
  have hv : H * v = 0 := by
    simp only [H, v, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ppd.invSqrt.val Ppd.sqrt.val A, Ppd.invSqrt_mul_sqrt,
      Matrix.one_mul, hU.2, Matrix.mul_zero]
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) := FiniteDimensional.completeSpace ℝ _
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] _ := LinearMap.toContinuousLinearMap {
    toFun := (· * v), map_add' := fun _ _ ↦ Matrix.add_mul _ _ _,
    map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ }
  have hs : Summable fun k : ℕ ↦ (↑k.factorial : ℝ)⁻¹ • (t • H) ^ k := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) _
  have hexp_v : exp (t • H) * v = v := by
    change L (exp (t • H)) = v; rw [NormedSpace.exp_eq_tsum ℝ, L.map_tsum hs]
    erw [(hs.map L L.continuous).tsum_eq_zero_add]; simp [L, pow_succ, Matrix.mul_assoc, hv]
  rw [posDefGeodesic_mat, Matrix.mul_assoc _ Ppd.sqrt.val A, Matrix.mul_assoc]; erw [hexp_v]
  rw [← Matrix.mul_assoc, Ppd.sqrt_mul_sqrt, posDefHadamardEquivPosDefMatrix_apply, hPA]

/-- Curvature-tensor invariance on $\mathscr{F}_A(B)$ under $T_P \mathscr{F}_A(B)$. -/
theorem actionFiberTangent_curvatureTensor {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (P : PosDefHadamard (Fin d)) {U V W : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P}
    (hU : actionFiberTangent A P U) (hV : actionFiberTangent A P V)
    (hW : actionFiberTangent A P W) :
    actionFiberTangent A P ((leviCivitaConnection 𝓘(ℝ, SymMatrix (Fin d))
      (PosDefHadamard (Fin d))).curvatureTensor P U V W) := by
  refine ⟨detOneTangent_curvatureTensor P U V W, ?_⟩
  simp only [curvatureTensor_posDefHadamard_eq, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_assoc, hU.2, hV.2, hW.2, Matrix.mul_zero, sub_self, add_zero, smul_zero]

/-- **Sectional curvature bounds** on $\mathscr{F}_A(B)$. -/
theorem actionFiber_sectionalCurvature_bounds {d m : ℕ} {A B_mat : Matrix (Fin d) (Fin m) ℝ}
    (P : PosDefHadamard (Fin d)) (hP_det : P.mat.det = 1) (hPA : P.mat * A = B_mat)
    {U V : TangentSpace 𝓘(ℝ, SymMatrix (Fin d)) P} (hU : actionFiberTangent A P U)
    (hV : actionFiberTangent A P V) (hUV : LinearIndependent ℝ ![U, V]) :
    (∀ t : ℝ, (posDefGeodesic P U t).mat.det = 1 ∧ (posDefGeodesic P U t).mat * A = B_mat) ∧
      (∀ t : ℝ, (posDefGeodesic P V t).mat.det = 1 ∧ (posDefGeodesic P V t).mat * A = B_mat) ∧
      -(1 / 2 : ℝ) ≤ (leviCivitaConnection 𝓘(ℝ, SymMatrix (Fin d))
        (PosDefHadamard (Fin d))).sectionalCurvature (isMetricCompatible_leviCivitaConnection
          𝓘(ℝ, SymMatrix (Fin d)) (M := PosDefHadamard (Fin d))) P U V ∧
        (leviCivitaConnection 𝓘(ℝ, SymMatrix (Fin d))
          (PosDefHadamard (Fin d))).sectionalCurvature (isMetricCompatible_leviCivitaConnection
            𝓘(ℝ, SymMatrix (Fin d)) (M := PosDefHadamard (Fin d))) P U V ≤ 0 :=
  ⟨posDefGeodesic_mem_actionFiber_of_actionFiberTangent P hP_det hPA hU,
    posDefGeodesic_mem_actionFiber_of_actionFiberTangent P hP_det hPA hV,
    posDefHadamard_sectionalCurvature_bounds P hUV⟩

/-- Sharpness witness at $I_3 \in \mathscr{F}_{e_0}(e_0)$ with $\mathrm{sec}_{I_3}(X, Y) = -1/2$. -/
theorem witness_actionFiber_neg_half_fin_three :
    let J₃ := 𝓘(ℝ, SymMatrix (Fin 3))
    let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
    let P₁ : PosDefHadamard (Fin 3) := 1
    let X : TangentSpace J₃ P₁ :=
      (tangentSpaceCastModel J₃ P₁).symm ⟨Matrix.diagonal ![0, 1, -1], Matrix.isSymm_diagonal _⟩
    let Y : TangentSpace J₃ P₁ := (tangentSpaceCastModel J₃ P₁).symm ⟨Matrix.of (fun i j : Fin 3 ↦
        if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / Real.sqrt 2 else 0), by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
      exact if_congr (by tauto) rfl rfl⟩
    P₁.mat.det = 1 ∧ P₁.mat * A = A ∧ actionFiberTangent A P₁ X ∧ actionFiberTangent A P₁ Y ∧
      LinearIndependent ℝ ![X, Y] ∧ (leviCivitaConnection J₃
        (PosDefHadamard (Fin 3))).sectionalCurvature (isMetricCompatible_leviCivitaConnection J₃
          (M := PosDefHadamard (Fin 3))) P₁ X Y = -(1 / 2 : ℝ) := by
  intro J₃ A P₁ X Y
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hgram : Matrix.gram ℝ ![X, Y] = Matrix.diagonal ![2, 1] := by
    ext i j; rw [Matrix.gram_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> rw [inner_posDefHadamard] <;>
      simp [P₁, X, Y, J₃, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
        Matrix.mul_apply, hsq] <;> norm_num
  have hgram_det : (Matrix.gram ℝ ![X, Y]).det = 2 := by simp [hgram, Fin.prod_univ_two]
  have hinner_num : inner ℝ ((leviCivitaConnection J₃ (PosDefHadamard (Fin 3))).curvatureTensor
      P₁ X Y Y) X = -1 := by
    have hinv1 : (posDefHadamardEquivPosDefMatrix P₁).invSqrt = 1 := by
      ext i j; simp [P₁, PosDefMatrix.coe_invSqrt, PosDefHadamard.mat_one, CFC.one_rpow]
    rw [inner_curvatureTensor_posDefHadamard_eq, hinv1]; dsimp only [X, Y, J₃]
    simp only [PosDefMatrix.coe_one, Matrix.one_mul, Matrix.mul_one,
      ContinuousLinearEquiv.apply_symm_apply, PosDefMatrix.frobNormSq_def, Fin.sum_univ_three,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]
    norm_num; ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨by simp [P₁], by simp [P₁],
    ⟨by simp [detOneTangent_iff, P₁, X, J₃, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three],
      by ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, A, J₃, Matrix.mul_apply, Fin.sum_univ_three]⟩,
    ⟨by simp [detOneTangent_iff, P₁, Y, J₃, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Y, A, J₃, Matrix.mul_apply]⟩,
    det_gram_ne_zero_iff_linearIndependent.mp (by rw [hgram_det]; norm_num),
    by rw [sectionalCurvature_apply, hinner_num, hgram_det]; norm_num⟩

end ActionFiberCurvature

end Papers.arxiv_2607_06723

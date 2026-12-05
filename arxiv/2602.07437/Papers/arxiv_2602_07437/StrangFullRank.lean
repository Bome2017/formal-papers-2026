module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmen Scalone, Nicola Guglielmi,
   "Convergence of a Low-Rank Strang Splitting for Stiff Matrix Differential Equations",
   arXiv:2602.07437v1, https://arxiv.org/abs/2602.07437v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07437.Defs

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Full-Rank Strang Splitting: Tangent Invariance, Stability, and Quadrature

This module establishes the foundational analytical results for Sections 2.1, 2.2, and 3.2.1 of
`arXiv:2602.07437`:
1. Tangent-space membership `sylvesterOp A Y ∈ Matrix.lowRankTangentSubspace Y`, rank invariance
   `(phiA A τ Y).rank = Y.rank`, manifold invariance, and Frobenius-norm derivatives/smoothness
   of `phiA`.
2. ODE Gronwall stability for `IsNonlinearFlow`, one-step stability of `strangStepAt`, and
   `errDelta` propagation bounds (`errDelta_bound_of_tube`, `errDelta_bound_of_global_lipschitz`).
3. Variation-of-constants formula for `IsMatrixOdeSol`, exact Peano midpoint quadrature identity,
   second-order Taylor integral remainder identity, `C²` regularity of `S.X` and `t ↦ G(t, X)`,
   and harmonic-sum / discrete sum Gronwall lemmas.

## Source correspondence

- `ultima_versione.tex`:
  - Section `\label{lrsol}` (L185-186): `sylvesterOp_mem_lowRankTangentSubspace`, `rank_phiA`,
    `phiA_mem_lowRankManifold`.
  - Section `\label{err_spl}` (L506-530): `variation_of_constants_matrixOdeSol`,
    `peano_midpoint_quadrature`, `taylor_order_two_integral`.
  - Section `\label{err_lr}` & `\label{final_proof}` (L887-893, L938-941):
    `nonlinearFlow_lipschitz_of_tube`, `strangStepAt_lipschitz_of_tube`, `errDelta_bound_of_tube`.
-/

public section

namespace Papers.arxiv_2602_07437

open Filter MeasureTheory Set
open scoped Matrix Topology

/-- Frobenius `ENormedAddMonoid` instance aligned with `Matrix`'s default product topology. -/
@[instance_reducible]
noncomputable def instMatrixFrobENormedAddMonoid {m : ℕ} :
    ENormedAddMonoid (Matrix (Fin m) (Fin m) ℂ) :=
  (@NormedAddCommGroup.toENormedAddCommMonoid
    (Matrix (Fin m) (Fin m) ℂ) Matrix.frobeniusNormedAddCommGroup).toENormedAddMonoid

/-- `IsNormableSpace ℝ` instance on square complex matrices aligned with `Matrix`'s default
product topology. -/
theorem instMatrixFrobIsNormableSpace {m : ℕ} :
    IsNormableSpace ℝ (Matrix (Fin m) (Fin m) ℂ) :=
  ⟨⟨@normSeminorm ℝ (Matrix (Fin m) (Fin m) ℂ) _
      Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusNormedSpace,
    @norm_withSeminorms ℝ (Matrix (Fin m) (Fin m) ℂ) _
      Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusNormedSpace⟩⟩

namespace FrobAnalysis

attribute [scoped instance] instMatrixFrobENormedAddMonoid instMatrixFrobIsNormableSpace

end FrobAnalysis

open scoped Papers.arxiv_2602_07437.FrobAnalysis

/-! ### 1. Linear Sylvester Flow: Rank, Tangent Space, and Frobenius Derivatives -/

section LinearFlowAnalysis

variable {m r : ℕ}

/-- For any matrices `A Y : Matrix (Fin m) (Fin m) ℂ`, `A Y + Y Aᴴ` lies in the low-rank tangent
subspace `Matrix.lowRankTangentSubspace Y`. -/
theorem sylvesterOp_mem_lowRankTangentSubspace (A Y : Matrix (Fin m) (Fin m) ℂ) :
    sylvesterOp A Y ∈ Matrix.lowRankTangentSubspace Y := by
  rw [Matrix.mem_lowRankTangentSubspace_iff_compl_eq_zero, sylvesterOp_def,
    Matrix.mul_add, Matrix.add_mul]
  have h1 : (1 - Matrix.colProj Y) * (A * Y) * (1 - Matrix.rowProj Y) = 0 := by
    calc (1 - Matrix.colProj Y) * (A * Y) * (1 - Matrix.rowProj Y)
        = (1 - Matrix.colProj Y) * A * (Y * (1 - Matrix.rowProj Y)) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_one_sub_rowProj_self, Matrix.mul_zero]
  have h2 : (1 - Matrix.colProj Y) * (Y * Aᴴ) * (1 - Matrix.rowProj Y) = 0 := by
    calc (1 - Matrix.colProj Y) * (Y * Aᴴ) * (1 - Matrix.rowProj Y)
        = ((1 - Matrix.colProj Y) * Y) * Aᴴ * (1 - Matrix.rowProj Y) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.one_sub_colProj_mul_self, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1, h2, add_zero]

private noncomputable def l2Exp (M : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  open scoped Matrix.Norms.L2Operator in NormedSpace.exp M

private lemma hasDerivAt_l2Exp (M : Matrix (Fin m) (Fin m) ℂ) (s : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    HasDerivAt (fun u : ℝ ↦ l2Exp ((u : ℂ) • M))
      (l2Exp ((s : ℂ) • M) * M) s := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℂ) := Matrix.l2OpNormedAlgebraReal
  simpa only [l2Exp, Complex.coe_smul] using hasDerivAt_exp_smul_const M s

private lemma l2Exp_zero : l2Exp (0 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  simp [l2Exp]

private lemma hasDerivAt_frobenius_of_l2Op {f : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {f' : Matrix (Fin m) (Fin m) ℂ} {t : ℝ}
    (h : open scoped Matrix.Norms.L2Operator in HasDerivAt f f' t) :
    open scoped Matrix.Norms.Frobenius in HasDerivAt f f' t := by
  have h_l2 : Tendsto
      (fun s : ℝ ↦ (open scoped Matrix.Norms.L2Operator in ‖s⁻¹ • (f (t + s) - f t) - f'‖))
      (𝓝[≠] 0) (𝓝 0) := by
    open scoped Matrix.Norms.L2Operator in
    rw [hasDerivAt_iff_tendsto_slope_zero] at h
    exact tendsto_iff_norm_sub_tendsto_zero.mp h
  let c : ℝ := Real.sqrt ((Fintype.card (Fin m) * Fintype.card (Fin m) : ℕ) : ℝ)
  have hc_tend : Tendsto
      (fun s : ℝ ↦
        c * (open scoped Matrix.Norms.L2Operator in ‖s⁻¹ • (f (t + s) - f t) - f'‖))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul h_l2
  have h_frob : Tendsto
      (fun s : ℝ ↦ (open scoped Matrix.Norms.Frobenius in ‖s⁻¹ • (f (t + s) - f t) - f'‖))
      (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc_tend (fun s ↦ ?_)
      (fun s ↦ ?_)
    · open scoped Matrix.Norms.Frobenius in exact norm_nonneg _
    · rw [← Matrix.matrixFrobNorm_eq_frobenius_norm]
      open scoped Matrix.Norms.L2Operator in
      exact Matrix.matrixFrobNorm_le_sqrt_card_mul_l2_opNorm _
  open scoped Matrix.Norms.Frobenius in
  exact hasDerivAt_iff_tendsto_slope_zero.mpr (tendsto_iff_norm_sub_tendsto_zero.mpr h_frob)

section FrobeniusFlow

open scoped Matrix.Norms.Frobenius

private noncomputable def frobExp (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.frobeniusNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℂ) := Matrix.frobeniusNormedAlgebra
  NormedSpace.exp M

private lemma frobExp_eq_exp (M : Matrix (Fin m) (Fin m) ℂ) :
    frobExp M = NormedSpace.exp M := rfl

private lemma l2Exp_eq_frobeniusExp (M : Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    l2Exp ((t : ℂ) • M) = NormedSpace.exp (t • M) := by
  let f : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ l2Exp ((s : ℂ) • M)
  let g : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ frobExp (s • M)
  have hf (s : ℝ) : HasDerivAt f (f s * M) s :=
    hasDerivAt_frobenius_of_l2Op (hasDerivAt_l2Exp M s)
  have hg_neg (s : ℝ) : HasDerivAt (fun u ↦ g (-u)) (-M * g (-s)) s := by
    have h0 : HasDerivAt (fun u : ℝ ↦ frobExp (u • (-M))) (-M * frobExp (s • (-M))) s :=
      hasDerivAt_exp_smul_const' (-M) s
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp only [g, smul_neg, neg_smul]
    · simp only [g, neg_mul, smul_neg, neg_smul]
  have hprod (s : ℝ) : HasDerivAt (fun u ↦ f u * g (-u)) 0 s := by
    have h := (hf s).mul (hg_neg s)
    refine h.congr_deriv ?_
    simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, add_neg_cancel]
  have hconst : ∀ s : ℝ, f s * g (-s) = f 0 * g (-0) := fun s ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hprod u).differentiableAt)
      (fun u ↦ (hprod u).deriv) s 0
  have h1 : f t * g (-t) = 1 := by
    rw [hconst t]
    have hf0 : f 0 = 1 := by simp [f, l2Exp_zero]
    have hg0 : g (-0) = 1 := by simp [g, frobExp_eq_exp]
    rw [hf0, hg0, mul_one]
  have hmul_inv : g (-t) * g t = 1 := by
    have hcomm : Commute ((-t) • M) (t • M) := (Commute.refl M).smul_left _ |>.smul_right _
    simp only [g, frobExp_eq_exp]
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc f t = f t * (g (-t) * g t) := by rw [hmul_inv, mul_one]
    _ = (f t * g (-t)) * g t := (Matrix.mul_assoc _ _ _).symm
    _ = g t := by rw [h1, one_mul]
    _ = NormedSpace.exp (t • M) := rfl

/-- The Frobenius-norm exponential representation of `phiA`. -/
theorem phiA_eq_frobenius_exp (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    phiA A τ Z = NormedSpace.exp (τ • A) * Z * NormedSpace.exp (τ • Aᴴ) := by
  rw [phiA_def]
  change l2Exp ((τ : ℂ) • A) * Z * l2Exp ((τ : ℂ) • Aᴴ) = _
  rw [l2Exp_eq_frobeniusExp, l2Exp_eq_frobeniusExp]

/-- Exact rank invariance of the Sylvester linear flow: `rank (Φ_τ^A(Y)) = rank Y`. -/
theorem rank_phiA (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (Y : Matrix (Fin m) (Fin m) ℂ) :
    (phiA A τ Y).rank = Y.rank := by
  rw [phiA_eq_frobenius_exp]
  have h1 : IsUnit (NormedSpace.exp (τ • A)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  have h2 : IsUnit (NormedSpace.exp (τ • Aᴴ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ h2,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ h1]

/-- Low-rank manifold invariance of the linear flow `Φ_τ^A`: `Y ∈ M_r → Φ_τ^A(Y) ∈ M_r`. -/
theorem phiA_mem_lowRankManifold (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y ∈ lowRankManifold m r) :
    phiA A τ Y ∈ lowRankManifold m r := by
  rw [mem_lowRankManifold_iff, rank_phiA]
  exact mem_lowRankManifold_iff.mp hY

/-- Direct action of the linear flow `Φ_τ^A` on low-rank factors `U * S * Vᴴ`:
`Φ_τ^A(U S Vᴴ) = (e^{τA} U) S (e^{τA} V)ᴴ`. -/
theorem phiA_factor_action {k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    (U V : Matrix (Fin m) (Fin k) ℂ) (S : Matrix (Fin k) (Fin k) ℂ) :
    phiA A τ (U * S * Vᴴ) =
      (open scoped Matrix.Norms.Frobenius in
        (NormedSpace.exp (τ • A) * U) * S * (NormedSpace.exp (τ • A) * V)ᴴ) := by
  have hexp : (NormedSpace.exp (τ • A))ᴴ = NormedSpace.exp (τ • Aᴴ) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial]
  rw [phiA_eq_frobenius_exp, Matrix.conjTranspose_mul, hexp]
  simp only [Matrix.mul_assoc]

/-- Frobenius norm invariance under left and right multiplication by column-orthonormal
matrices: if `Uᴴ * U = 1` and `Vᴴ * V = 1`, then `‖U * S * Vᴴ‖_F = ‖S‖_F`. -/
theorem matrixFrobNorm_orth_mul {m k l : ℕ}
    {U : Matrix (Fin m) (Fin k) ℂ} {V : Matrix (Fin m) (Fin l) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (S : Matrix (Fin k) (Fin l) ℂ) :
    Matrix.matrixFrobNorm (U * S * Vᴴ) = Matrix.matrixFrobNorm S := by
  have hprod : (U * S * Vᴴ)ᴴ * (U * S * Vᴴ) = V * (Sᴴ * S) * Vᴴ := by
    calc (U * S * Vᴴ)ᴴ * (U * S * Vᴴ)
        = (V * (Sᴴ * Uᴴ)) * (U * S * Vᴴ) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = V * (Sᴴ * ((Uᴴ * U) * (S * Vᴴ))) := by
          simp only [Matrix.mul_assoc]
      _ = V * (Sᴴ * S) * Vᴴ := by
          rw [hU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [← Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg (U * S * Vᴴ)),
    ← Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg S),
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    hprod, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- Commutativity of `phiA A τ` with `sylvesterOp A`:
`Φ_τ^A(A Z + Z Aᴴ) = A Φ_τ^A(Z) + Φ_τ^A(Z) Aᴴ`. -/
theorem phiA_sylvesterOp_comm (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    phiA A τ (sylvesterOp A Z) = sylvesterOp A (phiA A τ Z) := by
  rw [phiA_eq_frobenius_exp, phiA_eq_frobenius_exp, sylvesterOp_def, sylvesterOp_def]
  have hcommA : Commute A (NormedSpace.exp (τ • A)) :=
    (Commute.refl A).smul_right τ |>.exp_right
  have hcommAh : Commute Aᴴ (NormedSpace.exp (τ • Aᴴ)) :=
    (Commute.refl Aᴴ).smul_right τ |>.exp_right
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · calc NormedSpace.exp (τ • A) * (A * Z) * NormedSpace.exp (τ • Aᴴ)
        = (NormedSpace.exp (τ • A) * A) * Z * NormedSpace.exp (τ • Aᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = (A * NormedSpace.exp (τ • A)) * Z * NormedSpace.exp (τ • Aᴴ) := by
            rw [hcommA.symm.eq]
      _ = A * (NormedSpace.exp (τ • A) * Z * NormedSpace.exp (τ • Aᴴ)) := by
            simp only [Matrix.mul_assoc]
  · calc NormedSpace.exp (τ • A) * (Z * Aᴴ) * NormedSpace.exp (τ • Aᴴ)
        = NormedSpace.exp (τ • A) * Z * (Aᴴ * NormedSpace.exp (τ • Aᴴ)) := by
            simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp (τ • A) * Z * (NormedSpace.exp (τ • Aᴴ) * Aᴴ) := by
            rw [hcommAh.eq]
      _ = (NormedSpace.exp (τ • A) * Z * NormedSpace.exp (τ • Aᴴ)) * Aᴴ := by
            simp only [Matrix.mul_assoc]

/-- Derivative of `t ↦ phiA A t Z` in the Frobenius norm equals `sylvesterOp A (phiA A t Z)`. -/
theorem hasDerivAt_phiA (A Z : Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ phiA A s Z) (sylvesterOp A (phiA A t Z)) t := by
  simp_rw [phiA_eq_frobenius_exp]
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Aᴴ))
      (NormedSpace.exp (t • Aᴴ) * Aᴴ) t :=
    hasDerivAt_exp_smul_const Aᴴ t
  have hmul := (h1.mul_const Z).mul h2
  refine hmul.congr_deriv ?_
  simp only [sylvesterOp_def, Matrix.mul_assoc]

/-- Derivative of a composite flow `t ↦ phiA A (u t) (g t)` in the Frobenius norm. -/
theorem hasDerivWithinAt_phiA_comp (A : Matrix (Fin m) (Fin m) ℂ) {u : ℝ → ℝ} {u' : ℝ}
    {g : ℝ → Matrix (Fin m) (Fin m) ℂ} {g' : Matrix (Fin m) (Fin m) ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun x ↦ phiA A (u x) (g x))
      (phiA A (u t) (u' • sylvesterOp A (g t) + g')) s t := by
  simp_rw [phiA_eq_frobenius_exp]
  have h1 : HasDerivWithinAt (fun x ↦ NormedSpace.exp (u x • A))
      (u' • (NormedSpace.exp (u t • A) * A)) s t :=
    (hasDerivAt_exp_smul_const A (u t)).scomp_hasDerivWithinAt t hu
  have h2 : HasDerivWithinAt (fun x ↦ NormedSpace.exp (u x • Aᴴ))
      (u' • (Aᴴ * NormedSpace.exp (u t • Aᴴ))) s t :=
    (hasDerivAt_exp_smul_const' Aᴴ (u t)).scomp_hasDerivWithinAt t hu
  have hmul := (h1.mul hg).mul h2
  refine hmul.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [sylvesterOp_def]
  simp only [smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
  abel_nf

/-- Smoothness (`ContDiff ℝ 2`) of `t ↦ phiA A t Z` in the Frobenius norm. -/
theorem contDiff_phiA_time (A Z : Matrix (Fin m) (Fin m) ℂ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ phiA A s Z) := by
  simp_rw [phiA_eq_frobenius_exp]
  have h1 : ContDiff ℝ 2 (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_id.smul contDiff_const)
  have h2 : ContDiff ℝ 2 (fun s : ℝ ↦ NormedSpace.exp (s • Aᴴ)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_id.smul contDiff_const)
  exact (h1.mul contDiff_const).mul h2

/-- Commutativity of `phiA A τ` with interval integrals in the Frobenius norm. -/
theorem phiA_intervalIntegral_comm (A : Matrix (Fin m) (Fin m) ℂ) (τ a b : ℝ)
    (g : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hg : IntervalIntegrable g volume a b) :
    (∫ s in a..b, phiA A τ (g s)) = phiA A τ (∫ s in a..b, g s) := by
  let L : Matrix (Fin m) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    LinearMap.mkContinuous
      { toFun := phiA A τ
        map_add' := phiA_add_mat A τ
        map_smul' := fun c Z ↦ by
          change phiA A τ (c • Z) = c • phiA A τ Z
          simp only [← Complex.coe_smul, phiA_smul_mat] }
      (‖NormedSpace.exp (τ • A)‖ * ‖NormedSpace.exp (τ • Aᴴ)‖)
      fun Z ↦ by
        change ‖phiA A τ Z‖ ≤ _
        rw [phiA_eq_frobenius_exp]
        calc ‖NormedSpace.exp (τ • A) * Z * NormedSpace.exp (τ • Aᴴ)‖
            ≤ ‖NormedSpace.exp (τ • A) * Z‖ * ‖NormedSpace.exp (τ • Aᴴ)‖ :=
              norm_mul_le _ _
          _ ≤ (‖NormedSpace.exp (τ • A)‖ * ‖Z‖) * ‖NormedSpace.exp (τ • Aᴴ)‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖NormedSpace.exp (τ • A)‖ * ‖NormedSpace.exp (τ • Aᴴ)‖ * ‖Z‖ := by
              ring
  exact ContinuousLinearMap.intervalIntegral_comp_comm L hg

end FrobeniusFlow

/-- Extension of `Assumption1.stabilityBound` to `0 ≤ t` (including `t = 0`). -/
theorem Assumption1.stabilityBound_nonneg {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {t : ℝ} (ht : 0 ≤ t) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.matrixFrobNorm (phiA S.A t Z) ≤ Real.exp (A1.ω * t) * Matrix.matrixFrobNorm Z := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact A1.stabilityBound t ht_pos Z

end LinearFlowAnalysis

/-! ### 2. Nonlinear Flow Stability and Initial-Error Propagation `E^n_δ` -/

section StabilityAndErrDelta

variable {m r : ℕ}

/-- Gronwall Lipschitz stability for two classical solutions of `Ẋ₂ = G(t, X₂)` on `[a, b]`
satisfying a uniform Lipschitz bound `L ≥ 0` along the trajectories. -/
theorem nonlinearFlow_lipschitz_of_bound
    (G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ)
    {a b L : ℝ} (hab : a ≤ b)
    {X₂ Z₂ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hX_cont : open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc a b))
    (hX_deriv : open scoped Matrix.Norms.Frobenius in
      ∀ t ∈ Icc a b, HasDerivWithinAt X₂ (G t (X₂ t)) (Icc a b) t)
    (hZ_cont : open scoped Matrix.Norms.Frobenius in ContinuousOn Z₂ (Icc a b))
    (hZ_deriv : open scoped Matrix.Norms.Frobenius in
      ∀ t ∈ Icc a b, HasDerivWithinAt Z₂ (G t (Z₂ t)) (Icc a b) t)
    (hLip : ∀ t ∈ Icc a b,
      Matrix.matrixFrobNorm (G t (X₂ t) - G t (Z₂ t)) ≤ L * Matrix.matrixFrobNorm (X₂ t - Z₂ t)) :
    ∀ t ∈ Icc a b,
      Matrix.matrixFrobNorm (X₂ t - Z₂ t) ≤
        Real.exp (L * (t - a)) * Matrix.matrixFrobNorm (X₂ a - Z₂ a) := by
  open scoped Matrix.Norms.Frobenius in
  intro t ht
  have hsub_cont : ContinuousOn (fun s ↦ X₂ s - Z₂ s) (Icc a b) := hX_cont.sub hZ_cont
  have hsub_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt (fun u ↦ X₂ u - Z₂ u) (G s (X₂ s) - G s (Z₂ s)) s := fun s hs ↦
    ((hX_deriv s (Ioo_subset_Icc_self hs)).sub
      (hZ_deriv s (Ioo_subset_Icc_self hs))).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hbound : ∀ s ∈ Ioo a b, ‖G s (X₂ s) - G s (Z₂ s)‖ ≤ L * ‖X₂ s - Z₂ s‖ + 0 := by
    intro s hs
    simp only [← Matrix.matrixFrobNorm_eq_frobenius_norm, add_zero]
    exact hLip s (Ioo_subset_Icc_self hs)
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    ⟨le_rfl, hab⟩ hsub_cont hsub_deriv le_rfl hbound t ht
  rw [gronwallBound_ε0, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hgron
  simpa only [← Matrix.matrixFrobNorm_eq_frobenius_norm, mul_comm (Real.exp _)] using hgron

/-- Gronwall Lipschitz stability inside the `γ`-tube around `S.X(t)`. -/
theorem nonlinearFlow_lipschitz_of_tube {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {a b : ℝ} (hab : a ≤ b) (ha : S.t₀ ≤ a) (hb : b ≤ S.T)
    {X₂ Z₂ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hX_cont : open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc a b))
    (hX_deriv : open scoped Matrix.Norms.Frobenius in
      ∀ t ∈ Icc a b, HasDerivWithinAt X₂ (S.G t (X₂ t)) (Icc a b) t)
    (hX_tube : ∀ t ∈ Icc a b, Matrix.matrixFrobNorm (X₂ t - S.X t) ≤ A1.γ)
    (hZ_cont : open scoped Matrix.Norms.Frobenius in ContinuousOn Z₂ (Icc a b))
    (hZ_deriv : open scoped Matrix.Norms.Frobenius in
      ∀ t ∈ Icc a b, HasDerivWithinAt Z₂ (S.G t (Z₂ t)) (Icc a b) t)
    (hZ_tube : ∀ t ∈ Icc a b, Matrix.matrixFrobNorm (Z₂ t - S.X t) ≤ A1.γ) :
    ∀ t ∈ Icc a b,
      Matrix.matrixFrobNorm (X₂ t - Z₂ t) ≤
        Real.exp (A1.L * (t - a)) * Matrix.matrixFrobNorm (X₂ a - Z₂ a) :=
  nonlinearFlow_lipschitz_of_bound S.G hab hX_cont hX_deriv hZ_cont hZ_deriv
    fun t ht ↦ A1.gLipschitz t ⟨ha.trans ht.1, ht.2.trans hb⟩ (X₂ t) (Z₂ t)
      (hX_tube t ht) (hZ_tube t ht)

private lemma strangStepAt_lipschitz_of_bound {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    {t τ : ℝ} (hτ : 0 ≤ τ) {Z₁ Z₂ : Matrix (Fin m) (Fin m) ℂ}
    {X₂ W₂ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hX_init : X₂ t = phiA S.A (τ / 2) Z₁) (hX_end : X₂ (t + τ) = phiG t τ (phiA S.A (τ / 2) Z₁))
    (hX_cont : open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc t (t + τ)))
    (hX_deriv : open scoped Matrix.Norms.Frobenius in
      ∀ s ∈ Icc t (t + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc t (t + τ)) s)
    (hW_init : W₂ t = phiA S.A (τ / 2) Z₂) (hW_end : W₂ (t + τ) = phiG t τ (phiA S.A (τ / 2) Z₂))
    (hW_cont : open scoped Matrix.Norms.Frobenius in ContinuousOn W₂ (Icc t (t + τ)))
    (hW_deriv : open scoped Matrix.Norms.Frobenius in
      ∀ s ∈ Icc t (t + τ), HasDerivWithinAt W₂ (S.G s (W₂ s)) (Icc t (t + τ)) s)
    (hLip : ∀ s ∈ Icc t (t + τ),
      Matrix.matrixFrobNorm (S.G s (X₂ s) - S.G s (W₂ s)) ≤
        A1.L * Matrix.matrixFrobNorm (X₂ s - W₂ s)) :
    Matrix.matrixFrobNorm (strangStepAt S.A phiG t τ Z₁ - strangStepAt S.A phiG t τ Z₂) ≤
      Real.exp ((A1.L + A1.ω) * τ) * Matrix.matrixFrobNorm (Z₁ - Z₂) := by
  have hhalf : 0 ≤ τ / 2 := div_nonneg hτ (by norm_num)
  have h1 : Matrix.matrixFrobNorm
      (strangStepAt S.A phiG t τ Z₁ - strangStepAt S.A phiG t τ Z₂) ≤
      Real.exp (A1.ω * (τ / 2)) *
        Matrix.matrixFrobNorm
          (phiG t τ (phiA S.A (τ / 2) Z₁) - phiG t τ (phiA S.A (τ / 2) Z₂)) := by
    rw [strangStepAt_def, strangStepAt_def, ← phiA_sub_mat]
    exact A1.stabilityBound_nonneg hhalf _
  have h2 : Matrix.matrixFrobNorm
      (phiG t τ (phiA S.A (τ / 2) Z₁) - phiG t τ (phiA S.A (τ / 2) Z₂)) ≤
      Real.exp (A1.L * τ) *
        Matrix.matrixFrobNorm (phiA S.A (τ / 2) Z₁ - phiA S.A (τ / 2) Z₂) := by
    have hgron := nonlinearFlow_lipschitz_of_bound S.G (le_add_of_nonneg_right hτ)
      hX_cont hX_deriv hW_cont hW_deriv hLip (t + τ) ⟨le_add_of_nonneg_right hτ, le_rfl⟩
    simpa only [add_sub_cancel_left, hX_init, hX_end, hW_init, hW_end] using hgron
  have h3 : Matrix.matrixFrobNorm (phiA S.A (τ / 2) Z₁ - phiA S.A (τ / 2) Z₂) ≤
      Real.exp (A1.ω * (τ / 2)) * Matrix.matrixFrobNorm (Z₁ - Z₂) := by
    rw [← phiA_sub_mat]
    exact A1.stabilityBound_nonneg hhalf _
  calc Matrix.matrixFrobNorm (strangStepAt S.A phiG t τ Z₁ - strangStepAt S.A phiG t τ Z₂)
      ≤ Real.exp (A1.ω * (τ / 2)) *
          (Real.exp (A1.L * τ) *
            (Real.exp (A1.ω * (τ / 2)) * Matrix.matrixFrobNorm (Z₁ - Z₂))) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)) (Real.exp_pos _).le)
    _ = (Real.exp (A1.ω * (τ / 2)) * Real.exp (A1.ω * (τ / 2)) * Real.exp (A1.L * τ)) *
          Matrix.matrixFrobNorm (Z₁ - Z₂) := by ring
    _ = Real.exp ((A1.L + A1.ω) * τ) * Matrix.matrixFrobNorm (Z₁ - Z₂) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- One-step stability of `strangStepAt` when the two intermediate nonlinear flow trajectories
remain in the `γ`-tube around `S.X` on `[t, t + τ]`. -/
theorem strangStepAt_lipschitz_of_tube {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (_hphiG : IsNonlinearFlow S.G phiG)
    {t τ : ℝ} (hτ : 0 ≤ τ) (ht0 : S.t₀ ≤ t) (htT : t + τ ≤ S.T)
    {Z₁ Z₂ : Matrix (Fin m) (Fin m) ℂ}
    (hTube₁ : ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      X₂ t = phiA S.A (τ / 2) Z₁ ∧ X₂ (t + τ) = phiG t τ (phiA S.A (τ / 2) Z₁) ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc t (t + τ))) ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ s ∈ Icc t (t + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc t (t + τ)) s) ∧
      (∀ s ∈ Icc t (t + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ))
    (hTube₂ : ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      X₂ t = phiA S.A (τ / 2) Z₂ ∧ X₂ (t + τ) = phiG t τ (phiA S.A (τ / 2) Z₂) ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc t (t + τ))) ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ s ∈ Icc t (t + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc t (t + τ)) s) ∧
      (∀ s ∈ Icc t (t + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ)) :
    Matrix.matrixFrobNorm (strangStepAt S.A phiG t τ Z₁ - strangStepAt S.A phiG t τ Z₂) ≤
      Real.exp ((A1.L + A1.ω) * τ) * Matrix.matrixFrobNorm (Z₁ - Z₂) := by
  rcases hTube₁ with ⟨X₂, hX_init, hX_end, hX_cont, hX_deriv, hX_tube⟩
  rcases hTube₂ with ⟨W₂, hW_init, hW_end, hW_cont, hW_deriv, hW_tube⟩
  exact strangStepAt_lipschitz_of_bound A1 hτ hX_init hX_end hX_cont hX_deriv
    hW_init hW_end hW_cont hW_deriv
    fun s hs ↦ A1.gLipschitz s ⟨ht0.trans hs.1, hs.2.trans htT⟩ (X₂ s) (W₂ s)
      (hX_tube s hs) (hW_tube s hs)

/-- Propagation bound for `E^n_δ = S_τ^n(X⁰) - S_τ^n(Y⁰)` whenever all intermediate nonlinear
flow trajectories for `S_τ^k(X⁰)` and `S_τ^k(Y⁰)` remain in the `γ`-tube. -/
theorem errDelta_bound_of_tube {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG)
    {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} (hn : S.t₀ + (n : ℝ) * τ ≤ S.T)
    (hTubeX : ∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      let tk := S.t₀ + (k : ℝ) * τ
      let Wk := phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.X0)
      X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc tk (tk + τ))) ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
      (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ))
    (hTubeY : ∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      let tk := S.t₀ + (k : ℝ) * τ
      let Wk := phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.Y0)
      X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc tk (tk + τ))) ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
      (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ)) :
    Matrix.matrixFrobNorm (errDelta S phiG τ n) ≤
      Real.exp ((A1.L + A1.ω) * ((n : ℝ) * τ)) * S.delta := by
  induction n with
  | zero => simpa [errDelta_def] using S.hdelta
  | succ k ih =>
    have hkn : S.t₀ + (k : ℝ) * τ ≤ S.T := by
      have : (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ := by push_cast; nlinarith
      linarith
    have hih := ih hkn (fun j hj ↦ hTubeX j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hTubeY j (Nat.lt_succ_of_lt hj))
    have htk0 : S.t₀ ≤ S.t₀ + (k : ℝ) * τ := le_add_of_nonneg_right (by positivity)
    have htkT : S.t₀ + (k : ℝ) * τ + τ ≤ S.T := by
      simpa [Nat.cast_add, add_mul, one_mul, add_assoc] using hn
    have hstep := strangStepAt_lipschitz_of_tube A1 hphiG hτ htk0 htkT
      (hTubeX k (Nat.lt_succ_self k)) (hTubeY k (Nat.lt_succ_self k))
    rw [errDelta_def, strangIterate_succ, strangIterate_succ]
    calc Matrix.matrixFrobNorm
          (strangStepAt S.A phiG (S.t₀ + (k : ℝ) * τ) τ
              (strangIterate S.A phiG S.t₀ τ k S.X0) -
            strangStepAt S.A phiG (S.t₀ + (k : ℝ) * τ) τ
              (strangIterate S.A phiG S.t₀ τ k S.Y0))
        ≤ Real.exp ((A1.L + A1.ω) * τ) * Matrix.matrixFrobNorm (errDelta S phiG τ k) := hstep
      _ ≤ Real.exp ((A1.L + A1.ω) * τ) *
            (Real.exp ((A1.L + A1.ω) * ((k : ℝ) * τ)) * S.delta) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp ((A1.L + A1.ω) * (((k + 1 : ℕ) : ℝ) * τ)) * S.delta := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Horizon-uniform `E^n_δ` bound `‖E^n_δ‖_F ≤ exp (max (L + ω) 0 * (T - t₀)) * δ`. -/
theorem errDelta_bound_horizon_of_tube {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG)
    {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} (hn : S.t₀ + (n : ℝ) * τ ≤ S.T)
    (hTubeX : ∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      let tk := S.t₀ + (k : ℝ) * τ
      let Wk := phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.X0)
      X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc tk (tk + τ))) ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
      (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ))
    (hTubeY : ∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      let tk := S.t₀ + (k : ℝ) * τ
      let Wk := phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.Y0)
      X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc tk (tk + τ))) ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
      (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ)) :
    Matrix.matrixFrobNorm (errDelta S phiG τ n) ≤
      Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) * S.delta := by
  refine (errDelta_bound_of_tube A1 hphiG hτ hn hTubeX hTubeY).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) S.hdelta_nonneg
  calc (A1.L + A1.ω) * ((n : ℝ) * τ)
      ≤ max (A1.L + A1.ω) 0 * ((n : ℝ) * τ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max (A1.L + A1.ω) 0 * (S.T - S.t₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

/-- Unconditional `E^n_δ` propagation bound when `G` satisfies global `L`-Lipschitz continuity on
`[t₀, T]`. -/
theorem errDelta_bound_of_global_lipschitz {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG)
    (hGlobal : ∀ t ∈ Icc S.t₀ S.T, ∀ X₁ X₂ : Matrix (Fin m) (Fin m) ℂ,
      Matrix.matrixFrobNorm (S.G t X₁ - S.G t X₂) ≤ A1.L * Matrix.matrixFrobNorm (X₁ - X₂))
    {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} (hn : S.t₀ + (n : ℝ) * τ ≤ S.T) :
    Matrix.matrixFrobNorm (errDelta S phiG τ n) ≤
      Real.exp ((A1.L + A1.ω) * ((n : ℝ) * τ)) * S.delta := by
  induction n with
  | zero => simpa [errDelta_def] using S.hdelta
  | succ k ih =>
    have hkn : S.t₀ + (k : ℝ) * τ ≤ S.T := by
      have : (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ := by push_cast; nlinarith
      linarith
    have hih := ih hkn
    have htk0 : S.t₀ ≤ S.t₀ + (k : ℝ) * τ := le_add_of_nonneg_right (by positivity)
    have htkT : S.t₀ + (k : ℝ) * τ + τ ≤ S.T := by
      simpa [Nat.cast_add, add_mul, one_mul, add_assoc] using hn
    let tk := S.t₀ + (k : ℝ) * τ
    let Z₁ := strangIterate S.A phiG S.t₀ τ k S.X0
    let Z₂ := strangIterate S.A phiG S.t₀ τ k S.Y0
    rcases hphiG tk τ hτ (phiA S.A (τ / 2) Z₁) with ⟨X₂, hX0, hX1, hXc, hXd⟩
    rcases hphiG tk τ hτ (phiA S.A (τ / 2) Z₂) with ⟨W₂, hW0, hW1, hWc, hWd⟩
    have hstep := strangStepAt_lipschitz_of_bound A1 hτ hX0 hX1 hXc hXd hW0 hW1 hWc hWd
      fun s hs ↦ hGlobal s ⟨htk0.trans hs.1, hs.2.trans htkT⟩ _ _
    rw [errDelta_def, strangIterate_succ, strangIterate_succ]
    calc Matrix.matrixFrobNorm (strangStepAt S.A phiG tk τ Z₁ - strangStepAt S.A phiG tk τ Z₂)
        ≤ Real.exp ((A1.L + A1.ω) * τ) * Matrix.matrixFrobNorm (Z₁ - Z₂) := hstep
      _ ≤ Real.exp ((A1.L + A1.ω) * τ) *
            (Real.exp ((A1.L + A1.ω) * ((k : ℝ) * τ)) * S.delta) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp ((A1.L + A1.ω) * (((k + 1 : ℕ) : ℝ) * τ)) * S.delta := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

end StabilityAndErrDelta

/-! ### 3. Variation of Constants, Peano Midpoint Quadrature, and `C²` Regularity -/

section VariationOfConstantsAndPeano

variable {m r : ℕ}

/-- Variation-of-constants formula for any classical solution `X` of `Ẋ = A X + X Aᴴ + G(t, X)`
on `[t₀, T]` over any subinterval `[a, b] ⊆ [t₀, T]`. -/
theorem variation_of_constants_matrixOdeSol
    {A : Matrix (Fin m) (Fin m) ℂ}
    {G : ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    {t₀ T : ℝ} {X0 : Matrix (Fin m) (Fin m) ℂ} {X : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hX : IsMatrixOdeSol A G t₀ T X0 X)
    {a b : ℝ} (hab : a ≤ b) (ha : t₀ ≤ a) (hb : b ≤ T)
    (hG_cont : open scoped Matrix.Norms.Frobenius in
      ContinuousOn (fun t ↦ G t (X t)) (Icc a b)) :
    open scoped Matrix.Norms.Frobenius in
    X b = phiA A (b - a) (X a) +
      ∫ s in (0 : ℝ)..(b - a), phiA A ((b - a) - s) (G (a + s) (X (a + s))) := by
  open scoped Matrix.Norms.Frobenius in
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · rcases hX with ⟨_, hXc, hXd⟩
    let τ := b - a
    have hτ : 0 < τ := sub_pos.mpr hlt
    let h : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ phiA A (τ - s) (X (a + s))
    let h' : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ phiA A (τ - s) (G (a + s) (X (a + s)))
    have hX_shift_cont : ContinuousOn (fun s ↦ X (a + s)) (Icc 0 τ) :=
      hXc.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        ⟨ha.trans (le_add_of_nonneg_right hs.1), by linarith [hs.2]⟩
    have hexp_cont : ContinuousOn
        (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A)) (Icc 0 τ) :=
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 2)).continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
    have hexph_cont : ContinuousOn
        (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • Aᴴ)) (Icc 0 τ) :=
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 2)).continuous.comp
        ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
    have h_cont : ContinuousOn h (Icc 0 τ) := by
      simp only [h, phiA_eq_frobenius_exp]
      exact (hexp_cont.mul hX_shift_cont).mul hexph_cont
    have hG_shift_cont : ContinuousOn (fun s ↦ G (a + s) (X (a + s))) (Icc 0 τ) :=
      hG_cont.comp (continuous_const.add continuous_id).continuousOn fun s hs ↦
        ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩
    have h'_cont : ContinuousOn h' (Icc 0 τ) := by
      simp only [h', phiA_eq_frobenius_exp]
      exact (hexp_cont.mul hG_shift_cont).mul hexph_cont
    have h_deriv : ∀ s ∈ Ioo 0 τ, HasDerivAt h (h' s) s := by
      intro s hs
      have hu : HasDerivAt (fun u : ℝ ↦ τ - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub τ
      have has_in : a + s ∈ Ioo t₀ T :=
        ⟨lt_of_le_of_lt ha (lt_add_of_pos_right a hs.1),
          lt_of_lt_of_le (by linarith [hs.2]) hb⟩
      have hX_at : HasDerivAt X (sylvesterOp A (X (a + s)) + G (a + s) (X (a + s))) (a + s) :=
        (hXd (a + s) (Ioo_subset_Icc_self has_in)).hasDerivAt
          (Icc_mem_nhds has_in.1 has_in.2)
      have hadd : HasDerivAt (fun u : ℝ ↦ a + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add a
      have hg : HasDerivAt (fun u ↦ X (a + u))
          (sylvesterOp A (X (a + s)) + G (a + s) (X (a + s))) s := by
        have hcomp := hX_at.scomp s hadd
        rw [one_smul] at hcomp
        exact hcomp
      have hd := (hasDerivWithinAt_phiA_comp A hu.hasDerivWithinAt hg.hasDerivWithinAt
        (s := univ)).hasDerivAt Filter.univ_mem
      refine hd.congr_deriv ?_
      simp only [h', neg_one_smul, neg_add_cancel_left]
    have hint : IntervalIntegrable h' volume 0 τ :=
      h'_cont.intervalIntegrable_of_Icc hτ.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le h_cont h_deriv hint
    have h0 : h 0 = phiA A τ (X a) := by simp [h]
    have hτ_val : h τ = X b := by simp [h, τ]
    rw [hftc, hτ_val, h0, add_sub_cancel]

/-- Exact Peano midpoint quadrature identity on `[0, τ]` for `C²` matrix-valued functions with
kernel `s²/2` on `[0, τ/2]` and `(τ - s)²/2` on `[τ/2, τ]`. -/
theorem peano_midpoint_quadrature {τ : ℝ} (hτ : 0 ≤ τ)
    {f f' f'' : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hf : open scoped Matrix.Norms.Frobenius in
      ∀ s ∈ Icc 0 τ, HasDerivWithinAt f (f' s) (Icc 0 τ) s)
    (hf' : open scoped Matrix.Norms.Frobenius in
      ∀ s ∈ Icc 0 τ, HasDerivWithinAt f' (f'' s) (Icc 0 τ) s)
    (hf'' : open scoped Matrix.Norms.Frobenius in ContinuousOn f'' (Icc 0 τ)) :
    open scoped Matrix.Norms.Frobenius in
    (∫ s in (0 : ℝ)..τ, f s) =
      τ • f (τ / 2) +
        (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • f'' s) +
        (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • f'' s) := by
  open scoped Matrix.Norms.Frobenius in
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp
  have hf_cont : ContinuousOn f (Icc 0 τ) := fun s hs ↦ (hf s hs).continuousWithinAt
  have hf'_cont : ContinuousOn f' (Icc 0 τ) := fun s hs ↦ (hf' s hs).continuousWithinAt
  have hf_int1 : IntervalIntegrable f volume 0 (τ / 2) :=
    (hf_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hf_int2 : IntervalIntegrable f volume (τ / 2) τ :=
    (hf_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hf'_int1 : IntervalIntegrable f' volume 0 (τ / 2) :=
    (hf'_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hf'_int2 : IntervalIntegrable f' volume (τ / 2) τ :=
    (hf'_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hf''_int1 : IntervalIntegrable f'' volume 0 (τ / 2) :=
    (hf''.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hf''_int2 : IntervalIntegrable f'' volume (τ / 2) τ :=
    (hf''.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hibp1_a :
      (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • f'' s) =
        ((τ / 2) ^ 2 / 2) • f' (τ / 2) - ((0 : ℝ) ^ 2 / 2) • f' 0 -
          ∫ s in (0 : ℝ)..(τ / 2), s • f' s := by
    refine intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (u := fun s ↦ s ^ 2 / 2) (u' := fun s ↦ s) (v := f') (v' := f'')
      (fun s _ ↦ ?_) (fun s hs ↦ ?_) ?_ hf''_int1
    · have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const 2)
      exact hd.hasDerivWithinAt
    · rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ τ / 2)] at hs ⊢
      exact (hf' s ⟨hs.1, hs.2.trans (by linarith)⟩).mono (Icc_subset_Icc_right (by linarith))
    · exact continuous_id.continuousOn.intervalIntegrable_of_Icc (by linarith)
  have hibp1_b :
      (∫ s in (0 : ℝ)..(τ / 2), s • f' s) =
        (τ / 2) • f (τ / 2) - (0 : ℝ) • f 0 - ∫ s in (0 : ℝ)..(τ / 2), (1 : ℝ) • f s := by
    refine intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (u := fun s ↦ s) (u' := fun _ ↦ (1 : ℝ)) (v := f) (v' := f')
      (fun s _ ↦ (hasDerivAt_id s).hasDerivWithinAt) (fun s hs ↦ ?_)
      intervalIntegrable_const hf'_int1
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ τ / 2)] at hs ⊢
    exact (hf s ⟨hs.1, hs.2.trans (by linarith)⟩).mono (Icc_subset_Icc_right (by linarith))
  have hibp2_a :
      (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • f'' s) =
        ((τ - τ) ^ 2 / 2) • f' τ - ((τ - τ / 2) ^ 2 / 2) • f' (τ / 2) -
          ∫ s in (τ / 2)..τ, (-(τ - s)) • f' s := by
    refine intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (u := fun s ↦ (τ - s) ^ 2 / 2) (u' := fun s ↦ -(τ - s)) (v := f') (v' := f'')
      (fun s _ ↦ ?_) (fun s hs ↦ ?_) ?_ hf''_int2
    · have hsub : HasDerivAt (fun x : ℝ ↦ τ - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub τ
      have hsq : HasDerivAt (fun x : ℝ ↦ (τ - x) ^ 2 / 2) ((2 * (τ - s) ^ 1 * (-1)) / 2) s :=
        (hsub.pow 2).div_const 2
      refine hsq.hasDerivWithinAt.congr_deriv ?_
      ring
    · rw [uIcc_of_le (by linarith : τ / 2 ≤ τ)] at hs ⊢
      exact (hf' s ⟨(by linarith : (0 : ℝ) ≤ τ / 2).trans hs.1, hs.2⟩).mono
        (Icc_subset_Icc_left (by linarith))
    · exact (continuous_const.sub continuous_id).neg.continuousOn.intervalIntegrable_of_Icc
        (by linarith)
  have hibp2_b :
      (∫ s in (τ / 2)..τ, (-(τ - s)) • f' s) =
        (-(τ - τ)) • f τ - (-(τ - τ / 2)) • f (τ / 2) -
          ∫ s in (τ / 2)..τ, (1 : ℝ) • f s := by
    refine intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (u := fun s ↦ -(τ - s)) (u' := fun _ ↦ (1 : ℝ)) (v := f) (v' := f')
      (fun s _ ↦ ?_) (fun s hs ↦ ?_) intervalIntegrable_const hf'_int2
    · have hd : HasDerivAt (fun x : ℝ ↦ -(τ - x)) 1 s :=
        ((hasDerivAt_id' s).sub_const τ).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by ring)
      exact hd.hasDerivWithinAt
    · rw [uIcc_of_le (by linarith : τ / 2 ≤ τ)] at hs ⊢
      exact (hf s ⟨(by linarith : (0 : ℝ) ≤ τ / 2).trans hs.1, hs.2⟩).mono
        (Icc_subset_Icc_left (by linarith))
  have hsum : (∫ s in (0 : ℝ)..τ, f s) =
      (∫ s in (0 : ℝ)..(τ / 2), f s) + (∫ s in (τ / 2)..τ, f s) :=
    (intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2).symm
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_smul,
    sub_zero, sub_self, neg_zero, one_smul] at hibp1_a hibp1_b hibp2_a hibp2_b
  rw [hibp1_a, hibp1_b, hibp2_a, hibp2_b, hsum]
  have hcoe : (τ / 2) • f (τ / 2) + (τ / 2) • f (τ / 2) = τ • f (τ / 2) := by
    rw [← add_smul]; congr 1; ring
  have hcoeff1 : ((τ / 2) ^ 2 / 2) • f' (τ / 2) = ((τ - τ / 2) ^ 2 / 2) • f' (τ / 2) := by
    congr 1; ring
  have hcoeff2 : (-(τ - τ / 2)) • f (τ / 2) = -((τ / 2) • f (τ / 2)) := by
    rw [← neg_smul]; congr 1; ring
  rw [hcoeff1, hcoeff2]
  abel_nf
  rw [← hcoe]
  abel

/-- Exact second-order Taylor integral remainder identity for `C²` curves on `[0, τ]`:
`u τ = u 0 + τ • u' 0 + (τ^2 / 2) • u'' 0 + ∫ s in 0..τ, (τ - s) • (u'' s - u'' 0)`. -/
theorem taylor_order_two_integral {τ : ℝ} (hτ : 0 ≤ τ)
    {u u' u'' : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hu : open scoped Matrix.Norms.Frobenius in
      ∀ s ∈ Icc 0 τ, HasDerivWithinAt u (u' s) (Icc 0 τ) s)
    (hu' : open scoped Matrix.Norms.Frobenius in
      ∀ s ∈ Icc 0 τ, HasDerivWithinAt u' (u'' s) (Icc 0 τ) s)
    (hu'' : open scoped Matrix.Norms.Frobenius in ContinuousOn u'' (Icc 0 τ)) :
    open scoped Matrix.Norms.Frobenius in
    u τ = u 0 + τ • u' 0 + (τ ^ 2 / 2) • u'' 0 +
      ∫ s in (0 : ℝ)..τ, (τ - s) • (u'' s - u'' 0) := by
  open scoped Matrix.Norms.Frobenius in
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp
  have hu_cont : ContinuousOn u (Icc 0 τ) := fun s hs ↦ (hu s hs).continuousWithinAt
  have hu'_cont : ContinuousOn u' (Icc 0 τ) := fun s hs ↦ (hu' s hs).continuousWithinAt
  have hu'_int : IntervalIntegrable u' volume 0 τ := hu'_cont.intervalIntegrable_of_Icc hτ
  have hu''_int : IntervalIntegrable u'' volume 0 τ := hu''.intervalIntegrable_of_Icc hτ
  have hibp :
      (∫ s in (0 : ℝ)..τ, (τ - s) • u'' s) =
        (τ - τ) • u' τ - (τ - 0) • u' 0 - ∫ s in (0 : ℝ)..τ, (-1 : ℝ) • u' s := by
    refine intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (u := fun s ↦ τ - s) (u' := fun _ ↦ (-1 : ℝ)) (v := u') (v' := u'')
      (fun s _ ↦ ?_) (fun s hs ↦ ?_) intervalIntegrable_const hu''_int
    · simpa using ((hasDerivAt_id s).const_sub τ).hasDerivWithinAt
    · rw [uIcc_of_le hτ] at hs ⊢; exact hu' s hs
  have hftc : (∫ s in (0 : ℝ)..τ, u' s) = u τ - u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hu_cont
      (fun s hs ↦ (hu s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hu'_int
  have hconst_int : (∫ s in (0 : ℝ)..τ, (τ - s) • u'' 0) = (τ ^ 2 / 2) • u'' 0 := by
    have h1 : (∫ s in (0 : ℝ)..τ, (τ - s) • u'' 0) =
        (∫ s in (0 : ℝ)..τ, τ - s) • u'' 0 :=
      intervalIntegral.integral_smul_const (fun s ↦ τ - s) (u'' 0)
    have h2 : (∫ s in (0 : ℝ)..τ, τ - s) = τ ^ 2 / 2 := by
      have hd : ∀ s ∈ uIcc 0 τ,
          HasDerivAt (fun x ↦ τ * x - x ^ 2 / 2) (τ - s) s := fun s _ ↦ by
        have h := ((hasDerivAt_id s).const_mul τ).sub ((hasDerivAt_pow 2 s).div_const 2)
        refine h.congr_deriv ?_; ring
      have hint_poly := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ τ * x - x ^ 2 / 2) (f' := fun s ↦ τ - s) hd
        ((continuous_const.sub continuous_id).continuousOn.intervalIntegrable_of_Icc hτ)
      rw [hint_poly]; ring
    rw [h1, h2]
  have hsplit : (∫ s in (0 : ℝ)..τ, (τ - s) • (u'' s - u'' 0)) =
      (∫ s in (0 : ℝ)..τ, (τ - s) • u'' s) - (∫ s in (0 : ℝ)..τ, (τ - s) • u'' 0) := by
    simp_rw [smul_sub]
    exact intervalIntegral.integral_sub
      (((continuous_const.sub continuous_id).continuousOn.smul hu'').intervalIntegrable_of_Icc hτ)
      (((continuous_const.sub continuous_id).continuousOn.smul
        continuousOn_const).intervalIntegrable_of_Icc hτ)
  simp only [sub_self, zero_smul, sub_zero, zero_sub, neg_one_smul, intervalIntegral.integral_neg,
    sub_neg_eq_add] at hibp
  rw [hsplit, hibp, hftc, hconst_int]
  abel

/-- Smoothness (`ContDiffOn ℝ 2`) of the exact solution `S.X` and of `t ↦ S.G t (S.X t)` on
`[S.t₀, S.T]` under `Assumption1`. -/
theorem contDiffOn_exactSol_two {S : StandingHypotheses m r} (A1 : Assumption1 S) :
    open scoped Matrix.Norms.Frobenius in
    ContDiffOn ℝ 2 S.X (Icc S.t₀ S.T) ∧
      ContDiffOn ℝ 2 (fun t ↦ S.G t (S.X t)) (Icc S.t₀ S.T) := by
  open scoped Matrix.Norms.Frobenius in
  let tube : Set (ℝ × Matrix (Fin m) (Fin m) ℂ) :=
    {p | p.1 ∈ Icc S.t₀ S.T ∧ Matrix.matrixFrobNorm (p.2 - S.X p.1) ≤ A1.γ}
  have hmaps : MapsTo (fun t ↦ (t, S.X t)) (Icc S.t₀ S.T) tube := fun t ht ↦ by
    simp only [tube, mem_ofPred_eq, ht, sub_self, Matrix.matrixFrobNorm_zero, true_and]
    exact A1.hγ_pos.le
  rcases S.hX_sol with ⟨_, hXc, hXd⟩
  have hu : UniqueDiffOn ℝ (Icc S.t₀ S.T) := uniqueDiffOn_Icc S.ht₀T
  let sylCLM : Matrix (Fin m) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    LinearMap.mkContinuous
      { toFun := sylvesterOp S.A
        map_add' := sylvesterOp_add S.A
        map_smul' := fun c Z ↦ by
          change sylvesterOp S.A (c • Z) = c • sylvesterOp S.A Z
          simp only [← Complex.coe_smul, sylvesterOp_smul] }
      (‖S.A‖ + ‖S.Aᴴ‖)
      fun Z ↦ by
        change ‖sylvesterOp S.A Z‖ ≤ _
        rw [sylvesterOp_def]
        calc ‖S.A * Z + Z * S.Aᴴ‖
            ≤ ‖S.A * Z‖ + ‖Z * S.Aᴴ‖ := norm_add_le _ _
          _ ≤ ‖S.A‖ * ‖Z‖ + ‖Z‖ * ‖S.Aᴴ‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = (‖S.A‖ + ‖S.Aᴴ‖) * ‖Z‖ := by ring
  have hG_cont0 : ContinuousOn (fun t ↦ S.G t (S.X t)) (Icc S.t₀ S.T) :=
    A1.gSmooth.continuousOn.comp (continuousOn_id.prodMk hXc) hmaps
  have hX'_cont0 :
      ContinuousOn (fun t ↦ sylvesterOp S.A (S.X t) + S.G t (S.X t)) (Icc S.t₀ S.T) :=
    (sylCLM.continuous.comp_continuousOn hXc).add hG_cont0
  have hX_diff : DifferentiableOn ℝ S.X (Icc S.t₀ S.T) :=
    fun t ht ↦ (hXd t ht).differentiableWithinAt
  have hderiv_eq : ∀ t ∈ Icc S.t₀ S.T,
      derivWithin S.X (Icc S.t₀ S.T) t = sylvesterOp S.A (S.X t) + S.G t (S.X t) :=
    fun t ht ↦ (hXd t ht).derivWithin (hu.uniqueDiffWithinAt ht)
  have hX_C1 : ContDiffOn ℝ 1 S.X (Icc S.t₀ S.T) :=
    (contDiffOn_one_iff_derivWithin hu).mpr ⟨hX_diff, hX'_cont0.congr hderiv_eq⟩
  have hG_C1 : ContDiffOn ℝ 1 (fun t ↦ S.G t (S.X t)) (Icc S.t₀ S.T) :=
    (A1.gSmooth.of_le (by norm_num)).comp (contDiffOn_id.prodMk hX_C1) hmaps
  have hX'_C1 : ContDiffOn ℝ 1 (fun t ↦ sylvesterOp S.A (S.X t) + S.G t (S.X t)) (Icc S.t₀ S.T) :=
    (sylCLM.contDiff.comp_contDiffOn hX_C1).add hG_C1
  have hX_C2 : ContDiffOn ℝ 2 S.X (Icc S.t₀ S.T) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin hu]
    refine ⟨hX_diff, by simp, hX'_C1.congr hderiv_eq⟩
  have hG_C2 : ContDiffOn ℝ 2 (fun t ↦ S.G t (S.X t)) (Icc S.t₀ S.T) :=
    A1.gSmooth.comp (contDiffOn_id.prodMk hX_C2) hmaps
  exact ⟨hX_C2, hG_C2⟩

end VariationOfConstantsAndPeano

/-! ### 4. Harmonic Sum and Discrete Sum-Gronwall Helpers -/

section DiscreteBounds

/-- Sharp harmonic partial sum bound `∑ k ∈ Ico 1 m, (1 / k) ≤ 1 + log (m - 1)` for `2 ≤ m`. -/
theorem harmonic_sum_le_one_add_log_pred {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log ((m - 1 : ℕ) : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hm with hk | hk
    · have : k = 1 := by omega
      subst this; simp
    · have hk2 : 2 ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      have hih := ih hk2
      rw [Finset.sum_Ico_succ_top hk1]
      have hk_pos : (0 : ℝ) < k := by positivity
      have hkp_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        have : 1 ≤ k - 1 := by omega
        positivity
      have hlog : (1 : ℝ) / (k : ℝ) ≤
          Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) - (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤
            Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
          have :=
            Real.one_sub_inv_le_log_of_pos (x := (k : ℝ) / ((k - 1 : ℕ) : ℝ)) (by positivity)
          rwa [inv_div] at this
        have hdiff : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        have heq1 : (1 : ℝ) - (((k - 1 : ℕ) : ℝ) / (k : ℝ)) = (1 : ℝ) / (k : ℝ) := by
          rw [hdiff]; field_simp [hk_pos.ne']; ring
        have heq2 : Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) =
            Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) :=
          Real.log_div hk_pos.ne' hkp_pos.ne'
        linarith
      have hpred : (k + 1 - 1 : ℕ) = k := by omega
      rw [hpred]
      linarith

/-- Harmonic partial sum bound `∑ k ∈ Ico 1 m, (1 / k) ≤ 1 + log m` for `1 ≤ m`. -/
theorem harmonic_sum_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · refine (harmonic_sum_le_one_add_log_pred hm2).trans ?_
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      positivity
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    gcongr

/-- Logarithmic bound `1 + log n ≤ (1 + max (log D) 0) * (1 + |log τ|)` when `n * τ ≤ D`. -/
theorem one_add_log_le_of_mul_le {n : ℕ} (hn : 1 ≤ n) {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D)
    (hprod : (n : ℝ) * τ ≤ D) :
    1 + Real.log (n : ℝ) ≤ (1 + max (Real.log D) 0) * (1 + |Real.log τ|) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_le : (n : ℝ) ≤ D / τ := (le_div_iff₀ hτ).mpr hprod
  have hlog : Real.log (n : ℝ) ≤ Real.log D - Real.log τ := by
    calc Real.log (n : ℝ) ≤ Real.log (D / τ) := Real.log_le_log hn_pos hn_le
      _ = Real.log D - Real.log τ := Real.log_div hD.ne' hτ.ne'
  have hA : 0 ≤ max (Real.log D) 0 := le_max_right _ _
  have hB : 0 ≤ |Real.log τ| := abs_nonneg _
  have h1 : Real.log (n : ℝ) ≤ max (Real.log D) 0 + |Real.log τ| := by
    linarith [le_max_left (Real.log D) 0, neg_le_abs (Real.log τ)]
  nlinarith

/-- Discrete Gronwall inequality for cumulative-sum recurrences:
if `u j ≤ C * τ * (∑ k ∈ range j, u k) + B` for all `j ≤ n`, then `u n ≤ B * exp (C * n * τ)`. -/
theorem discrete_sum_gronwall {C τ B : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hB : 0 ≤ B)
    {u : ℕ → ℝ} {n : ℕ} (hu_nonneg : ∀ j ≤ n, 0 ≤ u j)
    (hrec : ∀ j ≤ n, u j ≤ C * τ * (∑ k ∈ Finset.range j, u k) + B) :
    u n ≤ B * Real.exp (C * ((n : ℝ) * τ)) := by
  let u' : ℕ → ℝ := fun j ↦ if j ≤ n then u j else 0
  have hu'_nonneg : ∀ j, 0 ≤ u' j := fun j ↦ by
    by_cases hj : j ≤ n
    · simpa [u', hj] using hu_nonneg j hj
    · simp [u', hj]
  let U : ℕ → ℝ := fun j ↦ C * τ * (∑ k ∈ Finset.range j, u' k) + B
  have hU_nonneg : ∀ j, 0 ≤ U j := fun j ↦
    add_nonneg (mul_nonneg (mul_nonneg hC hτ) (Finset.sum_nonneg fun _ _ ↦ hu'_nonneg _)) hB
  have hU_step : ∀ j ≥ 0, U (j + 1) ≤ (1 + C * τ) * U j + 0 := fun j _ ↦ by
    by_cases hj : j ≤ n
    · have hsum_eq : ∑ k ∈ Finset.range j, u' k = ∑ k ∈ Finset.range j, u k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := (Finset.mem_range.mp hk).le.trans hj
        simp [u', hk_le]
      have huj : u' j ≤ U j := by
        simpa [u', hj, U, hsum_eq] using hrec j hj
      calc U (j + 1) = U j + C * τ * u' j := by
            simp only [U, Finset.sum_range_succ]; ring
        _ ≤ U j + C * τ * U j := by
            gcongr
        _ = (1 + C * τ) * U j + 0 := by ring
    · have hu'j : u' j = 0 := by simp [u', hj]
      have hU_eq : U (j + 1) = U j := by
        simp [U, Finset.sum_range_succ, hu'j]
      rw [hU_eq, add_zero]
      have h1 : 1 ≤ 1 + C * τ := le_add_of_nonneg_right (mul_nonneg hC hτ)
      exact le_mul_of_one_le_left (hU_nonneg j) h1
  have hgron := discrete_gronwall (u := U) (b := fun _ ↦ 0) (c := fun _ ↦ C * τ)
    (hU_nonneg 0) hU_step (fun _ _ ↦ mul_nonneg hC hτ) (fun _ _ ↦ le_rfl) (Nat.zero_le n)
  have hU0 : U 0 = B := by simp [U]
  have hun : u n ≤ U n := by
    have hsum_eq : ∑ k ∈ Finset.range n, u' k = ∑ k ∈ Finset.range n, u k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [u', (Finset.mem_range.mp hk).le]
    simpa [U, hsum_eq] using hrec n le_rfl
  refine hun.trans (hgron.trans_eq ?_)
  rw [hU0]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.card_Ico, Nat.sub_zero,
    nsmul_eq_mul]
  congr 2; ring

end DiscreteBounds

/-! ### 5. Matrix Integral Bounds, Exact `C²` Bounds, and Tube Exit Containment -/

section TubeAndIntegralHelpers

open scoped Matrix.Norms.Frobenius

variable {m r : ℕ}

/-- Identity map from Frobenius-normed matrices to entrywise product-topology matrices is
continuous. -/
theorem continuous_frob_to_pi :
    @Continuous (Matrix (Fin m) (Fin m) ℂ) (Matrix (Fin m) (Fin m) ℂ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      instTopologicalSpaceMatrix id := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  refine LipschitzWith.continuous (K := 1) fun A B ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (Matrix.norm_apply_le_frobenius_norm (A - B) i j)

/-- Triangle inequality for finite sums under `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin m) ℂ) :
    Matrix.matrixFrobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Matrix.matrixFrobNorm (f i) := by
  simpa only [Matrix.matrixFrobNorm_eq_frobenius_norm] using norm_sum_le s f

/-- Frobenius norm bound for matrix-valued interval integrals from a real-valued dominating
integrable function `g`. -/
theorem matrixFrobNorm_integral_le {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → Matrix (Fin m) (Fin m) ℂ} {g : ℝ → ℝ}
    (hf : ∀ s ∈ Ioc a b, Matrix.matrixFrobNorm (f s) ≤ g s)
    (hg : IntervalIntegrable g volume a b) :
    Matrix.matrixFrobNorm (∫ s in a..b, f s) ≤ ∫ s in a..b, g s := by
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun s hs ↦ by
      simpa only [← Matrix.matrixFrobNorm_eq_frobenius_norm] using hf s hs)
    hg

/-- Constant-bound Frobenius norm estimate for matrix-valued interval integrals. -/
theorem matrixFrobNorm_integral_le_const {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hf : ∀ s ∈ Icc a b, Matrix.matrixFrobNorm (f s) ≤ C) :
    Matrix.matrixFrobNorm (∫ s in a..b, f s) ≤ C * (b - a) := by
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
    rw [uIoc_of_le hab] at hs
    simpa only [← Matrix.matrixFrobNorm_eq_frobenius_norm] using hf s (Ioc_subset_Icc_self hs)

/-- Any continuous matrix-valued curve on `[a, b]` is interval integrable under `FrobAnalysis`. -/
theorem frob_intervalIntegrable_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → Matrix (Fin m) (Fin m) ℂ} (hu : ContinuousOn u (Icc a b)) :
    IntervalIntegrable u volume a b :=
  hu.intervalIntegrable_of_Icc hab

/-- Linearity of interval integrals for sums of `FrobAnalysis`-integrable matrix functions. -/
theorem frob_integral_add {a b : ℝ} {f g : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  intervalIntegral.integral_add hf hg

/-- Linearity of interval integrals for differences of `FrobAnalysis`-integrable matrix
functions. -/
theorem frob_integral_sub {a b : ℝ} {f g : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ x in a..b, f x - g x) = (∫ x in a..b, f x) - ∫ x in a..b, g x :=
  intervalIntegral.integral_sub hf hg

/-- The linear Sylvester operator `Z ↦ A * Z + Z * Aᴴ` as a real continuous linear map under
the Frobenius norm. -/
noncomputable def sylvesterCLM (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
  LinearMap.mkContinuous
    { toFun := sylvesterOp A
      map_add' := sylvesterOp_add A
      map_smul' := fun c Z ↦ by
        change sylvesterOp A (c • Z) = c • sylvesterOp A Z
        simp only [← Complex.coe_smul, sylvesterOp_smul] }
    (‖A‖ + ‖Aᴴ‖)
    fun Z ↦ by
      change ‖sylvesterOp A Z‖ ≤ _
      rw [sylvesterOp_def]
      calc ‖A * Z + Z * Aᴴ‖
          ≤ ‖A * Z‖ + ‖Z * Aᴴ‖ := norm_add_le _ _
        _ ≤ ‖A‖ * ‖Z‖ + ‖Z‖ * ‖Aᴴ‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = (‖A‖ + ‖Aᴴ‖) * ‖Z‖ := by ring

/-- Evaluation lemma for `sylvesterCLM`. -/
@[simp]
theorem sylvesterCLM_apply (A Z : Matrix (Fin m) (Fin m) ℂ) :
    sylvesterCLM A Z = sylvesterOp A Z := by
  dsimp [sylvesterCLM]
  rfl

/-- Uniform Frobenius norm bound on `sylvesterOp S.A (S.X t)` over `[S.t₀, S.T]`. -/
theorem matrixFrobNorm_sylvester_exact_bound {S : StandingHypotheses m r} :
    ∃ M_AX : ℝ, 0 ≤ M_AX ∧
      ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)) ≤ M_AX := by
  have hX_cont : ContinuousOn S.X (Icc S.t₀ S.T) :=
    fun t ht ↦ (S.hX_sol.2.2 t ht).continuousWithinAt
  have hcont : ContinuousOn (fun t ↦ Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)))
      (Icc S.t₀ S.T) := by
    simp_rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
    exact ((sylvesterCLM S.A).continuous.comp_continuousOn hX_cont).norm
  have hne : (Icc S.t₀ S.T).Nonempty := ⟨S.t₀, left_mem_Icc.mpr S.ht₀T.le⟩
  obtain ⟨tMax, _, htMax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨Matrix.matrixFrobNorm (sylvesterOp S.A (S.X tMax)),
    Matrix.matrixFrobNorm_nonneg _, fun t ht ↦ htMax ht⟩

/-- Uniform `C²` bounds on the exact nonlinearity `t ↦ S.G t (S.X t)` over `[S.t₀, S.T]`. -/
theorem exact_nonlinearity_second_deriv_bound {S : StandingHypotheses m r} (A1 : Assumption1 S) :
    ∃ M_g1 M_g2 : ℝ, 0 ≤ M_g1 ∧ 0 ≤ M_g2 ∧
      ∃ g' g'' : ℝ → Matrix (Fin m) (Fin m) ℂ,
        (∀ t ∈ Icc S.t₀ S.T,
          HasDerivWithinAt (fun s ↦ S.G s (S.X s)) (g' t) (Icc S.t₀ S.T) t) ∧
        (∀ t ∈ Icc S.t₀ S.T, HasDerivWithinAt g' (g'' t) (Icc S.t₀ S.T) t) ∧
        ContinuousOn g'' (Icc S.t₀ S.T) ∧
        (∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (g' t) ≤ M_g1) ∧
        (∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (g'' t) ≤ M_g2) := by
  have hu : UniqueDiffOn ℝ (Icc S.t₀ S.T) := uniqueDiffOn_Icc S.ht₀T
  have hG_C2 : ContDiffOn ℝ 2 (fun t ↦ S.G t (S.X t)) (Icc S.t₀ S.T) :=
    (contDiffOn_exactSol_two A1).2
  let g : ℝ → Matrix (Fin m) (Fin m) ℂ := fun t ↦ S.G t (S.X t)
  let g' : ℝ → Matrix (Fin m) (Fin m) ℂ := derivWithin g (Icc S.t₀ S.T)
  let g'' : ℝ → Matrix (Fin m) (Fin m) ℂ := derivWithin g' (Icc S.t₀ S.T)
  have h1 : DifferentiableOn ℝ g (Icc S.t₀ S.T) ∧ ContDiffOn ℝ 1 g' (Icc S.t₀ S.T) := by
    have h := (contDiffOn_succ_iff_derivWithin hu).mp
      (by simpa only [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] using hG_C2)
    exact ⟨h.1, h.2.2⟩
  have h2 : DifferentiableOn ℝ g' (Icc S.t₀ S.T) ∧ ContinuousOn g'' (Icc S.t₀ S.T) :=
    (contDiffOn_one_iff_derivWithin hu).mp h1.2
  have hne : (Icc S.t₀ S.T).Nonempty := ⟨S.t₀, left_mem_Icc.mpr S.ht₀T.le⟩
  have hcont1 : ContinuousOn (fun t ↦ Matrix.matrixFrobNorm (g' t)) (Icc S.t₀ S.T) := by
    simp_rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
    exact h1.2.continuousOn.norm
  have hcont2 : ContinuousOn (fun t ↦ Matrix.matrixFrobNorm (g'' t)) (Icc S.t₀ S.T) := by
    simp_rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
    exact h2.2.norm
  obtain ⟨t1, _, ht1⟩ := isCompact_Icc.exists_isMaxOn hne hcont1
  obtain ⟨t2, _, ht2⟩ := isCompact_Icc.exists_isMaxOn hne hcont2
  refine ⟨Matrix.matrixFrobNorm (g' t1), Matrix.matrixFrobNorm (g'' t2),
    Matrix.matrixFrobNorm_nonneg _, Matrix.matrixFrobNorm_nonneg _, g', g'',
    fun t ht ↦ (h1.1 t ht).hasDerivWithinAt,
    fun t ht ↦ (h2.1 t ht).hasDerivWithinAt,
    continuous_frob_to_pi.comp_continuousOn h2.2,
    fun t ht ↦ ht1 ht, fun t ht ↦ ht2 ht⟩

/-- Increment bound on the exact solution `S.X b - S.X a` over `[a, b] ⊆ [S.t₀, S.T]`. -/
theorem exact_sol_diff_le {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {M_AX : ℝ}
    (hM_AX : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)) ≤ M_AX)
    {a b : ℝ} (hab : a ≤ b) (ha : S.t₀ ≤ a) (hb : b ≤ S.T) :
    Matrix.matrixFrobNorm (S.X b - S.X a) ≤ (M_AX + A1.B) * (b - a) := by
  have hX_cont : ContinuousOn S.X (Icc a b) :=
    fun t ht ↦ (S.hX_sol.2.2 t ⟨ha.trans ht.1, ht.2.trans hb⟩).continuousWithinAt.mono
      (Icc_subset_Icc ha hb)
  have hX_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt S.X (sylvesterOp S.A (S.X t) + S.G t (S.X t)) (Icc a b) t :=
    fun t ht ↦ (S.hX_sol.2.2 t ⟨ha.trans ht.1, ht.2.trans hb⟩).mono (Icc_subset_Icc ha hb)
  have hftc : S.X b - S.X a = ∫ t in a..b, (sylvesterOp S.A (S.X t) + S.G t (S.X t)) := by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hX_cont (fun t ht ↦ ?_)
        ?_).symm
      · exact (hX_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      · have hcont :
            ContinuousOn (fun t ↦ sylvesterOp S.A (S.X t) + S.G t (S.X t)) (Icc a b) := by
          have hg := A1.gSmooth.continuousOn.comp (continuousOn_id.prodMk hX_cont) fun t ht ↦ by
            refine ⟨⟨ha.trans ht.1, ht.2.trans hb⟩, ?_⟩
            simp [A1.hγ_pos.le]
          exact ((sylvesterCLM S.A).continuous.comp_continuousOn hX_cont).add hg
        exact (continuous_frob_to_pi.comp_continuousOn hcont).intervalIntegrable_of_Icc hab
  rw [hftc]
  refine matrixFrobNorm_integral_le_const hab fun t ht ↦ ?_
  have htS : t ∈ Icc S.t₀ S.T := ⟨ha.trans ht.1, ht.2.trans hb⟩
  exact (Matrix.matrixFrobNorm_add_le _ _).trans
    (add_le_add (hM_AX t htS) (A1.gBound t htS (S.X t) (by simp [A1.hγ_pos.le])))

/-- Linear semigroup drift estimate `‖Φ_t^A(Z) - Z‖_F ≤ t exp(max(ω, 0) t) ‖A Z + Z Aᴴ‖_F`. -/
theorem phiA_sub_self_le {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {t : ℝ} (ht : 0 ≤ t) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.matrixFrobNorm (phiA S.A t Z - Z) ≤
      t * Real.exp (max A1.ω 0 * t) * Matrix.matrixFrobNorm (sylvesterOp S.A Z) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hderiv : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun u ↦ phiA S.A u Z) (phiA S.A s (sylvesterOp S.A Z)) s := fun s _ ↦ by
    simpa only [phiA_sylvesterOp_comm] using hasDerivAt_phiA S.A Z s
  have hcont : ContinuousOn (fun s ↦ phiA S.A s (sylvesterOp S.A Z)) (Icc 0 t) :=
    continuous_frob_to_pi.comp_continuousOn
      ((contDiff_phiA_time S.A (sylvesterOp S.A Z)).continuous.continuousOn)
  have hftc : phiA S.A t Z - Z = ∫ s in (0 : ℝ)..t, phiA S.A s (sylvesterOp S.A Z) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s hs ↦ hderiv s (by rwa [uIcc_of_le ht] at hs)) (hcont.intervalIntegrable_of_Icc ht)
    simpa only [phiA_zero_time] using h.symm
  rw [hftc]
  have hbound : Matrix.matrixFrobNorm (∫ s in (0 : ℝ)..t, phiA S.A s (sylvesterOp S.A Z)) ≤
      (Real.exp (max A1.ω 0 * t) * Matrix.matrixFrobNorm (sylvesterOp S.A Z)) * (t - 0) := by
    refine matrixFrobNorm_integral_le_const ht fun s hs ↦ ?_
    refine (A1.stabilityBound_nonneg hs.1 _).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Matrix.matrixFrobNorm_nonneg _)
    calc A1.ω * s ≤ max A1.ω 0 * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1
      _ ≤ max A1.ω 0 * t := mul_le_mul_of_nonneg_left hs.2 (le_max_right _ _)
  simpa [sub_zero, mul_comm t _] using hbound.trans_eq (by ring)

/-- Real scalar homogeneity of `phiA`. -/
theorem phiA_smul_real (A : Matrix (Fin m) (Fin m) ℂ) (τ c : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    phiA A τ (c • Z) = c • phiA A τ Z := by
  simpa only [← Complex.coe_smul] using phiA_smul_mat A τ (c : ℂ) Z

/-- Continuity of `s ↦ phiA A (τ - s) (Z s)` when `Z` is continuous on `[a, b]`. -/
theorem continuousOn_phiA_sub_comp (A : Matrix (Fin m) (Fin m) ℂ) (τ : ℝ)
    {Z : ℝ → Matrix (Fin m) (Fin m) ℂ} {a b : ℝ}
    (hZ : ContinuousOn Z (Icc a b)) :
    ContinuousOn (fun s ↦ phiA A (τ - s) (Z s)) (Icc a b) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A)) (Icc a b) :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 2)).continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
  have h2 : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • Aᴴ)) (Icc a b) :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := 2)).continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
  have hprod : ContinuousOn (fun s ↦ phiA A (τ - s) (Z s)) (Icc a b) := by
    simp_rw [phiA_eq_frobenius_exp]
    exact (h1.mul hZ).mul h2
  exact continuous_frob_to_pi.comp_continuousOn hprod

/-- Integral representation of a tube-contained nonlinear subproblem solution on `[a, b]`. -/
theorem nonlinearFlow_integral_eq {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {a b : ℝ} (hab : a ≤ b) (ha : S.t₀ ≤ a) (hb : b ≤ S.T)
    {X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hX₂_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc a b) s)
    (hX₂_tube : ∀ s ∈ Icc a b, Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ) :
    X₂ b = X₂ a + ∫ s in a..b, S.G s (X₂ s) := by
  have hX₂_cont : ContinuousOn X₂ (Icc a b) := fun s hs ↦ (hX₂_deriv s hs).continuousWithinAt
  have hG_cont : ContinuousOn (fun s ↦ S.G s (X₂ s)) (Icc a b) := by
    have h := A1.gSmooth.continuousOn.comp (continuousOn_id.prodMk hX₂_cont) fun s hs ↦
      ⟨⟨ha.trans hs.1, hs.2.trans hb⟩, hX₂_tube s hs⟩
    exact continuous_frob_to_pi.comp_continuousOn h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hX₂_cont
    (fun s hs ↦ (hX₂_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hG_cont.intervalIntegrable_of_Icc hab)
  rw [hftc]; abel

/-- Shifted integral representation
`X₂ (tk + s) = X₂ tk + ∫ u in 0..s, S.G (tk + u) (X₂ (tk + u))` on `[0, s]`. -/
theorem nonlinearFlow_integral_shift_eq {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {tk s : ℝ} (hs : 0 ≤ s) (htk0 : S.t₀ ≤ tk) (htkT : tk + s ≤ S.T)
    {X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hX₂_deriv :
      ∀ u ∈ Icc tk (tk + s), HasDerivWithinAt X₂ (S.G u (X₂ u)) (Icc tk (tk + s)) u)
    (hX₂_tube : ∀ u ∈ Icc tk (tk + s), Matrix.matrixFrobNorm (X₂ u - S.X u) ≤ A1.γ) :
    X₂ (tk + s) = X₂ tk + ∫ u in (0 : ℝ)..s, S.G (tk + u) (X₂ (tk + u)) := by
  have h := nonlinearFlow_integral_eq A1 (le_add_of_nonneg_right hs) htk0 htkT hX₂_deriv hX₂_tube
  rw [h]
  congr 1
  have hshift :=
    intervalIntegral.integral_comp_add_left (fun u ↦ S.G u (X₂ u)) tk (a := 0) (b := s)
  simpa only [add_zero] using hshift.symm

/-- Exit-time tube containment for the nonlinear subproblem: if `‖X₂ t - X t‖_F ≤ γ/2` and
`τ (M_AX + 2 B) < γ/4`, then `‖X₂ s - X s‖_F ≤ 3γ/4` for all `s ∈ [t, t + τ]`. -/
theorem nonlinearFlow_tube_exit_containment {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {M_AX : ℝ}
    (hM_AX : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)) ≤ M_AX)
    {t τ : ℝ} (hτ : 0 < τ) (ht0 : S.t₀ ≤ t) (htT : t + τ ≤ S.T)
    {X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hX₂_init : X₂ t = W)
    (hX₂_deriv : ∀ s ∈ Icc t (t + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc t (t + τ)) s)
    (hInit : Matrix.matrixFrobNorm (W - S.X t) ≤ A1.γ / 2)
    (hStep : τ * (M_AX + 2 * A1.B) < A1.γ / 4) :
    ∀ s ∈ Icc t (t + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4 := by
  by_contra hnot
  push Not at hnot
  let Bbad : Set ℝ := {s ∈ Icc t (t + τ) | 3 * A1.γ / 4 < Matrix.matrixFrobNorm (X₂ s - S.X s)}
  have hBbad_ne : Bbad.Nonempty := by rcases hnot with ⟨s, hs1, hs2⟩; exact ⟨s, hs1, hs2⟩
  have hBbad_bdd : BddBelow Bbad := ⟨t, fun _ hs ↦ hs.1.1⟩
  let sStar : ℝ := sInf Bbad
  have hsStar_ge : t ≤ sStar := le_csInf hBbad_ne fun _ hs ↦ hs.1.1
  have hsStar_le : sStar ≤ t + τ := by
    rcases hBbad_ne with ⟨s₀, hs₀⟩
    exact (csInf_le hBbad_bdd hs₀).trans hs₀.1.2
  have hsStar_mem : sStar ∈ Icc t (t + τ) := ⟨hsStar_ge, hsStar_le⟩
  have hX₂_cont : ContinuousOn X₂ (Icc t (t + τ)) :=
    fun s hs ↦ (hX₂_deriv s hs).continuousWithinAt
  have hX_cont_sub : ContinuousOn S.X (Icc t (t + τ)) :=
    fun s hs ↦ (S.hX_sol.2.2 s ⟨ht0.trans hs.1, hs.2.trans htT⟩).continuousWithinAt.mono
      (Icc_subset_Icc ht0 htT)
  have hφ_cont : ContinuousOn (fun s ↦ Matrix.matrixFrobNorm (X₂ s - S.X s)) (Icc t (t + τ)) := by
    simp_rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
    exact (hX₂_cont.sub hX_cont_sub).norm
  have hle_below : ∀ s ∈ Ico t sStar, Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4 := by
    intro s hs; by_contra hgt; push Not at hgt
    exact (csInf_le hBbad_bdd ⟨⟨hs.1, hs.2.le.trans hsStar_le⟩, hgt⟩).not_gt hs.2
  have hsStar_gt : t < sStar := by
    rcases hsStar_ge.eq_or_lt with hEq | hlt
    · have h0_lt : Matrix.matrixFrobNorm (X₂ t - S.X t) < 3 * A1.γ / 4 := by
        rw [hX₂_init]; linarith [A1.hγ_pos]
      have hopen : {s ∈ Icc t (t + τ) | Matrix.matrixFrobNorm (X₂ s - S.X s) < 3 * A1.γ / 4} ∈
          𝓝[Icc t (t + τ)] t :=
        inter_mem self_mem_nhdsWithin
          ((hφ_cont t ⟨le_rfl, le_add_of_nonneg_right hτ.le⟩).preimage_mem_nhdsWithin
            (Iio_mem_nhds h0_lt))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hopen
      have hle_min : min (t + δ / 2) (t + τ) ≤ sStar := by
        refine le_csInf hBbad_ne fun s hs ↦ ?_
        by_contra hs_lt; push Not at hs_lt
        have hs_dist : dist s t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.1)]
          linarith [lt_of_lt_of_le hs_lt (min_le_left _ _)]
        exact ((hδ ⟨hs_dist, hs.1⟩).2).not_gt hs.2
      have hmin_gt : t < min (t + δ / 2) (t + τ) := lt_min (by linarith) (by linarith)
      linarith
    · exact hlt
  have hsStar_ge_34 : 3 * A1.γ / 4 ≤ Matrix.matrixFrobNorm (X₂ sStar - S.X sStar) := by
    by_contra hlt; push Not at hlt
    have hopen : {s ∈ Icc t (t + τ) | Matrix.matrixFrobNorm (X₂ s - S.X s) < 3 * A1.γ / 4} ∈
        𝓝[Icc t (t + τ)] sStar :=
      inter_mem self_mem_nhdsWithin
        ((hφ_cont sStar hsStar_mem).preimage_mem_nhdsWithin (Iio_mem_nhds hlt))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hopen
    have h_inf_ge : sStar + δ ≤ sStar := le_csInf hBbad_ne fun s hs ↦ by
      by_contra hlt_d; push Not at hlt_d
      have hs_dist : dist s sStar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hBbad_bdd hs))]
        linarith
      exact ((hδ ⟨hs_dist, hs.1⟩).2).not_gt hs.2
    linarith
  have hIcc_tube : ∀ s ∈ Icc t sStar, Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hsStar_le34 : Matrix.matrixFrobNorm (X₂ sStar - S.X sStar) ≤ 3 * A1.γ / 4 := by
        by_contra hgt; push Not at hgt
        have hopen :
            {s ∈ Icc t (t + τ) | 3 * A1.γ / 4 < Matrix.matrixFrobNorm (X₂ s - S.X s)} ∈
              𝓝[Icc t (t + τ)] sStar :=
          inter_mem self_mem_nhdsWithin
            ((hφ_cont sStar hsStar_mem).preimage_mem_nhdsWithin (Ioi_mem_nhds hgt))
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hopen
        let u := max t (sStar - δ / 2)
        have hu_mem : u ∈ Ico t sStar := ⟨le_max_left _ _, max_lt hsStar_gt (by linarith)⟩
        have hu_icc : u ∈ Icc t (t + τ) := ⟨hu_mem.1, hu_mem.2.le.trans hsStar_le⟩
        have hu_dist : dist u sStar < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_mem.2.le), neg_sub]
          have : sStar - δ / 2 ≤ u := le_max_right _ _
          linarith
        exact ((hδ ⟨hu_dist, hu_icc⟩).2).not_ge (hle_below u hu_mem)
      exact hsStar_le34.trans (by linarith [A1.hγ_pos])
    · exact (hle_below s ⟨hs.1, hlt⟩).trans (by linarith [A1.hγ_pos])
  have hsub : Icc t sStar ⊆ Icc t (t + τ) := Icc_subset_Icc_right hsStar_le
  have hX₂_diff : X₂ sStar = X₂ t + ∫ s in t..sStar, S.G s (X₂ s) :=
    nonlinearFlow_integral_eq A1 hsStar_ge ht0 (hsStar_le.trans htT)
      (fun s hs ↦ (hX₂_deriv s (hsub hs)).mono hsub) hIcc_tube
  have hX₂_move : Matrix.matrixFrobNorm (X₂ sStar - X₂ t) ≤ A1.B * (sStar - t) := by
    rw [hX₂_diff, add_sub_cancel_left]
    exact matrixFrobNorm_integral_le_const hsStar_ge fun s hs ↦
      A1.gBound s ⟨ht0.trans hs.1, (hs.2.trans hsStar_le).trans htT⟩ (X₂ s) (hIcc_tube s hs)
  have hX_move : Matrix.matrixFrobNorm (S.X sStar - S.X t) ≤ (M_AX + A1.B) * (sStar - t) :=
    exact_sol_diff_le A1 hM_AX hsStar_ge ht0 (hsStar_le.trans htT)
  have htri : Matrix.matrixFrobNorm (X₂ sStar - S.X sStar) ≤
      Matrix.matrixFrobNorm (X₂ sStar - X₂ t) + Matrix.matrixFrobNorm (X₂ t - S.X t) +
        Matrix.matrixFrobNorm (S.X sStar - S.X t) := by
    have hsplit :
        X₂ sStar - S.X sStar = (X₂ sStar - X₂ t) + (X₂ t - S.X t) - (S.X sStar - S.X t) := by
      abel
    have hrev : Matrix.matrixFrobNorm (-(S.X sStar - S.X t)) =
        Matrix.matrixFrobNorm (S.X sStar - S.X t) := Matrix.matrixFrobNorm_neg _
    calc Matrix.matrixFrobNorm (X₂ sStar - S.X sStar)
        = Matrix.matrixFrobNorm
            ((X₂ sStar - X₂ t) + (X₂ t - S.X t) + -(S.X sStar - S.X t)) := by
          rw [hsplit, sub_eq_add_neg]
      _ ≤ Matrix.matrixFrobNorm ((X₂ sStar - X₂ t) + (X₂ t - S.X t)) +
            Matrix.matrixFrobNorm (-(S.X sStar - S.X t)) := Matrix.matrixFrobNorm_add_le _ _
      _ ≤ Matrix.matrixFrobNorm (X₂ sStar - X₂ t) + Matrix.matrixFrobNorm (X₂ t - S.X t) +
            Matrix.matrixFrobNorm (S.X sStar - S.X t) := by
          rw [hrev]; exact add_le_add (Matrix.matrixFrobNorm_add_le _ _) le_rfl
  have hMAX_nn : 0 ≤ M_AX :=
    (Matrix.matrixFrobNorm_nonneg _).trans (hM_AX S.t₀ (left_mem_Icc.mpr S.ht₀T.le))
  have hstep_le : (M_AX + 2 * A1.B) * (sStar - t) ≤ τ * (M_AX + 2 * A1.B) := by
    have hnn : 0 ≤ M_AX + 2 * A1.B := by linarith [A1.hB_nonneg]
    calc (M_AX + 2 * A1.B) * (sStar - t)
        ≤ (M_AX + 2 * A1.B) * τ := mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = τ * (M_AX + 2 * A1.B) := mul_comm _ _
  have htotal : Matrix.matrixFrobNorm (X₂ sStar - S.X sStar) < 3 * A1.γ / 4 := by
    calc Matrix.matrixFrobNorm (X₂ sStar - S.X sStar)
        ≤ A1.B * (sStar - t) + A1.γ / 2 + (M_AX + A1.B) * (sStar - t) := by
          refine htri.trans (add_le_add (add_le_add hX₂_move ?_) hX_move)
          rwa [hX₂_init]
      _ = A1.γ / 2 + (M_AX + 2 * A1.B) * (sStar - t) := by ring
      _ ≤ A1.γ / 2 + τ * (M_AX + 2 * A1.B) := by gcongr
      _ < A1.γ / 2 + A1.γ / 4 := by gcongr
      _ = 3 * A1.γ / 4 := by ring
  linarith

end TubeAndIntegralHelpers

end Papers.arxiv_2602_07437

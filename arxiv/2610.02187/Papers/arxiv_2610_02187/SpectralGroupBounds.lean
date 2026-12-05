module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02187.ComplexPerturbations

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Stable and Unstable Spectral Group Bounds

This module formalizes the spectral-group estimates (`\eqref{eq:app-group}`) from Appendix G of
Peregudin and Dinh (`arXiv:2610.02187v1`):

1. **Stable spectral group bound**: polynomial transfer and Parseval energy estimates for a
   monic factor `p_s` whose roots all lie strictly inside the open unit disk.
2. **Unstable spectral group bound**: unit-circle contour integral resolvent argument combining
   the complex actuator gain bound with exponential decay of the closed-loop Schur matrix for a
   factor `p_u` whose roots all lie strictly outside the closed unit disk.

## Main declarations

- `stable_group_bound`: groupwise bound `\eqref{eq:app-group}` for a monic polynomial factor with
  all roots inside the open unit disk.
- `unstable_group_bound`: groupwise bound `\eqref{eq:app-group}` for a polynomial factor with all
  roots strictly outside the closed unit disk.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`), Appendix G
(`\label{app:boundary}`, `\eqref{eq:app-group}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Stable and Unstable Spectral Group Bounds -/

section SpectralGroupBounds

/-- Groupwise estimate (`\eqref{eq:app-group}`, Appendix G) for a monic polynomial `ps` whose roots
all lie strictly inside the open unit disk: if `vᵀ ps(A) = 0` and `‖φ_{ps}(z)‖₂ ≤ β₀ |ps(z)|` on
`|z| = 1`, then `ε ‖v‖₂ ≤ √m β₀ (∑_{k < deg ps} ‖vᵀ A^k B‖₂²)^{1/2}`. -/
theorem stable_group_bound {n m T : ℕ} [NeZero n] (hT : 1 ≤ T)
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ} (hπ : IsCausalPolicy π)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (hcert : IsCertifiedLevel 0 T π A B eps)
    {ps : Polynomial ℂ} (hps : ps.Monic)
    (hroots : ∀ μ : ℂ, ps.IsRoot μ → ‖μ‖ < 1)
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → l2VecNormC (phiVec ps z) ≤ β₀ * ‖ps.eval z‖)
    {v : Fin n → ℂ} (hv : v ᵥ* Polynomial.aeval (A.map Complex.ofRealHom) ps = 0) :
    eps * l2VecNormC v ≤
      Real.sqrt m * β₀ * Real.sqrt (∑ k : Fin ps.natDegree,
        l2VecNormC (v ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) ^ 2) := by
  have heps0 : 0 ≤ eps := (isCertifiedLevel_iff.mp hcert).1
  obtain ⟨⟨x0, xTilde0, U0⟩, hrun, -⟩ := existsUnique_physicalRun hπ A B 0 0
  dsimp only at hrun
  have hrun' := isPhysicalRun_iff.mp hrun
  have hxTilde : xTilde0 = x0 := by rw [hrun'.2.1, add_zero]
  have hx0_traj : x0 = stateTrajMat A B U0 0 := eq_stateTrajMat_zero_of_isPhysicalRun hrun
  have hcompat := (isCertifiedLevel_iff.mp hcert).2 0 0 x0 xTilde0 U0 hrun
    (by rw [norm_zero]; positivity) (by rw [norm_zero]; simp)
  rw [hxTilde, zero_mul, zero_mul,
    compatibilitySet_zero_eq_algCompatibilitySet (eps * Real.sqrt T) hrun'.1 U0] at hcompat
  have hdyn0 : nextBlock x0 = A * prevBlock x0 + B * U0 := by
    simpa only [add_zero] using hrun'.2.2.2
  have hmargin_lt :=
    (isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit
      (mul_nonneg heps0 (Real.sqrt_nonneg _)) hdyn0).mp hcompat
  have hB_tr : ∀ z : ℂ, ‖z‖ = 1 →
      ‖1 - (0 : ℂ) * z‖ * l2VecNormC (phiVec ps z) / ‖ps.eval z‖ ≤ β₀ := fun z hz ↦ by
    have hpz_ne : ps.eval z ≠ 0 := fun hpz0 ↦ by
      linarith [hroots z (Polynomial.IsRoot.def.mpr hpz0)]
    simp only [zero_mul, sub_zero, norm_one, one_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr hpz_ne)).mpr (hbound z hz)
  have hpencil := recordMargin_mul_le_pencil (prevBlock x0) (nextBlock x0) (star v) 0 (by simp)
  rw [l2VecNormC_star] at hpencil
  have hpencil_eq :
      (fun t : Fin T ↦ ∑ i : Fin n, star ((star v) i) *
        ((prevBlock x0 i t : ℂ) - (0 : ℂ) * (nextBlock x0 i t : ℂ))) =
      ((prevBlock (stateTrajMat A B U0 0)).map Complex.ofRealHom)ᵀ *ᵥ v -
        (0 : ℂ) • (((nextBlock (stateTrajMat A B U0 0)).map Complex.ofRealHom)ᵀ *ᵥ v) := by
    ext t; simp [hx0_traj, mulVec, dotProduct, mul_comm]
  rw [hpencil_eq] at hpencil
  have hpars := parseval_projected_traj_le_rowNorms A B U0 hps hroots hv 0 hβ₀.le hB_tr
  have hU_col := (isCausalPolicy_iff.mp hπ).1 xTilde0
  rw [← hrun'.2.2.1] at hU_col
  have hU_frob : frobeniusNormC (U0.map Complex.ofRealHom) ≤ Real.sqrt m * Real.sqrt T := by
    rw [frobeniusNormC_map_ofReal, frobeniusNorm_def, ← Real.sqrt_mul (Nat.cast_nonneg m)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin m, ∑ t : Fin T, U0 i t ^ 2
        ≤ ∑ _i : Fin m, ∑ _t : Fin T, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ by
            have hi : |U0 i t| ≤ 1 := by
              simpa only [colVec_apply, Real.norm_eq_abs] using
                (norm_le_pi_norm (colVec U0 t) i).trans (hU_col t)
            nlinarith [sq_abs (U0 i t), abs_nonneg (U0 i t)]
      _ = (m : ℝ) * (T : ℝ) := by simp
  let S_row := Real.sqrt (∑ k : Fin ps.natDegree,
    l2VecNormC (v ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) ^ 2)
  have hcomb : (eps * l2VecNormC v) * Real.sqrt T ≤ (Real.sqrt m * β₀ * S_row) * Real.sqrt T := by
    calc (eps * l2VecNormC v) * Real.sqrt T
        = (eps * Real.sqrt T) * l2VecNormC v := by ring
      _ ≤ recordMargin (prevBlock x0) (nextBlock x0) * l2VecNormC v :=
          mul_le_mul_of_nonneg_right hmargin_lt.le (l2VecNormC_nonneg v)
      _ ≤ β₀ * S_row * frobeniusNormC (U0.map Complex.ofRealHom) := hpencil.trans hpars
      _ ≤ β₀ * S_row * (Real.sqrt m * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left hU_frob (by positivity)
      _ = (Real.sqrt m * β₀ * S_row) * Real.sqrt T := by ring
  exact le_of_mul_le_mul_right hcomb (Real.sqrt_pos.mpr (by positivity))

private lemma exists_certificate_on_input_ball_of_isCertifiedLevel {n m T : ℕ}
    [NeZero m]
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ} (hπ : IsCausalPolicy π)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (hcert : IsCertifiedLevel 0 T π A B eps) (heps : 0 < eps) :
    ∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      P.PosDef ∧ (A + B * K).IsSchurStable ∧
      ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖E‖ ≤ eps / Real.sqrt m →
        (P - ((A + B * K) + E * K)ᵀ * P * ((A + B * K) + E * K)).PosDef := by
  obtain ⟨⟨x0, xTilde0, U0⟩, hrun, -⟩ := existsUnique_physicalRun hπ A B 0 0
  dsimp only at hrun
  have hrun' := isPhysicalRun_iff.mp hrun
  have hxTilde : xTilde0 = x0 := by rw [hrun'.2.1, add_zero]
  have hcompat := (isCertifiedLevel_iff.mp hcert).2 0 0 x0 xTilde0 U0 hrun
    (by rw [norm_zero]; positivity) (by rw [norm_zero]; simp)
  obtain ⟨_, K, P, hKP⟩ := isCertifiable_iff.mp hcompat
  have hU_col := (isCausalPolicy_iff.mp hπ).1 xTilde0
  rw [← hrun'.2.2.1] at hU_col
  have hU_norm : ‖U0‖ ≤ Real.sqrt m * Real.sqrt T := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    exact l2OpNorm_le_sqrt_mul_of_col_supNorm_le_one U0 hU_col
  have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hmem_ball : ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖E‖ ≤ eps / Real.sqrt m →
      (A, B + E) ∈ compatibilitySet (eps * Real.sqrt T) (0 * eps * Real.sqrt T) xTilde0 U0 := by
    intro E hE
    refine mem_compatibilitySet_iff.mpr ⟨x0, -(E * U0), 0, hrun'.1, ?_, by rw [hxTilde, add_zero],
      ?_, by simp⟩
    · calc nextBlock x0 = A * prevBlock x0 + B * U0 + 0 := hrun'.2.2.2
        _ = A * prevBlock x0 + (B + E) * U0 + -(E * U0) := by rw [Matrix.add_mul]; abel
    · calc ‖-(E * U0)‖ = ‖E * U0‖ := norm_neg _
        _ ≤ ‖E‖ * ‖U0‖ := Matrix.l2_opNorm_mul E U0
        _ ≤ (eps / Real.sqrt m) * (Real.sqrt m * Real.sqrt T) :=
            mul_le_mul hE hU_norm (norm_nonneg _) (by positivity)
        _ = eps * Real.sqrt T := by field_simp [hm_pos.ne']
  have h0_mem : (A, B) ∈
      compatibilitySet (eps * Real.sqrt T) (0 * eps * Real.sqrt T) xTilde0 U0 := by
    have hball := hmem_ball 0 (by simp only [norm_zero]; positivity)
    rwa [add_zero] at hball
  refine ⟨K, P, (isCertificate_iff.mp hKP).1, hKP.isSchurStable h0_mem, fun E hE ↦ ?_⟩
  have hpos := (isCertificate_iff.mp hKP).2 (A, B + E) (hmem_ball E hE)
  rwa [show A + (B + E) * K = (A + B * K) + E * K by rw [Matrix.add_mul, add_assoc]] at hpos

private lemma exists_l2OpNorm_pow_le_of_isSchurStable {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSchurStable) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, ‖(D.map Complex.ofRealHom) ^ t‖ ≤ C * γ ^ t := by
  obtain ⟨M, hM, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hD
  simp_rw [← l2VecNorm_def] at hbound
  let Dc := D.map Complex.ofRealHom
  refine ⟨2 * M, by positivity, γ, hγ, fun t ↦ ?_⟩
  have hmap_pow : Dc ^ t = (D ^ t).map Complex.ofRealHom := by
    induction t with
    | zero => ext i j; simp [Dc, Matrix.one_apply]
    | succ t ih =>
      rw [pow_succ, ih, pow_succ]
      ext i j; simp [Dc, Matrix.mul_apply, Complex.ofRealHom_eq_coe]
  refine l2OpNormC_le_of_mulVec (by have := hγ.1; positivity) fun xc ↦ ?_
  let u : Fin n → ℝ := fun i ↦ (xc.ofLp i).re
  let w : Fin n → ℝ := fun i ↦ (xc.ofLp i).im
  have hu_le : l2VecNorm u ≤ ‖xc‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [l2VecNorm_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg (xc.ofLp i).im]
  have hw_le : l2VecNorm w ≤ ‖xc‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [l2VecNorm_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg (xc.ofLp i).re]
  have hdecomp : (Dc ^ t) *ᵥ xc.ofLp =
      (fun i : Fin n ↦ (((D ^ t) *ᵥ u) i : ℂ)) +
        Complex.I • (fun i : Fin n ↦ (((D ^ t) *ᵥ w) i : ℂ)) := by
    ext i; rw [hmap_pow]
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.re_add_im (xc.ofLp j)]; dsimp only [u, w]; ring
  rw [← l2VecNormC_def, hdecomp, l2VecNormC_def]
  have htri := norm_add_le
    (WithLp.toLp 2 (fun i : Fin n ↦ (((D ^ t) *ᵥ u) i : ℂ)))
    (Complex.I • WithLp.toLp 2 (fun i : Fin n ↦ (((D ^ t) *ᵥ w) i : ℂ)))
  have hreal_norm (y : Fin n → ℝ) :
      ‖(WithLp.toLp 2 (fun i : Fin n ↦ (y i : ℂ)) : EuclideanSpace ℂ (Fin n))‖ = l2VecNorm y := by
    refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (l2VecNorm_nonneg y) ?_)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
    · rw [EuclideanSpace.norm_sq_eq, l2VecNorm_sq]; simp [Real.norm_eq_abs, sq_abs]
    · rw [EuclideanSpace.norm_sq_eq, l2VecNorm_sq]; simp [Real.norm_eq_abs, sq_abs]
  rw [norm_smul, Complex.norm_I, one_mul, hreal_norm, hreal_norm] at htri
  have hbu := (hbound t u).trans (mul_le_mul_of_nonneg_left hu_le (by have := hγ.1; positivity))
  have hbw := (hbound t w).trans (mul_le_mul_of_nonneg_left hw_le (by have := hγ.1; positivity))
  have hγ0 : 0 ≤ γ := hγ.1.le
  calc ‖(WithLp.toLp 2 ((fun i ↦ (((D ^ t) *ᵥ u) i : ℂ)) +
          Complex.I • fun i ↦ (((D ^ t) *ᵥ w) i : ℂ)) : EuclideanSpace ℂ (Fin n))‖
      ≤ l2VecNorm ((D ^ t) *ᵥ u) + l2VecNorm ((D ^ t) *ᵥ w) := htri
    _ ≤ M * γ ^ t * ‖xc‖ + M * γ ^ t * ‖xc‖ := add_le_add hbu hbw
    _ = 2 * M * γ ^ t * ‖xc‖ := by ring

private lemma circleIntegral_unstable_poly_resolvent_eq_zero {n : ℕ}
    (Ac : Matrix (Fin n) (Fin n) ℂ) {pu : Polynomial ℂ}
    (hroots : ∀ μ : ℂ, pu.IsRoot μ → 1 < ‖μ‖) (v : Fin n → ℂ) :
    (∮ z in C(0, 1), (pu.eval z)⁻¹ •
      (v ᵥ* ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k z • Ac ^ k)) = 0 := by
  let Ru : ℂ → (Fin n → ℂ) := fun z ↦
    (pu.eval z)⁻¹ • (v ᵥ* ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k z • Ac ^ k)
  have hdiff_on : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ Ru z := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hpz_ne : pu.eval z ≠ 0 := fun hpz0 ↦ by
      linarith [hroots z (Polynomial.IsRoot.def.mpr hpz0)]
    rw [differentiableAt_pi]
    intro j
    have hrow_diff : DifferentiableAt ℂ
        (fun w ↦ (v ᵥ* ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k w • Ac ^ k) j) z := by
      have heq :
          (fun w ↦ (v ᵥ* ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k w • Ac ^ k) j) =
          fun w ↦ ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k w * (v ᵥ* Ac ^ k) j := by
        ext w
        rw [Matrix.vecMul_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
      rw [heq]; simp_rw [phiCoeff_def]; fun_prop
    exact (pu.differentiable.differentiableAt.inv hpz_ne).mul hrow_diff
  refine DiffContOnCl.circleIntegral_eq_zero zero_le_one ⟨?_, ?_⟩
  · exact fun z hz ↦ (hdiff_on z (Metric.ball_subset_closedBall hz)).differentiableWithinAt
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun z hz ↦ (hdiff_on z hz).continuousAt.continuousWithinAt

private lemma continuous_matrix_det {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det) := by
  have heq : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i := by
    ext M; exact Matrix.det_apply M
  rw [heq]; fun_prop

private lemma continuousAt_matrix_inv_of_isUnit {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℂ}
    (hM₀ : IsUnit M₀) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M⁻¹) M₀ := by
  have hdet0 : M₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M₀).mp hM₀)
  have heq : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M⁻¹) = fun M ↦ M.det⁻¹ • M.adjugate := by
    ext M i j; simp [Matrix.inv_def]
  rw [heq]
  have hadj_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.adjugate) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.adjugate_apply]
    have hupd : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.updateRow j (Pi.single i 1)) := by
      refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      by_cases ha : a = j
      · subst ha; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne ha]; fun_prop
    exact continuous_matrix_det.comp hupd
  exact (continuous_matrix_det.continuousAt.inv₀ hdet0).smul hadj_cont.continuousAt

private lemma intervalIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hsub := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s hsub using 1; ext θ; simp
    rw [show (fun θ ↦ ∑ i ∈ insert x s, f i θ) = fun θ ↦ f x θ + ∑ i ∈ s, f i θ by
        ext θ; exact Finset.sum_insert hx,
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hs,
      Finset.sum_insert hx, ih hsub]

private lemma continuousWithinAt_finset_sum {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι)
    {f : ι → X → E} {T : Set X} {x : X}
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) T x) :
    ContinuousWithinAt (fun y ↦ ∑ i ∈ s, f i y) T x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousWithinAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι)
    {f : ι → X → E} {T : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) T := fun x hx ↦
  continuousWithinAt_finset_sum s fun i hi ↦ hf i hi x hx

private lemma circleIntegral_inv_sub_eq_two_pi_I_smul_one {n : ℕ}
    {Dc : Matrix (Fin n) (Fin n) ℂ}
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc))
    {C γ : ℝ} (hC : 0 < C) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : ∀ t : ℕ, ‖Dc ^ t‖ ≤ C * γ ^ t) :
    (∮ z in C(0, 1), (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹) =
      (2 * Real.pi * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let invRes : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ (z • 1 - Dc)⁻¹
  have hinv_cont : ContinuousOn invRes (Metric.sphere 0 1) := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hlin : Continuous (fun w : ℂ ↦ w • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) := by fun_prop
    have hcomp : ContinuousAt invRes z :=
      (continuousAt_matrix_inv_of_isUnit (hunit z hz)).comp
        (f := fun w : ℂ ↦ w • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) (hlin.continuousAt (x := z))
    exact hcomp.continuousWithinAt
  obtain ⟨B_inv, hB_inv⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hinv_cont
  let B₀ := max B_inv 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  let S : ℕ → ℂ → Matrix (Fin n) (Fin n) ℂ := fun N z ↦
    ∑ t ∈ Finset.range N, z ^ (-(t : ℤ) - 1) • Dc ^ t
  have hcirc_ne : ∀ θ : ℝ, circleMap 0 1 θ ≠ 0 := fun θ ↦ by simp [circleMap]
  have hd_circle : Continuous (deriv (circleMap 0 1)) := by
    have heq : deriv (circleMap 0 1) = fun θ ↦ circleMap 0 1 θ * Complex.I := by
      ext θ; exact deriv_circleMap 0 1 θ
    rw [heq]; fun_prop
  have hS_int : ∀ N : ℕ, 1 ≤ N →
      (∮ z in C(0, 1), S N z) = (2 * Real.pi * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro N hN
    simp only [S, circleIntegral]
    have hterm_int : ∀ t ∈ Finset.range N, IntervalIntegrable
        (fun θ : ℝ ↦ (deriv (circleMap 0 1) θ * circleMap 0 1 θ ^ (-(t : ℤ) - 1)) • Dc ^ t)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      fun t _ ↦ Continuous.intervalIntegrable ((hd_circle.mul (Continuous.zpow₀
        (continuous_circleMap 0 1) _ fun θ ↦ Or.inl (hcirc_ne θ))).smul continuous_const) _ _
    have hsum_eq :
        (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 1) θ •
          ∑ t ∈ Finset.range N, circleMap 0 1 θ ^ (-(t : ℤ) - 1) • Dc ^ t) =
        ∑ t ∈ Finset.range N, ∫ θ in (0 : ℝ)..2 * Real.pi,
          (deriv (circleMap 0 1) θ * circleMap 0 1 θ ^ (-(t : ℤ) - 1)) • Dc ^ t := by
      simp_rw [Finset.smul_sum, smul_smul]
      exact intervalIntegral_sum (Finset.range N) hterm_int
    rw [hsum_eq]
    have hterm_val : ∀ t ∈ Finset.range N,
        (∫ θ in (0 : ℝ)..2 * Real.pi,
          (deriv (circleMap 0 1) θ * circleMap 0 1 θ ^ (-(t : ℤ) - 1)) • Dc ^ t) =
        (∮ z in C(0, 1), (z - 0) ^ (-(t : ℤ) - 1)) • Dc ^ t := fun t _ ↦ by
      simp only [circleIntegral, sub_zero, smul_eq_mul, intervalIntegral.integral_smul_const]
    rw [Finset.sum_congr rfl hterm_val,
      Finset.sum_eq_single 0 (fun t _ ht0 ↦ by
        rw [circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 1, zero_smul])
        (fun h0 ↦ absurd (Finset.mem_range.mpr hN) h0)]
    have hz1 : ∀ z : ℂ, (z - 0) ^ (-((0 : ℕ) : ℤ) - 1) = (z - 0)⁻¹ := fun z ↦ by
      rw [Nat.cast_zero, neg_zero, zero_sub, _root_.zpow_neg_one]
    simp_rw [hz1]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self zero_lt_one), pow_zero]
  have hrem_bound : ∀ N : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖invRes z - S N z‖ ≤ (B₀ * C) * γ ^ N := by
    intro N z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz ▸ zero_lt_one)
    have htele : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) * S N z =
        1 - (z⁻¹) ^ N • Dc ^ N := by
      dsimp only [S]; rw [Matrix.mul_sum]
      have hterm (t : ℕ) :
          (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) * (z ^ (-(t : ℤ) - 1) • Dc ^ t) =
            (z⁻¹) ^ t • Dc ^ t - (z⁻¹) ^ (t + 1) • Dc ^ (t + 1) := by
        have hzpow1 : z * z ^ (-(t : ℤ) - 1) = (z⁻¹) ^ t := by
          rw [← zpow_one_add₀ hz_ne, show (1 : ℤ) + (-(t : ℤ) - 1) = -(t : ℤ) by ring,
            _root_.zpow_neg, zpow_natCast, inv_pow]
        have hzpow2 : z ^ (-(t : ℤ) - 1) = (z⁻¹) ^ (t + 1) := by
          rw [show (-(t : ℤ) - 1 : ℤ) = -((t + 1 : ℕ) : ℤ) by push_cast; ring,
            _root_.zpow_neg, zpow_natCast, inv_pow]
        rw [sub_mul, smul_mul_assoc, one_mul, smul_smul, hzpow1, mul_smul_comm, hzpow2,
          pow_succ' Dc]
      simp_rw [hterm]
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; abel
    have hdiff : invRes z - S N z = invRes z * ((z⁻¹) ^ N • Dc ^ N) := by
      have hmul := congrArg (invRes z * ·) htele
      dsimp only [invRes] at hmul ⊢
      rw [← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit z hz)),
        one_mul, mul_sub, mul_one] at hmul
      exact sub_eq_of_eq_add (eq_add_of_sub_eq' hmul.symm)
    rw [hdiff]
    have hinv_le : ‖invRes z‖ ≤ B₀ := (hB_inv z (by simp [hz])).trans (le_max_left _ _)
    have hzinv : ‖(z⁻¹) ^ N‖ = 1 := by simp [hz]
    calc ‖invRes z * ((z⁻¹) ^ N • Dc ^ N)‖
        ≤ ‖invRes z‖ * ‖(z⁻¹) ^ N • Dc ^ N‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖invRes z‖ * (‖(z⁻¹) ^ N‖ * ‖Dc ^ N‖) := by rw [norm_smul]
      _ ≤ B₀ * (1 * (C * γ ^ N)) := by
          rw [hzinv]
          exact mul_le_mul hinv_le (mul_le_mul_of_nonneg_left (hpow N) zero_le_one)
            (by positivity) hB₀_nn
      _ = (B₀ * C) * γ ^ N := by ring
  have hnorm_le : ∀ N : ℕ, 1 ≤ N →
      ‖(∮ z in C(0, 1), invRes z) - (2 * Real.pi * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤
        2 * Real.pi * ((B₀ * C) * γ ^ N) := fun N hN ↦ by
    rw [← hS_int N hN]
    have hS_cont : ContinuousOn (S N) (Metric.sphere 0 1) :=
      continuousOn_finset_sum (Finset.range N) fun t _ z hz ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hz
        have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz ▸ zero_lt_one)
        exact ((ContinuousAt.zpow₀ continuousAt_id _ (Or.inl hz_ne)).smul
          continuousAt_const).continuousWithinAt
    rw [← circleIntegral.integral_sub (hinv_cont.circleIntegrable zero_le_one)
      (hS_cont.circleIntegrable zero_le_one)]
    simpa [mul_one] using
      circleIntegral.norm_integral_le_of_norm_le_const zero_le_one (hrem_bound N)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 2 * Real.pi * ((B₀ * C) * γ ^ N))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul (B₀ * C)).const_mul
      (2 * Real.pi)
  have hnorm_zero :
      ‖(∮ z in C(0, 1), invRes z) - (2 * Real.pi * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)‖ =
        0 := by
    refine le_antisymm (ge_of_tendsto' hlim fun N ↦ ?_) (norm_nonneg _)
    have h1 := hnorm_le (N + 1) (Nat.succ_pos N)
    have hγpow : γ ^ (N + 1) ≤ γ ^ N := by
      calc γ ^ (N + 1) = γ ^ N * γ := pow_succ γ N
        _ ≤ γ ^ N * 1 := mul_le_mul_of_nonneg_left hγ.2.le (pow_nonneg hγ.1.le N)
        _ = γ ^ N := mul_one _
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hγpow (mul_nonneg hB₀_nn hC.le)) (by positivity))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

private lemma circleIntegral_vecMul_inv_sub_eq {n : ℕ}
    {Dc : Matrix (Fin n) (Fin n) ℂ}
    (hunit : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc))
    {C γ : ℝ} (hC : 0 < C) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : ∀ t : ℕ, ‖Dc ^ t‖ ≤ C * γ ^ t) (v : Fin n → ℂ) :
    (∮ z in C(0, 1), (v ᵥ* (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹)) =
      (2 * Real.pi * Complex.I) • v := by
  let L_v : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
    { toLinearMap :=
        { toFun := fun M ↦ v ᵥ* M
          map_add' := fun M₁ M₂ ↦ Matrix.vecMul_add M₁ M₂ v
          map_smul' := fun c M ↦ Matrix.vecMul_smul v c M }
      cont := by
        refine continuous_pi fun j ↦ ?_
        simp only [vecMul, dotProduct]; fun_prop }
  have hinv_cont : ContinuousOn
      (fun z : ℂ ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹) (Metric.sphere 0 1) :=
    fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hlin : Continuous (fun w : ℂ ↦ w • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) := by fun_prop
      have hcomp : ContinuousAt (fun w : ℂ ↦ (w • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹) z :=
        (continuousAt_matrix_inv_of_isUnit (hunit z hz)).comp
          (f := fun w : ℂ ↦ w • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) (hlin.continuousAt (x := z))
      exact hcomp.continuousWithinAt
  have hcomm := L_v.circleIntegral_comp_comm (hinv_cont.circleIntegrable zero_le_one)
  simp only [L_v, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at hcomm
  rw [hcomm, circleIntegral_inv_sub_eq_two_pi_I_smul_one hunit hC hγ hpow,
    Matrix.vecMul_smul, Matrix.vecMul_one]

private lemma unstable_resolvent_diff_identity {n m : ℕ}
    {Ac Dc : Matrix (Fin n) (Fin n) ℂ} {Bc : Matrix (Fin n) (Fin m) ℂ}
    {Kc : Matrix (Fin m) (Fin n) ℂ} (hDc : Dc = Ac + Bc * Kc)
    {pu : Polynomial ℂ} {v : Fin n → ℂ} (hv : v ᵥ* Polynomial.aeval Ac pu = 0)
    {z : ℂ} (hpz : pu.eval z ≠ 0) (hunit : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)) :
    let Ru : Fin n → ℂ := (pu.eval z)⁻¹ •
      (v ᵥ* ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k z • Ac ^ k)
    v ᵥ* (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹ - Ru =
      (Ru ᵥ* Bc) ᵥ* (Kc * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹) := by
  intro Ru
  let M_D := z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc
  have hphi := vecMul_sum_phiCoeff_mul_sub hv z
  have hsplit : z • (1 : Matrix (Fin n) (Fin n) ℂ) - Ac = M_D + Bc * Kc := by
    dsimp only [M_D]; rw [hDc]; abel
  rw [hsplit, Matrix.vecMul_add] at hphi
  have hscaled : Ru ᵥ* M_D + (Ru ᵥ* Bc) ᵥ* Kc = v := by
    have h1 := congrArg ((pu.eval z)⁻¹ • ·) hphi
    rw [smul_add, inv_smul_smul₀ hpz] at h1
    simpa only [Ru, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc] using h1
  have hmul := congrArg (· ᵥ* M_D⁻¹) hscaled
  rw [Matrix.add_vecMul, Matrix.vecMul_vecMul Ru M_D M_D⁻¹,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.vecMul_one,
    Matrix.vecMul_vecMul (Ru ᵥ* Bc) Kc M_D⁻¹] at hmul
  exact sub_eq_iff_eq_add'.mpr hmul.symm

/-- Groupwise estimate (`\eqref{eq:app-group}`, Appendix G) for a polynomial `pu` whose roots all
lie strictly outside the closed unit disk: if `vᵀ pu(A) = 0` and `‖φ_{pu}(z)‖₂ ≤ β₀ |pu(z)|` on
`|z| = 1`, then `ε ‖v‖₂ ≤ √m β₀ (∑_{k < deg pu} ‖vᵀ A^k B‖₂²)^{1/2}`. -/
theorem unstable_group_bound {n m T : ℕ} [NeZero n] [NeZero m]
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ} (hπ : IsCausalPolicy π)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (hcert : IsCertifiedLevel 0 T π A B eps)
    {pu : Polynomial ℂ}
    (hroots : ∀ μ : ℂ, pu.IsRoot μ → 1 < ‖μ‖)
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → l2VecNormC (phiVec pu z) ≤ β₀ * ‖pu.eval z‖)
    {v : Fin n → ℂ} (hv : v ᵥ* Polynomial.aeval (A.map Complex.ofRealHom) pu = 0) :
    eps * l2VecNormC v ≤
      Real.sqrt m * β₀ * Real.sqrt (∑ k : Fin pu.natDegree,
        l2VecNormC (v ᵥ* (A.map Complex.ofRealHom ^ k.1 * B.map Complex.ofRealHom)) ^ 2) := by
  have heps0 : 0 ≤ eps := (isCertifiedLevel_iff.mp hcert).1
  by_cases heps : eps = 0
  · subst heps; rw [zero_mul]; positivity
  have heps_pos : 0 < eps := lt_of_le_of_ne heps0 (Ne.symm heps)
  have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  let rB : ℝ := eps / Real.sqrt m
  obtain ⟨K, P, hP, hD_schur, hD_ball⟩ :=
    exists_certificate_on_input_ball_of_isCertifiedLevel hπ hcert heps_pos
  obtain ⟨_, _, hgain_circ⟩ :=
    complex_actuator_certificate_of_real hP (div_pos heps_pos hm_pos) hD_ball
  let D := A + B * K
  let Ac := A.map Complex.ofRealHom
  let Bc := B.map Complex.ofRealHom
  let Dc := D.map Complex.ofRealHom
  let Kc := K.map Complex.ofRealHom
  have hDc_eq : Dc = Ac + Bc * Kc := by
    ext i j; simp [Dc, D, Ac, Bc, Kc, Matrix.mul_apply, Complex.ofRealHom_eq_coe]
  obtain ⟨C_dec, hC_dec, γ, hγ, hpow_dec⟩ := exists_l2OpNorm_pow_le_of_isSchurStable hD_schur
  have hunitD : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) :=
    fun z hz ↦ (hgain_circ z hz).1
  have hlin_sub : Continuous (fun w : ℂ ↦ w • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) := by fun_prop
  let Ru : ℂ → (Fin n → ℂ) := fun z ↦
    (pu.eval z)⁻¹ • (v ᵥ* ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k z • Ac ^ k)
  let G : ℂ → (Fin n → ℂ) := fun z ↦
    (Ru z ᵥ* Bc) ᵥ* (Kc * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹)
  have hinv_cont : ContinuousOn
      (fun z : ℂ ↦ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹) (Metric.sphere 0 1) :=
    fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hcomp : ContinuousAt (fun w : ℂ ↦ (w • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹) z :=
        (continuousAt_matrix_inv_of_isUnit (hunitD z hz)).comp
          (f := fun w : ℂ ↦ w • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)
          (hlin_sub.continuousAt (x := z))
      exact hcomp.continuousWithinAt
  have hcont1 : ContinuousOn (fun z : ℂ ↦ v ᵥ* (z • 1 - Dc)⁻¹) (Metric.sphere 0 1) := fun z hz ↦ by
    have hmul : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ v ᵥ* M) := by
      refine continuous_pi fun j ↦ ?_; simp only [vecMul, dotProduct]; fun_prop
    exact hmul.continuousAt.comp_continuousWithinAt (hinv_cont z hz)
  have hcont2 : ContinuousOn Ru (Metric.sphere 0 1) := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hpz_ne : pu.eval z ≠ 0 := fun hpz0 ↦ by
      linarith [hroots z (Polynomial.IsRoot.def.mpr hpz0)]
    have hrow_cont : Continuous
        (fun w : ℂ ↦ v ᵥ* ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k w • Ac ^ k) := by
      refine continuous_pi fun j ↦ ?_
      simp only [vecMul, dotProduct]; simp_rw [phiCoeff_def]; fun_prop
    exact ((pu.continuous.continuousAt.inv₀ hpz_ne).smul hrow_cont.continuousAt).continuousWithinAt
  have hcontG : ContinuousOn G (Metric.sphere 0 1) := fun z hz ↦ by
    have hRu_at : ContinuousWithinAt Ru (Metric.sphere 0 1) z := hcont2 z hz
    have hinv := hinv_cont z hz
    refine continuousWithinAt_pi.mpr fun j ↦ ?_
    simp only [G, vecMul, dotProduct, Matrix.mul_apply]
    refine continuousWithinAt_finset_sum Finset.univ fun i _ ↦ ContinuousWithinAt.mul
      (continuousWithinAt_finset_sum Finset.univ fun r _ ↦
        (continuousWithinAt_pi.mp hRu_at r).mul continuousWithinAt_const)
      (continuousWithinAt_finset_sum Finset.univ fun l _ ↦
        continuousWithinAt_const.mul (continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hinv l) j))
  have h_int_eq : (2 * Real.pi * Complex.I) • v = ∮ z in C(0, 1), G z := by
    have h1 := circleIntegral_vecMul_inv_sub_eq hunitD hC_dec hγ hpow_dec v
    have h2 := circleIntegral_unstable_poly_resolvent_eq_zero Ac hroots v
    have hsub := circleIntegral.integral_sub (hcont1.circleIntegrable zero_le_one)
      (hcont2.circleIntegrable zero_le_one)
    rw [h1, h2, sub_zero] at hsub
    refine hsub.symm.trans ?_
    simp only [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hz_sph : ‖circleMap 0 1 θ‖ = 1 := by simp
    have hpz_ne : pu.eval (circleMap 0 1 θ) ≠ 0 := fun hpz0 ↦ by
      linarith [hroots (circleMap 0 1 θ) (Polynomial.IsRoot.def.mpr hpz0)]
    congr 1
    exact unstable_resolvent_diff_identity hDc_eq hv hpz_ne (hunitD _ hz_sph)
  let toEucl : (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap
  have h_int_eucl :
      (2 * Real.pi * Complex.I) • WithLp.toLp 2 v = ∮ z in C(0, 1), WithLp.toLp 2 (G z) := by
    have hcomm := toEucl.circleIntegral_comp_comm (hcontG.circleIntegrable zero_le_one)
    have harg := congrArg toEucl h_int_eq
    rw [map_smul] at harg
    have hto : ∀ y : Fin n → ℂ, toEucl y = WithLp.toLp 2 y := fun _ ↦ rfl
    simp_rw [hto] at hcomm harg
    exact harg.trans hcomm.symm
  let H_v : Matrix (Fin pu.natDegree) (Fin m) ℂ :=
    Matrix.of fun (k : Fin pu.natDegree) (r : Fin m) ↦ (v ᵥ* (Ac ^ k.1 * Bc)) r
  have hH_frob : frobeniusNormC H_v = Real.sqrt (∑ k : Fin pu.natDegree,
      l2VecNormC (v ᵥ* (Ac ^ k.1 * Bc)) ^ 2) := by
    rw [frobeniusNormC_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [l2VecNormC_sq]; rfl
  have hG_bound : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖(WithLp.toLp 2 (G z) : EuclideanSpace ℂ (Fin n))‖ ≤
        (Real.sqrt m / eps) * (β₀ * frobeniusNormC H_v) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hpz_ne : pu.eval z ≠ 0 := fun hpz0 ↦ by
      linarith [hroots z (Polynomial.IsRoot.def.mpr hpz0)]
    have hRuB_eq : Ru z ᵥ* Bc = (pu.eval z)⁻¹ • (phiVec pu z ᵥ* H_v) := by
      ext r
      dsimp only [Ru]
      rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hlhs : ((v ᵥ* ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k z • Ac ^ k) ᵥ* Bc) r =
          ∑ k ∈ Finset.range pu.natDegree, phiCoeff pu k z * (v ᵥ* (Ac ^ k * Bc)) r := by
        rw [Matrix.vecMul_vecMul, Matrix.sum_mul, Matrix.vecMul_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.smul_mul, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
      rw [hlhs, ← Fin.sum_univ_eq_sum_range]
      simp [vecMul, dotProduct, H_v, phiVec_apply]
    have hRuB_norm : l2VecNormC (Ru z ᵥ* Bc) ≤ β₀ * frobeniusNormC H_v := by
      rw [hRuB_eq, l2VecNormC_smul, norm_inv]
      calc ‖pu.eval z‖⁻¹ * l2VecNormC (phiVec pu z ᵥ* H_v)
          ≤ ‖pu.eval z‖⁻¹ * (‖H_v‖ * l2VecNormC (phiVec pu z)) :=
            mul_le_mul_of_nonneg_left (l2VecNormC_vecMul_le _ _) (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ ‖pu.eval z‖⁻¹ * (frobeniusNormC H_v * (β₀ * ‖pu.eval z‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (l2OpNorm_le_frobeniusNormC H_v) (hbound z hz)
                (l2VecNormC_nonneg _) (frobeniusNormC_nonneg _))
              (inv_nonneg.mpr (norm_nonneg _))
        _ = β₀ * frobeniusNormC H_v := by
            have hpz_pos : 0 < ‖pu.eval z‖ := norm_pos_iff.mpr hpz_ne
            field_simp [hpz_pos.ne']
    have hgain_le : ‖Kc * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹‖ ≤ Real.sqrt m / eps := by
      have hlt : ‖Kc * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹‖ < rB⁻¹ := (hgain_circ z hz).2
      have hinv_eq : rB⁻¹ = Real.sqrt m / eps := by dsimp only [rB]; rw [inv_div]
      rw [hinv_eq] at hlt
      exact hlt.le
    rw [← l2VecNormC_def]
    dsimp only [G]
    calc l2VecNormC ((Ru z ᵥ* Bc) ᵥ* (Kc * (z • 1 - Dc)⁻¹))
        ≤ ‖Kc * (z • 1 - Dc)⁻¹‖ * l2VecNormC (Ru z ᵥ* Bc) := l2VecNormC_vecMul_le _ _
      _ ≤ (Real.sqrt m / eps) * (β₀ * frobeniusNormC H_v) :=
          mul_le_mul hgain_le hRuB_norm (l2VecNormC_nonneg _) (by positivity)
  have hcircle := circleIntegral.norm_integral_le_of_norm_le_const zero_le_one hG_bound
  rw [← h_int_eucl, mul_one] at hcircle
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm_lhs :
      ‖(2 * Real.pi * Complex.I) • (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ =
        (2 * Real.pi) * l2VecNormC v := by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, ← l2VecNormC_def]
  rw [hnorm_lhs] at hcircle
  have hv_le : l2VecNormC v ≤ (Real.sqrt m / eps) * (β₀ * frobeniusNormC H_v) :=
    le_of_mul_le_mul_left hcircle hpi_pos
  have hmul := mul_le_mul_of_nonneg_left hv_le heps_pos.le
  rw [hH_frob] at hmul
  calc eps * l2VecNormC v
      ≤ eps * ((Real.sqrt m / eps) * (β₀ * Real.sqrt (∑ k : Fin pu.natDegree,
          l2VecNormC (v ᵥ* (Ac ^ k.1 * Bc)) ^ 2))) := hmul
    _ = Real.sqrt m * β₀ * Real.sqrt (∑ k : Fin pu.natDegree,
          l2VecNormC (v ᵥ* (Ac ^ k.1 * Bc)) ^ 2) := by
        field_simp [heps_pos.ne']

end SpectralGroupBounds

end Papers.arxiv_2610_02187

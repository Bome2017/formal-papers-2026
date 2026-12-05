module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Saether, Amir Kolic, Tomaso Poggio,
   Pierfrancesco Beneventano, "Does Weight Decay Enhance Training Stability?", arXiv:2605.16622
   (v1), https://arxiv.org/abs/2605.16622. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16622.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Derivation of the Reduced Edge-of-Stability Model with Weight Decay

Formalizes Section 3 and Appendices B.1–B.2 of Marius Saether, Amir Kolic, Tomaso Poggio, and
Pierfrancesco Beneventano, *"Does Weight Decay Enhance Training Stability?"* (`arXiv:2605.16622v1`):

1. Gradient, Hessian, and shifted sharpness threshold of the `L²`-regularized loss
   `L̃(θ) = L(θ) + (γ / 2) * ‖θ‖ ^ 2`.
2. Consequences of the Edge-of-Stability reference setup at `θStar` (`EoSReferenceSetup`),
   including orthogonality `⟪u, ∇ L(θStar)⟫ = 0`, positivity `β = ‖∇ S(θStar)‖ ^ 2 > 0`, and
   third-derivative identities `D³ L(θStar)(u, u, h) = ⟪∇ S(θStar), h⟫`.
3. Exact coordinate projections of gradient descent with weight decay onto `u` and `∇ S(θStar)`,
   together with a counterexample witnessing the intermediate sign discrepancy `+ η * γ * c_y` in
   the derivation before the final corrected update rule.
4. Second-order Taylor expansion of `∇ L` around `θStar` and derivation of the reduced
   two-dimensional discrete dynamical system `reducedStep`.
-/

namespace Papers.arxiv_2605_16622

public section

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Regularized Loss Gradient, Hessian, and Shifted EoS Threshold -/

section RegularizedLoss

private lemma hasGradientAt_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (γ : ℝ) (θ : E) :
    HasGradientAt (fun x : E ↦ (γ / 2) * ‖x‖ ^ 2) (γ • θ) θ := by
  have hnorm : (fun x : E ↦ (γ / 2) * ‖x‖ ^ 2) = fun x : E ↦ (γ / 2) * ⟪x, x⟫_ℝ := by
    ext x
    rw [real_inner_self_eq_norm_sq]
  rw [hnorm, HasGradientAt]
  have hid := hasFDerivAt_id (𝕜 := ℝ) θ
  have hinner := (hid.inner ℝ hid).const_mul (γ / 2)
  refine hinner.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  ring

/-- Gradient of the `L²`-regularized loss `L̃(θ) = L(θ) + (γ / 2) * ‖θ‖ ^ 2`. -/
theorem gradient_regularizedLoss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {θ : E}
    (hL : DifferentiableAt ℝ L θ) (γ : ℝ) :
    gradient (regularizedLoss L γ) θ = gradient L θ + γ • θ := by
  have hreg : regularizedLoss L γ = fun x ↦ L x + (γ / 2) * ‖x‖ ^ 2 :=
    funext (regularizedLoss_def L γ)
  rw [hreg]
  have hsum : HasGradientAt (fun x ↦ L x + (γ / 2) * ‖x‖ ^ 2) (gradient L θ + γ • θ) θ := by
    change HasFDerivAt (fun x ↦ L x + (γ / 2) * ‖x‖ ^ 2)
      ((InnerProductSpace.toDual ℝ E) (gradient L θ + γ • θ)) θ
    rw [map_add]
    exact hL.hasGradientAt.add (hasGradientAt_half_mul_norm_sq γ θ)
  exact hsum.gradient

/-- Fréchet derivative of the gradient of the `L²`-regularized loss at a `C²` point. -/
theorem fderiv_gradient_regularizedLoss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} {θ : E}
    (hL : ContDiffAt ℝ 2 L θ) (γ : ℝ) :
    fderiv ℝ (gradient (regularizedLoss L γ)) θ =
      fderiv ℝ (gradient L) θ + γ • ContinuousLinearMap.id ℝ E := by
  have hL_ev : ∀ᶠ x in 𝓝 θ, ContDiffAt ℝ 2 L x := hL.eventually (by simp)
  have hgrad_ev : gradient (regularizedLoss L γ) =ᶠ[𝓝 θ] fun x ↦ gradient L x + γ • x := by
    filter_upwards [hL_ev] with x hx
    exact gradient_regularizedLoss ((hx.of_le (by norm_num)).differentiableAt one_ne_zero) γ
  rw [hgrad_ev.fderiv_eq]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ L) θ :=
    (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgrad_fderiv : HasFDerivAt (gradient L)
      ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap ∘L
        fderiv ℝ (fderiv ℝ L) θ) θ :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp
      θ hfderiv_diff.hasFDerivAt
  have hsmul_fderiv : HasFDerivAt (fun x : E ↦ γ • x) (γ • ContinuousLinearMap.id ℝ E) θ :=
    (hasFDerivAt_id (𝕜 := ℝ) θ).const_smul γ
  exact (hgrad_fderiv.add hsmul_fderiv).fderiv.trans (by rw [hgrad_fderiv.fderiv])

/-- Sharpness of the `L²`-regularized loss shifts by `γ` when the unregularized Hessian is
symmetric. -/
theorem sharpness_regularizedLoss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {L : E → ℝ} {θ : E}
    (hSymm : (fderiv ℝ (gradient L) θ).toLinearMap.IsSymmetric)
    (hL : ContDiffAt ℝ 2 L θ) (γ : ℝ) :
    sharpness (regularizedLoss L γ) θ = sharpness L θ + γ := by
  rw [sharpness_def, sharpness_def, fderiv_gradient_regularizedLoss hL γ]
  exact ContinuousLinearMap.maxEigenvalue_add_smul_id hSymm γ

/-- Naive Edge-of-Stability threshold shift for the regularized loss: `S̃(θ) = 2 / η` holds if and
only if `S(θ) = 2 / η - γ`. -/
theorem naive_eos_threshold_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {L : E → ℝ} {θ : E}
    (hSymm : (fderiv ℝ (gradient L) θ).toLinearMap.IsSymmetric)
    (hL : ContDiffAt ℝ 2 L θ) (η γ : ℝ) :
    sharpness (regularizedLoss L γ) θ = 2 / η ↔ sharpness L θ = 2 / η - γ := by
  rw [sharpness_regularizedLoss hSymm hL γ]
  constructor <;> intro h <;> linarith

end RegularizedLoss

/-! ### 2. Consequences of Structural Assumptions at the Reference Point -/

section ReferenceSetupConsequences

/-- At the Edge-of-Stability reference point `θStar`, the loss gradient is orthogonal to the top
eigenvector `u` because `∇ L(θStar) ∈ ker(∇² L(θStar))` and `S(θStar) = 2 / η ≠ 0`. -/
theorem EoSReferenceSetup.gradLoss_orth_u {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) :
    ⟪u, gradient L θStar⟫_ℝ = 0 := by
  have hmul : sharpness L θStar * ⟪u, gradient L θStar⟫_ℝ = 0 := by
    calc sharpness L θStar * ⟪u, gradient L θStar⟫_ℝ
        = ⟪sharpness L θStar • u, gradient L θStar⟫_ℝ := by rw [real_inner_smul_left]
      _ = ⟪fderiv ℝ (gradient L) θStar u, gradient L θStar⟫_ℝ := by rw [h.u_eigenvector]
      _ = ⟪(fderiv ℝ (gradient L) θStar).toLinearMap u, gradient L θStar⟫_ℝ := rfl
      _ = ⟪u, (fderiv ℝ (gradient L) θStar).toLinearMap (gradient L θStar)⟫_ℝ :=
          h.simple_top_eig.isSymmetric u (gradient L θStar)
      _ = ⟪u, fderiv ℝ (gradient L) θStar (gradient L θStar)⟫_ℝ := rfl
      _ = ⟪u, 0⟫_ℝ := by rw [h.gradLoss_in_ker]
      _ = 0 := inner_zero_right _
  have hS_ne : sharpness L θStar ≠ 0 := by
    rw [h.sharpness_eq_threshold]
    exact div_ne_zero two_ne_zero h.eta_pos.ne'
  exact (mul_eq_zero.mp hmul).resolve_left hS_ne

/-- Positivity of the sharpening coefficient `α > 0` implies `β = ‖∇ S(θStar)‖ ^ 2 > 0`. -/
theorem EoSReferenceSetup.sharpnessGradNormSq_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) :
    0 < sharpnessGradNormSq L θStar := by
  have hgrad_ne : gradient (sharpness L) θStar ≠ 0 := by
    intro h0
    have hα := h.alpha_pos
    rw [sharpeningCoeff_def, h0, inner_zero_right, neg_zero] at hα
    exact lt_irrefl 0 hα
  rw [sharpnessGradNormSq_def]
  exact sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)

/-- Third-derivative identity `⟪∇ S(θStar), h⟫ = D³ L(θStar)(u, u, h)` at the reference point. -/
theorem EoSReferenceSetup.thirdDeriv_sharpnessGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) (v : E) :
    ⟪gradient (sharpness L) θStar, v⟫_ℝ = fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u v :=
  (InnerProductSpace.gradient_maxEigenvalue_hessian
    h.contDiff_three h.simple_top_eig h.u_unit h.u_eigenvector).2.1 v

/-- Evaluating the third derivative along `(u, u, ∇ S(θStar))` yields `β = ‖∇ S(θStar)‖ ^ 2`. -/
theorem EoSReferenceSetup.thirdDeriv_u_u_gradSharpness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u (gradient (sharpness L) θStar) =
      sharpnessGradNormSq L θStar := by
  rw [← h.thirdDeriv_sharpnessGrad, real_inner_self_eq_norm_sq, sharpnessGradNormSq_def]

/-- Evaluating the third derivative along `(u, u, u)` vanishes because `∇ S(θStar) ⊥ u`. -/
theorem EoSReferenceSetup.thirdDeriv_u_u_u {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u u = 0 := by
  rw [← h.thirdDeriv_sharpnessGrad, h.gradSharpness_orth_u]

/-- In any decomposition `θ - θStar = localX u θStar θ • u + δ_perp`, the remainder `δ_perp` is
orthogonal to `u`. -/
theorem EoSReferenceSetup.inner_u_perp_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) (θ δ_perp : E)
    (hdecomp : θ - θStar = localX u θStar θ • u + δ_perp) :
    ⟪u, δ_perp⟫_ℝ = 0 := by
  have h1 := congrArg (fun v ↦ ⟪u, v⟫_ℝ) hdecomp
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.u_unit,
    one_pow, mul_one, ← localX_def] at h1
  linarith

/-- Evaluating the third derivative along `(u, u, δ_perp)` for the orthogonal displacement
remainder `δ_perp = (θ - θStar) - localX u θStar θ • u` recovers `localY L θStar θ`. -/
theorem EoSReferenceSetup.thirdDeriv_u_u_perp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) (θ δ_perp : E)
    (hdecomp : θ - θStar = localX u θStar θ • u + δ_perp) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u δ_perp = localY L θStar θ := by
  have hperp_eq : δ_perp = (θ - θStar) - localX u θStar θ • u := eq_sub_of_add_eq' hdecomp.symm
  rw [← h.thirdDeriv_sharpnessGrad, hperp_eq, inner_sub_right, real_inner_smul_right,
    h.gradSharpness_orth_u, mul_zero, sub_zero, localY_def]

end ReferenceSetupConsequences

/-! ### 3. Exact Coordinate Projections of Weight-Decay Gradient Descent -/

section ExactCoordinateProjections

private lemma weightDecayStep_sub_ref {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E → ℝ) (η γ : ℝ) (θStar θ : E) :
    weightDecayStep L η γ θ - θStar =
      (1 - η * γ) • (θ - θStar) - (η * γ) • θStar - η • gradient L θ := by
  rw [weightDecayStep_def, smul_sub, sub_smul, one_smul, sub_smul, one_smul]
  abel

/-- Exact one-step evolution of the sharpness-gradient coordinate `y(θ) = ⟪∇ S(θStar), θ - θStar⟫`
under gradient descent with weight decay. -/
theorem localY_weightDecayStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (η γ : ℝ) (θStar θ : E) :
    localY L θStar (weightDecayStep L η γ θ) =
      (1 - η * γ) * localY L θStar θ - η * γ * globalOffsetY L θStar -
        η * ⟪gradient (sharpness L) θStar, gradient L θ⟫_ℝ := by
  rw [localY_def, weightDecayStep_sub_ref, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    localY_def, globalOffsetY_def]

/-- Whenever `η * γ * globalOffsetY L θStar ≠ 0`, the exact `y`-update strictly disagrees with the
intermediate `+ η * γ * c_y` sign written before the final update formula. -/
theorem localY_weightDecayStep_ne_plus_offset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (L : E → ℝ) (η γ : ℝ) (θStar θ : E)
    (hne : η * γ * globalOffsetY L θStar ≠ 0) :
    localY L θStar (weightDecayStep L η γ θ) ≠
      (1 - η * γ) * localY L θStar θ + η * γ * globalOffsetY L θStar -
        η * ⟪gradient (sharpness L) θStar, gradient L θ⟫_ℝ := by
  rw [localY_weightDecayStep]
  intro heq
  apply hne
  linarith

/-- Explicit one-dimensional witness showing that the intermediate `+ η * γ * c_y` expression
differs from `localY L θStar (weightDecayStep L η γ θ)` for positive `η, γ`. -/
theorem localY_weightDecayStep_sign_counterexample :
    ∃ (L : ℝ → ℝ) (η γ θStar θ : ℝ),
      0 < η ∧ 0 < γ ∧
      localY L θStar (weightDecayStep L η γ θ) ≠
        (1 - η * γ) * localY L θStar θ + η * γ * globalOffsetY L θStar -
          η * ⟪gradient (sharpness L) θStar, gradient L θ⟫_ℝ := by
  let L : ℝ → ℝ := fun x ↦ (1 / 6 : ℝ) * (x - 1) ^ 3 + (x - 1) ^ 2
  refine ⟨L, 1, 1, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
  apply localY_weightDecayStep_ne_plus_offset
  have hS : sharpness L = fun x : ℝ ↦ (x - 1) + 2 := by
    ext x
    have hgrad : gradient L = fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2 + 2 * (y - 1) := by
      ext y
      rw [gradient_eq_deriv]
      have h1 : HasDerivAt (fun z : ℝ ↦ (1 / 6 : ℝ) * (z - 1) ^ 3)
          ((1 / 6 : ℝ) * (3 * (y - 1) ^ 2 * 1)) y := by
        simpa using (((hasDerivAt_id y).sub_const 1).pow 3).const_mul (1 / 6 : ℝ)
      have h2 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (y - 1) * 1) y := by
        convert ((hasDerivAt_id y).sub_const 1).mul ((hasDerivAt_id y).sub_const 1) using 1
        · ext z
          simp [sq]
        · simp [id]
          ring
      exact (h1.add h2).deriv.trans (by ring)
    have hhess : fderiv ℝ (gradient L) x = ((x - 1) + 2) • ContinuousLinearMap.id ℝ ℝ := by
      rw [hgrad]
      have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2)
          ((1 / 2 : ℝ) * (2 * (x - 1) * 1)) x := by
        simpa using (((hasDerivAt_id x).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1)) (2 * 1) x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul (2 : ℝ)
      have hd2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2 + 2 * (y - 1))
          ((x - 1) + 2) x := by
        convert h1.add h2 using 1
        ring
      apply ContinuousLinearMap.ext
      intro v
      rw [hd2.hasFDerivAt.fderiv]
      simp [smul_eq_mul, mul_comm]
    have hsymm : (fderiv ℝ (gradient L) x).toLinearMap.IsSymmetric := fun a b ↦ by
      simp [hhess, smul_eq_mul, mul_comm, mul_left_comm]
    rw [sharpness_def, ContinuousLinearMap.maxEigenvalue_of_isSymmetric hsymm]
    have hev : Module.End.HasEigenvalue (fderiv ℝ (gradient L) x).toLinearMap ((x - 1) + 2) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, one_ne_zero⟩
      simp [hhess, smul_eq_mul]
    have hle := ContinuousLinearMap.le_maxEigenvalue_of_hasEigenvalue hsymm hev
    rw [ContinuousLinearMap.maxEigenvalue_of_isSymmetric hsymm] at hle
    have hge : hsymm.eigenvalues rfl ⟨0, Module.finrank_pos⟩ ≤ (x - 1) + 2 := by
      have happ := hsymm.apply_eigenvectorBasis rfl ⟨0, Module.finrank_pos⟩
      have hne : (hsymm.eigenvectorBasis rfl ⟨0, Module.finrank_pos⟩ : ℝ) ≠ 0 := by
        intro h0
        have hnorm := (hsymm.eigenvectorBasis rfl).norm_eq_one ⟨0, Module.finrank_pos⟩
        rw [h0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have happ' : ((x - 1) + 2) * (hsymm.eigenvectorBasis rfl ⟨0, Module.finrank_pos⟩ : ℝ) =
          hsymm.eigenvalues rfl ⟨0, Module.finrank_pos⟩ *
            (hsymm.eigenvectorBasis rfl ⟨0, Module.finrank_pos⟩ : ℝ) := by
        simpa [hhess, smul_eq_mul] using happ
      exact le_of_eq (mul_right_cancel₀ hne happ').symm
    exact le_antisymm hge hle
  have hgradS : gradient (sharpness L) 1 = 1 := by
    rw [hS, gradient_eq_deriv]
    have hd : HasDerivAt (fun x : ℝ ↦ (x - 1) + 2) 1 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).add_const 2
    exact hd.deriv
  rw [globalOffsetY_def, hgradS]
  norm_num

/-- Exact one-step evolution of the top-eigenvector coordinate `x(θ) = ⟪u, θ - θStar⟫` under
gradient descent with weight decay. -/
theorem localX_weightDecayStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η γ : ℝ) (u θStar θ : E) :
    localX u θStar (weightDecayStep L η γ θ) =
      (1 - η * γ) * localX u θStar θ - η * γ * globalOffsetX u θStar -
        η * ⟪u, gradient L θ⟫_ℝ := by
  rw [localX_def, weightDecayStep_sub_ref, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    localX_def, globalOffsetX_def]

end ExactCoordinateProjections

/-! ### 4. Second-Order Gradient Taylor Expansion and Reduced Discrete System -/

section ReducedSystemDerivation

/-- Second-order Taylor approximation of the loss gradient `∇ L(θStar + δ)` around `θStar`:
`∇ L(θStar) + ∇² L(θStar) δ + (1 / 2) • D³ L(θStar)(δ, δ, ·)♯`. -/
@[expose] noncomputable def gradSecondOrderTaylor {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E → ℝ) (θStar δ : E) : E :=
  gradient L θStar + fderiv ℝ (gradient L) θStar δ +
    (1 / 2 : ℝ) •
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar δ) δ)

theorem gradSecondOrderTaylor_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E → ℝ) (θStar δ : E) :
    gradSecondOrderTaylor L θStar δ =
      gradient L θStar + fderiv ℝ (gradient L) θStar δ +
        (1 / 2 : ℝ) •
          (InnerProductSpace.toDual ℝ E).symm
            ((fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar δ) δ) := rfl

private lemma inner_gradSecondOrderTaylor {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : E → ℝ) (θStar δ v : E) :
    ⟪v, gradSecondOrderTaylor L θStar δ⟫_ℝ =
      ⟪v, gradient L θStar⟫_ℝ + ⟪v, fderiv ℝ (gradient L) θStar δ⟫_ℝ +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar δ δ v := by
  rw [gradSecondOrderTaylor_def, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_comm ((InnerProductSpace.toDual ℝ E).symm _) v,
    InnerProductSpace.toDual_symm_apply]

private lemma thirdDeriv_smul_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : E → ℝ) (θStar u v : E) (x : ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar (x • u) (x • u) v =
      x ^ 2 * fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u v := by
  rw [map_smul, smul_apply, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Pairing the sharpness gradient `∇ S(θStar)` with the second-order gradient Taylor expansion
along the dominant mode `δ = x • u` yields `-α + β * (x ^ 2 / 2)`. -/
theorem EoSReferenceSetup.inner_gradSharpness_gradSecondOrderTaylor_along_u
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) (x : ℝ) :
    ⟪gradient (sharpness L) θStar, gradSecondOrderTaylor L θStar (x • u)⟫_ℝ =
      -sharpeningCoeff L θStar + sharpnessGradNormSq L θStar * (x ^ 2 / 2) := by
  rw [inner_gradSecondOrderTaylor]
  have h1 : ⟪gradient (sharpness L) θStar, gradient L θStar⟫_ℝ = -sharpeningCoeff L θStar := by
    rw [real_inner_comm, sharpeningCoeff_def, neg_neg]
  have h2 : ⟪gradient (sharpness L) θStar, fderiv ℝ (gradient L) θStar (x • u)⟫_ℝ = 0 := by
    change ⟪gradient (sharpness L) θStar, (fderiv ℝ (gradient L) θStar).toLinearMap (x • u)⟫_ℝ = 0
    rw [← h.simple_top_eig.isSymmetric]
    change ⟪fderiv ℝ (gradient L) θStar (gradient (sharpness L) θStar), x • u⟫_ℝ = 0
    rw [h.gradSharpness_in_ker, inner_zero_left]
  rw [h1, h2, thirdDeriv_smul_smul, h.thirdDeriv_u_u_gradSharpness]
  ring

/-- Pairing the top eigenvector `u` with the truncated second-order gradient Taylor expansion
(dropping the quadratic orthogonal remainder `D³ L(θStar)(u, δ_perp, δ_perp)`) yields
`(2 / η + y) * x`. -/
theorem EoSReferenceSetup.inner_u_gradSecondOrderTaylor_truncated
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) (x y : ℝ) (δ δ_perp : E)
    (hδ : δ = x • u + δ_perp) (hperp : ⟪u, δ_perp⟫_ℝ = 0)
    (hy : ⟪gradient (sharpness L) θStar, δ_perp⟫_ℝ = y) :
    ⟪u, gradient L θStar + fderiv ℝ (gradient L) θStar δ⟫_ℝ +
      (1 / 2 : ℝ) *
        (x ^ 2 * fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u u +
          2 * x * fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u δ_perp) =
      (2 / η + y) * x := by
  have hhess : ⟪u, fderiv ℝ (gradient L) θStar δ⟫_ℝ = (2 / η) * x := by
    change ⟪u, (fderiv ℝ (gradient L) θStar).toLinearMap δ⟫_ℝ = (2 / η) * x
    rw [← h.simple_top_eig.isSymmetric]
    change ⟪fderiv ℝ (gradient L) θStar u, δ⟫_ℝ = (2 / η) * x
    rw [h.u_eigenvector, h.sharpness_eq_threshold, hδ, real_inner_smul_left,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.u_unit,
      one_pow, mul_one, hperp, add_zero]
  rw [inner_add_right, h.gradLoss_orth_u, zero_add, hhess, h.thirdDeriv_u_u_u,
    ← h.thirdDeriv_sharpnessGrad, hy]
  ring

/-- Substituting the truncated second-order Taylor approximations of `⟪u, ∇ L(θ)⟫` and
`⟪∇ S(θStar), ∇ L(θ)⟫` into the exact coordinate projection updates recovers the reduced
two-dimensional discrete dynamical system `reducedStep`. -/
theorem EoSReferenceSetup.reducedStep_from_taylor_projections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {η γ : ℝ} {θStar u : E}
    (h : EoSReferenceSetup L η γ θStar u) (θ δ_perp : E)
    (hdecomp : θ - θStar = localX u θStar θ • u + δ_perp) :
    ((1 - η * γ) * localX u θStar θ - η * γ * globalOffsetX u θStar -
        η *
          (⟪u, gradient L θStar + fderiv ℝ (gradient L) θStar (θ - θStar)⟫_ℝ +
            (1 / 2 : ℝ) *
              (localX u θStar θ ^ 2 * fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u u +
                2 * localX u θStar θ * fderiv ℝ (fderiv ℝ (fderiv ℝ L)) θStar u u δ_perp)),
      (1 - η * γ) * localY L θStar θ - η * γ * globalOffsetY L θStar -
        η * ⟪gradient (sharpness L) θStar,
          gradSecondOrderTaylor L θStar (localX u θStar θ • u)⟫_ℝ) =
      reducedStep η γ (sharpeningCoeff L θStar) (sharpnessGradNormSq L θStar)
        (globalOffsetX u θStar) (globalOffsetY L θStar)
        (localX u θStar θ, localY L θStar θ) := by
  have hperp : ⟪u, δ_perp⟫_ℝ = 0 := h.inner_u_perp_eq_zero θ δ_perp hdecomp
  have hy : ⟪gradient (sharpness L) θStar, δ_perp⟫_ℝ = localY L θStar θ := by
    rw [h.thirdDeriv_sharpnessGrad, h.thirdDeriv_u_u_perp θ δ_perp hdecomp]
  rw [h.inner_u_gradSecondOrderTaylor_truncated (localX u θStar θ) (localY L θStar θ)
    (θ - θStar) δ_perp hdecomp hperp hy,
    h.inner_gradSharpness_gradSecondOrderTaylor_along_u (localX u θStar θ)]
  ext
  · simp only [reducedStep_fst]
    have hη : η ≠ 0 := h.eta_pos.ne'
    field_simp
    ring
  · simp only [reducedStep_snd]
    ring

end ReducedSystemDerivation

end

end Papers.arxiv_2605_16622

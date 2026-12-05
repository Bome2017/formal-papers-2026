module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.CompositeSlaterDuality

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Problem Definitions, Gradient-Mapping Bounds, and Primal-Dual Gap Estimates

Problem solution predicates and foundational gradient-mapping and primal-dual subgradient lemmas
for convex smooth composite optimization (CSCO) and linearly constrained CSCO (LC-CSCO) on real
Hilbert spaces, building on `Optimization.HasLinearCompositeSlater`,
`Optimization.linearCompositePrimalVal`, `Optimization.linearCompositeDualObj`,
`Optimization.linearLagrangian`, `Optimization.linearAugLagrangian`, `TauCeti.proxGradStep`, and
`TauCeti.gradMapping`, proved under standard Lean axioms.

## Main declarations

- **Approximate optimality predicates (`Papers.arxiv_2602_17878`)**:
  `IsEpsCompositeSol`, `isEpsCompositeSol_def`, `isEpsCompositeSol_iff`,
  `IsEpsPrimalSol`, `isEpsPrimalSol_def`, `isEpsPrimalSol_iff`,
  `IsEpsPrimalDualSol`, `isEpsPrimalDualSol_def`, `isEpsPrimalDualSol_iff`.
- **Gradient-mapping suboptimality, subgradient, and quadratic perturbation bounds**:
  `gradMapping_sub_optimal_gap`, `exists_mem_subdifferential_of_norm_gradMapping_le`,
  `norm_gradMapping_add_quad_sub_le`, `norm_gradMapping_le_of_add_quad_le`.
- **Augmented Lagrangian subgradient transfer, primal-dual gap, and step-size counterexample**:
  `exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le`,
  `abs_compositeObj_sub_primalVal_le_of_isEpsPrimalDualSol`,
  `exists_counterexample_prop_lag_subgradient_unrepaired`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`):

- Section 1:
  `IsEpsCompositeSol`, `IsEpsPrimalSol`, `IsEpsPrimalDualSol`.
- Appendix B (`\label{lem:grad_map_merged}` (a)–(c)):
  `gradMapping_sub_optimal_gap`, `exists_mem_subdifferential_of_norm_gradMapping_le`,
  `norm_gradMapping_add_quad_sub_le`, `norm_gradMapping_le_of_add_quad_le`,
  `exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le`,
  `abs_compositeObj_sub_primalVal_le_of_isEpsPrimalDualSol`,
  `exists_counterexample_prop_lag_subgradient_unrepaired`.

## Formalization Notes

- Statement discrepancy in `\label{prop:lag_subgradient}` (`\eqref{eq:lora_update_appdx_b}`): the
  printed formula $x^+ = \tilde{x} - M_\rho^{-1} \mathcal{G}^\eta_{\mathcal{L}_\rho(\cdot,
  \lambda)}(\tilde{x})$ can leave $\mathrm{dom}\,h$ when $\eta < M_\rho^{-1}$ (witnessed in
  `exists_counterexample_prop_lag_subgradient_unrepaired` under `\label{assmp:constrained}`).
  Using step $\eta$ (matching `\label{lem:grad_map_merged}`(b) and downstream calls) gives
  `exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le`.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### Approximate solution predicates -/

section CompositeSolDefs

variable {E : Type*}

/-- An `ε`-solution to an unconstrained composite optimization problem: `0 < ε`, `x ∈ dom h`, and
`φ(x) - φ_* ≤ ε`. -/
def IsEpsCompositeSol (f : E → ℝ) (h : E → EReal) (φStar ε : ℝ) (x : E) : Prop :=
  0 < ε ∧ h x ≠ ⊤ ∧ TauCeti.compositeObj f h x - φStar ≤ ε

/-- Definitional unfolding of `IsEpsCompositeSol`. -/
theorem isEpsCompositeSol_def (f : E → ℝ) (h : E → EReal) (φStar ε : ℝ) (x : E) :
    IsEpsCompositeSol f h φStar ε x =
      (0 < ε ∧ h x ≠ ⊤ ∧ TauCeti.compositeObj f h x - φStar ≤ ε) := by
  rfl

@[simp, grind =]
theorem isEpsCompositeSol_iff {f : E → ℝ} {h : E → EReal} {φStar ε : ℝ} {x : E} :
    IsEpsCompositeSol f h φStar ε x ↔
      0 < ε ∧ h x ≠ ⊤ ∧ TauCeti.compositeObj f h x - φStar ≤ ε := by
  rfl

end CompositeSolDefs

section ConstrainedSolDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An `ε`-primal solution to a linearly constrained composite optimization problem: `0 < ε`,
`x ∈ dom h`, `|φ(x) - φ̂_*| ≤ ε`, and `‖A x - b‖ ≤ ε`. -/
def IsEpsPrimalSol (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (φHatStar ε : ℝ) (x : E) : Prop :=
  0 < ε ∧ h x ≠ ⊤ ∧ |TauCeti.compositeObj f h x - φHatStar| ≤ ε ∧ ‖A x - b‖ ≤ ε

/-- Definitional unfolding of `IsEpsPrimalSol`. -/
theorem isEpsPrimalSol_def (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (φHatStar ε : ℝ) (x : E) :
    IsEpsPrimalSol f h A b φHatStar ε x =
      (0 < ε ∧ h x ≠ ⊤ ∧ |TauCeti.compositeObj f h x - φHatStar| ≤ ε ∧ ‖A x - b‖ ≤ ε) := by
  rfl

@[simp, grind =]
theorem isEpsPrimalSol_iff {f : E → ℝ} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {φHatStar ε : ℝ} {x : E} :
    IsEpsPrimalSol f h A b φHatStar ε x ↔
      0 < ε ∧ h x ≠ ⊤ ∧ |TauCeti.compositeObj f h x - φHatStar| ≤ ε ∧ ‖A x - b‖ ≤ ε := by
  rfl

end ConstrainedSolDefs

section HilbertConstrainedSolDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- An `ε`-primal-dual solution to a linearly constrained composite optimization problem: `0 < ε`,
`x ∈ dom h`, and there exists `w ∈ ∂h(x)` with `‖w + grad_f x + A.adjoint lam‖ ≤ ε` and
`‖A x - b‖ ≤ ε`. -/
def IsEpsPrimalDualSol (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (ε : ℝ) (x : E) (lam : F) : Prop :=
  0 < ε ∧ h x ≠ ⊤ ∧
    ∃ w ∈ TauCeti.subdifferential (innerₗ E) h x,
      ‖w + grad_f x + A.adjoint lam‖ ≤ ε ∧ ‖A x - b‖ ≤ ε

/-- Definitional unfolding of `IsEpsPrimalDualSol`. -/
theorem isEpsPrimalDualSol_def (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] F)
    (b : F) (ε : ℝ) (x : E) (lam : F) :
    IsEpsPrimalDualSol grad_f h A b ε x lam =
      (0 < ε ∧ h x ≠ ⊤ ∧ ∃ w ∈ TauCeti.subdifferential (innerₗ E) h x,
        ‖w + grad_f x + A.adjoint lam‖ ≤ ε ∧ ‖A x - b‖ ≤ ε) := by
  rfl

@[simp, grind =]
theorem isEpsPrimalDualSol_iff {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F}
    {b : F} {ε : ℝ} {x : E} {lam : F} :
    IsEpsPrimalDualSol grad_f h A b ε x lam ↔
      0 < ε ∧ h x ≠ ⊤ ∧ ∃ w ∈ TauCeti.subdifferential (innerₗ E) h x,
        ‖w + grad_f x + A.adjoint lam‖ ≤ ε ∧ ‖A x - b‖ ≤ ε := by
  rfl

end HilbertConstrainedSolDefs

/-! ### Gradient mapping properties -/

section TechnicalLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Suboptimality upper bound in terms of the gradient mapping: for
`x^+ = proxGradStep grad_f h η tx` with `0 < η`, `η * L_f ≤ 1`, `tx, xStar ∈ dom h`, and effective
domain diameter bound `D`,
`φ(x^+) - φ(xStar) ≤ D * ‖G^η_φ(tx)‖ - (η / 2) * ‖G^η_φ(tx)‖ ^ 2`. -/
theorem gradMapping_sub_optimal_gap {f : H → ℝ} {grad_f : H → H} {h : H → EReal}
    {L_f : ℝ} {η : ℝ≥0} {D : ℝ}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hη : 0 < η) (hηL : (η : ℝ) * L_f ≤ 1)
    (hD : ∀ x y : H, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    {tx xStar : H} (htx : h tx ≠ ⊤) (hxStar : h xStar ≠ ⊤) :
    let xPlus := TauCeti.proxGradStep grad_f h η tx
    TauCeti.compositeObj f h xPlus - TauCeti.compositeObj f h xStar ≤
      D * ‖TauCeti.gradMapping grad_f h η tx‖ -
        ((η : ℝ) / 2) * ‖TauCeti.gradMapping grad_f h η tx‖ ^ 2 := by
  dsimp only
  have hηpos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential grad_f hh.isProper hh.lowerSemicontinuous
      hh.convex_epigraph hη tx)
    hxStar
  set xPlus := TauCeti.proxGradStep grad_f h η tx
  rw [innerₗ_apply_apply, inner_sub_right] at hsub
  have hf_lip_step := hf_lip.apply_le_add_inner_add_div_norm_sq tx xPlus
  have hf_conv_star := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt tx) xStar
  have hinner_id : ⟪grad_f tx, xPlus - tx⟫ - ⟪grad_f tx, xStar - tx⟫ +
      ⟪grad_f tx, xStar - xPlus⟫ = 0 := by
    rw [← inner_sub_right, ← inner_add_right,
      show (xPlus - tx) - (xStar - tx) + (xStar - xPlus) = (0 : H) by abel, inner_zero_right]
  have hcomm1 : ⟪xStar - xPlus, TauCeti.gradMapping grad_f h η tx⟫ =
      ⟪TauCeti.gradMapping grad_f h η tx, xStar - tx⟫ -
        ⟪TauCeti.gradMapping grad_f h η tx, xPlus - tx⟫ := by
    rw [real_inner_comm, ← inner_sub_right,
      show (xStar - tx) - (xPlus - tx) = xStar - xPlus by abel]
  rw [hcomm1, real_inner_comm (grad_f tx) (xStar - xPlus)] at hsub
  have hdisp : xPlus - tx = -((η : ℝ) • TauCeti.gradMapping grad_f h η tx) := by
    rw [show xPlus = _ from TauCeti.proxGradStep_eq_sub_smul_gradMapping grad_f h hη tx]
    abel
  have hnorm_disp : ‖xPlus - tx‖ = (η : ℝ) * ‖TauCeti.gradMapping grad_f h η tx‖ :=
    TauCeti.norm_proxGradStep_sub_eq grad_f h hη tx
  have hinner_disp : ⟪TauCeti.gradMapping grad_f h η tx, xPlus - tx⟫ =
      -(η : ℝ) * ‖TauCeti.gradMapping grad_f h η tx‖ ^ 2 := by
    rw [hdisp, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hcs : ⟪TauCeti.gradMapping grad_f h η tx, tx - xStar⟫ ≤
      D * ‖TauCeti.gradMapping grad_f h η tx‖ :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (hD tx xStar htx hxStar) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hneg_star : -⟪TauCeti.gradMapping grad_f h η tx, xStar - tx⟫ =
      ⟪TauCeti.gradMapping grad_f h η tx, tx - xStar⟫ := by
    rw [show xStar - tx = -(tx - xStar) by abel, inner_neg_right, neg_neg]
  have hL_bound : L_f / 2 * ‖xPlus - tx‖ ^ 2 ≤
      ((η : ℝ) / 2) * ‖TauCeti.gradMapping grad_f h η tx‖ ^ 2 := by
    rw [hnorm_disp, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hηL
      (mul_nonneg hηpos.le (sq_nonneg ‖TauCeti.gradMapping grad_f h η tx‖))]
  simp only [TauCeti.compositeObj_def]
  linarith

/-- Subgradient bound from the gradient mapping: if `‖G^η_φ(tx)‖ ≤ ε` with `0 < η` and
`η * L_f ≤ 1`, then at `x^+ = proxGradStep grad_f h η tx` there exists `v ∈ ∂φ(x^+)` satisfying
`v - grad_f x^+ ∈ ∂h(x^+)` and `‖v‖ ≤ 2 * ε`. -/
theorem exists_mem_subdifferential_of_norm_gradMapping_le {f : H → ℝ} {grad_f : H → H}
    {h : H → EReal} {L_f ε : ℝ} {η : ℝ≥0}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hη : 0 < η) (hηL : (η : ℝ) * L_f ≤ 1)
    {tx : H} (hgrad : ‖TauCeti.gradMapping grad_f h η tx‖ ≤ ε) :
    let xPlus := TauCeti.proxGradStep grad_f h η tx
    ∃ v ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f h) xPlus,
      v - grad_f xPlus ∈ TauCeti.subdifferential (innerₗ H) h xPlus ∧ ‖v‖ ≤ 2 * ε := by
  dsimp only
  set xPlus := TauCeti.proxGradStep grad_f h η tx
  set w := TauCeti.gradMapping grad_f h η tx - grad_f tx
  have hw : w ∈ TauCeti.subdifferential (innerₗ H) h xPlus :=
    TauCeti.gradMapping_sub_mem_subdifferential grad_f hh.isProper hh.lowerSemicontinuous
      hh.convex_epigraph hη tx
  set v := w + grad_f xPlus
  have hv_mem : v ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f h) xPlus := by
    rw [mem_subdifferential_erealCompositeObj_iff hh.isProper hh.convex_epigraph hf_conv
      hf_lip.hasFDerivAt]
    simpa [v] using hw
  have hdisp : ‖xPlus - tx‖ = (η : ℝ) * ‖TauCeti.gradMapping grad_f h η tx‖ :=
    TauCeti.norm_proxGradStep_sub_eq grad_f h hη tx
  have hnorm_v : ‖v‖ ≤ 2 * ε := by
    rw [show v = TauCeti.gradMapping grad_f h η tx + (grad_f xPlus - grad_f tx) by
      simp only [v, w]; abel]
    calc ‖TauCeti.gradMapping grad_f h η tx + (grad_f xPlus - grad_f tx)‖
        ≤ ‖TauCeti.gradMapping grad_f h η tx‖ + ‖grad_f xPlus - grad_f tx‖ := norm_add_le _ _
      _ ≤ ‖TauCeti.gradMapping grad_f h η tx‖ + L_f * ‖xPlus - tx‖ :=
          add_le_add le_rfl (hf_lip.lipschitz xPlus tx)
      _ = (1 + (η : ℝ) * L_f) * ‖TauCeti.gradMapping grad_f h η tx‖ := by rw [hdisp]; ring
      _ ≤ 2 * ‖TauCeti.gradMapping grad_f h η tx‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hgrad (by norm_num)
  exact ⟨v, hv_mem, by simpa [v] using hw, hnorm_v⟩

/-- Adding `(γ / 2) * ‖· - xBar‖ ^ 2` to the smooth component perturbs the gradient mapping at
`tx` by at most `|γ| * ‖tx - xBar‖`. -/
theorem norm_gradMapping_add_quad_sub_le {grad_f : H → H} {h : H → EReal}
    {η : ℝ≥0} (hh : IsClosedProperConvex h) (hη : 0 < η) (γ : ℝ) (xBar tx : H) :
    ‖TauCeti.gradMapping grad_f h η tx -
        TauCeti.gradMapping (fun z ↦ grad_f z + γ • (z - xBar)) h η tx‖ ≤
      |γ| * ‖tx - xBar‖ := by
  have hηpos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  let g₁ := grad_f
  let g₂ := fun z : H ↦ grad_f z + γ • (z - xBar)
  rw [TauCeti.gradMapping_of_pos g₁ h hη tx, TauCeti.gradMapping_of_pos g₂ h hη tx,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hηpos.le)]
  rw [show (tx - TauCeti.proxGradStep g₁ h η tx) - (tx - TauCeti.proxGradStep g₂ h η tx) =
      TauCeti.proxGradStep g₂ h η tx - TauCeti.proxGradStep g₁ h η tx by abel]
  have hlip := (TauCeti.lipschitzWith_proximalMap hh.isProper hh.convex_epigraph
    hh.lowerSemicontinuous hη).dist_le_mul (tx - (η : ℝ) • g₂ tx) (tx - (η : ℝ) • g₁ tx)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← TauCeti.proxGradStep_def] at hlip
  have hdiff : (tx - (η : ℝ) • g₂ tx) - (tx - (η : ℝ) • g₁ tx) =
      (-((η : ℝ) * γ)) • (tx - xBar) := by
    simp only [g₁, g₂]
    module
  rw [hdiff, norm_smul, norm_neg, norm_mul, Real.norm_of_nonneg hηpos.le,
    Real.norm_eq_abs] at hlip
  calc (η : ℝ)⁻¹ * ‖TauCeti.proxGradStep g₂ h η tx - TauCeti.proxGradStep g₁ h η tx‖
      ≤ (η : ℝ)⁻¹ * ((η : ℝ) * |γ| * ‖tx - xBar‖) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 hηpos.le)
    _ = |γ| * ‖tx - xBar‖ := by field_simp [hηpos.ne']

/-- Unregularized gradient-mapping bound from a quadratically regularized gradient mapping: if
`dom h` has diameter bound `D > 0`, `0 ≤ γ ≤ ε / (2 * D)`, `tx, xBar ∈ dom h`, and the gradient
mapping of the `γ`-regularized objective satisfies `‖G^η_{φ_γ}(tx)‖ ≤ ε / 2`, then
`‖G^η_φ(tx)‖ ≤ ε`. -/
theorem norm_gradMapping_le_of_add_quad_le {grad_f : H → H} {h : H → EReal}
    {η : ℝ≥0} {D γ ε : ℝ} {xBar tx : H}
    (hh : IsClosedProperConvex h) (hη : 0 < η) (hD_pos : 0 < D) (hγ_nn : 0 ≤ γ)
    (hγ_le : γ ≤ ε / (2 * D))
    (hD : ∀ x y : H, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D)
    (htx : h tx ≠ ⊤) (hxBar : h xBar ≠ ⊤)
    (hgrad : ‖TauCeti.gradMapping (fun z ↦ grad_f z + γ • (z - xBar)) h η tx‖ ≤ ε / 2) :
    ‖TauCeti.gradMapping grad_f h η tx‖ ≤ ε := by
  let g₁ := TauCeti.gradMapping grad_f h η tx
  let g₂ := TauCeti.gradMapping (fun z ↦ grad_f z + γ • (z - xBar)) h η tx
  have hpert := norm_gradMapping_add_quad_sub_le (grad_f := grad_f) hh hη γ xBar tx
  rw [abs_of_nonneg hγ_nn] at hpert
  have hnorm_sum : ‖g₁‖ ≤ ‖g₂‖ + ‖g₁ - g₂‖ := by
    simpa only [add_sub_cancel] using norm_add_le g₂ (g₁ - g₂)
  linarith [hnorm_sum, hgrad, hpert, mul_le_mul_of_nonneg_left (hD tx xBar htx hxBar) hγ_nn,
    (le_div_iff₀ (by positivity : 0 < 2 * D)).1 hγ_le]

end TechnicalLemmas

/-! ### Augmented Lagrangian subgradient transfer, primal-dual gap, and step-size counterexample -/

section AugLagSubgradient

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Lagrangian subgradient bound from the augmented Lagrangian gradient mapping: with
`M_ρ = L_f + ρ * ‖A‖ ^ 2`, `0 < η` satisfying `η * M_ρ ≤ 1`,
`x^+ = proxGradStep grad_Lρ h η tx`, and `λ^+ = λ + ρ • (A x^+ - b)`, if
`‖G^η_{L_ρ(·, λ)}(tx)‖ ≤ ε / 2`, then there exists `w ∈ ∂h(x^+)` such that
`v = w + grad_f x^+ + A.adjoint λ^+` belongs to `∂L(·, λ^+)(x^+)` and satisfies `‖v‖ ≤ ε`. -/
theorem exists_mem_subdifferential_linearLagrangian_of_norm_gradMapping_le
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f ρ ε : ℝ} {η : ℝ≥0}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hηM : (η : ℝ) * (L_f + ρ * ‖A‖ ^ 2) ≤ 1) (lam : F) {tx : E}
    (hgrad : ‖TauCeti.gradMapping
      (fun x : E ↦ grad_f x + A.adjoint lam + ρ • A.adjoint (A x - b)) h η tx‖ ≤ ε / 2) :
    let grad_Lρ := fun x : E ↦ grad_f x + A.adjoint lam + ρ • A.adjoint (A x - b)
    let xPlus := TauCeti.proxGradStep grad_Lρ h η tx
    let lamPlus := lam + ρ • (A xPlus - b)
    ∃ w ∈ TauCeti.subdifferential (innerₗ E) h xPlus,
      let v := w + grad_f xPlus + A.adjoint lamPlus
      v ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.erealCompositeObj (fun x : E ↦ linearLagrangian f A b x lamPlus) h)
        xPlus ∧ ‖v‖ ≤ ε := by
  dsimp only
  let grad_Lρ := fun x : E ↦ grad_f x + A.adjoint lam + ρ • A.adjoint (A x - b)
  let xPlus := TauCeti.proxGradStep grad_Lρ h η tx
  let lamPlus := lam + ρ • (A xPlus - b)
  obtain ⟨v, _, hw, hv_norm⟩ := exists_mem_subdifferential_of_norm_gradMapping_le
    (grad_f := grad_Lρ) hh (convexOn_linearAugLagrangian_univ hf_conv hρ lam)
    (hasLipschitzGrad_linearAugLagrangian hf_lip hρ lam) hη hηM hgrad
  have hlam_eq : grad_Lρ xPlus = grad_f xPlus + A.adjoint lamPlus := by
    simp only [grad_Lρ, lamPlus, map_add, map_smul]
    abel
  let w := v - grad_Lρ xPlus
  have hv_eq : w + grad_f xPlus + A.adjoint lamPlus = v := by
    dsimp only [w]
    rw [hlam_eq]
    abel
  have hlag_conv : ConvexOn ℝ univ (fun x : E ↦ linearLagrangian f A b x lamPlus) := by
    simpa only [linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul,
      add_zero] using convexOn_linearAugLagrangian_univ (A := A) (b := b) hf_conv le_rfl lamPlus
  have hlag_deriv : ∀ x : E,
      HasFDerivAt (fun z : E ↦ linearLagrangian f A b z lamPlus)
        (innerSL ℝ (grad_f x + A.adjoint lamPlus)) x := fun x ↦ by
    simpa only [linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul,
      add_zero, zero_smul] using
      (hasLipschitzGrad_linearAugLagrangian (A := A) (b := b) hf_lip le_rfl lamPlus).hasFDerivAt x
  refine ⟨w, hw, ?_, hv_eq.symm ▸ hv_norm.trans_eq (by ring)⟩
  rw [mem_subdifferential_erealCompositeObj_iff hh.isProper hh.convex_epigraph hlag_conv
    hlag_deriv,
    show w + grad_f xPlus + A.adjoint lamPlus - (grad_f xPlus + A.adjoint lamPlus) = w by abel]
  exact hw

end AugLagSubgradient

section PrimalDualGap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Primal-dual gap and absolute primal suboptimality bounds for an `ε`-primal-dual solution
`(x, lam)`: if `dom h` is bounded with diameter bound `D`, Slater's condition holds, and `lamStar`
attains `linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b`, then
`φ(x) - d(lam) ≤ ε * (‖lam‖ + D)` and `|φ(x) - φ̂_*| ≤ ε * max ‖lamStar‖ (‖lam‖ + D)`. -/
theorem abs_compositeObj_sub_primalVal_le_of_isEpsPrimalDualSol
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {L_f ε D : ℝ} {x : E} {lam lamStar : F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤})
    (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D)
    (hsl : HasLinearCompositeSlater h A b)
    (hlamStar : linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b)
    (hsol : IsEpsPrimalDualSol grad_f h A b ε x lam) :
    TauCeti.compositeObj f h x - linearCompositeDualObj f h A b lam ≤ ε * (‖lam‖ + D) ∧
      |TauCeti.compositeObj f h x - linearCompositePrimalVal f h A b| ≤
        ε * max ‖lamStar‖ (‖lam‖ + D) := by
  obtain ⟨hε_pos, hx_dom, w, hw_sub, hv_norm, hfeas_norm⟩ := isEpsPrimalDualSol_iff.1 hsol
  obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ :=
    exists_isMinOn_linearCompositeDualObj hh hf_lip.continuous hdom_bdd A b lam
  have hlag_conv : ConvexOn ℝ univ (fun z : E ↦ linearLagrangian f A b z lam) := by
    simpa only [linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul,
      add_zero] using convexOn_linearAugLagrangian_univ (A := A) (b := b) hf_conv le_rfl lam
  have hlag_deriv : ∀ z : E,
      HasFDerivAt (fun y : E ↦ linearLagrangian f A b y lam)
        (innerSL ℝ (grad_f z + A.adjoint lam)) z := fun z ↦ by
    simpa only [linearAugLagrangian_eq_linearLagrangian_add, zero_div, zero_mul,
      add_zero, zero_smul] using
      (hasLipschitzGrad_linearAugLagrangian (A := A) (b := b) hf_lip le_rfl lam).hasFDerivAt z
  set v := w + grad_f x + A.adjoint lam
  have hv_mem : v ∈ TauCeti.subdifferential (innerₗ E)
      (TauCeti.erealCompositeObj (fun z : E ↦ linearLagrangian f A b z lam) h) x := by
    rw [mem_subdifferential_erealCompositeObj_iff hh.isProper hh.convex_epigraph hlag_conv
      hlag_deriv]
    simpa [v, add_sub_cancel_right, add_assoc] using hw_sub
  have hu_top : TauCeti.erealCompositeObj
      (fun z ↦ linearLagrangian f A b z lam) h u ≠ ⊤ := by simpa using hu_dom
  have hsub_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv_mem hu_top
  have hx_eq :
      (TauCeti.erealCompositeObj (fun z ↦ linearLagrangian f A b z lam) h x).toReal =
        linearLagrangian (TauCeti.compositeObj f h) A b x lam := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x) hx_dom, EReal.toReal_coe]
    simp [TauCeti.compositeObj_def, linearLagrangian_def]
    ring
  have hu_eq' :
      (TauCeti.erealCompositeObj (fun z ↦ linearLagrangian f A b z lam) h u).toReal =
        linearCompositeDualObj f h A b lam := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot u) hu_dom, EReal.toReal_coe,
      ← hu_eq]
    simp [TauCeti.compositeObj_def, linearLagrangian_def]
    ring
  rw [hx_eq, hu_eq', innerₗ_apply_apply, real_inner_comm] at hsub_ineq
  have hpd_gap :
      TauCeti.compositeObj f h x - linearCompositeDualObj f h A b lam ≤ ε * (‖lam‖ + D) := by
    have h1 : -⟪lam, A x - b⟫ ≤ ‖lam‖ * ε := by
      calc -⟪lam, A x - b⟫ = ⟪lam, -(A x - b)⟫ := (inner_neg_right _ _).symm
        _ ≤ ‖lam‖ * ‖A x - b‖ := (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
        _ ≤ ‖lam‖ * ε := mul_le_mul_of_nonneg_left hfeas_norm (norm_nonneg _)
    have h2 : -⟪v, u - x⟫ ≤ ε * D := by
      calc -⟪v, u - x⟫ = ⟪v, -(u - x)⟫ := (inner_neg_right _ _).symm
        _ ≤ ‖v‖ * ‖u - x‖ := (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
        _ ≤ ε * D := mul_le_mul hv_norm (hD u x hu_dom hx_dom) (norm_nonneg _) hε_pos.le
    rw [linearLagrangian_def] at hsub_ineq
    linarith
  have hweak :=
    (exists_linearCompositeDualMax_of_slater hh hf_conv hf_lip.continuous hdom_bdd hsl).2 lam
  have hupper :
      TauCeti.compositeObj f h x - linearCompositePrimalVal f h A b ≤
        ε * max ‖lamStar‖ (‖lam‖ + D) :=
    (by linarith :
      TauCeti.compositeObj f h x - linearCompositePrimalVal f h A b ≤ ε * (‖lam‖ + D)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le)
  have hlower :
      -(ε * max ‖lamStar‖ (‖lam‖ + D)) ≤
        TauCeti.compositeObj f h x - linearCompositePrimalVal f h A b := by
    have hl_le :=
      linearCompositeDualObj_le_linearLagrangian hh hf_lip.continuous hdom_bdd A b lamStar hx_dom
    rw [hlamStar, linearLagrangian_def] at hl_le
    have hcs : ⟪lamStar, A x - b⟫ ≤ ‖lamStar‖ * ε :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hfeas_norm (norm_nonneg _))
    have h6 : ‖lamStar‖ * ε ≤ ε * max ‖lamStar‖ (‖lam‖ + D) :=
      (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hε_pos.le)
    linarith
  exact ⟨hpd_gap, abs_le.2 ⟨hlower, hupper⟩⟩

end PrimalDualGap

section StepSizeCounterexample

/-- Concrete one-dimensional counterexample showing that when `η < M_ρ⁻¹` (with
`M_ρ = L_f + ρ * ‖A‖ ^ 2`), replacing the proximal step length `η` by `M_ρ⁻¹` in
`xPlusPaper = tx - M_ρ⁻¹ • G^η_{L_ρ(·, λ)}(tx)` can push `xPlusPaper` outside `dom h`, leaving
the composite Lagrangian subdifferential empty even though all convexity, smoothness, Slater,
compact-domain (`D ≥ 1`), and gradient-mapping norm assumptions hold. -/
theorem exists_counterexample_prop_lag_subgradient_unrepaired :
    let E := EuclideanSpace ℝ (Fin 1)
    ∃ (f : E → ℝ) (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] E) (b : E)
      (L_f D ρ ε : ℝ) (η : ℝ≥0) (lam tx : E),
      0 < L_f ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f grad_f ∧
      IsClosedProperConvex h ∧ HasLinearCompositeSlater h A b ∧
      Bornology.IsBounded {x : E | h x ≠ ⊤} ∧ 1 ≤ D ∧
      (∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D) ∧
      0 < ρ ∧ 0 < η ∧ (η : ℝ) * (L_f + ρ * ‖A‖ ^ 2) ≤ 1 ∧
      h tx ≠ ⊤ ∧ 0 < ε ∧
      let grad_Lρ := fun x : E ↦ grad_f x + A.adjoint lam + ρ • A.adjoint (A x - b)
      ‖TauCeti.gradMapping grad_Lρ h η tx‖ ≤ ε / 2 ∧
      let xPlusPaper := tx - (L_f + ρ * ‖A‖ ^ 2)⁻¹ • TauCeti.gradMapping grad_Lρ h η tx
      let lamPlus := lam + ρ • (A xPlusPaper - b)
      ∀ v : E, v ∉ TauCeti.subdifferential (innerₗ E)
        (TauCeti.erealCompositeObj (fun x : E ↦ linearLagrangian f A b x lamPlus) h)
        xPlusPaper := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  have hnorm_eq (x : E) : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  let f : E → ℝ := fun x ↦ -10 * x 0
  let grad_f : E → E := fun _ ↦ WithLp.toLp 2 ![-10]
  let Ω : Set E := {x : E | x 0 ∈ Icc (-1 : ℝ) 1}
  let h : E → EReal := fun x ↦ if x 0 ∈ Icc (-1 : ℝ) 1 then 0 else ⊤
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let η : ℝ≥0 := 1 / 4
  let tx : E := WithLp.toLp 2 ![1 / 2]
  have hf_conv : ConvexOn ℝ univ f := ⟨convex_univ, fun x _ y _ a c _ _ _ ↦ by
    change -10 * (a * x 0 + c * y 0) ≤ a * (-10 * x 0) + c * (-10 * y 0)
    linarith⟩
  have hf_lip : TauCeti.HasLipschitzGrad 1 f grad_f := by
    have hf_eq : f = fun x : E ↦ (innerSL ℝ (WithLp.toLp 2 ![-10])) x := by
      ext x
      simp [f, PiLp.inner_apply]
      ring
    exact ⟨zero_le_one, fun _ ↦ hf_eq ▸ (innerSL ℝ (WithLp.toLp 2 ![-10])).hasFDerivAt,
      fun _ _ ↦ by simp [grad_f]⟩
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ by dsimp only [h]; split_ifs <;> simp, 0, by simp [h]⟩
  have hh_lsc : LowerSemicontinuous h := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · have htop_pre : h ⁻¹' Iic ⊤ = univ := eq_univ_of_forall fun x ↦ (le_top : h x ≤ ⊤)
      exact htop_pre ▸ isClosed_univ
    · by_cases hr0 : (0 : EReal) ≤ r
      · have heq :
            h ⁻¹' Iic r = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Icc (-1 : ℝ) 1 := by
          ext x
          change (if x 0 ∈ Icc (-1 : ℝ) 1 then (0 : EReal) else ⊤) ≤ r ↔ x 0 ∈ Icc (-1 : ℝ) 1
          split_ifs with hx <;> simp [hx, hr0, hr_top]
        exact heq ▸ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      · push Not at hr0
        have heq : h ⁻¹' Iic r = ∅ := by
          ext x
          simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, h]
          split_ifs
          · exact hr0
          · exact lt_top_iff_ne_top.2 hr_top
        exact heq ▸ isClosed_empty
  have hΩ_conv : Convex ℝ Ω :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap
  have hh_epi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2} := by
    have h_ite : h = fun x ↦ if x ∈ Ω then ((0 : ℝ) : EReal) else ⊤ := by ext x; rfl
    exact h_ite ▸ TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_const 0 hΩ_conv)
  have hh : IsClosedProperConvex h := isClosedProperConvex_iff.2 ⟨hh_prop, hh_epi, hh_lsc⟩
  have hdom_iff (x : E) : h x ≠ ⊤ ↔ x 0 ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [h]
    split_ifs with hx <;> simp [hx]
  have hsl : HasLinearCompositeSlater h A 0 := by
    rw [hasLinearCompositeSlater_iff]
    refine ⟨0, interior_subset_intrinsicInterior ?_, by simp [A]⟩
    rw [mem_interior]
    refine ⟨Metric.ball (0 : E) 1, fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
    rw [Metric.mem_ball, dist_zero_right, hnorm_eq] at hx
    exact (hdom_iff x).2 (abs_le.1 hx.le)
  have hbdd : Bornology.IsBounded {x : E | h x ≠ ⊤} :=
    Metric.isBounded_closedBall (x := (0 : E)) (r := 1) |>.subset fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_eq]
      exact abs_le.2 ((hdom_iff x).1 hx)
  have hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ 2 := fun x y hx hy ↦ by
    have hx' := (hdom_iff x).1 hx
    have hy' := (hdom_iff y).1 hy
    rw [hnorm_eq, abs_le]
    change -2 ≤ x 0 - y 0 ∧ x 0 - y 0 ≤ 2
    exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩
  have hnormA : ‖A‖ = 1 := ContinuousLinearMap.norm_id
  have hη : 0 < η := by norm_num [η]
  have hηM : (η : ℝ) * (1 + 1 * ‖A‖ ^ 2) ≤ 1 := by rw [hnormA]; norm_num [η]
  have htx : h tx ≠ ⊤ := (hdom_iff tx).2 (by change (1 / 2 : ℝ) ∈ Icc (-1) 1; norm_num)
  let grad_Lρ : E → E := fun x ↦ grad_f x + A.adjoint 0 + (1 : ℝ) • A.adjoint (A x - 0)
  let z : E := tx - (η : ℝ) • grad_Lρ tx
  let p : E := WithLp.toLp 2 ![1]
  have hp_mem : p 0 ∈ Icc (-1 : ℝ) 1 := by change (1 : ℝ) ∈ Icc (-1) 1; norm_num
  have hp0 : h p = 0 := by simp only [h, hp_mem, ↓reduceIte]
  have hp_sub : ((η : ℝ)⁻¹ • (z - p)) ∈ TauCeti.subdifferential (innerₗ E) h p := by
    rw [TauCeti.mem_subdifferential_iff, hp0]
    refine ⟨by simp, by simp, fun y ↦ ?_⟩
    by_cases hy : y 0 ∈ Icc (-1 : ℝ) 1
    · have hy0 : h y = 0 := by simp only [h, hy, ↓reduceIte]
      rw [hy0, zero_add, innerₗ_apply_apply, EReal.coe_nonpos, PiLp.inner_apply, Fin.sum_univ_one]
      have hval : ((η : ℝ)⁻¹ • (z - p)) 0 = 15 / 2 := by
        have h_adj : A.adjoint = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.adjoint_id
        dsimp only [z, grad_Lρ, A]
        rw [h_adj]
        change (η : ℝ)⁻¹ * ((1 / 2 - (η : ℝ) * (-10 + 0 + 1 * (1 / 2 - 0))) - 1) = 15 / 2
        norm_num [η]
      have hydiff : (y - p) 0 = y 0 - 1 := rfl
      rw [hval, hydiff]
      simp only [RCLike.inner_apply, conj_trivial]
      linarith [hy.2]
    · have hy_top : h y = ⊤ := by simp only [h, hy, ↓reduceIte]
      rw [hy_top]
      exact le_top
  have hp_res : p ∈ TauCeti.moreauYosidaResolvent h η z :=
    (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hh.isProper hh.convex_epigraph
      hη).2 hp_sub
  have hprox_eq : TauCeti.proxGradStep grad_Lρ h η tx = p :=
    TauCeti.subsingleton_moreauYosidaResolvent hh.isProper hh.convex_epigraph hη z
      (TauCeti.proximalMap_mem_of_nonempty ⟨p, hp_res⟩) hp_res
  have hG0 : (TauCeti.gradMapping grad_Lρ h η tx) 0 = -2 := by
    rw [TauCeti.gradMapping_of_pos grad_Lρ h hη tx, hprox_eq]
    change (η : ℝ)⁻¹ * ((1 / 2 : ℝ) - 1) = -2
    norm_num [η]
  have hG_norm : ‖TauCeti.gradMapping grad_Lρ h η tx‖ ≤ (4 : ℝ) / 2 := by
    rw [hnorm_eq, hG0]
    norm_num
  let xPlusPaper : E := tx - (1 + 1 * ‖A‖ ^ 2)⁻¹ • TauCeti.gradMapping grad_Lρ h η tx
  have hxP_top : h xPlusPaper = ⊤ := by
    have hxP0 : xPlusPaper 0 = 3 / 2 := by
      change (1 / 2 : ℝ) - (1 + 1 * ‖A‖ ^ 2)⁻¹ * (TauCeti.gradMapping grad_Lρ h η tx) 0 = 3 / 2
      rw [hnormA, hG0]
      norm_num
    have hnot : xPlusPaper 0 ∉ Icc (-1 : ℝ) 1 := by rw [hxP0]; norm_num
    simp only [h, hnot, ↓reduceIte]
  exact ⟨f, grad_f, h, A, 0, 1, 2, 1, 4, η, 0, tx, zero_lt_one, hf_conv, hf_lip, hh, hsl,
    hbdd, by norm_num, hD, zero_lt_one, hη, hηM, htx, by norm_num, hG_norm, fun _ hv ↦
      TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv
        (TauCeti.erealCompositeObj_eq_top_iff.2 hxP_top)⟩

end StepSizeCounterexample

end Papers.arxiv_2602_17878

end

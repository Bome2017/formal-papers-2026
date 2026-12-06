module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Shima Shabani, Michael
   Breuss, "Reservoir Zero-Coordinatewise Projected Subspace Search for Minimization Over Sparse
   Symmetric Sets in Machine Learning", arXiv:2606.28124, https://arxiv.org/abs/2606.28124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_28124.AlgorithmAndDescent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Strong

/-!
# Local Linear Convergence Rate and Logarithmic Complexity

Formalization of restricted strong convexity, restricted projected-gradient error bounds, local
candidate richness, inexact restricted descent, conditional local linear convergence rate, and
conditional local logarithmic iteration complexity (`O(log(1/ε))`) from `arXiv:2606.28124`:

1. **Restricted strong convexity and smoothness**:
   `HasRestrictedStrongConvexity`, `lipschitzOn_restrictedGrad_of_rsc`,
   `restrictedObj_descent_le_of_rsc`, `strongConvexOn_restrictedObj_of_rsc`, and
   `restrictedObj_strongConvex_tangent_le_of_rsc`.
2. **Restricted projected-gradient mapping and local regularity**:
   `restrictedProjGradMap`, `restrictedPGTrial`, `restrictedPGTrial_mem_liftedFixedSupport`,
   `HasRestrictedPGErrorBound`, `HasLocalCandidateRichness`, `restrictedPGTrial_decrease_ge`, and
   `restrictedPGTrial_mem_ball_of_rsc`.
3. **Inexact descent, linear convergence rate, and logarithmic complexity**:
   `actualDecrease_ge_of_inexact_descent`, `localLinearRateConst`,
   `local_linear_rate_under_safeguard`, `local_linear_rate_under_safeguard_ball`,
   `geomDecay_le_eps_of_nat_ceil_log`, and `local_log_iteration_complexity`.

## Main declarations

- `Papers.arxiv_2606_28124.HasRestrictedStrongConvexity`,
  `Papers.arxiv_2606_28124.lipschitzOn_restrictedGrad_of_rsc`,
  `Papers.arxiv_2606_28124.restrictedObj_descent_le_of_rsc`,
  `Papers.arxiv_2606_28124.strongConvexOn_restrictedObj_of_rsc`,
  `Papers.arxiv_2606_28124.restrictedObj_strongConvex_tangent_le_of_rsc`.
- `Papers.arxiv_2606_28124.restrictedProjGradMap`,
  `Papers.arxiv_2606_28124.restrictedPGTrial`,
  `Papers.arxiv_2606_28124.restrictedPGTrial_mem_liftedFixedSupport`,
  `Papers.arxiv_2606_28124.HasRestrictedPGErrorBound`,
  `Papers.arxiv_2606_28124.HasLocalCandidateRichness`,
  `Papers.arxiv_2606_28124.restrictedPGTrial_decrease_ge`,
  `Papers.arxiv_2606_28124.restrictedPGTrial_mem_ball_of_rsc`.
- `Papers.arxiv_2606_28124.actualDecrease_ge_of_inexact_descent`,
  `Papers.arxiv_2606_28124.localLinearRateConst`,
  `Papers.arxiv_2606_28124.local_linear_rate_under_safeguard`,
  `Papers.arxiv_2606_28124.local_linear_rate_under_safeguard_ball`,
  `Papers.arxiv_2606_28124.geomDecay_le_eps_of_nat_ceil_log`,
  `Papers.arxiv_2606_28124.local_log_iteration_complexity`.

## Source correspondence

- Assumption 4: `HasRestrictedStrongConvexity`, `lipschitzOn_restrictedGrad_of_rsc`,
  `restrictedObj_descent_le_of_rsc`, `strongConvexOn_restrictedObj_of_rsc`,
  `restrictedObj_strongConvex_tangent_le_of_rsc`.
- Assumption 5, Eq. (44):
  `restrictedProjGradMap`, `restrictedPGTrial`, `HasRestrictedPGErrorBound`,
  `HasLocalCandidateRichness`, `restrictedPGTrial_decrease_ge`,
  `restrictedPGTrial_mem_ball_of_rsc`.
- Proposition 2: `actualDecrease_ge_of_inexact_descent`.
- Theorem 4, Eq. (45): `localLinearRateConst`,
  `local_linear_rate_under_safeguard`, `local_linear_rate_under_safeguard_ball`,
  `geomDecay_le_eps_of_nat_ceil_log`, `local_log_iteration_complexity`.

## Formalization Notes

Two local-convergence statements in `RZCW-PSS.tex` require explicit hypotheses or index shifts
documented in `README.md#formalization-notes` alongside compiling counterexamples in
`Papers/arxiv_2606_28124/LocalRateCounterexamples.lean`:
1. Proposition 2 (`RZCW-PSS.tex` L2651–2669) assumes only an open neighborhood
   `N`, whereas the descent lemma requires convexity of `N` (or segment containment
   `[x^k, \tilde{x}^k] \subseteq N`).
2. Theorem 4 (`RZCW-PSS.tex` L2798–2839) omits convexity/segment containment on
   `N` and trial-point invariance (`\tilde{x}^k \in N`), and states contraction `∀ k ≥ k₀` where
   `k₀` is the entry time into `N`, whereas its proof shifts `k₀` past safeguard stabilization to
   `∃ K ≥ k₀, ∀ k ≥ K`. (`local_linear_rate_under_safeguard_ball` eliminates both extra
   `N`-hypotheses on Euclidean balls `Metric.ball xStar r`.)
-/

public section

namespace Papers.arxiv_2606_28124

open Filter Set
open scoped Gradient InnerProductSpace Topology

/-! ### 1. Restricted strong convexity and Hessian-to-first-order bridges -/

section RestrictedStrongConvexity

variable {n : ℕ}

private lemma toDual_eq_innerSL_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext; simp [innerSL_apply_apply]

private lemma norm_innerSL_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : ‖innerSL ℝ v‖ = ‖v‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
    simpa [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm v w) ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hle : ‖v‖ * ‖v‖ ≤ ‖innerSL ℝ v‖ * ‖v‖ := by
      calc ‖v‖ * ‖v‖ = ‖(innerSL ℝ v) v‖ := by
            rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq,
              Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg v))]
        _ ≤ ‖innerSL ℝ v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv)

private lemma opNorm_le_of_symm_bilin_quad_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsymm : ∀ u v : E, B u v = B v u)
    (hquad : ∀ v : E, 0 ≤ B v v ∧ B v v ≤ M * ‖v‖ ^ 2) : ‖B‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg u)) fun v ↦ ?_
  by_cases hu : u = 0; · subst hu; simp
  by_cases hv : v = 0; · subst hv; simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let uHat : E := ‖u‖⁻¹ • u; let vHat : E := ‖v‖⁻¹ • v
  have huHat : ‖uHat‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have hvHat : ‖vHat‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hpol : 4 * B uHat vHat =
      B (uHat + vHat) (uHat + vHat) - B (uHat - vHat) (uHat - vHat) := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsymm vHat uHat]; ring
  have hsq_add : ‖uHat + vHat‖ ^ 2 ≤ 4 := by
    have : ‖uHat + vHat‖ ≤ 2 := (norm_add_le uHat vHat).trans (by rw [huHat, hvHat]; norm_num)
    nlinarith [norm_nonneg (uHat + vHat)]
  have hsq_sub : ‖uHat - vHat‖ ^ 2 ≤ 4 := by
    have : ‖uHat - vHat‖ ≤ 2 := (norm_sub_le uHat vHat).trans (by rw [huHat, hvHat]; norm_num)
    nlinarith [norm_nonneg (uHat - vHat)]
  have h1 := hquad (uHat + vHat); have h2 := hquad (uHat - vHat)
  have h1_le : B (uHat + vHat) (uHat + vHat) ≤ 4 * M :=
    h1.2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsq_add hM)
  have h2_le : B (uHat - vHat) (uHat - vHat) ≤ 4 * M :=
    h2.2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsq_sub hM)
  have habs_hat : |B uHat vHat| ≤ M := abs_le.mpr ⟨by linarith [h1.1], by linarith [h2.1]⟩
  have hscale : B u v = (‖u‖ * ‖v‖) * B uHat vHat := by
    dsimp only [uHat, vHat]; simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp [hu_pos.ne', hv_pos.ne']
  rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_nonneg (mul_nonneg hu_pos.le hv_pos.le)]
  calc (‖u‖ * ‖v‖) * |B uHat vHat|
      ≤ (‖u‖ * ‖v‖) * M := mul_le_mul_of_nonneg_left habs_hat (mul_nonneg hu_pos.le hv_pos.le)
    _ = M * ‖u‖ * ‖v‖ := by ring

/-- **Restricted Strong Convexity and Smoothness**:
`f` is twice continuously differentiable on `ℝ^n`, `0 < μ ≤ L`, and at every `x ∈ N` with
`activeSupport x ⊆ TStar`, the restricted Hessian satisfies `μ I ⪯ ∇²_{T*} f(x) ⪯ L I`. -/
@[expose, nolint defsWithUnderscore]
def HasRestrictedStrongConvexity (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (TStar : Finset (Fin n)) (N : Set (EuclideanSpace ℝ (Fin n))) (μ L : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ 0 < μ ∧ μ ≤ L ∧
    ∀ x ∈ N, activeSupport x ⊆ TStar → ∀ v : EuclideanSpace ℝ TStar,
      μ * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ f) x) (embedSupport TStar v) (embedSupport TStar v) ∧
      (fderiv ℝ (fderiv ℝ f) x) (embedSupport TStar v) (embedSupport TStar v) ≤ L * ‖v‖ ^ 2

/-- Definitional unfolding of `HasRestrictedStrongConvexity`. -/
theorem hasRestrictedStrongConvexity_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (TStar : Finset (Fin n)) (N : Set (EuclideanSpace ℝ (Fin n))) (μ L : ℝ) :
    HasRestrictedStrongConvexity f TStar N μ L = (ContDiff ℝ 2 f ∧ 0 < μ ∧ μ ≤ L ∧
      ∀ x ∈ N, activeSupport x ⊆ TStar → ∀ v : EuclideanSpace ℝ TStar,
        μ * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ f) x) (embedSupport TStar v) (embedSupport TStar v) ∧
        (fderiv ℝ (fderiv ℝ f) x) (embedSupport TStar v) (embedSupport TStar v) ≤ L * ‖v‖ ^ 2) :=
  rfl

/-- Characterization of `HasRestrictedStrongConvexity`. -/
theorem hasRestrictedStrongConvexity_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {TStar : Finset (Fin n)} {N : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ} :
    HasRestrictedStrongConvexity f TStar N μ L ↔ ContDiff ℝ 2 f ∧ 0 < μ ∧ μ ≤ L ∧
      ∀ x ∈ N, activeSupport x ⊆ TStar → ∀ v : EuclideanSpace ℝ TStar,
        μ * ‖v‖ ^ 2 ≤ (fderiv ℝ (fderiv ℝ f) x) (embedSupport TStar v) (embedSupport TStar v) ∧
        (fderiv ℝ (fderiv ℝ f) x) (embedSupport TStar v) (embedSupport TStar v) ≤ L * ‖v‖ ^ 2 :=
  Iff.rfl

private lemma contDiff_restrictedObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (TStar : Finset (Fin n)) :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ TStar ↦ f (embedSupport TStar w)) :=
  hf.comp (embedSupport TStar).toContinuousLinearMap.contDiff

private lemma hasFDerivAt_restrictedObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (TStar : Finset (Fin n))
    {w : EuclideanSpace ℝ TStar}
    (hgrad : HasFDerivAt f (innerSL ℝ (g (embedSupport TStar w))) (embedSupport TStar w)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ TStar ↦ f (embedSupport TStar z))
      (innerSL ℝ (restrictSupport TStar (g (embedSupport TStar w)))) w := by
  have heq :
      (innerSL ℝ (g (embedSupport TStar w))).comp (embedSupport TStar).toContinuousLinearMap =
        innerSL ℝ (restrictSupport TStar (g (embedSupport TStar w))) := by
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, innerSL_apply_apply]
    exact inner_eq_inner_restrictSupport TStar (g (embedSupport TStar w)) v
  exact heq ▸ hgrad.comp w (embedSupport TStar).toContinuousLinearMap.hasFDerivAt

private lemma fderiv_fderiv_restrictedObj_apply {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (TStar : Finset (Fin n)) (w u v : EuclideanSpace ℝ TStar) :
    fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ TStar ↦ f (embedSupport TStar z))) w u v =
      fderiv ℝ (fderiv ℝ f) (embedSupport TStar w) (embedSupport TStar u)
        (embedSupport TStar v) := by
  let U : EuclideanSpace ℝ TStar →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (embedSupport TStar).toContinuousLinearMap
  have hcomp := TauCeti.fderiv_fderiv_comp_apply (f := f) (φ := U) (b := w)
    hf.contDiffAt U.contDiff.contDiffAt u v
  have hDU : ∀ b, fderiv ℝ U b = U := fun _ ↦ U.fderiv
  have hD2U : fderiv ℝ (fderiv ℝ U) w = 0 := by
    rw [show (fderiv ℝ fun x ↦ U x) = fun _ ↦ U from funext hDU]
    exact (hasFDerivAt_const U w).fderiv
  rw [show f ∘ ⇑U = fun z ↦ f (embedSupport TStar z) from rfl, hDU w, hD2U] at hcomp
  simpa [U] using hcomp

private lemma norm_fderiv_fderiv_restrictedObj_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {TStar : Finset (Fin n)} {N : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ}
    (hrsc : HasRestrictedStrongConvexity f TStar N μ L) {w : EuclideanSpace ℝ TStar}
    (hw : embedSupport TStar w ∈ N) :
    ‖fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ TStar ↦ f (embedSupport TStar z))) w‖ ≤ L := by
  have hφ := contDiff_restrictedObj hrsc.1 TStar
  refine opNorm_le_of_symm_bilin_quad_bound (hrsc.2.1.le.trans hrsc.2.2.1)
    (hφ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq fun v ↦ ?_
  rw [fderiv_fderiv_restrictedObj_apply hrsc.1 TStar w v v]
  have hq := hrsc.2.2.2 (embedSupport TStar w) hw (activeSupport_embedSupport_subset TStar w) v
  exact ⟨(mul_nonneg hrsc.2.1.le (sq_nonneg _)).trans hq.1, hq.2⟩

/-- **Restricted gradient Lipschitz continuity**: on any convex `S` with
`embedSupport TStar '' S ⊆ N`, `w ↦ restrictSupport TStar (g (embedSupport TStar w))` is
`L`-Lipschitz on `S`. -/
theorem lipschitzOn_restrictedGrad_of_rsc {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {TStar : Finset (Fin n)}
    {N : Set (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ TStar)} {μ L : ℝ}
    (hrsc : HasRestrictedStrongConvexity f TStar N μ L)
    (hgrad : ∀ x ∈ N, activeSupport x ⊆ TStar → HasFDerivAt f (innerSL ℝ (g x)) x)
    (hS_conv : Convex ℝ S) (hSN : embedSupport TStar '' S ⊆ N) :
    ∀ u ∈ S, ∀ v ∈ S,
      ‖restrictSupport TStar (g (embedSupport TStar u)) -
        restrictSupport TStar (g (embedSupport TStar v))‖ ≤ L * ‖u - v‖ := by
  let φ : EuclideanSpace ℝ TStar → ℝ := fun z ↦ f (embedSupport TStar z)
  have hφ := contDiff_restrictedObj hrsc.1 TStar
  have hfderiv_eq : ∀ w ∈ S,
      fderiv ℝ φ w = innerSL ℝ (restrictSupport TStar (g (embedSupport TStar w))) := fun w hw ↦
    (hasFDerivAt_restrictedObj TStar (hgrad _ (hSN ⟨w, hw, rfl⟩)
      (activeSupport_embedSupport_subset TStar w))).fderiv
  intro u hu v hv
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ (hφ.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt)
    (fun w hw ↦ norm_fderiv_fderiv_restrictedObj_le hrsc (hSN ⟨w, hw, rfl⟩)) hS_conv hv hu
  rwa [hfderiv_eq u hu, hfderiv_eq v hv, ← map_sub, norm_innerSL_eq] at hmv

/-- **Restricted descent lemma**: for `w₁, w₂ ∈ S` with `S` convex and
`embedSupport TStar '' S ⊆ N`,
`f (embedSupport TStar w₂) ≤ f (embedSupport TStar w₁) + ⟪g_T(w₁), w₂ - w₁⟫ + (L/2)‖w₂ - w₁‖²`. -/
theorem restrictedObj_descent_le_of_rsc {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {TStar : Finset (Fin n)}
    {N : Set (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ TStar)} {μ L : ℝ}
    (hrsc : HasRestrictedStrongConvexity f TStar N μ L)
    (hgrad : ∀ x ∈ N, activeSupport x ⊆ TStar → HasFDerivAt f (innerSL ℝ (g x)) x)
    (hS_conv : Convex ℝ S) (hSN : embedSupport TStar '' S ⊆ N)
    {w₁ w₂ : EuclideanSpace ℝ TStar} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    f (embedSupport TStar w₂) ≤ f (embedSupport TStar w₁) +
      ⟪restrictSupport TStar (g (embedSupport TStar w₁)), w₂ - w₁⟫_ℝ +
      (L / 2) * ‖w₂ - w₁‖ ^ 2 := by
  let φ : EuclideanSpace ℝ TStar → ℝ := fun z ↦ f (embedSupport TStar z)
  have hφ := contDiff_restrictedObj hrsc.1 TStar
  have hgrad_φ : ∀ z ∈ S, ∇ φ z = restrictSupport TStar (g (embedSupport TStar z)) := fun z hz ↦ by
    have hd := hasFDerivAt_restrictedObj TStar
      (hgrad _ (hSN ⟨z, hz, rfl⟩) (activeSupport_embedSupport_subset TStar z))
    rw [← toDual_eq_innerSL_gen, ← hasGradientAt_iff_hasFDerivAt] at hd; exact hd.gradient
  have hdesc := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn hS_conv
    (fun z _ ↦ hφ.contDiffAt.differentiableAt (by norm_num))
    (fun u hu v hv ↦ by
      rw [hgrad_φ u hu, hgrad_φ v hv]
      exact lipschitzOn_restrictedGrad_of_rsc hrsc hgrad hS_conv hSN u hu v hv) hw₁ hw₂
  rw [hgrad_φ w₁ hw₁] at hdesc; linarith

/-- **Restricted `μ`-strong convexity**: on any convex `S` with
`embedSupport TStar '' S ⊆ N`, `w ↦ f (embedSupport TStar w)` is `μ`-strongly convex on `S`. -/
theorem strongConvexOn_restrictedObj_of_rsc {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {TStar : Finset (Fin n)} {N : Set (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ TStar)} {μ L : ℝ}
    (hrsc : HasRestrictedStrongConvexity f TStar N μ L)
    (hS_conv : Convex ℝ S) (hSN : embedSupport TStar '' S ⊆ N) :
    StrongConvexOn S μ (fun w ↦ f (embedSupport TStar w)) := by
  let φ : EuclideanSpace ℝ TStar → ℝ := fun z ↦ f (embedSupport TStar z)
  have hφ := contDiff_restrictedObj hrsc.1 TStar
  refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let d := y - x; let γ : ℝ → EuclideanSpace ℝ TStar := fun t ↦ x + t • d
  let c := μ * ‖d‖ ^ 2
  let ψ : ℝ → ℝ := fun t ↦ φ (γ t) - (c / 2) * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (γ t) d - c * t
  let ψ'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ φ) (γ t) d d - c
  have hγ : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add x
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) ψ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := ψ') (f'' := ψ'') (convex_Icc 0 1)
      (((hφ.continuous.comp (by fun_prop : Continuous γ)).sub
        (continuous_const.mul (continuous_pow 2))).continuousOn)
      (fun t _ ↦ ((hφ.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        t (hγ t)).sub (((hasDerivAt_pow 2 t).const_mul (c / 2)).congr_deriv
          (by simp; ring)) |>.hasDerivWithinAt)
      (fun t _ ↦ ((((hφ.contDiffAt.hasFDerivAt_fderiv le_rfl).comp_hasDerivAt
        t (hγ t)).clm_apply (hasDerivAt_const t d)).congr_deriv
        (by dsimp only [φ]; simp)).sub
        (by simpa using (hasDerivAt_id t).const_mul c) |>.hasDerivWithinAt)
      (fun t ht ↦ ?_)
    have hq := hrsc.2.2.2 (embedSupport TStar (γ t))
      (hSN ⟨γ t, hS_conv.add_smul_sub_mem hx hy (interior_subset ht), rfl⟩)
      (activeSupport_embedSupport_subset TStar (γ t)) d
    have heq := fderiv_fderiv_restrictedObj_apply hrsc.1 TStar (γ t) d d
    dsimp only [ψ'', c]; linarith [hq.1]
  have hineq := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
  have hγb : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, γ, d]; rw [ha_eq]; module
  dsimp only [ψ, smul_eq_mul, c] at hineq
  rw [show a * 0 + b * 1 = a • (0 : ℝ) + b • (1 : ℝ) from rfl, hγb,
    show γ 0 = x by simp [γ], show γ 1 = y by simp [γ, d], norm_sub_rev y x] at hineq
  have hident : a * (φ x - μ * ‖x - y‖ ^ 2 / 2 * 0 ^ 2) +
      b * (φ y - μ * ‖x - y‖ ^ 2 / 2 * 1 ^ 2) +
      μ * ‖x - y‖ ^ 2 / 2 * (a • (0 : ℝ) + b • (1 : ℝ)) ^ 2 =
      a * φ x + b * φ y - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    simp only [smul_eq_mul]; rw [ha_eq]; ring
  change φ (a • x + b • y) ≤ a * φ x + b * φ y - a * b * (μ / 2 * ‖x - y‖ ^ 2)
  linarith

/-- **Strong-convexity tangent paraboloid bound**: for `w₁, w₂ ∈ S` with `S`
convex and `embedSupport TStar '' S ⊆ N`,
`f (embedSupport TStar w₁) + ⟪g_T(w₁), w₂ - w₁⟫ + (μ / 2) * ‖w₂ - w₁‖ ^ 2 ≤
  f (embedSupport TStar w₂)`. -/
theorem restrictedObj_strongConvex_tangent_le_of_rsc {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {TStar : Finset (Fin n)}
    {N : Set (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ TStar)} {μ L : ℝ}
    (hrsc : HasRestrictedStrongConvexity f TStar N μ L)
    (hgrad : ∀ x ∈ N, activeSupport x ⊆ TStar → HasFDerivAt f (innerSL ℝ (g x)) x)
    (hS_conv : Convex ℝ S) (hSN : embedSupport TStar '' S ⊆ N)
    {w₁ w₂ : EuclideanSpace ℝ TStar} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    f (embedSupport TStar w₁) +
      ⟪restrictSupport TStar (g (embedSupport TStar w₁)), w₂ - w₁⟫_ℝ +
      (μ / 2) * ‖w₂ - w₁‖ ^ 2 ≤ f (embedSupport TStar w₂) := by
  have hsc := strongConvexOn_restrictedObj_of_rsc hrsc hS_conv hSN
  have hd := hasFDerivAt_restrictedObj TStar
    (hgrad _ (hSN ⟨w₁, hw₁, rfl⟩) (activeSupport_embedSupport_subset TStar w₁))
  simpa only [innerSL_apply_apply] using
    StrongConvexOn.add_add_le_of_hasFDerivWithinAt hsc hw₁ hw₂ hd.hasFDerivWithinAt

end RestrictedStrongConvexity

/-! ### 2. Restricted projected-gradient mapping and local regularity assumptions -/

section RestrictedProjectedGradient

variable {n : ℕ}

/-- Restricted projected-gradient mapping
`G_L^{T*}(x) = L (x_{T*} - proj_{C_{T*}}(x_{T*} - L⁻¹ g_{T*}(x)))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restrictedProjGradMap (C : Set (EuclideanSpace ℝ (Fin n)))
    (TStar : Finset (Fin n)) (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ TStar :=
  L • (restrictSupport TStar x - Optimization.metricProj (restrictedSet C TStar)
    (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x)))

/-- Definitional unfolding of `restrictedProjGradMap`. -/
theorem restrictedProjGradMap_def (C : Set (EuclideanSpace ℝ (Fin n))) (TStar : Finset (Fin n))
    (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    restrictedProjGradMap C TStar L g x =
      L • (restrictSupport TStar x - Optimization.metricProj (restrictedSet C TStar)
        (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x))) := rfl

/-- Coordinate evaluation of `restrictedProjGradMap`. -/
@[simp, grind =]
theorem restrictedProjGradMap_apply (C : Set (EuclideanSpace ℝ (Fin n))) (TStar : Finset (Fin n))
    (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j : TStar) :
    restrictedProjGradMap C TStar L g x j =
      L * (x j.1 - Optimization.metricProj (restrictedSet C TStar)
        (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x)) j) := by
  simp [restrictedProjGradMap_def]

/-- Norm identity for `restrictedProjGradMap`. -/
@[simp, grind =]
theorem norm_restrictedProjGradMap_eq (C : Set (EuclideanSpace ℝ (Fin n)))
    (TStar : Finset (Fin n)) (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖restrictedProjGradMap C TStar L g x‖ = |L| * ‖restrictSupport TStar x -
      Optimization.metricProj (restrictedSet C TStar)
        (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x))‖ := by
  rw [restrictedProjGradMap_def, norm_smul, Real.norm_eq_abs]

/-- Restricted projected-gradient trial point `\tilde x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restrictedPGTrial (C : Set (EuclideanSpace ℝ (Fin n)))
    (TStar : Finset (Fin n)) (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  embedSupport TStar (Optimization.metricProj (restrictedSet C TStar)
    (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x)))

/-- Definitional unfolding of `restrictedPGTrial`. -/
theorem restrictedPGTrial_def (C : Set (EuclideanSpace ℝ (Fin n))) (TStar : Finset (Fin n))
    (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    restrictedPGTrial C TStar L g x =
      embedSupport TStar (Optimization.metricProj (restrictedSet C TStar)
        (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x))) := rfl

/-- Coordinate evaluation of `restrictedPGTrial` on `TStar`. -/
@[simp, grind =]
theorem restrictedPGTrial_apply_mem {C : Set (EuclideanSpace ℝ (Fin n))}
    {TStar : Finset (Fin n)} (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∈ TStar) :
    restrictedPGTrial C TStar L g x i = Optimization.metricProj (restrictedSet C TStar)
      (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x)) ⟨i, hi⟩ :=
  embedSupport_apply_mem _ hi

/-- Coordinate evaluation of `restrictedPGTrial` outside `TStar`. -/
@[simp, grind =]
theorem restrictedPGTrial_apply_notMem {C : Set (EuclideanSpace ℝ (Fin n))}
    {TStar : Finset (Fin n)} (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∉ TStar) :
    restrictedPGTrial C TStar L g x i = 0 :=
  embedSupport_apply_notMem _ hi

/-- Coordinate restriction of `restrictedPGTrial` recovers the restricted Euclidean projection. -/
@[simp, grind =]
theorem restrictSupport_restrictedPGTrial (C : Set (EuclideanSpace ℝ (Fin n)))
    (TStar : Finset (Fin n)) (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    restrictSupport TStar (restrictedPGTrial C TStar L g x) =
      Optimization.metricProj (restrictedSet C TStar)
        (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x)) :=
  restrictSupport_embedSupport TStar _

/-- The active support of `restrictedPGTrial C TStar L g x` is contained in `TStar`. -/
theorem activeSupport_restrictedPGTrial_subset (C : Set (EuclideanSpace ℝ (Fin n)))
    (TStar : Finset (Fin n)) (L : ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    activeSupport (restrictedPGTrial C TStar L g x) ⊆ TStar :=
  activeSupport_embedSupport_subset TStar _

/-- For closed convex `C` and `x ∈ liftedFixedSupport C TStar`, the trial point
`restrictedPGTrial C TStar L g x` lies in `liftedFixedSupport C TStar`. -/
theorem restrictedPGTrial_mem_liftedFixedSupport {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {TStar : Finset (Fin n)} (L : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ liftedFixedSupport C TStar) :
    restrictedPGTrial C TStar L g x ∈ liftedFixedSupport C TStar := by
  have hm := Optimization.metricProj_mem (restrictedSet_nonempty_of_subset hx.1 hx.2)
    (isClosed_restrictedSet hC_closed TStar) (convex_restrictedSet hC_conv TStar)
    (restrictSupport TStar x - (1 / L) • restrictSupport TStar (g x))
  exact mem_liftedFixedSupport_iff.mpr
    ⟨mem_restrictedSet_iff.mp hm, activeSupport_restrictedPGTrial_subset C TStar L g x⟩

/-- **Restricted projected-gradient error bound**:
`0 < μ_pg` and `2 * μ_pg * (f x - f xStar) ≤ ‖restrictedProjGradMap C TStar L g x‖ ^ 2` for
every `x ∈ N` with `activeSupport x ⊆ TStar`. -/
@[expose, nolint defsWithUnderscore]
def HasRestrictedPGErrorBound (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (TStar : Finset (Fin n))
    (N : Set (EuclideanSpace ℝ (Fin n))) (L μ_pg : ℝ) : Prop :=
  0 < μ_pg ∧ ∀ x ∈ N, activeSupport x ⊆ TStar →
    2 * μ_pg * (f x - f xStar) ≤ ‖restrictedProjGradMap C TStar L g x‖ ^ 2

/-- Definitional unfolding of `HasRestrictedPGErrorBound`. -/
theorem hasRestrictedPGErrorBound_def (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (TStar : Finset (Fin n))
    (N : Set (EuclideanSpace ℝ (Fin n))) (L μ_pg : ℝ) :
    HasRestrictedPGErrorBound C f g xStar TStar N L μ_pg = (0 < μ_pg ∧
      ∀ x ∈ N, activeSupport x ⊆ TStar →
        2 * μ_pg * (f x - f xStar) ≤ ‖restrictedProjGradMap C TStar L g x‖ ^ 2) := rfl

/-- Characterization of `HasRestrictedPGErrorBound`. -/
theorem hasRestrictedPGErrorBound_iff {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {TStar : Finset (Fin n)}
    {N : Set (EuclideanSpace ℝ (Fin n))} {L μ_pg : ℝ} :
    HasRestrictedPGErrorBound C f g xStar TStar N L μ_pg ↔ 0 < μ_pg ∧
      ∀ x ∈ N, activeSupport x ⊆ TStar →
        2 * μ_pg * (f x - f xStar) ≤ ‖restrictedProjGradMap C TStar L g x‖ ^ 2 := Iff.rfl

/-- **Local candidate richness**:
for all `k ≥ k₀`, `Ω k` contains a point `xBar` with
`f xBar ≤ f (restrictedPGTrial C TStar L g (x k))`. -/
@[expose, nolint defsWithUnderscore]
def HasLocalCandidateRichness (C : Set (EuclideanSpace ℝ (Fin n)))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (TStar : Finset (Fin n)) (L : ℝ) (k₀ : ℕ) : Prop :=
  ∀ k ≥ k₀, ∃ xBar ∈ Ω k, f xBar ≤ f (restrictedPGTrial C TStar L g (x k))

/-- Definitional unfolding of `HasLocalCandidateRichness`. -/
theorem hasLocalCandidateRichness_def (C : Set (EuclideanSpace ℝ (Fin n)))
    (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (TStar : Finset (Fin n)) (L : ℝ) (k₀ : ℕ) :
    HasLocalCandidateRichness C Ω f g x TStar L k₀ =
      (∀ k ≥ k₀, ∃ xBar ∈ Ω k, f xBar ≤ f (restrictedPGTrial C TStar L g (x k))) := rfl

/-- Characterization of `HasLocalCandidateRichness`. -/
theorem hasLocalCandidateRichness_iff {C : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {TStar : Finset (Fin n)} {L : ℝ} {k₀ : ℕ} :
    HasLocalCandidateRichness C Ω f g x TStar L k₀ ↔
      ∀ k ≥ k₀, ∃ xBar ∈ Ω k, f xBar ≤ f (restrictedPGTrial C TStar L g (x k)) := Iff.rfl

/-- **Fixed-support projected-gradient sufficient decrease**: on closed convex `C` and convex `N`
satisfying `HasRestrictedStrongConvexity`, whenever `x ∈ liftedFixedSupport C TStar ∩ N` and
`restrictedPGTrial C TStar L g x ∈ N`,
`f (restrictedPGTrial C TStar L g x) ≤
  f x - (1 / (2 * L)) * ‖restrictedProjGradMap C TStar L g x‖ ^ 2`. -/
theorem restrictedPGTrial_decrease_ge {C N : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hN_conv : Convex ℝ N)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {TStar : Finset (Fin n)} {μ L : ℝ} (hrsc : HasRestrictedStrongConvexity f TStar N μ L)
    (hgrad : ∀ z ∈ N, activeSupport z ⊆ TStar → HasFDerivAt f (innerSL ℝ (g z)) z)
    {x : EuclideanSpace ℝ (Fin n)} (hx_mem : x ∈ liftedFixedSupport C TStar)
    (hx_N : x ∈ N) (htrial_N : restrictedPGTrial C TStar L g x ∈ N) :
    f (restrictedPGTrial C TStar L g x) ≤
      f x - (1 / (2 * L)) * ‖restrictedProjGradMap C TStar L g x‖ ^ 2 := by
  have hL_pos : 0 < L := lt_of_lt_of_le hrsc.2.1 hrsc.2.2.1
  let w := restrictSupport TStar x
  let wTilde := Optimization.metricProj (restrictedSet C TStar)
    (w - (1 / L) • restrictSupport TStar (g x))
  have hw_eq : embedSupport TStar w = x := embedSupport_restrictSupport_of_subset hx_mem.2
  have hdesc := restrictedObj_descent_le_of_rsc hrsc hgrad
    (hN_conv.linear_preimage (embedSupport TStar).toLinearMap) (Set.image_preimage_subset _ _)
    (show w ∈ embedSupport TStar ⁻¹' N by rwa [Set.mem_preimage, hw_eq]) htrial_N
  rw [hw_eq] at hdesc
  have hw_C := restrictSupport_mem_restrictedSet hx_mem.1 hx_mem.2
  have hvi := Optimization.inner_sub_metricProj_le_zero ⟨w, hw_C⟩
    (isClosed_restrictedSet hC_closed TStar) (convex_restrictedSet hC_conv TStar)
    (w - (1 / L) • restrictSupport TStar (g x)) hw_C
  change ⟪w - (1 / L) • restrictSupport TStar (g x) - wTilde, w - wTilde⟫_ℝ ≤ 0 at hvi
  rw [show w - (1 / L) • restrictSupport TStar (g x) - wTilde =
      (w - wTilde) - (1 / L) • restrictSupport TStar (g x) by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hvi
  have hinner_le : ⟪restrictSupport TStar (g x), wTilde - w⟫_ℝ ≤ -L * ‖wTilde - w‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvi hL_pos.le
    rw [mul_sub, ← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul, mul_zero] at hmul
    rw [show wTilde - w = -(w - wTilde) by abel, inner_neg_right, norm_neg]; linarith
  have hcoeff : (1 / (2 * L)) * ‖restrictedProjGradMap C TStar L g x‖ ^ 2 =
      (L / 2) * ‖wTilde - w‖ ^ 2 := by
    rw [norm_restrictedProjGradMap_eq, abs_of_pos hL_pos, mul_pow, norm_sub_rev w wTilde]
    field_simp [hL_pos.ne']
  change f (embedSupport TStar wTilde) ≤
    f x - (1 / (2 * L)) * ‖restrictedProjGradMap C TStar L g x‖ ^ 2
  linarith

private lemma metricProj_eq_self_of_isMinOn_ball {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    {TStar : Finset (Fin n)} {r L : ℝ} (hr : 0 < r) (hL_pos : 0 < L)
    (hxStar : xStar ∈ liftedFixedSupport C TStar)
    (hgrad_xStar : HasFDerivAt f (innerSL ℝ (g xStar)) xStar)
    (hxStar_min : ∀ z ∈ Metric.ball xStar r ∩ liftedFixedSupport C TStar, f xStar ≤ f z) :
    Optimization.metricProj (restrictedSet C TStar)
      (restrictSupport TStar xStar - (1 / L) • restrictSupport TStar (g xStar)) =
      restrictSupport TStar xStar := by
  let wStar := restrictSupport TStar xStar
  have hwStar_eq := embedSupport_restrictSupport_of_subset hxStar.2
  have hwStar_C := restrictSupport_mem_restrictedSet hxStar.1 hxStar.2
  refine ((Optimization.eq_metricProj_iff ⟨wStar, hwStar_C⟩
    (isClosed_restrictedSet hC_closed TStar) (convex_restrictedSet hC_conv TStar)).mpr
    ⟨hwStar_C, fun y hy ↦ ?_⟩).symm
  let z := embedSupport TStar y
  have hz_mem : z ∈ liftedFixedSupport C TStar :=
    mem_liftedFixedSupport_iff.mpr
      ⟨mem_restrictedSet_iff.mp hy, activeSupport_embedSupport_subset TStar y⟩
  have hev_ball : ∀ᶠ t : ℝ in 𝓝[>] 0, xStar + t • (z - xStar) ∈ Metric.ball xStar r :=
    ((by fun_prop : Continuous fun t : ℝ ↦ xStar + t • (z - xStar)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually
      (by simpa using Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr))
  have hseg : ∀ᶠ t : ℝ in 𝓝[>] 0, f xStar ≤ f (xStar + t • (z - xStar)) := by
    filter_upwards [hev_ball, Ioo_mem_nhdsGT zero_lt_one] with t ht_ball ht_01
    have hxt : xStar + t • (z - xStar) = (1 - t) • xStar + t • z := by
      rw [smul_sub, sub_smul, one_smul]; abel
    exact hxStar_min _ ⟨ht_ball, hxt ▸ convex_liftedFixedSupport hC_conv TStar hxStar hz_mem
      (sub_nonneg.mpr ht_01.2.le) ht_01.1.le (sub_add_cancel 1 t)⟩
  have hline : HasDerivAt (fun t : ℝ ↦ f (xStar + t • (z - xStar))) ⟪g xStar, z - xStar⟫_ℝ 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ xStar + t • (z - xStar)) (z - xStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - xStar)).const_add xStar
    simpa [Function.comp_def, innerSL_apply_apply] using (by simpa using hgrad_xStar :
      HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • (z - xStar))).comp_hasDerivAt 0 hp
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hge : 0 ≤ ⟪g xStar, z - xStar⟫_ℝ := by
    refine ge_of_tendsto htend ?_
    filter_upwards [hseg, self_mem_nhdsWithin] with t ht_le (ht_pos : 0 < t)
    simpa [slope_def_field, div_eq_inv_mul] using div_nonneg (sub_nonneg.mpr ht_le) ht_pos.le
  rw [show z - xStar = embedSupport TStar (y - wStar) by rw [map_sub, hwStar_eq],
    inner_eq_inner_restrictSupport] at hge
  rw [show wStar - (1 / L) • restrictSupport TStar (g xStar) - wStar =
      -((1 / L) • restrictSupport TStar (g xStar)) by abel,
    inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact mul_nonneg (one_div_pos.mpr hL_pos).le hge

/-- **Euclidean-ball contraction of the restricted projected-gradient step**: on
`Metric.ball xStar r` (`0 < r`) where `xStar ∈ liftedFixedSupport C TStar` minimizes `f` on
`Metric.ball xStar r ∩ liftedFixedSupport C TStar` under `HasRestrictedStrongConvexity`, every
`x ∈ Metric.ball xStar r` with `activeSupport x ⊆ TStar` contracts toward `xStar` by factor
`1 - μ / L` and remains inside `Metric.ball xStar r`. -/
theorem restrictedPGTrial_mem_ball_of_rsc {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    {TStar : Finset (Fin n)} {r μ L : ℝ} (hr : 0 < r)
    (hxStar : xStar ∈ liftedFixedSupport C TStar)
    (hrsc : HasRestrictedStrongConvexity f TStar (Metric.ball xStar r) μ L)
    (hgrad : ∀ z ∈ Metric.ball xStar r, activeSupport z ⊆ TStar →
      HasFDerivAt f (innerSL ℝ (g z)) z)
    (hxStar_min : ∀ z ∈ Metric.ball xStar r ∩ liftedFixedSupport C TStar, f xStar ≤ f z)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball xStar r)
    (hx_supp : activeSupport x ⊆ TStar) :
    ‖restrictedPGTrial C TStar L g x - xStar‖ ≤ (1 - μ / L) * ‖x - xStar‖ ∧
      restrictedPGTrial C TStar L g x ∈ Metric.ball xStar r := by
  have hL_pos : 0 < L := lt_of_lt_of_le hrsc.2.1 hrsc.2.2.1
  have h1μL_nn : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL_pos).mpr hrsc.2.2.1)
  let wStar := restrictSupport TStar xStar; let w := restrictSupport TStar x
  have hwStar_eq := embedSupport_restrictSupport_of_subset hxStar.2
  have hw_eq := embedSupport_restrictSupport_of_subset hx_supp
  have hxStar_fix := metricProj_eq_self_of_isMinOn_ball hC_closed hC_conv hr hL_pos hxStar
    (hgrad xStar (Metric.mem_ball_self hr) hxStar.2) hxStar_min
  let φ : EuclideanSpace ℝ TStar → ℝ := fun z ↦ f (embedSupport TStar z)
  have hφ := contDiff_restrictedObj hrsc.1 TStar
  let d := w - wStar
  let u := d - (1 / L) • (restrictSupport TStar (g x) - restrictSupport TStar (g xStar))
  let γ : ℝ → EuclideanSpace ℝ TStar := fun t ↦ wStar + t • d
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1,
      embedSupport TStar (γ t) ∈ Metric.ball xStar r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, ← hwStar_eq, ← map_sub, LinearIsometry.norm_map,
      show γ t - wStar = t • d by simp [γ], norm_smul, Real.norm_of_nonneg ht.1]
    have hd_lt : ‖d‖ < r := by
      have hx' : ‖x - xStar‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      rwa [← hw_eq, ← hwStar_eq, ← map_sub, LinearIsometry.norm_map] at hx'
    exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt hd_lt
  let ψ : ℝ → ℝ := fun t ↦ ⟪u, γ t⟫_ℝ - (1 / L) * fderiv ℝ φ (γ t) u
  let ψ' : ℝ → ℝ := fun t ↦ ⟪u, d⟫_ℝ - (1 / L) * fderiv ℝ (fderiv ℝ φ) (γ t) d u
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hγ : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add wStar
    have h1 : HasDerivAt (fun s : ℝ ↦ ⟪u, γ s⟫_ℝ) ⟪u, d⟫_ℝ t := by
      simpa [Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hγ
    have h2 : HasDerivAt (fun s ↦ fderiv ℝ φ (γ s) u) (fderiv ℝ (fderiv ℝ φ) (γ t) d u) t := by
      simpa using ((hφ.contDiffAt.hasFDerivAt_fderiv le_rfl).comp_hasDerivAt t hγ).clm_apply
        (hasDerivAt_const t u)
    exact h1.sub (h2.const_mul (1 / L))
  have hψ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ (1 - μ / L) * ‖d‖ * ‖u‖ := fun t ht ↦ by
    let B : EuclideanSpace ℝ TStar →L[ℝ] EuclideanSpace ℝ TStar →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ TStar)).toContinuousLinearMap -
        (1 / L) • fderiv ℝ (fderiv ℝ φ) (γ t)
    have hB_apply : ∀ a b, B a b = ⟪a, b⟫_ℝ - (1 / L) * fderiv ℝ (fderiv ℝ φ) (γ t) a b :=
      fun a b ↦ by simp [B]
    have hB_norm : ‖B‖ ≤ 1 - μ / L := opNorm_le_of_symm_bilin_quad_bound h1μL_nn
      (fun a b ↦ by rw [hB_apply, hB_apply, real_inner_comm,
        (hφ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq a b])
      fun v ↦ by
        rw [hB_apply, real_inner_self_eq_norm_sq, fderiv_fderiv_restrictedObj_apply hrsc.1]
        have hq := hrsc.2.2.2 (embedSupport TStar (γ t)) (hγ_ball t ht)
          (activeSupport_embedSupport_subset TStar (γ t)) v
        have hlo := mul_le_mul_of_nonneg_left hq.1 (one_div_pos.mpr hL_pos).le
        have hhi := mul_le_mul_of_nonneg_left hq.2 (one_div_pos.mpr hL_pos).le
        rw [show (1 / L) * (μ * ‖v‖ ^ 2) = (μ / L) * ‖v‖ ^ 2 by ring] at hlo
        rw [show (1 / L) * (L * ‖v‖ ^ 2) = ‖v‖ ^ 2 by field_simp [hL_pos.ne']] at hhi
        exact ⟨by linarith, by nlinarith⟩
    rw [show ψ' t = B d u by rw [hB_apply, real_inner_comm]]
    calc ‖B d u‖ ≤ ‖B d‖ * ‖u‖ := (B d).le_opNorm u
      _ ≤ (‖B‖ * ‖d‖) * ‖u‖ := mul_le_mul_of_nonneg_right (B.le_opNorm d) (norm_nonneg u)
      _ ≤ ((1 - μ / L) * ‖d‖) * ‖u‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg d)) (norm_nonneg u)
      _ = (1 - μ / L) * ‖d‖ * ‖u‖ := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt) (fun t ht ↦ hψ'_bound t (Ico_subset_Icc_self ht))
  have hfw : fderiv ℝ φ w = innerSL ℝ (restrictSupport TStar (g x)) := by
    have hd := hasFDerivAt_restrictedObj TStar (w := w) (by rw [hw_eq]; exact hgrad x hx hx_supp)
    rw [hw_eq] at hd; exact hd.fderiv
  have hfwS : fderiv ℝ φ wStar = innerSL ℝ (restrictSupport TStar (g xStar)) := by
    have hd := hasFDerivAt_restrictedObj TStar (w := wStar)
      (by rw [hwStar_eq]; exact hgrad xStar (Metric.mem_ball_self hr) hxStar.2)
    rw [hwStar_eq] at hd; exact hd.fderiv
  have hdiff_ψ : ψ 1 - ψ 0 = ‖u‖ ^ 2 := by
    dsimp only [ψ]
    rw [show γ 1 = w by simp [γ, d], show γ 0 = wStar by simp [γ],
      hfw, hfwS, innerSL_apply_apply, innerSL_apply_apply]
    have hinner : ⟪u, u⟫_ℝ = ⟪u, w⟫_ℝ - ⟪u, wStar⟫_ℝ -
        (1 / L) * (⟪u, restrictSupport TStar (g x)⟫_ℝ -
          ⟪u, restrictSupport TStar (g xStar)⟫_ℝ) := by
      simp only [u, d, inner_sub_right, real_inner_smul_right]
    rw [← real_inner_self_eq_norm_sq, hinner,
      real_inner_comm u (restrictSupport TStar (g x)),
      real_inner_comm u (restrictSupport TStar (g xStar))]
    ring
  rw [hdiff_ψ, Real.norm_of_nonneg (sq_nonneg _)] at hmv
  have hu_le : ‖u‖ ≤ (1 - μ / L) * ‖d‖ := by
    by_cases hu0 : u = 0
    · rw [hu0, norm_zero]; exact mul_nonneg h1μL_nn (norm_nonneg d)
    · exact le_of_mul_le_mul_right (by simpa [sq] using hmv) (norm_pos_iff.mpr hu0)
  have hcontract : ‖restrictedPGTrial C TStar L g x - xStar‖ ≤ (1 - μ / L) * ‖x - xStar‖ := by
    have hproj := (Optimization.lipschitzWith_one_metricProj (restrictedSet C TStar)).dist_le_mul
      (w - (1 / L) • restrictSupport TStar (g x))
      (wStar - (1 / L) • restrictSupport TStar (g xStar))
    rw [NNReal.coe_one, one_mul, hxStar_fix, dist_eq_norm, dist_eq_norm,
      show (w - (1 / L) • restrictSupport TStar (g x)) -
        (wStar - (1 / L) • restrictSupport TStar (g xStar)) = u by
        dsimp only [u, d]; rw [smul_sub]; abel] at hproj
    have hn1 : ‖restrictedPGTrial C TStar L g x - xStar‖ =
        ‖Optimization.metricProj (restrictedSet C TStar)
          (w - (1 / L) • restrictSupport TStar (g x)) - wStar‖ := by
      rw [restrictedPGTrial_def, ← hwStar_eq, ← map_sub, LinearIsometry.norm_map]
    have hn2 : ‖d‖ = ‖x - xStar‖ := by
      rw [← hw_eq, ← hwStar_eq, ← map_sub, LinearIsometry.norm_map]
    exact hn1 ▸ hproj.trans (hn2 ▸ hu_le)
  refine ⟨hcontract, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hx_norm : ‖x - xStar‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hsub1 : 1 - μ / L ≤ 1 := by linarith [div_nonneg hrsc.2.1.le hL_pos.le]
  exact hcontract.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hsub1).trans_lt hx_norm)

end RestrictedProjectedGradient

/-! ### 3. Inexact descent, linear convergence rate, and logarithmic complexity -/

section InexactDescentAndLinearRate

variable {n : ℕ}

/-- **Descent under inexact subproblem solutions**: under
`HasRestrictedStrongConvexity` on convex `N`, `HasLocalCandidateRichness`, fixed-support
containment `x k ∈ liftedFixedSupport C TStar ∩ N` with `restrictedPGTrial C TStar L g (x k) ∈ N`
for `k ≥ k₀`, inexact acceptance `f (x (k + 1)) ≤ candMin f (Ω k) + ξ k`, and relative error
`ξ k ≤ η * candGap f (x k) (Ω k)` with `η ∈ Ioo 0 1`,
`((1 - η) / (2 * L)) * ‖restrictedProjGradMap C TStar L g (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))`. -/
theorem actualDecrease_ge_of_inexact_descent {C N : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hN_conv : Convex ℝ N)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ξ : ℕ → ℝ}
    {TStar : Finset (Fin n)} {μ L η : ℝ} {k₀ : ℕ}
    (hrsc : HasRestrictedStrongConvexity f TStar N μ L)
    (hgrad : ∀ z ∈ N, activeSupport z ⊆ TStar → HasFDerivAt f (innerSL ℝ (g z)) z)
    (hx_lifted : ∀ k ≥ k₀, x k ∈ liftedFixedSupport C TStar) (hx_N : ∀ k ≥ k₀, x k ∈ N)
    (htrial_N : ∀ k ≥ k₀, restrictedPGTrial C TStar L g (x k) ∈ N)
    (hΩ_fin : ∀ k ≥ k₀, (Ω k).Finite)
    (hrich : HasLocalCandidateRichness C Ω f g x TStar L k₀)
    (hacc : ∀ k ≥ k₀, f (x (k + 1)) ≤ candMin f (Ω k) + ξ k) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hξ : ∀ k ≥ k₀, ξ k ≤ η * candGap f (x k) (Ω k)) :
    ∀ k ≥ k₀,
      ((1 - η) / (2 * L)) * ‖restrictedProjGradMap C TStar L g (x k)‖ ^ 2 ≤
        f (x k) - f (x (k + 1)) := by
  intro k hk
  have htrial := restrictedPGTrial_decrease_ge hC_closed hC_conv hN_conv hrsc hgrad
    (hx_lifted k hk) (hx_N k hk) (htrial_N k hk)
  obtain ⟨xBar, hxBar_Ω, hxBar_le⟩ := hrich k hk
  have hmin_le := (candMin_le f (hΩ_fin k hk) hxBar_Ω).trans hxBar_le
  have hgap_ge : (1 / (2 * L)) * ‖restrictedProjGradMap C TStar L g (x k)‖ ^ 2 ≤
      candGap f (x k) (Ω k) := by rw [candGap_def]; linarith
  have hmul := mul_le_mul_of_nonneg_left hgap_ge (sub_pos.mpr hη.2).le
  have hcoeff : (1 - η) * ((1 / (2 * L)) * ‖restrictedProjGradMap C TStar L g (x k)‖ ^ 2) =
      ((1 - η) / (2 * L)) * ‖restrictedProjGradMap C TStar L g (x k)‖ ^ 2 := by ring
  linarith [hξ k hk, sufficient_descent_of_accept (xk := x k) (hacc k hk), hmul, hcoeff]

/-- Local linear convergence rate constant `\rho_{lin} = min(1/2, (1 - η) μ_{pg} / L)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def localLinearRateConst (L η μ_pg : ℝ) : ℝ :=
  min (1 / 2 : ℝ) ((1 - η) * μ_pg / L)

/-- Definitional unfolding of `localLinearRateConst`. -/
theorem localLinearRateConst_def (L η μ_pg : ℝ) :
    localLinearRateConst L η μ_pg = min (1 / 2 : ℝ) ((1 - η) * μ_pg / L) := rfl

/-- `localLinearRateConst L η μ_pg ≤ 1 / 2`. -/
theorem localLinearRateConst_le_half (L η μ_pg : ℝ) :
    localLinearRateConst L η μ_pg ≤ 1 / 2 := min_le_left _ _

/-- `localLinearRateConst L η μ_pg ≤ (1 - η) * μ_pg / L`. -/
theorem localLinearRateConst_le_ratio (L η μ_pg : ℝ) :
    localLinearRateConst L η μ_pg ≤ (1 - η) * μ_pg / L := min_le_right _ _

/-- Positivity of `localLinearRateConst` when `0 < L`, `η ∈ Ioo 0 1`, and `0 < μ_pg`. -/
theorem localLinearRateConst_pos {L η μ_pg : ℝ} (hL : 0 < L) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hμ : 0 < μ_pg) : 0 < localLinearRateConst L η μ_pg :=
  lt_min (by norm_num) (div_pos (mul_pos (sub_pos.mpr hη.2) hμ) hL)

/-- `localLinearRateConst L η μ_pg < 1`. -/
theorem localLinearRateConst_lt_one (L η μ_pg : ℝ) :
    localLinearRateConst L η μ_pg < 1 :=
  (localLinearRateConst_le_half L η μ_pg).trans_lt (by norm_num)

/-- Under `0 < L`, `η ∈ Ioo 0 1`, and `0 < μ_pg`, `1 - localLinearRateConst L η μ_pg ∈ Ioo 0 1`. -/
theorem one_sub_localLinearRateConst_mem_Ioo {L η μ_pg : ℝ} (hL : 0 < L)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hμ : 0 < μ_pg) :
    1 - localLinearRateConst L η μ_pg ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (localLinearRateConst_lt_one L η μ_pg),
    sub_lt_self _ (localLinearRateConst_pos hL hη hμ)⟩

private lemma stabilized_support_of_safeguard {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    (hC_closed : IsClosed C) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ξ : ℕ → ℝ}
    {TStar : Finset (Fin n)} {α δ_supp η : ℝ}
    (hbdd : Bornology.IsBounded (feasibleSublevel C s f (x 0)))
    (hx0 : x 0 ∈ C ∩ sparseSet n s) (hfull0 : IsFullSupport s (x 0))
    (halpha0 : ∀ i ∈ activeSupport (x 0), α ≤ |x 0 i|) (hα : 0 < α) (hδ : 0 < δ_supp)
    (hΩ_sub : ∀ k, Ω k ⊆ C ∩ sparseSet n s) (hΩ_fin : ∀ k, (Ω k).Finite)
    (hx_mem : ∀ k, x k ∈ Ω k)
    (hsafe : ∀ k, x (k + 1) ∈ safeguardAdmissible s f (x k) (Ω k) α δ_supp)
    (hacc : ∀ k, f (x (k + 1)) ≤ candMin f (Ω k) + ξ k)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hξ : ∀ k, ξ k ≤ η * candGap f (x k) (Ω k))
    (hT_match : ∀ T : Finset (Fin n), (∀ᶠ k in atTop, activeSupport (x k) = T) → T = TStar) :
    (∀ k, x k ∈ C ∩ sparseSet n s) ∧ ∃ K_stab : ℕ,
      ∀ k ≥ K_stab, activeSupport (x k) = TStar ∧ ∀ i ∈ TStar, α ≤ |x k i| := by
  have hanti := antitone_obj_of_relError hx_mem hΩ_fin hacc ⟨η, hη, hξ⟩
  have hx_feas : ∀ k, x k ∈ C ∩ sparseSet n s := by
    rintro (_ | m); exacts [hx0, hΩ_sub m (hsafe m).1]
  obtain ⟨K_stab, T_s, _, hstab, _⟩ := eventual_fullSupport_stabilization_of_safeguard
    (fun k ↦ ⟨hx_feas k, hanti (Nat.zero_le k)⟩)
    (bddBelow_feasibleSublevel hC_closed s hf_cont hbdd)
    (fun k ↦ hanti (Nat.le_succ k)) hα hδ hfull0 halpha0 hsafe
  obtain rfl := hT_match T_s (eventually_atTop.mpr ⟨K_stab, fun k hk ↦ (hstab k hk).1⟩)
  exact ⟨hx_feas, K_stab, hstab⟩

/-- **Conditional local linear convergence under the safeguard**:
combining `eventual_fullSupport_stabilization_of_safeguard`, `HasRestrictedStrongConvexity`,
`HasRestrictedPGErrorBound`, `HasLocalCandidateRichness`, relative error
`ξ k ≤ η * candGap f (x k) (Ω k)` with `η ∈ Ioo 0 1`, and eventual containment in a convex
neighborhood `N` where `xStar` minimizes `f` on `N ∩ liftedFixedSupport C TStar`, there exists
`K ≥ k₀` from which `f (x k) - f xStar` contracts geometrically at rate
`1 - localLinearRateConst L η μ_pg`. -/
theorem local_linear_rate_under_safeguard {C N : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hN_conv : Convex ℝ N)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ξ : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {TStar : Finset (Fin n)}
    {α δ_supp μ L μ_pg η : ℝ} {k₀ : ℕ} (hrsc : HasRestrictedStrongConvexity f TStar N μ L)
    (hgrad : ∀ z ∈ N, activeSupport z ⊆ TStar → HasFDerivAt f (innerSL ℝ (g z)) z)
    (hpg : HasRestrictedPGErrorBound C f g xStar TStar N L μ_pg)
    (hmin_loc : ∀ z ∈ N ∩ liftedFixedSupport C TStar, f xStar ≤ f z)
    (hbdd : Bornology.IsBounded (feasibleSublevel C s f (x 0)))
    (hx0 : x 0 ∈ C ∩ sparseSet n s) (hfull0 : IsFullSupport s (x 0))
    (halpha0 : ∀ i ∈ activeSupport (x 0), α ≤ |x 0 i|) (hα : 0 < α) (hδ : 0 < δ_supp)
    (hΩ_sub : ∀ k, Ω k ⊆ C ∩ sparseSet n s) (hΩ_fin : ∀ k, (Ω k).Finite)
    (hx_mem : ∀ k, x k ∈ Ω k)
    (hsafe : ∀ k, x (k + 1) ∈ safeguardAdmissible s f (x k) (Ω k) α δ_supp)
    (hacc : ∀ k, f (x (k + 1)) ≤ candMin f (Ω k) + ξ k)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hξ : ∀ k, ξ k ≤ η * candGap f (x k) (Ω k))
    (hT_match : ∀ T : Finset (Fin n), (∀ᶠ k in atTop, activeSupport (x k) = T) → T = TStar)
    (hx_N : ∀ k ≥ k₀, x k ∈ N) (htrial_N : ∀ k ≥ k₀, restrictedPGTrial C TStar L g (x k) ∈ N)
    (hrich : HasLocalCandidateRichness C Ω f g x TStar L k₀) :
    ∃ K ≥ k₀,
      (∀ k ≥ K, f (x (k + 1)) - f xStar ≤
        (1 - localLinearRateConst L η μ_pg) * (f (x k) - f xStar)) ∧
      (∀ m : ℕ, f (x (K + m)) - f xStar ≤
        (1 - localLinearRateConst L η μ_pg) ^ m * (f (x K) - f xStar)) := by
  obtain ⟨hx_feas, K_stab, hstab⟩ := stabilized_support_of_safeguard hC_closed hrsc.1.continuous
    hbdd hx0 hfull0 halpha0 hα hδ hΩ_sub hΩ_fin hx_mem hsafe hacc hη hξ hT_match
  let K := max k₀ K_stab
  have hK_ge0 : k₀ ≤ K := le_max_left _ _; have hK_geS : K_stab ≤ K := le_max_right _ _
  have hL_pos : 0 < L := lt_of_lt_of_le hrsc.2.1 hrsc.2.2.1
  have hx_lifted : ∀ k ≥ K, x k ∈ liftedFixedSupport C TStar := fun k hk ↦
    ⟨(hx_feas k).1, (hstab k (hK_geS.trans hk)).1.le⟩
  have hdesc := actualDecrease_ge_of_inexact_descent hC_closed hC_conv hN_conv hrsc hgrad
    hx_lifted (fun k hk ↦ hx_N k (hK_ge0.trans hk)) (fun k hk ↦ htrial_N k (hK_ge0.trans hk))
    (fun k _ ↦ hΩ_fin k) (fun k hk ↦ hrich k (hK_ge0.trans hk)) (fun k _ ↦ hacc k)
    hη (fun k _ ↦ hξ k)
  let ρ := localLinearRateConst L η μ_pg
  have hstep : ∀ k ≥ K, f (x (k + 1)) - f xStar ≤ (1 - ρ) * (f (x k) - f xStar) := fun k hk ↦ by
    have hgap_nn : 0 ≤ f (x k) - f xStar :=
      sub_nonneg.mpr (hmin_loc _ ⟨hx_N k (hK_ge0.trans hk), hx_lifted k hk⟩)
    have hc_nn : 0 ≤ (1 - η) / (2 * L) := div_nonneg (sub_pos.mpr hη.2).le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left
      (hpg.2 (x k) (hx_N k (hK_ge0.trans hk)) (hstab k (hK_geS.trans hk)).1.le) hc_nn
    have hdec := hmul.trans (hdesc k hk)
    rw [show ((1 - η) / (2 * L)) * (2 * μ_pg * (f (x k) - f xStar)) =
        ((1 - η) * μ_pg / L) * (f (x k) - f xStar) by field_simp [hL_pos.ne']] at hdec
    have hρ_le := mul_le_mul_of_nonneg_right (localLinearRateConst_le_ratio L η μ_pg) hgap_nn
    linarith
  refine ⟨K, hK_ge0, hstep, fun m ↦ ?_⟩
  have h1ρ_nn : 0 ≤ 1 - ρ := (one_sub_localLinearRateConst_mem_Ioo hL_pos hη hpg.1).1.le
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, pow_succ', mul_assoc]
    exact (hstep (K + m) (Nat.le_add_right K m)).trans (mul_le_mul_of_nonneg_left ih h1ρ_nn)

/-- **Ball-neighborhood specialization of `local_linear_rate_under_safeguard`**: when
`N = Metric.ball xStar r` (`0 < r`) and `xStar ∈ liftedFixedSupport C TStar`, eventual containment
`∀ k ≥ k₀, x k ∈ Metric.ball xStar r` automatically keeps all trial points
`restrictedPGTrial C TStar L g (x k)` inside `Metric.ball xStar r`. -/
theorem local_linear_rate_under_safeguard_ball {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ξ : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {TStar : Finset (Fin n)}
    {r α δ_supp μ L μ_pg η : ℝ} {k₀ : ℕ} (hr : 0 < r)
    (hxStar : xStar ∈ liftedFixedSupport C TStar)
    (hrsc : HasRestrictedStrongConvexity f TStar (Metric.ball xStar r) μ L)
    (hgrad : ∀ z ∈ Metric.ball xStar r, activeSupport z ⊆ TStar →
      HasFDerivAt f (innerSL ℝ (g z)) z)
    (hpg : HasRestrictedPGErrorBound C f g xStar TStar (Metric.ball xStar r) L μ_pg)
    (hmin_loc : ∀ z ∈ Metric.ball xStar r ∩ liftedFixedSupport C TStar, f xStar ≤ f z)
    (hbdd : Bornology.IsBounded (feasibleSublevel C s f (x 0)))
    (hx0 : x 0 ∈ C ∩ sparseSet n s) (hfull0 : IsFullSupport s (x 0))
    (halpha0 : ∀ i ∈ activeSupport (x 0), α ≤ |x 0 i|) (hα : 0 < α) (hδ : 0 < δ_supp)
    (hΩ_sub : ∀ k, Ω k ⊆ C ∩ sparseSet n s) (hΩ_fin : ∀ k, (Ω k).Finite)
    (hx_mem : ∀ k, x k ∈ Ω k)
    (hsafe : ∀ k, x (k + 1) ∈ safeguardAdmissible s f (x k) (Ω k) α δ_supp)
    (hacc : ∀ k, f (x (k + 1)) ≤ candMin f (Ω k) + ξ k)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hξ : ∀ k, ξ k ≤ η * candGap f (x k) (Ω k))
    (hT_match : ∀ T : Finset (Fin n), (∀ᶠ k in atTop, activeSupport (x k) = T) → T = TStar)
    (hx_N : ∀ k ≥ k₀, x k ∈ Metric.ball xStar r)
    (hrich : HasLocalCandidateRichness C Ω f g x TStar L k₀) :
    ∃ K ≥ k₀,
      (∀ k ≥ K, f (x (k + 1)) - f xStar ≤
        (1 - localLinearRateConst L η μ_pg) * (f (x k) - f xStar)) ∧
      (∀ m : ℕ, f (x (K + m)) - f xStar ≤
        (1 - localLinearRateConst L η μ_pg) ^ m * (f (x K) - f xStar)) := by
  obtain ⟨_, K_stab, hstab⟩ := stabilized_support_of_safeguard hC_closed hrsc.1.continuous
    hbdd hx0 hfull0 halpha0 hα hδ hΩ_sub hΩ_fin hx_mem hsafe hacc hη hξ hT_match
  obtain ⟨K, hK_ge, hres⟩ := local_linear_rate_under_safeguard hC_closed hC_conv
    (convex_ball xStar r) hrsc hgrad hpg hmin_loc hbdd hx0 hfull0 halpha0 hα hδ hΩ_sub hΩ_fin
    hx_mem hsafe hacc hη hξ hT_match (fun k hk ↦ hx_N k ((le_max_left k₀ K_stab).trans hk))
    (fun k hk ↦ (restrictedPGTrial_mem_ball_of_rsc hC_closed hC_conv hr hxStar hrsc hgrad hmin_loc
      (hx_N k ((le_max_left k₀ K_stab).trans hk))
      (hstab k ((le_max_right k₀ K_stab).trans hk)).1.le).2)
    (fun k hk ↦ hrich k ((le_max_left k₀ K_stab).trans hk))
  exact ⟨K, (le_max_left k₀ K_stab).trans hK_ge, hres⟩

/-- **Geometric decay logarithmic iteration bound**: if `a m ≤ (1 - ρ) ^ m * Δ₀` for all `m`
with `ρ ∈ Ioo 0 1`, `0 ≤ Δ₀`, and `0 < ε`, then `a m ≤ ε` for all
`m ≥ Nat.ceil (Real.log (Δ₀ / ε) / (-Real.log (1 - ρ))) ≤ Nat.ceil (Real.log (Δ₀ / ε) / ρ)`. -/
theorem geomDecay_le_eps_of_nat_ceil_log {a : ℕ → ℝ} {ρ Δ₀ ε : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hΔ₀ : 0 ≤ Δ₀) (hε : 0 < ε) (hdecay : ∀ m : ℕ, a m ≤ (1 - ρ) ^ m * Δ₀) :
    let M : ℕ := Nat.ceil (Real.log (Δ₀ / ε) / (-Real.log (1 - ρ)))
    M ≤ Nat.ceil (Real.log (Δ₀ / ε) / ρ) ∧ ∀ m ≥ M, a m ≤ ε := by
  intro M
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h1ρ_lt1 : 1 - ρ < 1 := sub_lt_self _ hρ.1
  have hneg_log_pos : 0 < -Real.log (1 - ρ) := neg_pos.mpr (Real.log_neg h1ρ_pos h1ρ_lt1)
  have hρ_le_neg_log : ρ ≤ -Real.log (1 - ρ) := by
    have hlt := Real.log_lt_sub_one_of_pos h1ρ_pos h1ρ_lt1.ne; linarith
  have hM_le : M ≤ Nat.ceil (Real.log (Δ₀ / ε) / ρ) := by
    by_cases hlog_nn : 0 ≤ Real.log (Δ₀ / ε)
    · exact Nat.ceil_mono (div_le_div_of_nonneg_left hlog_nn hρ.1 hρ_le_neg_log)
    · dsimp only [M]
      rw [Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (not_le.mp hlog_nn).le
        hneg_log_pos.le), Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg
        (not_le.mp hlog_nn).le hρ.1.le)]
  refine ⟨hM_le, fun m hm ↦ (hdecay m).trans ?_⟩
  by_cases hΔε : Δ₀ ≤ ε
  · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ h1ρ_pos.le h1ρ_lt1.le) hΔ₀).trans
      (by rwa [one_mul])
  · have hΔ_pos : 0 < Δ₀ := hε.trans (not_le.mp hΔε)
    have hmul : Real.log (Δ₀ / ε) ≤ (m : ℝ) * (-Real.log (1 - ρ)) :=
      (div_le_iff₀ hneg_log_pos).mp (Nat.ceil_le.mp hm)
    have hlog_lhs : Real.log ((1 - ρ) ^ m * Δ₀) ≤ Real.log ε := by
      rw [Real.log_mul (pow_pos h1ρ_pos m).ne' hΔ_pos.ne', Real.log_pow]
      rw [Real.log_div hΔ_pos.ne' hε.ne'] at hmul; linarith
    exact (Real.log_le_log_iff (mul_pos (pow_pos h1ρ_pos m) hΔ_pos) hε).mp hlog_lhs

/-- **Conditional local `O(log(1/ε))` iteration complexity**: under the hypotheses of
`local_linear_rate_under_safeguard` and `0 < ε`, after support stabilization at `K ≥ k₀`, at most
`M = ⌈log((f(x^K) - f(x*))/ε) / (-log(1 - ρ_lin))⌉ ≤ ⌈log((f(x^K) - f(x*))/ε) / ρ_lin⌉`
iterations suffice to achieve `f (x (K + m)) - f xStar ≤ ε`. -/
theorem local_log_iteration_complexity {C N : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hN_conv : Convex ℝ N)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ξ : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {TStar : Finset (Fin n)}
    {α δ_supp μ L μ_pg η ε : ℝ} {k₀ : ℕ} (hrsc : HasRestrictedStrongConvexity f TStar N μ L)
    (hgrad : ∀ z ∈ N, activeSupport z ⊆ TStar → HasFDerivAt f (innerSL ℝ (g z)) z)
    (hpg : HasRestrictedPGErrorBound C f g xStar TStar N L μ_pg)
    (hmin_loc : ∀ z ∈ N ∩ liftedFixedSupport C TStar, f xStar ≤ f z)
    (hbdd : Bornology.IsBounded (feasibleSublevel C s f (x 0)))
    (hx0 : x 0 ∈ C ∩ sparseSet n s) (hfull0 : IsFullSupport s (x 0))
    (halpha0 : ∀ i ∈ activeSupport (x 0), α ≤ |x 0 i|) (hα : 0 < α) (hδ : 0 < δ_supp)
    (hΩ_sub : ∀ k, Ω k ⊆ C ∩ sparseSet n s) (hΩ_fin : ∀ k, (Ω k).Finite)
    (hx_mem : ∀ k, x k ∈ Ω k)
    (hsafe : ∀ k, x (k + 1) ∈ safeguardAdmissible s f (x k) (Ω k) α δ_supp)
    (hacc : ∀ k, f (x (k + 1)) ≤ candMin f (Ω k) + ξ k)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hξ : ∀ k, ξ k ≤ η * candGap f (x k) (Ω k))
    (hT_match : ∀ T : Finset (Fin n), (∀ᶠ k in atTop, activeSupport (x k) = T) → T = TStar)
    (hx_N : ∀ k ≥ k₀, x k ∈ N) (htrial_N : ∀ k ≥ k₀, restrictedPGTrial C TStar L g (x k) ∈ N)
    (hrich : HasLocalCandidateRichness C Ω f g x TStar L k₀) (hε : 0 < ε) :
    ∃ K ≥ k₀,
      let ρ := localLinearRateConst L η μ_pg
      let M : ℕ := Nat.ceil (Real.log ((f (x K) - f xStar) / ε) / (-Real.log (1 - ρ)))
      M ≤ Nat.ceil (Real.log ((f (x K) - f xStar) / ε) / ρ) ∧
      ∀ m ≥ M, f (x (K + m)) - f xStar ≤ ε := by
  obtain ⟨hx_feas, K_stab, hstab⟩ := stabilized_support_of_safeguard hC_closed hrsc.1.continuous
    hbdd hx0 hfull0 halpha0 hα hδ hΩ_sub hΩ_fin hx_mem hsafe hacc hη hξ hT_match
  obtain ⟨K, hK_ge, _, hdecay⟩ := local_linear_rate_under_safeguard hC_closed hC_conv hN_conv hrsc
    hgrad hpg hmin_loc hbdd hx0 hfull0 halpha0 hα hδ hΩ_sub hΩ_fin hx_mem hsafe hacc hη hξ
    hT_match hx_N htrial_N hrich
  have hL_pos : 0 < L := lt_of_lt_of_le hrsc.2.1 hrsc.2.2.1
  have h1ρ := one_sub_localLinearRateConst_mem_Ioo hL_pos hη hpg.1
  have hgap_nn : 0 ≤ f (x K) - f xStar := by
    have hnonneg : 0 ≤ (1 - localLinearRateConst L η μ_pg) ^ K_stab * (f (x K) - f xStar) :=
      (sub_nonneg.mpr (hmin_loc _ ⟨hx_N (K + K_stab) (hK_ge.trans (Nat.le_add_right K K_stab)),
        (hx_feas _).1, (hstab _ (Nat.le_add_left K_stab K)).1.le⟩)).trans (hdecay K_stab)
    exact nonneg_of_mul_nonneg_right hnonneg (pow_pos h1ρ.1 K_stab)
  exact ⟨K, hK_ge, geomDecay_le_eps_of_nat_ceil_log
    ⟨localLinearRateConst_pos hL_pos hη hpg.1, localLinearRateConst_lt_one L η μ_pg⟩
    hgap_nn hε hdecay⟩

end InexactDescentAndLinearRate

end Papers.arxiv_2606_28124

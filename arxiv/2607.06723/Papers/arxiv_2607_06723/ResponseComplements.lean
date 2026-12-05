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

public import Papers.arxiv_2607_06723.FactorialContrasts
public import Papers.arxiv_2607_06723.ResponseInteraction

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hidden Response Complements: Non-Affine Curvature, Covariance, and Contrasts

Complements to Section 4.2 and Appendix A.5 of *Optimization Geometrodynamics: Variational
Reduction and Interaction Curvature* (`arXiv:2607.06723`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Non-affine Hessian: `invHessianSigmaOp`,
  `secondDerivU_eq_nonaffine_inner`, `secondDerivU_eq_nonaffine`, and witness
  `nonaffine_positive_selfCurvature_witness`.
- Basis-change covariance (`04_response_interaction.tex:118-121`): `secondDerivU_comp_linear`,
  `secondDerivU_reducedEnergy_comp_linear`, `interactionCurvature_comp_linear`.
- Local factorial contrasts:
  `pairFactorialContrast_eq_integral_on`, `pairFactorialContrast_reducedEnergy_eq`.
- Non-degenerate 2D witnesses (`affine2D_smoothStableReduction`, `affine2D_selfCurvature_neg`,
  `affine2D_mixedCurvature_coupled`, `affine2D_mixedCurvature_orthogonal`) and $[0, 1]^2$
  cancellation witness (`cancel_smoothStableReduction`, `cancel_reducedEnergy_eq`,
  `cancel_factorialContrast_eq_zero`, `cancel_secondDerivU_eq`, `cancel_secondDerivU_ne_zero`).
-/

public section

namespace Papers.arxiv_2607_06723

open Filter Set MeasureTheory
open scoped Topology ContDiff

noncomputable section

private def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap

@[simp]
private lemma coordCLM_apply (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM n i x = x i := (rfl)

private def toLpCLM (p : ℕ) : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap.toContinuousLinearMap

@[simp]
private lemma toLpCLM_apply (p : ℕ) (u : Fin p → ℝ) : toLpCLM p u = WithLp.toLp 2 u := (rfl)

private lemma toLpCLM_single (p : ℕ) (i : Fin p) :
    toLpCLM p (Pi.single i 1) = EuclideanSpace.single i 1 := by
  ext j; simp [EuclideanSpace.single, PiLp.single_apply]

private def diagCLM {n : ℕ} (w : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (toLpCLM n).comp (ContinuousLinearMap.pi fun i ↦ w i • coordCLM n i)

@[simp]
private lemma diagCLM_apply {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagCLM w x i = w i * x i := by simp [diagCLM]

private lemma contDiff_coord_snd {E_Z : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    (n : ℕ) (i : Fin n) :
    ContDiff ℝ (3 : ℕ) (fun p : E_Z × EuclideanSpace ℝ (Fin n) ↦ coordCLM n i p.2) :=
  ((coordCLM n i).contDiff.comp contDiff_snd).of_le le_top

private lemma contDiff_affine_sum {m n : ℕ}
    {E₀ : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Δ : Fin m → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hE₀ : ContDiff ℝ (3 : ℕ) E₀) (hΔ : ∀ i, ContDiff ℝ (3 : ℕ) (Δ i)) :
    ContDiff ℝ (2 + 1 : ℕ)
      (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) ↦
        E₀ p + ∑ i : Fin m, p.1.2 i * Δ i (p.1.1, p.2)) := by
  have hproj : ContDiff ℝ (3 : ℕ)
      (fun p : (ℝ × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin n) ↦ (p.1.1, p.2)) :=
    (((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin m))).comp
      contDiff_fst).prodMk contDiff_snd).of_le le_top
  exact hE₀.add (ContDiff.sum fun i _ ↦
    (((coordCLM m i).contDiff.comp (contDiff_snd.comp contDiff_fst)).of_le le_top).mul
      ((hΔ i).comp hproj))

private lemma gradSigma_eq_of_inner {E_Z : Type*} {n : ℕ}
    {E : E_Z × EuclideanSpace ℝ (Fin n) → ℝ} {z : E_Z} {σ g : EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hd : HasFDerivAt (fun τ ↦ E (z, τ)) L σ)
    (hL : ∀ v, L v = inner ℝ g v) : gradSigma E z σ = g := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  ext v; simp only [InnerProductSpace.toDual_apply_apply, inner_gradSigma, hd.fderiv, hL]

private lemma gradSigma_diagQuad {E_Z : Type*} {n : ℕ}
    {E : E_Z × EuclideanSpace ℝ (Fin n) → ℝ} {z : E_Z} {a b : Fin n → ℝ} {c₀ : ℝ}
    (hq : ∀ τ : EuclideanSpace ℝ (Fin n),
      E (z, τ) = (1 / 2 : ℝ) * (∑ i : Fin n, a i * (τ i + b i) ^ 2) - c₀)
    (τ : EuclideanSpace ℝ (Fin n)) :
    gradSigma E z τ = WithLp.toLp 2 (fun i ↦ a i * (τ i + b i)) := by
  have hfn : (fun τ' : EuclideanSpace ℝ (Fin n) ↦ E (z, τ')) =
      fun τ' ↦ (∑ i : Fin n, ((1 / 2 : ℝ) * a i) * (coordCLM n i τ' + b i) ^ 2) - c₀ :=
    funext fun τ' ↦ by
      simp only [hq, Finset.mul_sum, coordCLM_apply]
      exact congrArg (· - c₀) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hi : ∀ i : Fin n, HasFDerivAt
      (fun τ' : EuclideanSpace ℝ (Fin n) ↦ ((1 / 2 : ℝ) * a i) * (coordCLM n i τ' + b i) ^ 2)
      ((a i * (τ i + b i)) • coordCLM n i) τ := fun i ↦ by
    convert (((coordCLM n i).hasFDerivAt.add_const (b i)).pow 2).const_mul
      ((1 / 2 : ℝ) * a i) using 1
    ext v; simp [smul_eq_mul]; ring
  have hd : HasFDerivAt (fun τ' ↦ E (z, τ'))
      (∑ i : Fin n, (a i * (τ i + b i)) • coordCLM n i) τ := by
    rw [hfn]; exact (HasFDerivAt.fun_sum fun i _ ↦ hi i).sub_const c₀
  exact gradSigma_eq_of_inner hd fun v ↦ by simp [PiLp.inner_apply, mul_comm, mul_assoc]

private lemma hessianSigmaOp_diagQuad {E_Z : Type*} {n : ℕ}
    {E : E_Z × EuclideanSpace ℝ (Fin n) → ℝ} {z : E_Z} {a b : Fin n → ℝ} {c₀ : ℝ}
    (hq : ∀ τ : EuclideanSpace ℝ (Fin n),
      E (z, τ) = (1 / 2 : ℝ) * (∑ i : Fin n, a i * (τ i + b i) ^ 2) - c₀)
    (σ : EuclideanSpace ℝ (Fin n)) : hessianSigmaOp E z σ = diagCLM a := by
  have hg : (fun τ ↦ gradSigma E z τ) =
      fun τ ↦ diagCLM a τ + WithLp.toLp 2 (fun i ↦ a i * b i) := funext fun τ ↦ by
    rw [gradSigma_diagQuad hq τ]; ext i; simp [mul_add]
  rw [hessianSigmaOp_def, hg]
  exact ((diagCLM a).hasFDerivAt.add_const _).fderiv

private lemma compact_le_of_continuousOn {E_Z : Type*} [TopologicalSpace E_Z] {U K : Set E_Z}
    (hKU : K ⊆ U) (hK : IsCompact K) {f : E_Z → ℝ} (hf : ContinuousOn f U) :
    ∃ M : ℝ, ∀ z ∈ K, f z ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h ↦ h.elim⟩
  · obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hne (hf.mono hKU)
    exact ⟨f z₀, fun z hz ↦ hz₀ hz⟩

private lemma compact_pos_lb_of_continuousOn {E_Z : Type*} [TopologicalSpace E_Z] {n : ℕ}
    [NeZero n] {U K : Set E_Z} (hKU : K ⊆ U) (hK : IsCompact K) {a : E_Z → Fin n → ℝ}
    (ha_pos : ∀ z ∈ U, ∀ i, 0 < a z i) (ha_cont : ∀ i, ContinuousOn (fun z ↦ a z i) U) :
    ∃ δ > 0, ∀ z ∈ K, ∀ i : Fin n, δ ≤ a z i := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · choose z hzm hmin using fun i : Fin n ↦ hK.exists_isMinOn hne ((ha_cont i).mono hKU)
    refine ⟨Finset.univ.inf' Finset.univ_nonempty fun i ↦ a (z i) i,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha_pos _ (hKU (hzm i)) i,
      fun w hw i ↦ (Finset.inf'_le _ (Finset.mem_univ i)).trans (hmin i hw)⟩

private lemma smoothStableReduction_diagQuad {E_Z : Type*} [NormedAddCommGroup E_Z]
    [NormedSpace ℝ E_Z] {n : ℕ} [NeZero n] {U : Set E_Z}
    {E : E_Z × EuclideanSpace ℝ (Fin n) → ℝ} {a b : E_Z → Fin n → ℝ} {c₀ : E_Z → ℝ}
    (hU : IsOpen U) (hE : ContDiffOn ℝ (2 + 1 : ℕ) E (U ×ˢ Set.univ))
    (hq : ∀ z ∈ U, ∀ τ : EuclideanSpace ℝ (Fin n),
      E (z, τ) = (1 / 2 : ℝ) * (∑ i : Fin n, a z i * (τ i + b z i) ^ 2) - c₀ z)
    (ha : ∀ z ∈ U, ∀ i : Fin n, 0 < a z i)
    (ha_cont : ∀ i, ContinuousOn (fun z ↦ a z i) U)
    (hb_cont : ∀ i, ContinuousOn (fun z ↦ b z i) U) (hc_cont : ContinuousOn c₀ U) :
    SmoothStableReduction U (Set.univ : Set (EuclideanSpace ℝ (Fin n))) E 2 where
  two_le_r := le_rfl
  isOpen_U := hU
  isOpen_V := isOpen_univ
  contDiffOn_E := hE
  locally_uniformly_infCompact K hKU hK c := by
    obtain ⟨δ, hδ, haδ⟩ := compact_pos_lb_of_continuousOn hKU hK ha ha_cont
    choose Mb hMb using fun i ↦ compact_le_of_continuousOn hKU hK (hb_cont i).abs
    obtain ⟨Mc, hMc⟩ := compact_le_of_continuousOn hKU hK hc_cont
    let M := max (Finset.univ.sup' Finset.univ_nonempty Mb) Mc
    let R := Real.sqrt (2 * max (c + M) 0 / δ) + M
    let B := Real.sqrt (n * (max R 0) ^ 2)
    have hsub : {σ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) | ∃ z ∈ K, E (z, σ) ≤ c} ⊆
        Metric.closedBall 0 B := by
      rintro σ ⟨_, z, hz, hle⟩
      have hcM : c₀ z ≤ M := (hMc z hz).trans (le_max_right _ _)
      have hterm : ∀ i : Fin n, |σ i| ≤ R := fun i ↦ by
        have hbi : |b z i| ≤ M := (hMb i z hz).trans
          ((Finset.le_sup' Mb (Finset.mem_univ i)).trans (le_max_left _ _))
        have hsum_ge : a z i * (σ i + b z i) ^ 2 ≤ ∑ j, a z j * (σ j + b z j) ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ a z j * (σ j + b z j) ^ 2)
            (fun j _ ↦ mul_nonneg (ha z (hKU hz) j).le (sq_nonneg _)) (Finset.mem_univ i)
        have hE_ge : (1 / 2 : ℝ) * δ * (σ i + b z i) ^ 2 - M ≤ E (z, σ) := by
          rw [hq z (hKU hz)]
          have h1 : δ * (σ i + b z i) ^ 2 ≤ a z i * (σ i + b z i) ^ 2 :=
            mul_le_mul_of_nonneg_right (haδ z hz i) (sq_nonneg _)
          linarith
        have hsq : (σ i + b z i) ^ 2 ≤ 2 * max (c + M) 0 / δ := by
          rw [le_div_iff₀ hδ]; linarith [le_max_left (c + M) 0]
        have hrt : |σ i + b z i| ≤ Real.sqrt (2 * max (c + M) 0 / δ) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        have htri : |σ i| ≤ |σ i + b z i| + |b z i| :=
          (congrArg abs (by ring) : |σ i| = |(σ i + b z i) - b z i|).trans_le (abs_sub _ _)
        linarith
      rw [Metric.mem_closedBall, dist_zero_right]
      refine Real.le_sqrt_of_sq_le ?_
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖σ i‖ ^ 2
          ≤ ∑ _i : Fin n, (max R 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, ← sq_abs (σ i)]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hterm i).trans (le_max_left _ _)) 2
        _ = n * (max R 0) ^ 2 := by simp
    exact ⟨(isCompact_closedBall 0 B).of_isClosed_subset isClosed_closure
      (closure_minimal hsub Metric.isClosed_closedBall), subset_univ _⟩
  existsUnique_minimizer z hz := by
    let σ_star : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ -b z i)
    have hstar : E (z, σ_star) = -c₀ z := by simp [hq z hz, σ_star]
    refine ⟨σ_star, ⟨mem_univ _, fun τ _ ↦ ?_⟩, fun σ ⟨_, hmin⟩ ↦ ?_⟩
    · rw [hstar, hq z hz]
      have hnn : 0 ≤ ∑ i : Fin n, a z i * (τ i + b z i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha z hz i).le (sq_nonneg _)
      linarith
    · have h0 := hmin σ_star (mem_univ _)
      rw [hstar, hq z hz] at h0
      have hsum0 : ∑ i : Fin n, a z i * (σ i + b z i) ^ 2 = 0 :=
        le_antisymm (by linarith)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha z hz i).le (sq_nonneg _))
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (ha z hz i).le (sq_nonneg _))]
        at hsum0
      ext i
      have hi := mul_eq_zero.mp (hsum0 i (Finset.mem_univ i)) |>.resolve_left (ha z hz i).ne'
      simp only [σ_star]; linarith [sq_eq_zero_iff.mp hi]
  posDef_verticalHessian z hz σ _ _ w hw := by
    rw [hessianSigmaOp_diagQuad (hq z hz) σ, PiLp.inner_apply]
    simp only [diagCLM_apply, RCLike.inner_apply, conj_trivial]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw (by ext i; exact h i)
    calc (0 : ℝ) < w i * (a z i * w i) := by nlinarith [ha z hz i, sq_pos_iff.mpr hi]
      _ ≤ ∑ j : Fin n, w j * (a z j * w j) := Finset.single_le_sum
        (f := fun j ↦ w j * (a z j * w j))
        (fun j _ ↦ by rw [mul_left_comm]; exact mul_nonneg (ha z hz j).le (mul_self_nonneg (w j)))
        (Finset.mem_univ i)

private lemma minimizerSection_diagQuad {E_Z : Type*} [NormedAddCommGroup E_Z]
    [NormedSpace ℝ E_Z] {n : ℕ} {U : Set E_Z} {E : E_Z × EuclideanSpace ℝ (Fin n) → ℝ}
    {a b : Fin n → ℝ} {c₀ : ℝ}
    (hred : SmoothStableReduction U (Set.univ : Set (EuclideanSpace ℝ (Fin n))) E 2)
    {z : E_Z} (hz : z ∈ U)
    (hq : ∀ τ : EuclideanSpace ℝ (Fin n),
      E (z, τ) = (1 / 2 : ℝ) * (∑ i : Fin n, a i * (τ i + b i) ^ 2) - c₀)
    (ha : ∀ i : Fin n, 0 ≤ a i) :
    minimizerSection hred z = WithLp.toLp 2 (fun i ↦ -b i) := by
  refine (eq_minimizerSection hred hz (mem_univ _) fun τ _ ↦ ?_).symm
  have hstar : E (z, WithLp.toLp 2 fun i ↦ -b i) = -c₀ := by simp [hq, neg_add_cancel]
  rw [hstar, hq]
  have hnn : 0 ≤ ∑ i : Fin n, a i * (τ i + b i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _)
  linarith

private lemma invHessian_diagQuad {E_Z : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    {n : ℕ} {U : Set E_Z} {E : E_Z × EuclideanSpace ℝ (Fin n) → ℝ}
    {a b : Fin n → ℝ} {c₀ : ℝ}
    (hred : SmoothStableReduction U (Set.univ : Set (EuclideanSpace ℝ (Fin n))) E 2)
    {z : E_Z} (hz : z ∈ U)
    (hq : ∀ τ : EuclideanSpace ℝ (Fin n),
      E (z, τ) = (1 / 2 : ℝ) * (∑ i : Fin n, a i * (τ i + b i) ^ 2) - c₀)
    (ha : ∀ i : Fin n, a i ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    (hessianSigmaEquiv hred hz).symm v = diagCLM (fun i ↦ (a i)⁻¹) v := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  simp only [hessianSigmaEquiv_apply, hessianSigmaAt_def, hessianSigmaOp_diagQuad hq]
  ext i; simp only [diagCLM_apply]; rw [← mul_assoc, mul_inv_cancel₀ (ha i), one_mul]

private lemma fderiv_second_comp_clm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₂ → ℝ} (L : E₁ →L[ℝ] E₂) {x : E₁} (hg : ContDiffAt ℝ (2 : ℕ) g (L x)) (a b : E₁) :
    fderiv ℝ (fun x' ↦ fderiv ℝ (fun x'' ↦ g (L x'')) x' b) x a =
      fderiv ℝ (fun y' ↦ fderiv ℝ g y' (L b)) (L x) (L a) := by
  have hg_nhd : ∀ᶠ y in 𝓝 (L x), DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have h1st : (fun x' ↦ fderiv ℝ (fun x'' ↦ g (L x'')) x' b) =ᶠ[𝓝 x]
      (fun x' ↦ fderiv ℝ g (L x') (L b)) := by
    filter_upwards [L.continuous.continuousAt.tendsto.eventually hg_nhd] with x' hx'
    exact DFunLike.congr_fun (hx'.hasFDerivAt.comp x' L.hasFDerivAt).fderiv b
  have hdf' : DifferentiableAt ℝ (fderiv ℝ g) (L x) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hrhs : HasFDerivAt (fun y' ↦ fderiv ℝ g y' (L b))
      ((ContinuousLinearMap.apply ℝ ℝ (L b)).comp (fderiv ℝ (fderiv ℝ g) (L x))) (L x) :=
    (ContinuousLinearMap.apply ℝ ℝ (L b)).hasFDerivAt.comp (L x) hdf'.hasFDerivAt
  have hlhs : HasFDerivAt (fun x' ↦ fderiv ℝ (fun x'' ↦ g (L x'')) x' b)
      (((ContinuousLinearMap.apply ℝ ℝ (L b)).comp (fderiv ℝ (fderiv ℝ g) (L x))).comp L) x :=
    (hrhs.comp x L.hasFDerivAt).congr_of_eventuallyEq h1st
  rw [hlhs.fderiv, hrhs.fderiv]; rfl

private lemma secondDerivU_eq_fderiv2 {E_Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
    {p : ℕ} {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} (hU : IsOpen U)
    {f : E_Y × EuclideanSpace ℝ (Fin p) → ℝ} {r : ℕ} (hr : 2 ≤ r) (hf : ContDiffOn ℝ r f U)
    {y : E_Y} {u : EuclideanSpace ℝ (Fin p)} (hyu : (y, u) ∈ U)
    (a b : EuclideanSpace ℝ (Fin p)) :
    secondDerivU f y u a b = fderiv ℝ (fderiv ℝ f) (y, u) (0, a) (0, b) := by
  have hr0 : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hdiff : ∀ᶠ u' in 𝓝 u, DifferentiableAt ℝ f (y, u') := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id :
      Tendsto (fun u' ↦ (y, u')) (𝓝 u) (𝓝 (y, u))) (hU.mem_nhds hyu)] with u' hu'
    exact (hf.contDiffAt (hU.mem_nhds hu')).differentiableAt hr0
  have h1st : (fun u' ↦ fderiv ℝ (fun u'' ↦ f (y, u'')) u' b) =ᶠ[𝓝 u]
      (fun u' ↦ fderiv ℝ f (y, u') (0, b)) := by
    filter_upwards [hdiff] with u' hd'
    exact DFunLike.congr_fun
      (hd'.hasFDerivAt.comp u' ((hasFDerivAt_const y u').prodMk (hasFDerivAt_id u'))).fderiv b
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) (y, u) := by
    have hcd' : ContDiffAt ℝ (((r - 1 : ℕ) : WithTop ℕ∞) + 1) f (y, u) := by
      have hcast : (((r - 1 : ℕ) : WithTop ℕ∞) + 1) = (r : WithTop ℕ∞) := by
        exact_mod_cast (by omega : (r - 1) + 1 = r)
      exact hcast ▸ hf.contDiffAt (hU.mem_nhds hyu)
    exact (hcd'.fderiv_right le_rfl).differentiableAt (by exact_mod_cast (by omega : r - 1 ≠ 0))
  have h2nd : HasFDerivAt (fun u' ↦ fderiv ℝ (fun u'' ↦ f (y, u'')) u' b)
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : E_Y), b)).comp (fderiv ℝ (fderiv ℝ f) (y, u))).comp
        (ContinuousLinearMap.inr ℝ E_Y (EuclideanSpace ℝ (Fin p)))) u :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : E_Y), b)).hasFDerivAt.comp
      (y, u) hdf'.hasFDerivAt).comp u
      ((hasFDerivAt_const y u).prodMk (hasFDerivAt_id u))).congr_of_eventuallyEq h1st
  rw [secondDerivU_def, h2nd.fderiv]; rfl

/-! ### Non-affine interaction Hessian -/

section NonAffineHessian

variable {E_Z E_H : Type*} [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
  [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
  {U : Set E_Z} {V : Set E_H} {E : E_Z × E_H → ℝ} {r : ℕ}

/-- Non-dependent inverse vertical Hessian operator $H(z)^{-1}$ on $U$, extended by $0$
outside $U$. -/
def invHessianSigmaOp (hred : SmoothStableReduction U V E r) (z : E_Z) : E_H →L[ℝ] E_H :=
  let _ := Classical.propDecidable
  if hz : z ∈ U then (hessianSigmaEquiv hred hz).symm.toContinuousLinearMap else 0

/-- Definitional equality for `invHessianSigmaOp`. -/
theorem invHessianSigmaOp_def (hred : SmoothStableReduction U V E r) (z : E_Z) :
    invHessianSigmaOp hred z =
      let _ := Classical.propDecidable
      if hz : z ∈ U then (hessianSigmaEquiv hred hz).symm.toContinuousLinearMap else 0 := (rfl)

/-- On $U$, `invHessianSigmaOp hred z` equals `(hessianSigmaEquiv hred hz).symm`. -/
@[simp]
theorem invHessianSigmaOp_of_mem (hred : SmoothStableReduction U V E r)
    {z : E_Z} (hz : z ∈ U) :
    invHessianSigmaOp hred z = (hessianSigmaEquiv hred hz).symm.toContinuousLinearMap := by
  simp only [invHessianSigmaOp_def, hz, ↓reduceDIte]

end NonAffineHessian

/-- Non-affine interaction Hessian in inner-product form:
$D^2_{uu}\bar{E}(y, u)[a, b] = E_{uu}(z, \sigma_\star)[a, b] -
\langle E_{\sigma u}(z, \sigma_\star) a, H(z)^{-1} E_{\sigma u}(z, \sigma_\star) b \rangle$. -/
theorem secondDerivU_eq_nonaffine_inner {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
    {p : ℕ} {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ} {r : ℕ}
    (hred : SmoothStableReduction U V E r) {y : E_Y} {u : EuclideanSpace ℝ (Fin p)}
    (hyu : (y, u) ∈ U) (a b : EuclideanSpace ℝ (Fin p)) :
    secondDerivU (reducedEnergy hred) y u a b =
      hessianZOp E (y, u) (minimizerSection hred (y, u)) (0, a) (0, b) -
        inner ℝ (crossDerivSigmaZ E (y, u) (minimizerSection hred (y, u)) (0, a))
          ((hessianSigmaEquiv hred hyu).symm
            (crossDerivSigmaZ E (y, u) (minimizerSection hred (y, u)) (0, b))) := by
  rw [secondDerivU_eq_fderiv2 hred.isOpen_U hred.two_le_r (contDiffOn_reducedEnergy hred) hyu a b,
    secondDeriv_reducedEnergy_eq_schur hred hyu]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  congr 1
  have hr1 : 1 ≤ r := by have := hred.two_le_r; omega
  rw [← inner_crossDerivSigmaZ_eq_crossDerivZSigma hred.isOpen_U hred.isOpen_V hr1
    hred.contDiffOn_E hyu (minimizerSection_mem hred hyu)]
  exact (isSymm_hessianSigmaEquiv_symm hred hyu _ _).symm.trans (real_inner_comm _ _)

/-- Non-affine interaction Hessian:
$D^2_{uu}\bar{E} = E_{uu} - E_{u\sigma} H^{-1} E_{\sigma u}$. -/
theorem secondDerivU_eq_nonaffine {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
    {p : ℕ} {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ} {r : ℕ}
    (hred : SmoothStableReduction U V E r) {y : E_Y} {u : EuclideanSpace ℝ (Fin p)}
    (hyu : (y, u) ∈ U) (a b : EuclideanSpace ℝ (Fin p)) :
    secondDerivU (reducedEnergy hred) y u a b =
      hessianZOp E (y, u) (minimizerSection hred (y, u)) (0, a) (0, b) -
        crossDerivZSigma E (y, u) (minimizerSection hred (y, u))
          ((hessianSigmaEquiv hred hyu).symm
            (crossDerivSigmaZ E (y, u) (minimizerSection hred (y, u)) (0, b))) (0, a) := by
  rw [secondDerivU_eq_nonaffine_inner hred hyu a b]
  have hr1 : 1 ≤ r := by have := hred.two_le_r; omega
  rw [inner_crossDerivSigmaZ_eq_crossDerivZSigma hred.isOpen_U hred.isOpen_V hr1
    hred.contDiffOn_E hyu (minimizerSection_mem hred hyu)]

/-- Non-affine witness energy $E((y, u), \sigma) = \frac{1}{2}\sigma_0^2 + \frac{1}{2}u_0^2$. -/
def nonaffineWitnessEnergy
    (p : (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * p.2 0 ^ 2 + (1 / 2 : ℝ) * p.1.2 0 ^ 2

/-- Definitional equality for `nonaffineWitnessEnergy`. -/
theorem nonaffineWitnessEnergy_def
    (p : (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :
    nonaffineWitnessEnergy p = (1 / 2 : ℝ) * p.2 0 ^ 2 + (1 / 2 : ℝ) * p.1.2 0 ^ 2 := (rfl)

/-- `nonaffineWitnessEnergy` satisfies `SmoothStableReduction` on `Set.univ × Set.univ`. -/
theorem nonaffineWitness_smoothStableReduction :
    SmoothStableReduction (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 1)))
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) nonaffineWitnessEnergy 2 :=
  smoothStableReduction_diagQuad
    (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c₀ := fun z ↦ -(1 / 2 : ℝ) * z.2 0 ^ 2)
    isOpen_univ
    (by
      have h2 : ContDiff ℝ (3 : ℕ)
          (fun p : (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦
            coordCLM 1 0 p.1.2) :=
        ((coordCLM 1 0).contDiff.comp (contDiff_snd.comp contDiff_fst)).of_le le_top
      rw [show nonaffineWitnessEnergy = fun p ↦
          (1 / 2 : ℝ) * coordCLM 1 0 p.2 ^ 2 + (1 / 2 : ℝ) * coordCLM 1 0 p.1.2 ^ 2 from
        funext fun p ↦ by simp [nonaffineWitnessEnergy_def]]
      exact ((contDiff_const.mul ((contDiff_coord_snd 1 0).pow 2)).add
        (contDiff_const.mul (h2.pow 2))).contDiffOn)
    (fun _ _ τ ↦ by simp [nonaffineWitnessEnergy_def])
    (fun _ _ _ ↦ zero_lt_one)
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
    (continuous_const.mul (((coordCLM 1 0).continuous.comp continuous_snd).pow 2)).continuousOn

/-- Without the affine intervention assumption, reduced self-curvature can be strictly positive. -/
theorem nonaffine_positive_selfCurvature_witness :
    0 < secondDerivU (reducedEnergy nonaffineWitness_smoothStableReduction) 0 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
  have hmin : ∀ u : EuclideanSpace ℝ (Fin 1),
      minimizerSection nonaffineWitness_smoothStableReduction (0, u) = 0 := fun u ↦ by
    rw [minimizerSection_diagQuad nonaffineWitness_smoothStableReduction (mem_univ (0, u))
      (a := fun _ ↦ 1) (b := fun _ ↦ 0) (c₀ := -(1 / 2 : ℝ) * u 0 ^ 2)
      (fun τ ↦ by simp [nonaffineWitnessEnergy_def]) (fun _ ↦ zero_le_one)]
    ext i; simp
  have hred_eq : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      reducedEnergy nonaffineWitness_smoothStableReduction (0, u)) =
      fun u ↦ (1 / 2 : ℝ) * coordCLM 1 0 u ^ 2 := by
    ext u; simp [reducedEnergy_def, hmin u, nonaffineWitnessEnergy_def]
  have h1 : ∀ u' : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun u'' ↦ reducedEnergy nonaffineWitness_smoothStableReduction (0, u'')) u'
        (EuclideanSpace.single 0 1) = coordCLM 1 0 u' := fun u' ↦ by
    have hd : HasFDerivAt (fun u'' : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * coordCLM 1 0 u'' ^ 2)
        ((coordCLM 1 0 u') • coordCLM 1 0) u' := by
      convert ((coordCLM 1 0).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ) using 1
      ext v; simp [smul_eq_mul]; ring
    rw [hred_eq, hd.fderiv]; simp [EuclideanSpace.single]
  rw [secondDerivU_def]; simp_rw [h1]; rw [(coordCLM 1 0).hasFDerivAt.fderiv]
  simp [EuclideanSpace.single]

/-! ### Amplitude basis-change covariance (`04_response_interaction.tex:118-121`) -/

section BasisCovariance

/-- Amplitude basis-change covariance for general $C^2$ functions. -/
theorem secondDerivU_comp_linear {E_Y : Type*} {p q : ℕ}
    {f : E_Y × EuclideanSpace ℝ (Fin p) → ℝ}
    (T : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {y : E_Y} {u' : EuclideanSpace ℝ (Fin q)}
    (hf : ContDiffAt ℝ (2 : ℕ) (fun u ↦ f (y, u)) (T u'))
    (a' b' : EuclideanSpace ℝ (Fin q)) :
    secondDerivU (fun p' : E_Y × EuclideanSpace ℝ (Fin q) ↦ f (p'.1, T p'.2)) y u' a' b' =
      secondDerivU f y (T u') (T a') (T b') := by
  rw [secondDerivU_def, secondDerivU_def]
  exact fderiv_second_comp_clm T hf a' b'

/-- Specialization of amplitude basis-change covariance to `reducedEnergy hred`. -/
theorem secondDerivU_reducedEnergy_comp_linear {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
    {p q : ℕ} {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ} {r : ℕ}
    (hred : SmoothStableReduction U V E r)
    (T : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {y : E_Y} {u' : EuclideanSpace ℝ (Fin q)} (hyTu : (y, T u') ∈ U)
    (a' b' : EuclideanSpace ℝ (Fin q)) :
    secondDerivU (fun p' : E_Y × EuclideanSpace ℝ (Fin q) ↦
        reducedEnergy hred (p'.1, T p'.2)) y u' a' b' =
      secondDerivU (reducedEnergy hred) y (T u') (T a') (T b') :=
  secondDerivU_comp_linear T
    ((((contDiffOn_reducedEnergy hred).contDiffAt (hred.isOpen_U.mem_nhds hyTu)).comp (T u')
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast hred.two_le_r)) a' b'

/-- Interaction curvature under linear reparametrization $u = T\tilde{u}$ with affine
interventions: $D^2_{\tilde{u}\tilde{u}}\bar{E} = -T^* G^* H^{-1} G T$. -/
theorem interactionCurvature_comp_linear {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
    {p q : ℕ} {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E E₀ : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ}
    {Δ : Fin p → E_Y × E_H → ℝ} {r : ℕ}
    (hred : SmoothStableReduction U V E r)
    (hE_aff : ∀ (y : E_Y) (u : EuclideanSpace ℝ (Fin p)) (σ : E_H),
      E ((y, u), σ) = E₀ ((y, u), σ) + ∑ i : Fin p, u i * Δ i (y, σ))
    (hE₀_indep : ∀ (y : E_Y) (u u' : EuclideanSpace ℝ (Fin p)) (σ : E_H),
      E₀ ((y, u), σ) = E₀ ((y, u'), σ))
    (hE₀_cd : ContDiffOn ℝ (r + 1 : ℕ) E₀ (U ×ˢ V))
    (hΔ_cd : ∀ i : Fin p, ContDiffOn ℝ (r + 1 : ℕ) (fun q' : E_Y × E_H ↦ Δ i q')
      ((Prod.fst '' U) ×ˢ V))
    (T : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {y : E_Y} {u' : EuclideanSpace ℝ (Fin q)} (hyTu : (y, T u') ∈ U)
    (a' b' : EuclideanSpace ℝ (Fin q)) :
    secondDerivU (fun p' : E_Y × EuclideanSpace ℝ (Fin q) ↦
        reducedEnergy hred (p'.1, T p'.2)) y u' a' b' =
      -inner ℝ (interactionGradientMap Δ y (minimizerSection hred (y, T u')) (T a'))
        ((hessianSigmaEquiv hred hyTu).symm
          (interactionGradientMap Δ y (minimizerSection hred (y, T u')) (T b'))) := by
  rw [secondDerivU_reducedEnergy_comp_linear hred T hyTu a' b']
  exact interactionCurvature_eq_neg_adjoint_inv_mul hred hE_aff hE₀_indep hE₀_cd hΔ_cd hyTu
    (T a') (T b')

end BasisCovariance

/-! ### Local-on-box factorial finite differences -/

section LocalFactorialContrasts

private lemma update_pair_mem_Icc {p : ℕ} (i j : Fin p) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (k : Fin p) :
    Function.update (Function.update (0 : Fin p → ℝ) i a) j b k ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hkj : k = j
  · subst hkj; simpa using hb
  · by_cases hki : k = i
    · subst hki; simpa [hkj] using ha
    · simp [hkj, hki]

private lemma continuousOn_fderiv_update {p : ℕ} {S : Set (Fin p → ℝ)} (hS : IsOpen S)
    {g : (Fin p → ℝ) → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g S) (u : Fin p → ℝ) (k v : Fin p)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.update u k t ∈ S) :
    ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (Function.update u k t) (Pi.single v 1))
      (Set.Icc 0 1) := by
  have hline : Continuous (fun s : ℝ ↦ Function.update u k s) := continuous_pi fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self]; exact continuous_id
    · simp [Function.update_of_ne hik, continuous_const]
  exact fun t ht ↦ (((hg.contDiffAt (hS.mem_nhds (hseg t ht))).continuousAt_fderiv
    (by simp)).comp hline.continuousAt |>.clm_apply continuousAt_const).continuousWithinAt

private lemma intervalIntegral_fderiv_single_on {p : ℕ} {S : Set (Fin p → ℝ)} (hS : IsOpen S)
    {g : (Fin p → ℝ) → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g S) (u : Fin p → ℝ) (k : Fin p)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.update u k t ∈ S) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ g (Function.update u k t) (Pi.single k 1)) =
      g (Function.update u k 1) - g (Function.update u k 0) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ g (Function.update u k s)) (fun t ht ↦ ?_)
    ((continuousOn_fderiv_update hS hg u k k hseg).intervalIntegrable_of_Icc zero_le_one)
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update u k s) (Pi.single k 1) t := by
    have hpi : HasFDerivAt (fun s : ℝ ↦ Function.update u k s)
        (ContinuousLinearMap.pi fun i ↦ if i = k then ContinuousLinearMap.id ℝ ℝ else 0) t :=
      hasFDerivAt_pi.mpr fun i ↦ by
        by_cases hik : i = k
        · subst hik
          simp only [Function.update_self]
          exact (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
        · simp only [Function.update_of_ne hik, hik, ↓reduceIte]; exact hasFDerivAt_const (u i) t
    convert hpi.hasDerivAt using 1; ext i; by_cases hik : i = k <;> simp [hik]
  exact ((hg.contDiffAt (hS.mem_nhds (hseg t ht))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hupd

/-- Local-on-box version of : if $f$ is $C^2$ on an open
neighborhood $S \supseteq [0, 1]^p$, then $\delta_{\{i,j\}} f = \int_0^1 \int_0^1
\partial^2_{u_i u_j} f(u_i e_i + u_j e_j)\,du_j\,du_i$. -/
theorem pairFactorialContrast_eq_integral_on {p : ℕ} {S : Set (Fin p → ℝ)}
    {f : (Fin p → ℝ) → ℝ} (hS_open : IsOpen S)
    (hS_cube : ∀ u : Fin p → ℝ, (∀ k, u k ∈ Set.Icc (0 : ℝ) 1) → u ∈ S)
    (hf : ContDiffOn ℝ (2 : ℕ) f S) {i j : Fin p} (hij : i ≠ j) :
    factorialContrast f {i, j} =
      ∫ u_i in (0 : ℝ)..1, ∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single j 1))
          (Function.update (Function.update 0 i u_i) j u_j) (Pi.single i 1) := by
  let upd : ℝ → ℝ → (Fin p → ℝ) := fun a b ↦ Function.update (Function.update 0 i a) j b
  have hcube : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, upd a b ∈ S :=
    fun _ ha _ hb ↦ hS_cube _ (update_pair_mem_Icc i j ha hb)
  have hfi_cd : ContDiffOn ℝ (1 : ℕ) (fun w ↦ fderiv ℝ f w (Pi.single i 1)) S := fun w hw ↦
    ((hf.contDiffAt (hS_open.mem_nhds hw)).fderiv_right le_rfl).clm_apply
      contDiffAt_const |>.contDiffWithinAt
  have hinner : ∀ u_i ∈ Set.uIcc (0 : ℝ) 1,
      (∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single j 1)) (upd u_i u_j) (Pi.single i 1)) =
      fderiv ℝ f (upd u_i 1) (Pi.single i 1) - fderiv ℝ f (upd u_i 0) (Pi.single i 1) := by
    intro u_i hu_i
    rw [Set.uIcc_of_le zero_le_one] at hu_i
    have hswap : ∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single j 1)) (upd u_i u_j) (Pi.single i 1) =
        ∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single i 1)) (upd u_i u_j) (Pi.single j 1) := by
      refine intervalIntegral.integral_congr fun u_j hu_j ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu_j
      have hw2 : ContDiffAt ℝ (2 : ℕ) f (upd u_i u_j) :=
        hf.contDiffAt (hS_open.mem_nhds (hcube u_i hu_i u_j hu_j))
      have hd2 : DifferentiableAt ℝ (fderiv ℝ f) (upd u_i u_j) :=
        (hw2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hfd : ∀ a b : Fin p → ℝ, fderiv ℝ (fun w ↦ fderiv ℝ f w a) (upd u_i u_j) b =
          fderiv ℝ (fderiv ℝ f) (upd u_i u_j) b a := fun a b ↦ by
        simpa [Function.comp_def] using DFunLike.congr_fun
          ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp
            (upd u_i u_j) hd2.hasFDerivAt).fderiv b
      rw [hfd (Pi.single j 1) (Pi.single i 1), hfd (Pi.single i 1) (Pi.single j 1)]
      exact hw2.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)
    rw [hswap]
    exact intervalIntegral_fderiv_single_on hS_open hfi_cd (Function.update 0 i u_i) j
      (hcube u_i hu_i)
  have hrew : ∀ c : ℝ, (fun u_i ↦ fderiv ℝ f (upd u_i c) (Pi.single i 1)) =
      fun u_i ↦ fderiv ℝ f (Function.update (Function.update 0 j c) i u_i) (Pi.single i 1) :=
    fun c ↦ funext fun u_i ↦ by dsimp only [upd]; rw [Function.update_comm hij]
  have hint : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun u_i ↦ fderiv ℝ f (upd u_i c) (Pi.single i 1)) volume 0 1 :=
    fun c hc ↦ by
      rw [hrew c]
      refine (continuousOn_fderiv_update hS_open (hf.of_le (by norm_num))
        (Function.update 0 j c) i i fun t ht ↦ ?_).intervalIntegrable_of_Icc zero_le_one
      rw [← Function.update_comm hij]; exact hcube t ht c hc
  have houter : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (∫ u_i in (0 : ℝ)..1, fderiv ℝ f (upd u_i c) (Pi.single i 1)) =
        f (upd 1 c) - f (upd 0 c) := fun c hc ↦ by
    rw [hrew c, intervalIntegral_fderiv_single_on hS_open (hf.of_le (by norm_num))
      (Function.update 0 j c) i fun t ht ↦ by
        rw [← Function.update_comm hij]; exact hcube t ht c hc]
    dsimp only [upd]; rw [Function.update_comm hij, Function.update_comm hij]
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub (hint 1 ⟨zero_le_one, le_rfl⟩) (hint 0 ⟨le_rfl, zero_le_one⟩),
    houter 1 ⟨zero_le_one, le_rfl⟩, houter 0 ⟨le_rfl, zero_le_one⟩,
    show ({i, j} : Finset (Fin p)) = insert i {j} from rfl,
    factorialContrast_insert f (Finset.notMem_singleton.mpr hij),
    factorialContrast_singleton, factorialContrast_singleton]
  have h11 : Function.update (Pi.single j (1 : ℝ)) i 1 = upd 1 1 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [upd, hki, hkj, hij, hij.symm]
  have h10 : Function.update (0 : Fin p → ℝ) i 1 = upd 1 0 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [upd, hki, hkj, hij, hij.symm]
  have h01 : Function.update (Pi.single j (1 : ℝ)) i 0 = upd 0 1 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [upd, hki, hkj, hij, hij.symm]
  have h00 : Function.update (0 : Fin p → ℝ) i 0 = upd 0 0 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [upd, hki, hkj]
  rw [h11, h10, h01, h00]; ring

/-- Specialization of `pairFactorialContrast_eq_integral_on` to `SmoothStableReduction` under
affine interventions when $\{y\} \times [0, 1]^p \subseteq U$. -/
theorem pairFactorialContrast_reducedEnergy_eq {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
    {p : ℕ} {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E E₀ : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ}
    {Δ : Fin p → E_Y × E_H → ℝ} {r : ℕ}
    (hred : SmoothStableReduction U V E r)
    (hE_aff : ∀ (y : E_Y) (u : EuclideanSpace ℝ (Fin p)) (σ : E_H),
      E ((y, u), σ) = E₀ ((y, u), σ) + ∑ i : Fin p, u i * Δ i (y, σ))
    (hE₀_indep : ∀ (y : E_Y) (u u' : EuclideanSpace ℝ (Fin p)) (σ : E_H),
      E₀ ((y, u), σ) = E₀ ((y, u'), σ))
    (hE₀_cd : ContDiffOn ℝ (r + 1 : ℕ) E₀ (U ×ˢ V))
    (hΔ_cd : ∀ i : Fin p, ContDiffOn ℝ (r + 1 : ℕ) (fun q : E_Y × E_H ↦ Δ i q)
      ((Prod.fst '' U) ×ˢ V))
    {y : E_Y} (hy_cube : ∀ u : Fin p → ℝ, (∀ k, u k ∈ Set.Icc (0 : ℝ) 1) →
      (y, WithLp.toLp 2 u) ∈ U)
    {i j : Fin p} (hij : i ≠ j) :
    factorialContrast (fun u : Fin p → ℝ ↦ reducedEnergy hred (y, WithLp.toLp 2 u)) {i, j} =
      - ∫ u_i in (0 : ℝ)..1, ∫ u_j in (0 : ℝ)..1,
        inner ℝ
          (gradSigma (Δ i) y (minimizerSection hred
            (y, WithLp.toLp 2 (Function.update (Function.update 0 i u_i) j u_j))))
          (invHessianSigmaOp hred
            (y, WithLp.toLp 2 (Function.update (Function.update 0 i u_i) j u_j))
            (gradSigma (Δ j) y (minimizerSection hred
              (y, WithLp.toLp 2 (Function.update (Function.update 0 i u_i) j u_j))))) := by
  let S : Set (Fin p → ℝ) := {u | (y, WithLp.toLp 2 u) ∈ U}
  have hmap_cd : ContDiff ℝ (2 : ℕ) (fun u : Fin p → ℝ ↦ (y, toLpCLM p u)) :=
    contDiff_const.prodMk (toLpCLM p).contDiff
  have hf_cd : ContDiffOn ℝ (2 : ℕ)
      (fun u : Fin p → ℝ ↦ reducedEnergy hred (y, WithLp.toLp 2 u)) S :=
    ((contDiffOn_reducedEnergy hred).of_le (by exact_mod_cast hred.two_le_r)).comp
      hmap_cd.contDiffOn fun _ hu ↦ hu
  rw [pairFactorialContrast_eq_integral_on (hred.isOpen_U.preimage hmap_cd.continuous)
    hy_cube hf_cd hij, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u_i hu_i ↦ ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u_j hu_j ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu_i hu_j
  set w := Function.update (Function.update (0 : Fin p → ℝ) i u_i) j u_j
  have hwU : (y, WithLp.toLp 2 w) ∈ U := hy_cube w (update_pair_mem_Icc i j hu_i hu_j)
  have hg_at : ContDiffAt ℝ (2 : ℕ) (fun u ↦ reducedEnergy hred (y, u)) (toLpCLM p w) :=
    (((contDiffOn_reducedEnergy hred).contDiffAt (hred.isOpen_U.mem_nhds hwU)).comp
      (toLpCLM p w) (contDiffAt_const.prodMk contDiffAt_id)).of_le
        (by exact_mod_cast hred.two_le_r)
  have hchain := fderiv_second_comp_clm (toLpCLM p) hg_at (Pi.single i 1) (Pi.single j 1)
  rw [toLpCLM_single, toLpCLM_single, toLpCLM_apply] at hchain
  have hpair : fderiv ℝ (fun v ↦ fderiv ℝ (fun u ↦ reducedEnergy hred (y, WithLp.toLp 2 u)) v
      (Pi.single j 1)) w (Pi.single i 1) =
      secondDerivU (reducedEnergy hred) y (WithLp.toLp 2 w)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simpa [secondDerivU_def] using hchain
  rw [hpair, pairInteractionCurvature_eq hred hE_aff hE₀_indep hE₀_cd hΔ_cd hwU i j,
    invHessianSigmaOp_of_mem hred hwU]
  simp

end LocalFactorialContrasts

/-! ### Non-degenerate 2D and `[0, 1]^2` integral-cancellation witnesses -/

section Witnesses

/-- Base energy $E_0((y, u), \sigma) = \frac{1}{2}(\sigma_0^2 + \sigma_1^2) + y \sigma_0$. -/
def affine2DBaseEnergy
    (p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (p.2 0 ^ 2 + p.2 1 ^ 2) + p.1.1 * p.2 0

/-- Definitional equality for `affine2DBaseEnergy`. -/
theorem affine2DBaseEnergy_def
    (p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)) :
    affine2DBaseEnergy p = (1 / 2 : ℝ) * (p.2 0 ^ 2 + p.2 1 ^ 2) + p.1.1 * p.2 0 := (rfl)

/-- Linear perturbations $\Delta_0(y, \sigma) = \sigma_0 + \sigma_1$,
$\Delta_1(y, \sigma) = \sigma_0 + \alpha \sigma_1$. -/
def affine2DPerturb (α : ℝ) (i : Fin 2) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then q.2 0 + q.2 1 else q.2 0 + α * q.2 1

/-- Definitional equality for `affine2DPerturb`. -/
theorem affine2DPerturb_def (α : ℝ) (i : Fin 2) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    affine2DPerturb α i q = if i = 0 then q.2 0 + q.2 1 else q.2 0 + α * q.2 1 := (rfl)

/-- Full 2D energy $E((y, u), \sigma) = E_0((y, u), \sigma) + \sum_i u_i \Delta_i(y, \sigma)$. -/
def affine2DEnergy (α : ℝ)
    (p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  affine2DBaseEnergy p + ∑ i : Fin 2, p.1.2 i * affine2DPerturb α i (p.1.1, p.2)

/-- Definitional equality for `affine2DEnergy`. -/
theorem affine2DEnergy_def (α : ℝ)
    (p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)) :
    affine2DEnergy α p =
      affine2DBaseEnergy p + ∑ i : Fin 2, p.1.2 i * affine2DPerturb α i (p.1.1, p.2) := (rfl)

private lemma contDiff_affine2DBaseEnergy : ContDiff ℝ (2 + 1 : ℕ) affine2DBaseEnergy := by
  have hy : ContDiff ℝ (3 : ℕ)
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦ p.1.1) :=
    (contDiff_fst.comp contDiff_fst).of_le le_top
  rw [show affine2DBaseEnergy = fun p ↦ (1 / 2 : ℝ) * (coordCLM 2 0 p.2 ^ 2 +
      coordCLM 2 1 p.2 ^ 2) + p.1.1 * coordCLM 2 0 p.2 from funext affine2DBaseEnergy_def]
  exact (contDiff_const.mul (((contDiff_coord_snd 2 0).pow 2).add
    ((contDiff_coord_snd 2 1).pow 2))).add (hy.mul (contDiff_coord_snd 2 0))

private lemma contDiff_affine2DPerturb (α : ℝ) (i : Fin 2) :
    ContDiff ℝ (2 + 1 : ℕ) (affine2DPerturb α i) := by
  fin_cases i <;> dsimp
  · rw [show affine2DPerturb α 0 = fun q ↦ coordCLM 2 0 q.2 + coordCLM 2 1 q.2 from
      funext (affine2DPerturb_def α 0)]
    exact (contDiff_coord_snd 2 0).add (contDiff_coord_snd 2 1)
  · rw [show affine2DPerturb α 1 = fun q ↦ coordCLM 2 0 q.2 + α * coordCLM 2 1 q.2 from
      funext (affine2DPerturb_def α 1)]
    exact (contDiff_coord_snd 2 0).add (contDiff_const.mul (contDiff_coord_snd 2 1))

private lemma affine2DEnergy_quad (α : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2))
    (τ : EuclideanSpace ℝ (Fin 2)) :
    affine2DEnergy α (z, τ) = (1 / 2 : ℝ) * (∑ i : Fin 2, (1 : ℝ) *
        (τ i + (if i = 0 then z.1 + z.2 0 + z.2 1 else z.2 0 + α * z.2 1)) ^ 2) -
      ((1 / 2 : ℝ) * (z.1 + z.2 0 + z.2 1) ^ 2 + (1 / 2 : ℝ) * (z.2 0 + α * z.2 1) ^ 2) := by
  simp only [affine2DEnergy_def, affine2DBaseEnergy_def, affine2DPerturb_def, Fin.sum_univ_two]
  simp; ring

/-- The 2D coupled quadratic family `affine2DEnergy α` satisfies `SmoothStableReduction`. -/
theorem affine2D_smoothStableReduction (α : ℝ) :
    SmoothStableReduction (Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (affine2DEnergy α) 2 := by
  have hc₀ : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.1 + z.2 0 + z.2 1) :=
    (continuous_fst.add ((coordCLM 2 0).continuous.comp continuous_snd)).add
      ((coordCLM 2 1).continuous.comp continuous_snd)
  have hc₁ : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.2 0 + α * z.2 1) :=
    ((coordCLM 2 0).continuous.comp continuous_snd).add
      (continuous_const.mul ((coordCLM 2 1).continuous.comp continuous_snd))
  exact smoothStableReduction_diagQuad
    (a := fun _ _ ↦ 1)
    (b := fun z i ↦ if i = 0 then z.1 + z.2 0 + z.2 1 else z.2 0 + α * z.2 1)
    (c₀ := fun z ↦ (1 / 2 : ℝ) * (z.1 + z.2 0 + z.2 1) ^ 2 +
      (1 / 2 : ℝ) * (z.2 0 + α * z.2 1) ^ 2)
    isOpen_univ
    (by
      rw [show affine2DEnergy α = fun p ↦
          affine2DBaseEnergy p + ∑ i : Fin 2, p.1.2 i * affine2DPerturb α i (p.1.1, p.2) from
        funext (affine2DEnergy_def α)]
      exact (contDiff_affine_sum contDiff_affine2DBaseEnergy
        (contDiff_affine2DPerturb α)).contDiffOn)
    (fun z _ ↦ affine2DEnergy_quad α z) (fun _ _ _ ↦ zero_lt_one)
    (fun _ ↦ continuousOn_const)
    (fun i ↦ by fin_cases i <;> dsimp <;> exact (by assumption : Continuous _).continuousOn)
    ((continuous_const.mul (hc₀.pow 2)).add (continuous_const.mul (hc₁.pow 2))).continuousOn

private lemma affine2D_pairCurvature (α y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    secondDerivU (reducedEnergy (affine2D_smoothStableReduction α)) y u
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -inner ℝ (gradSigma (affine2DPerturb α i) y
          (minimizerSection (affine2D_smoothStableReduction α) (y, u)))
        (gradSigma (affine2DPerturb α j) y
          (minimizerSection (affine2D_smoothStableReduction α) (y, u))) := by
  have hinv := invHessian_diagQuad (affine2D_smoothStableReduction α) (mem_univ (y, u))
    (a := fun _ ↦ 1) (b := fun k ↦ if k = 0 then y + u 0 + u 1 else u 0 + α * u 1)
    (c₀ := (1 / 2 : ℝ) * (y + u 0 + u 1) ^ 2 + (1 / 2 : ℝ) * (u 0 + α * u 1) ^ 2)
    (affine2DEnergy_quad α (y, u)) (fun _ ↦ one_ne_zero)
  have hdiag : ∀ v, diagCLM (fun _ : Fin 2 ↦ (1 : ℝ)⁻¹) v = v := fun v ↦ by ext k; simp
  rw [pairInteractionCurvature_eq (affine2D_smoothStableReduction α)
    (fun y' u' σ ↦ by simp [affine2DEnergy_def]) (fun _ _ _ _ ↦ rfl)
    contDiff_affine2DBaseEnergy.contDiffOn (fun k ↦ (contDiff_affine2DPerturb α k).contDiffOn)
    (mem_univ (y, u)) i j, hinv, hdiag]

private lemma gradSigma_affine2DPerturb (α y : ℝ) (σ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradSigma (affine2DPerturb α i) y σ =
      WithLp.toLp 2 (if i = 0 then ![1, 1] else ![1, α]) := by
  fin_cases i <;> dsimp
  · have hd : HasFDerivAt (fun τ ↦ affine2DPerturb α 0 (y, τ))
        (coordCLM 2 0 + coordCLM 2 1) σ := by
      simp only [affine2DPerturb_def, ↓reduceIte]
      exact (coordCLM 2 0).hasFDerivAt.fun_add (coordCLM 2 1).hasFDerivAt
    exact gradSigma_eq_of_inner hd fun v ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two]
  · have hd : HasFDerivAt (fun τ ↦ affine2DPerturb α 1 (y, τ))
        (coordCLM 2 0 + α • coordCLM 2 1) σ := by
      simp only [affine2DPerturb_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact (coordCLM 2 0).hasFDerivAt.fun_add ((coordCLM 2 1).hasFDerivAt.const_mul α)
    exact gradSigma_eq_of_inner hd fun v ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Strict negative self-curvature at every $(y, u)$ for `affine2DEnergy α`. -/
theorem affine2D_selfCurvature_neg (α y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    secondDerivU (reducedEnergy (affine2D_smoothStableReduction α)) y u
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) < 0 ∧
      secondDerivU (reducedEnergy (affine2D_smoothStableReduction α)) y u
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) < 0 := by
  rw [affine2D_pairCurvature, affine2D_pairCurvature,
    gradSigma_affine2DPerturb α y _ 0, gradSigma_affine2DPerturb α y _ 1]
  refine ⟨by norm_num [PiLp.inner_apply, Fin.sum_univ_two], ?_⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg α]

/-- Coupled negative mixed interaction curvature for `α = 1`. -/
theorem affine2D_mixedCurvature_coupled (y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    secondDerivU (reducedEnergy (affine2D_smoothStableReduction 1)) y u
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) < 0 := by
  rw [affine2D_pairCurvature, gradSigma_affine2DPerturb 1 y _ 0, gradSigma_affine2DPerturb 1 y _ 1]
  norm_num [PiLp.inner_apply, Fin.sum_univ_two]

/-- Orthogonal zero mixed interaction curvature for `α = -1`. -/
theorem affine2D_mixedCurvature_orthogonal (y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    secondDerivU (reducedEnergy (affine2D_smoothStableReduction (-1))) y u
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 0 := by
  rw [affine2D_pairCurvature,
    gradSigma_affine2DPerturb (-1) y _ 0, gradSigma_affine2DPerturb (-1) y _ 1]
  norm_num [PiLp.inner_apply, Fin.sum_univ_two]

/-- Open amplitude domain $U = \{ (y, u) : -\frac{1}{2} < u_1 \}$ for integral cancellation. -/
def cancelDomain : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := {p | -(1 / 2 : ℝ) < p.2 1}

/-- Definitional equality for `cancelDomain`. -/
theorem cancelDomain_def :
    cancelDomain = {p : ℝ × EuclideanSpace ℝ (Fin 2) | -(1 / 2 : ℝ) < p.2 1} := (rfl)

/-- Membership characterization for `cancelDomain`. -/
@[simp]
theorem mem_cancelDomain_iff {p : ℝ × EuclideanSpace ℝ (Fin 2)} :
    p ∈ cancelDomain ↔ -(1 / 2 : ℝ) < p.2 1 := Iff.rfl

/-- Base quadratic energy $E_0((y, u), \sigma) = \frac{1}{2}\sigma_0^2 + y \sigma_0$. -/
def cancelBaseEnergy (p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * p.2 0 ^ 2 + p.1.1 * p.2 0

/-- Definitional equality for `cancelBaseEnergy`. -/
theorem cancelBaseEnergy_def (p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1)) :
    cancelBaseEnergy p = (1 / 2 : ℝ) * p.2 0 ^ 2 + p.1.1 * p.2 0 := (rfl)

/-- Perturbation mechanisms $\Delta_0(y, \sigma) = \sigma_0$ and
$\Delta_1(y, \sigma) = \frac{1}{2}\sigma_0^2$. -/
def cancelPerturb (i : Fin 2) (q : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if i = 0 then q.2 0 else (1 / 2 : ℝ) * q.2 0 ^ 2

/-- Definitional equality for `cancelPerturb`. -/
theorem cancelPerturb_def (i : Fin 2) (q : ℝ × EuclideanSpace ℝ (Fin 1)) :
    cancelPerturb i q = if i = 0 then q.2 0 else (1 / 2 : ℝ) * q.2 0 ^ 2 := (rfl)

/-- Full energy $E((y, u), \sigma) = \frac{1}{2}(1 + u_1)\sigma_0^2 + (y + u_0)\sigma_0$. -/
def cancelEnergy (p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  cancelBaseEnergy p + ∑ i : Fin 2, p.1.2 i * cancelPerturb i (p.1.1, p.2)

/-- Definitional equality for `cancelEnergy`. -/
theorem cancelEnergy_def (p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1)) :
    cancelEnergy p =
      cancelBaseEnergy p + ∑ i : Fin 2, p.1.2 i * cancelPerturb i (p.1.1, p.2) := (rfl)

private lemma cancelEnergy_quad {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hz : z ∈ cancelDomain)
    (τ : EuclideanSpace ℝ (Fin 1)) :
    cancelEnergy (z, τ) =
      (1 / 2 : ℝ) * (∑ _i : Fin 1, (1 + z.2 1) * (τ _i + (z.1 + z.2 0) / (1 + z.2 1)) ^ 2) -
        (z.1 + z.2 0) ^ 2 / (2 * (1 + z.2 1)) := by
  have hpos : 1 + z.2 1 ≠ 0 := by linarith [mem_cancelDomain_iff.mp hz]
  simp only [cancelEnergy_def, cancelBaseEnergy_def, cancelPerturb_def, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  field_simp; ring

private lemma contDiff_cancelBaseEnergy : ContDiff ℝ (2 + 1 : ℕ) cancelBaseEnergy := by
  have hy : ContDiff ℝ (3 : ℕ)
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1) ↦ p.1.1) :=
    (contDiff_fst.comp contDiff_fst).of_le le_top
  rw [show cancelBaseEnergy = fun p ↦ (1 / 2 : ℝ) * coordCLM 1 0 p.2 ^ 2 +
      p.1.1 * coordCLM 1 0 p.2 from funext cancelBaseEnergy_def]
  exact (contDiff_const.mul ((contDiff_coord_snd 1 0).pow 2)).add (hy.mul (contDiff_coord_snd 1 0))

private lemma contDiff_cancelPerturb (i : Fin 2) : ContDiff ℝ (2 + 1 : ℕ) (cancelPerturb i) := by
  fin_cases i <;> dsimp
  · rw [show cancelPerturb 0 = fun q ↦ coordCLM 1 0 q.2 from funext (cancelPerturb_def 0)]
    exact contDiff_coord_snd 1 0
  · rw [show cancelPerturb 1 = fun q ↦ (1 / 2 : ℝ) * coordCLM 1 0 q.2 ^ 2 from
      funext (cancelPerturb_def 1)]
    exact contDiff_const.mul ((contDiff_coord_snd 1 0).pow 2)

/-- The $[0, 1]^2$ integral-cancellation energy satisfies `SmoothStableReduction`. -/
theorem cancel_smoothStableReduction :
    SmoothStableReduction cancelDomain (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      cancelEnergy 2 := by
  have ha : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 1 + z.2 1) :=
    continuous_const.add ((coordCLM 2 1).continuous.comp continuous_snd)
  have hnum : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.1 + z.2 0) :=
    continuous_fst.add ((coordCLM 2 0).continuous.comp continuous_snd)
  have hne : ∀ z ∈ cancelDomain, 1 + z.2 1 ≠ 0 := fun _ hz ↦ by
    linarith [mem_cancelDomain_iff.mp hz]
  exact smoothStableReduction_diagQuad
    (a := fun z _ ↦ 1 + z.2 1)
    (b := fun z _ ↦ (z.1 + z.2 0) / (1 + z.2 1))
    (c₀ := fun z ↦ (z.1 + z.2 0) ^ 2 / (2 * (1 + z.2 1)))
    (isOpen_Ioi.preimage ((coordCLM 2 1).continuous.comp continuous_snd))
    (by
      rw [show cancelEnergy = fun p ↦
          cancelBaseEnergy p + ∑ i : Fin 2, p.1.2 i * cancelPerturb i (p.1.1, p.2) from
        funext cancelEnergy_def]
      exact (contDiff_affine_sum contDiff_cancelBaseEnergy contDiff_cancelPerturb).contDiffOn)
    (fun _ hz ↦ cancelEnergy_quad hz)
    (fun _ hz _ ↦ by linarith [mem_cancelDomain_iff.mp hz])
    (fun _ ↦ ha.continuousOn) (fun _ ↦ hnum.continuousOn.div ha.continuousOn hne)
    ((hnum.pow 2).continuousOn.div (continuous_const.mul ha).continuousOn
      fun z hz ↦ mul_ne_zero two_ne_zero (hne z hz))

private lemma cancel_minimizerSection_eq {y : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hyu : (y, u) ∈ cancelDomain) :
    minimizerSection cancel_smoothStableReduction (y, u) =
      WithLp.toLp 2 ![-(y + u 0) / (1 + u 1)] := by
  rw [minimizerSection_diagQuad cancel_smoothStableReduction hyu
    (a := fun _ ↦ 1 + u 1) (b := fun _ ↦ (y + u 0) / (1 + u 1))
    (c₀ := (y + u 0) ^ 2 / (2 * (1 + u 1)))
    (cancelEnergy_quad hyu) fun _ ↦ by linarith [mem_cancelDomain_iff.mp hyu]]
  ext i; fin_cases i; simp; ring

/-- Exact reduced energy $\bar{E}(y, u) = -\frac{(y + u_0)^2}{2(1 + u_1)}$ on `cancelDomain`. -/
theorem cancel_reducedEnergy_eq {y : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hyu : (y, u) ∈ cancelDomain) :
    reducedEnergy cancel_smoothStableReduction (y, u) = -((y + u 0) ^ 2 / (2 * (1 + u 1))) := by
  rw [reducedEnergy_def, cancel_minimizerSection_eq hyu, cancelEnergy_quad hyu]
  have hzero : (WithLp.toLp 2 ![-(y + u 0) / (1 + u 1)] 0 + (y + u 0) / (1 + u 1)) = 0 := by
    simp; ring
  simp only [Fin.sum_univ_one, Fin.isValue]; rw [hzero]; simp

/-- On $[0, 1]^2$ at $y = -\frac{1}{2}$, $\delta_{\{0,1\}} \bar{E} = 0$ by cancellation. -/
theorem cancel_factorialContrast_eq_zero :
    factorialContrast
      (fun u : Fin 2 → ℝ ↦
        reducedEnergy cancel_smoothStableReduction (-(1 / 2 : ℝ), WithLp.toLp 2 u))
      {0, 1} = 0 := by
  rw [show ({0, 1} : Finset (Fin 2)) = insert 0 {1} from rfl,
    factorialContrast_insert _ (by decide), factorialContrast_singleton,
    factorialContrast_singleton]
  have hp : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) = Function.update (0 : Fin 2 → ℝ) 1 1 := by
    ext k; fin_cases k <;> simp
  have hmem : ∀ a b : ℝ, -(1 / 2 : ℝ) < b →
      (-(1 / 2 : ℝ), WithLp.toLp 2 (Function.update (Function.update (0 : Fin 2 → ℝ) 1 b) 0 a)) ∈
        cancelDomain := fun a b hb ↦ by simpa [mem_cancelDomain_iff] using hb
  have h11 : reducedEnergy cancel_smoothStableReduction
      (-(1 / 2 : ℝ), WithLp.toLp 2 (Function.update (Pi.single 1 1) 0 1)) = -(1 / 16 : ℝ) := by
    rw [hp, cancel_reducedEnergy_eq (hmem 1 1 (by norm_num))]; simp; norm_num
  have h10 : reducedEnergy cancel_smoothStableReduction
      (-(1 / 2 : ℝ), WithLp.toLp 2 (Function.update (0 : Fin 2 → ℝ) 0 1)) = -(1 / 8 : ℝ) := by
    rw [cancel_reducedEnergy_eq (by simp [mem_cancelDomain_iff])]; simp; norm_num
  have h01 : reducedEnergy cancel_smoothStableReduction
      (-(1 / 2 : ℝ), WithLp.toLp 2 (Function.update (Pi.single 1 1) 0 0)) = -(1 / 16 : ℝ) := by
    rw [hp, cancel_reducedEnergy_eq (hmem 0 1 (by norm_num))]; simp; norm_num
  have h00 : reducedEnergy cancel_smoothStableReduction
      (-(1 / 2 : ℝ), WithLp.toLp 2 (Function.update (0 : Fin 2 → ℝ) 0 0)) = -(1 / 8 : ℝ) := by
    rw [cancel_reducedEnergy_eq (by simp [mem_cancelDomain_iff])]; simp; norm_num
  rw [h11, h10, h01, h00]; norm_num

/-- At $(y, u) = (-\frac{1}{2}, 0)$, the pointwise mixed interaction curvature equals
$-\frac{1}{2}$. -/
theorem cancel_secondDerivU_eq :
    secondDerivU (reducedEnergy cancel_smoothStableReduction) (-(1 / 2 : ℝ)) 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = -(1 / 2 : ℝ) := by
  have hyu : (-(1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ∈ cancelDomain := by
    simp [mem_cancelDomain_iff]
  have hinv := invHessian_diagQuad cancel_smoothStableReduction hyu
    (a := fun _ ↦ 1 + (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (b := fun _ ↦ (-(1 / 2 : ℝ) + (0 : EuclideanSpace ℝ (Fin 2)) 0) /
      (1 + (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (c₀ := (-(1 / 2 : ℝ) + (0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 /
      (2 * (1 + (0 : EuclideanSpace ℝ (Fin 2)) 1)))
    (cancelEnergy_quad hyu) (fun _ ↦ by simp)
  have hmin : minimizerSection cancel_smoothStableReduction (-(1 / 2 : ℝ), 0) =
      WithLp.toLp 2 ![1 / 2] := by
    rw [cancel_minimizerSection_eq hyu]; ext i; fin_cases i; simp
  have hg0 : gradSigma (cancelPerturb 0) (-(1 / 2 : ℝ)) (WithLp.toLp 2 ![1 / 2]) =
      WithLp.toLp 2 ![1] := by
    have hd : HasFDerivAt (fun τ ↦ cancelPerturb 0 (-(1 / 2 : ℝ), τ))
        (coordCLM 1 0) (WithLp.toLp 2 ![1 / 2]) := by
      simp only [cancelPerturb_def, ↓reduceIte]; exact (coordCLM 1 0).hasFDerivAt
    exact gradSigma_eq_of_inner hd fun w ↦ by simp [PiLp.inner_apply]
  have hg1 : gradSigma (cancelPerturb 1) (-(1 / 2 : ℝ)) (WithLp.toLp 2 ![1 / 2]) =
      WithLp.toLp 2 ![1 / 2] := by
    have hd : HasFDerivAt (fun τ ↦ cancelPerturb 1 (-(1 / 2 : ℝ), τ))
        ((1 / 2 : ℝ) • coordCLM 1 0) (WithLp.toLp 2 ![1 / 2]) := by
      simp only [cancelPerturb_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      refine (((coordCLM 1 0).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext w'; simp [smul_eq_mul]
    exact gradSigma_eq_of_inner hd fun w ↦ by simp [PiLp.inner_apply]; ring
  rw [pairInteractionCurvature_eq cancel_smoothStableReduction
    (fun y' u' σ ↦ by simp [cancelEnergy_def]) (fun _ _ _ _ ↦ rfl)
    contDiff_cancelBaseEnergy.contDiffOn (fun k ↦ (contDiff_cancelPerturb k).contDiffOn) hyu 0 1,
    hmin, hinv, hg0, hg1]
  simp [PiLp.inner_apply]

/-- At $(y, u) = (-\frac{1}{2}, 0)$, the pointwise mixed interaction curvature is nonzero despite
vanishing pairwise factorial contrast over $[0, 1]^2$. -/
theorem cancel_secondDerivU_ne_zero :
    secondDerivU (reducedEnergy cancel_smoothStableReduction) (-(1 / 2 : ℝ)) 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ≠ 0 := by
  rw [cancel_secondDerivU_eq]; norm_num

end Witnesses

end

end Papers.arxiv_2607_06723

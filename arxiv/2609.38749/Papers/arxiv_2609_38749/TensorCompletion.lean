module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38749.LocalSdpAndZeroBridge
public import Papers.arxiv_2609_38749.PowerMethodConcentration
public import Papers.arxiv_2609_38749.ThmNov2Counterexamples

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Matrix.Spectrum

/-!
# End-to-End ANOVA Tensor Completion Instantiation

This module completes the formalization of Simon Foucart and Jingchun Shao, *Worst-Case Completion
of Tensors with Approximately Few ANOVA Terms* (`arXiv:2609.38749`), under standard Lean axioms,
wiring all abstract Optimal Recovery theorems directly to the concrete ANOVA tensor completion
model (`tensorAnovaSpace ℝ n s` and `tensorObsMap ℝ n O`):

- **Structural tensor-completion guarantees (`OR_ANOVA.tex` §§2–4)**:
  `Papers.«arxiv-2609.38749».tensorAnovaSpace_ne_bot`,
  `Papers.«arxiv-2609.38749».ker_tensorObsMap_ne_bot_of_ne_univ`,
  `Papers.«arxiv-2609.38749».exists_coercive_tensorAnova_tensorObsMap`,
  `Papers.«arxiv-2609.38749».finrank_tensorSpace`.
- **End-to-end accurate completion (`OR_ANOVA.tex` §3)**:
  `Papers.«arxiv-2609.38749».tensorCompletion_exact_optimal_and_chebRadEigMax`.
- **End-to-end inaccurate global and local completion (`OR_ANOVA.tex` §§4.2–4.3)**:
  `Papers.«arxiv-2609.38749».tensorCompletion_inaccurate_global_thmNov1`,
  `Papers.«arxiv-2609.38749».tensorCompletion_inaccurate_local_thmNov2_and_zero`,
  `Papers.«arxiv-2609.38749».tensorCompletion_powerMethod_pac`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38749

open Matrix MeasureTheory NumericalAnalysis.OptimalRecovery
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

section TensorCompletionInstantiation

variable {d : ℕ}

/-- The order-`s` ANOVA subspace `tensorAnovaSpace 𝕜 n s` is always nontrivial (`V_s ≠ ⊥`), since
the constant tensor belongs to it (and `dim V_s = |I_{d, s}| ≥ 1`). -/
theorem tensorAnovaSpace_ne_bot (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) : tensorAnovaSpace 𝕜 n s ≠ ⊥ := by
  have hcard : 0 < (anovaObsIdx n s).card :=
    Finset.card_pos.mpr ⟨0, by rw [mem_anovaObsIdx_iff]; simp⟩
  rw [card_anovaObsIdx_eq_finrank_tensorAnovaSpace 𝕜 n s] at hcard
  intro hbot
  rw [hbot, finrank_bot] at hcard
  exact (Nat.lt_irrefl 0) hcard

/-- Whenever `O ≠ Finset.univ`, the tensor sampling operator `tensorObsMap 𝕜 n O` has
nontrivial kernel (`ker Λ ≠ ⊥`). -/
theorem ker_tensorObsMap_ne_bot_of_ne_univ (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] {O : Finset (TensorIdx n)} (hO : O ≠ Finset.univ) :
    LinearMap.ker (tensorObsMap 𝕜 n O).toLinearMap ≠ ⊥ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : TensorIdx n, i₀ ∉ O := by
    by_contra h; push Not at h; exact hO (Finset.eq_univ_iff_forall.mpr h)
  let e : TensorSpace 𝕜 n := EuclideanSpace.single i₀ (1 : 𝕜)
  have he_ne : e ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun X : TensorSpace 𝕜 n ↦ X i₀) h
    simp [e] at h0
  have he_ker : e ∈ LinearMap.ker (tensorObsMap 𝕜 n O).toLinearMap := by
    rw [LinearMap.mem_ker]; ext j
    change tensorObsMap 𝕜 n O e j = 0
    have hne : j.1 ≠ i₀ := fun h ↦ hi₀ (h ▸ j.2)
    simp [e, hne]
  intro hbot
  rw [hbot, Submodule.mem_bot] at he_ker
  exact he_ne he_ker

/-- Footnote 5 coercivity holds unconditionally for `T = P_{V_s⊥}` and `Λ = tensorObsMap ℝ n O`
whenever `anovaObsIdx n s ⊆ O`. -/
theorem exists_coercive_tensorAnova_tensorObsMap (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ)
    {O : Finset (TensorIdx n)} (hO : anovaObsIdx n s ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : TensorSpace ℝ n,
      δ * ‖X‖ ≤ max ‖(tensorAnovaSpace ℝ n s)ᗮ.starProjection X‖ ‖tensorObsMap ℝ n O X‖ := by
  refine exists_coercive_of_finiteDimensional
    (tensorAnovaSpace ℝ n s)ᗮ.starProjection (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ O))
    (tensorObsMap ℝ n O) ?_
  simpa [ContinuousLinearMap.id_comp] using
    ker_starProjection_orthogonal_inter_ker_eq_bot (tensorAnovaSpace ℝ n s)
      (tensorObsMap ℝ n O) (tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot ℝ n s hO)

/-- Ambient tensor space dimension `N = ∏ j, n j`, bounding the conjugate-gradient iteration
count `t_max ≤ N` in Section 4.3 (L1896). -/
theorem finrank_tensorSpace (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    Module.finrank 𝕜 (TensorSpace 𝕜 n) = ∏ j : Fin d, n j := by
  rw [finrank_euclideanSpace, card_tensorIdx]

/-- **End-to-end accurate ANOVA tensor completion (`OR_ANOVA.tex` §3)**: whenever
`anovaObsIdx n s ⊆ O` and `O ≠ Finset.univ` (`q = finrank ker Λ > 0`), for any `ε > 0` and
linear target `Γ`:
1. `Γ ∘ Δ^{cheb}` is locally and globally optimal (`chebMap`);
2. `Δ^{cheb}(y)` coincides with the `\eqref{FlaGram}` real Hartley / canonical tensor formula;
3. the squared minimal local worst-case error satisfies `\eqref{CheRadEigMax}` via `chebRadOp`. -/
theorem tensorCompletion_exact_optimal_and_chebRadEigMax {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) {O : Finset (TensorIdx n)}
    (hO : anovaObsIdx n s ⊆ O) (hOne : O ≠ Finset.univ)
    (Γ : TensorSpace ℝ n →L[ℝ] G) {ε : ℝ} (hε : 0 < ε) :
    let V := tensorAnovaSpace ℝ n s
    let T : TensorSpace ℝ n →L[ℝ] TensorSpace ℝ n := ε⁻¹ • Vᗮ.starProjection
    let Λ := tensorObsMap ℝ n O
    let hsurj : Function.Surjective Λ :=
      surjective_of_comp_adjoint_eq_id Λ (tensorObsMap_comp_adjoint ℝ n O)
    let hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥ := by
      have hker0 := ker_starProjection_orthogonal_inter_ker_eq_bot V Λ
        (tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot ℝ n s hO)
      have hT : LinearMap.ker T.toLinearMap = LinearMap.ker Vᗮ.starProjection.toLinearMap := by
        ext x
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        dsimp only [T]
        rw [smul_apply, smul_eq_zero, or_iff_right (inv_pos.mpr hε).ne']
      rwa [hT]
    let Δcheb := chebMap T Λ hsurj hker
    let q := Module.finrank ℝ (LinearMap.ker Λ.toLinearMap)
    IsOptimalRecovery Γ Λ (hyperellipsoid T) (Γ.comp Δcheb) ∧
      (∀ (y : EuclideanSpace ℝ O) (g : G), y ∈ Λ '' hyperellipsoid T →
        exactLWCE T Λ Γ y (Γ (Δcheb y)) ≤ exactLWCE T Λ Γ y g) ∧
      (∀ y : EuclideanSpace ℝ O,
        let u := realTensorObsVec n O
        let v : anovaObsIdx n s → TensorSpace ℝ n := fun k ↦ realHartleyVec n k.1
        let C := obsCrossGramian u v
        let b := (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y.ofLp)
        let a := y.ofLp - C *ᵥ b
        Δcheb y = ∑ i : O, a i • u i + ∑ k : anovaObsIdx n s, b k • v k) ∧
      (∃ hq : 0 < q, ∀ y : EuclideanSpace ℝ O, ‖T (Δcheb y)‖ ≤ 1 →
        (exactLWCE T Λ Γ y (Γ (Δcheb y))) ^ 2 =
          (chebRadOp_isSymmetric T Λ Γ hker).eigenvalues (rfl : Module.finrank ℝ _ = q)
            ⟨0, hq⟩ * (1 - ‖T (Δcheb y)‖ ^ 2)) := by
  intro V T Λ hsurj hker Δcheb q
  have hopt := isOptimalRecovery_comp_chebMap T Λ Γ hsurj hker
  have hfla : ∀ y : EuclideanSpace ℝ O,
      let u := realTensorObsVec n O
      let v : anovaObsIdx n s → TensorSpace ℝ n := fun k ↦ realHartleyVec n k.1
      let C := obsCrossGramian u v
      let b := (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ y.ofLp)
      let a := y.ofLp - C *ᵥ b
      Δcheb y = ∑ i : O, a i • u i + ∑ k : anovaObsIdx n s, b k • v k := fun y ↦ by
    intro u v C b a
    have hmin_V := (isMinNormInterp_tensorAnova_flaGram n s hO y).2.2
    have hmin_T :
        IsMinNormInterp T Λ y (∑ i : O, a i • u i + ∑ k : anovaObsIdx n s, b k • v k) := by
      rw [isMinNormInterp_iff_ker_inner_zero]
      have h0 := (isMinNormInterp_iff_ker_inner_zero _ _ _ _).mp hmin_V
      refine ⟨h0.1, fun h hh ↦ ?_⟩
      dsimp only [T]
      simp only [smul_apply, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      rw [h0.2 h hh, mul_zero, mul_zero]
    exact (eq_chebMap_of_isMinNormInterp hsurj hker hmin_T).symm
  have hq : 0 < q := by
    have hW_ne := ker_tensorObsMap_ne_bot_of_ne_univ ℝ n hOne
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW_ne)
  refine ⟨hopt.1, fun y g hy ↦ hopt.2.2.2.1 y hy g, hfla, hq, fun y hy ↦ ?_⟩
  exact exactLWCE_sq_chebCenter_eq_maxEigenvalue hq T Λ Γ hker rfl
    (chebMap_isMinNormInterp T Λ hsurj hker y) hy

/-- **End-to-end inaccurate global ANOVA tensor completion (`OR_ANOVA.tex` §4.2, Theorem 1)**:
when `anovaObsIdx n s ⊆ O` and `O ≠ Finset.univ`, for every `ε, η > 0` and every `σ ∈ (0, 1)`:
1. `Δ^σ` is globally optimal for full recovery (`Γ = Id`);
2. for any unobserved entry set `U_set` disjoint from `O` (`U_set ⊆ Oᶜ`),
   `Γ = tensorObsMap ℝ n U_set` satisfies `range(Γ*) ⊆ ker Λ`, `Γ ∘ Δ^σ` is globally optimal,
   and `(Δ^σ y)|_{U_set}` is independent of `σ`. -/
theorem tensorCompletion_inaccurate_global_thmNov1
    (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) {O U_set : Finset (TensorIdx n)}
    (hO : anovaObsIdx n s ⊆ O) (hOne : O ≠ Finset.univ) (hdisj : Disjoint U_set O)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let V := tensorAnovaSpace ℝ n s
    let Λ := tensorObsMap ℝ n O
    let Γ_unobs := tensorObsMap ℝ n U_set
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ O)
    let hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖ :=
      exists_coercive_tensorAnova_tensorObsMap n s hO
    let hcoercT := coercive_smul_of_coercive _ _ Λ hε hη hcoerc
    (∀ (σ : ℝ) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1),
      IsOptimalRecovery (compoundTargetMap (EuclideanSpace ℝ O) (ContinuousLinearMap.id ℝ _))
        (compoundInfoMap Λ) (compoundModelSet T U) (regMap T U Λ hcoercT hσ)) ∧
    LinearMap.range Γ_unobs.adjoint.toLinearMap ≤ LinearMap.ker Λ.toLinearMap ∧
    (∀ (σ : ℝ) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1),
      IsOptimalRecovery (compoundTargetMap (EuclideanSpace ℝ O) Γ_unobs)
        (compoundInfoMap Λ) (compoundModelSet T U) (Γ_unobs.comp (regMap T U Λ hcoercT hσ))) ∧
    (∀ (σ₁ σ₂ : ℝ) (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1)
        (y : EuclideanSpace ℝ O),
      Γ_unobs (regMap T U Λ hcoercT hσ₁ y) = Γ_unobs (regMap T U Λ hcoercT hσ₂ y)) := by
  intro V Λ Γ_unobs T U hcoerc hcoercT
  have hΛ := tensorObsMap_comp_adjoint ℝ n O
  have hV := tensorAnovaSpace_ne_bot ℝ n s
  have hW := ker_tensorObsMap_ne_bot_of_ne_univ ℝ n hOne
  have hVW := tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot ℝ n s hO
  have hcomp_zero : Γ_unobs.comp Λ.adjoint = 0 := by
    ext y i
    rw [ContinuousLinearMap.comp_apply, zero_apply,
      PiLp.zero_apply, tensorObsMap_apply, tensorObsMap_adjoint_apply]
    have hi : i.1 ∉ O := Finset.disjoint_left.mp hdisj i.2
    simp [hi]
  have hrange : LinearMap.range Γ_unobs.adjoint.toLinearMap ≤ LinearMap.ker Λ.toLinearMap :=
    (comp_adjoint_eq_zero_iff_range_adjoint_le_ker Λ Γ_unobs).mp hcomp_zero
  refine ⟨fun σ hσ ↦ (thmNov1_id V hV Λ hΛ hW hcoerc hε hη hσ).1, hrange,
    fun σ hσ ↦ (thmNov1_range_adjoint_le_ker V Λ hΛ Γ_unobs hrange hcoerc hε hη hσ).1,
    fun σ₁ σ₂ hσ₁ hσ₂ y ↦ ?_⟩
  exact thmNov1_unobserved_regMap_indep_of_sigma V Λ hΛ Γ_unobs hcomp_zero hcoerc hε hη hσ₁ hσ₂
    (trajectoryU_mem_orthogonal V Λ hΛ hVW y) (trajectoryU_mem_range_adjoint V Λ hΛ hVW y)
    (trajectoryV_mem V Λ hΛ hVW y) (apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y)

/-- **End-to-end inaccurate local ANOVA tensor completion (`OR_ANOVA.tex` §§4.2–4.3)**: when
`anovaObsIdx n s ⊆ O` and `O ≠ Finset.univ`, for any `ε, η > 0`:
1. `V_s` and `ker Λ` satisfy every condition of Theorem 2 (`c < 1`, `V_s ≠ ⊥`, `ker Λ ≠ ⊥`,
   `V_s ⊓ ker Λ = ⊥`, `Λ ∘L Λ* = Id`);
2. for every feasible observation `δ(y) ≤ ε + η`, there exists a unique `τs` solving
   `\eqref{Sextic}`, `fs = τs • u₀ + v₀ = regMap ... (σ(τs)) y` is the unique Chebyshev center
   achieving `\eqref{MinLWCE=fla}`, and satisfies the CG normal equation `A_{τs} fs = τs Λ^* y`;
3. `inaccurateLocalCenter` is globally optimal;
4. at `y = 0`, the sextic formula recovers the exact minimal global worst-case error. -/
theorem tensorCompletion_inaccurate_local_thmNov2_and_zero
    (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) {O : Finset (TensorIdx n)}
    (hO : anovaObsIdx n s ⊆ O) (hOne : O ≠ Finset.univ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let V := tensorAnovaSpace ℝ n s
    let Λ := tensorObsMap ℝ n O
    let W := LinearMap.ker Λ.toLinearMap
    let hV := tensorAnovaSpace_ne_bot ℝ n s
    let hΛ := tensorObsMap_comp_adjoint ℝ n O
    let hVW := tensorAnovaSpace_inf_ker_tensorObsMap_eq_bot ℝ n s hO
    let hW := ker_tensorObsMap_ne_bot_of_ne_univ ℝ n hOne
    let hnot := tensorAnovaSpace_not_isOrtho_ker_tensorObsMap ℝ n s hOne
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ O)
    twoProjConst V W < 1 ∧
      (∀ (y : EuclideanSpace ℝ O), inaccurateDelta V Λ y ≤ ε + η →
        ∃ τs : ℝ,
          (∀ τ : ℝ, τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ∧
            sexticVal (twoProjConst V W) ε η (inaccurateDelta V Λ y) τ = 0 ↔ τ = τs) ∧
          let fs := τs • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y
          IsChebyshevCenter (targetValueSet
              (compoundTargetMap (EuclideanSpace ℝ O) (ContinuousLinearMap.id ℝ _))
              (compoundInfoMap Λ) (compoundModelSet T U) y) fs ∧
          twoProjOp V W τs fs = τs • Λ.adjoint y ∧
          (inaccurateLWCE T U Λ (ContinuousLinearMap.id ℝ _) y fs) ^ 2 =
            foucartDualObj V W ε η (inaccurateDelta V Λ y) τs) ∧
      IsOptimalRecovery (compoundTargetMap (EuclideanSpace ℝ O) (ContinuousLinearMap.id ℝ _))
        (compoundInfoMap Λ) (compoundModelSet T U)
        (inaccurateLocalCenter V hV Λ hΛ hVW hW hnot hε hη) ∧
      (∃ τs : ℝ,
        (∀ τ : ℝ, τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ∧
          sexticVal (twoProjConst V W) ε η 0 τ = 0 ↔ τ = τs) ∧
        (realIntrinsicRecoveryError (compoundTargetMap (EuclideanSpace ℝ O)
            (ContinuousLinearMap.id ℝ _))
          (compoundInfoMap Λ) (compoundModelSet T U)) ^ 2 = foucartDualObj V W ε η 0 τs) := by
  intro V Λ W hV hΛ hVW hW hnot T U
  have hc : twoProjConst V W < 1 := (twoProjConst_lt_one_iff hVW hV).mpr hnot
  refine ⟨hc, fun y hδ ↦ ?_, (isOptimalRecovery_localCenter_id V hV Λ hΛ hVW hW hnot hε hη).1, ?_⟩
  · obtain ⟨τs, hτs_iff, _, _, _, _, hcheb, _, _, hlwce, _⟩ :=
      thmNov2_sextic V hV Λ hΛ hVW hW hnot hε hη hδ
    have hnorm := twoProjOp_trajectory_eq_adjoint V Λ hΛ hVW τs y
    exact ⟨τs, hτs_iff, hcheb, hnorm, hlwce⟩
  · obtain ⟨τs, hτs_iff, _, hrad_sq⟩ := thmNov2_sextic_at_zero V hV Λ hΛ hVW hW hnot hε hη
    exact ⟨τs, hτs_iff, hrad_sq⟩

/-- **End-to-end Section 4.3 randomized power-method PAC guarantee (`\label{PropPower}`,
`OR_ANOVA.tex` L1931–2051)** on the tensor-completion shifted projector matrix
`B = 2 I - P_{V_s⊥} - Λ^* Λ`:
1. `B` is positive semidefinite and `twoProjConst V_s (ker Λ) = (2 - λ_max(B)) * λ_max(B)`;
2. with independent standard Gaussian initial tensors `g^{(1)}, ..., g^{(k)}` and
   `k ≥ 25 ln(2 / θ)`, `t ≥ ln(9 N) / ln(1 + ι)` (`N = ∏ j, n j`), the estimator
   `powerMethodEstimator B k t` satisfies `λ_max(B) ≤ estimator ≤ (1 + ι) λ_max(B)` with
   probability at least `1 - θ`. -/
theorem tensorCompletion_powerMethod_pac (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ)
    (O : Finset (TensorIdx n)) :
    let b := EuclideanSpace.basisFun (TensorIdx n) ℝ
    let V := tensorAnovaSpace ℝ n s
    let Λ := tensorObsMap ℝ n O
    let W := LinearMap.ker Λ.toLinearMap
    let P_proj : Matrix (TensorIdx n) (TensorIdx n) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis (Vᗮ.starProjection : _ →ₗ[ℝ] _)
    let Q_proj : Matrix (TensorIdx n) (TensorIdx n) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis (Wᗮ.starProjection : _ →ₗ[ℝ] _)
    let B : Matrix (TensorIdx n) (TensorIdx n) ℝ := twoSubSum P_proj Q_proj
    ∃ hB : B.PosSemidef,
      twoProjConst V W =
        (2 - hB.isHermitian.maxEigenvalue) * hB.isHermitian.maxEigenvalue ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (k t : ℕ) (g : Fin k → Ω → TensorSpace ℝ n),
        ProbabilityTheory.iIndepFun g P →
        (∀ j, ProbabilityTheory.HasLaw (g j)
          (ProbabilityTheory.stdGaussian (TensorSpace ℝ n)) P) →
        ∀ (ι_err θ : ℝ), 0 < ι_err → 0 < θ →
          25 * Real.log (2 / θ) ≤ (k : ℝ) →
          Real.log (9 * ((∏ j : Fin d, n j : ℕ) : ℝ)) / Real.log (1 + ι_err) ≤ (t : ℝ) →
          1 - θ ≤ P.real
            {ω | hB.isHermitian.maxEigenvalue ≤ powerMethodEstimator B k t (fun j ↦ g j ω) ∧
              powerMethodEstimator B k t (fun j ↦ g j ω) ≤
                (1 + ι_err) * hB.isHermitian.maxEigenvalue} := by
  intro b V Λ W P_proj Q_proj B
  have : Nonempty (TensorIdx n) := ⟨(0 : TensorIdx n)⟩
  have hP : P_proj.IsHermitian := by
    dsimp only [P_proj]
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, b.repr_apply_apply,
      ← Vᗮ.starProjection_isSymmetric (b i) (b j), real_inner_comm]
  have hQ : Q_proj.IsHermitian := by
    dsimp only [Q_proj]
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, b.repr_apply_apply,
      ← Wᗮ.starProjection_isSymmetric (b i) (b j), real_inner_comm]
  have hP2 : P_proj * P_proj = P_proj := by
    dsimp only [P_proj]
    rw [← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis]
    congr 1
    exact LinearMap.ext fun x ↦ DFunLike.congr_fun Vᗮ.isIdempotentElem_starProjection.eq x
  have hQ2 : Q_proj * Q_proj = Q_proj := by
    dsimp only [Q_proj]
    rw [← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis]
    congr 1
    exact LinearMap.ext fun x ↦ DFunLike.congr_fun Wᗮ.isIdempotentElem_starProjection.eq x
  have hPQ_lin : ∀ x : TensorSpace ℝ n,
      (P_proj + Q_proj).toEuclideanLin x = (Vᗮ.starProjection + Wᗮ.starProjection) x := fun x ↦ by
    dsimp only [P_proj, Q_proj]
    have h1 : ∀ (L : TensorSpace ℝ n →ₗ[ℝ] TensorSpace ℝ n),
        (LinearMap.toMatrix b.toBasis b.toBasis L).toEuclideanLin x = L x := fun L ↦ by
      let M := LinearMap.toMatrix b.toBasis b.toBasis L
      have hrepr : ∀ v : TensorSpace ℝ n, ⇑(b.toBasis.repr v) = v.ofLp := fun v ↦
        funext fun i ↦ by rw [b.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      have hM_mul : M *ᵥ x.ofLp = (L x).ofLp := by
        simpa [M, hrepr] using LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis L x
      ext i
      rw [Matrix.toLpLin_apply, PiLp.toLp_apply, hM_mul]
    rw [LinearEquiv.map_add Matrix.toEuclideanLin _ _, LinearMap.add_apply, h1, h1]
    rfl
  have hsum_eq : (hP.add hQ).minEigenvalue = twoProjSumMinEig V W := by
    rw [twoProjSumMinEig_def]
    have hne : {r : ℝ | ∃ x : TensorSpace ℝ n, ‖x‖ = 1 ∧
        r = ⟪x, (Vᗮ.starProjection + Wᗮ.starProjection) x⟫_ℝ}.Nonempty :=
      ⟨_, b 0, b.orthonormal.1 0, rfl⟩
    refine le_antisymm (le_csInf hne ?_) (csInf_le ⟨(hP.add hQ).minEigenvalue, ?_⟩ ?_)
    · rintro r ⟨x, hx, rfl⟩
      have hle := (hP.add hQ).minEigenvalue_mul_norm_sq_le_re_inner x
      simp only [hx, one_pow, mul_one, RCLike.re_to_real] at hle
      exact hle.trans_eq (congrArg (⟪x, ·⟫_ℝ) (hPQ_lin x))
    · rintro r ⟨x, hx, rfl⟩
      have hle := (hP.add hQ).minEigenvalue_mul_norm_sq_le_re_inner x
      simp only [hx, one_pow, mul_one, RCLike.re_to_real] at hle
      exact hle.trans_eq (congrArg (⟪x, ·⟫_ℝ) (hPQ_lin x))
    · obtain ⟨i0, hi0⟩ := (hP.add hQ).isLeast_range_eigenvalues_minEigenvalue.1
      refine ⟨(hP.add hQ).eigenvectorBasis i0, (hP.add hQ).eigenvectorBasis.norm_eq_one i0, ?_⟩
      rw [← hPQ_lin, (hP.add hQ).toEuclideanLin_eigenvectorBasis i0, inner_smul_right,
        real_inner_self_eq_norm_sq, (hP.add hQ).eigenvectorBasis.norm_eq_one i0, one_pow,
        mul_one, hi0]
      simp
  have hB : B.PosSemidef := posSemidef_twoSubSum_of_proj hP hP2 hQ hQ2
  have hc_eq : twoProjConst V W =
      (2 - hB.isHermitian.maxEigenvalue) * hB.isHermitian.maxEigenvalue := by
    rw [twoProjConst_def, ← hsum_eq, eigMin_mul_two_sub_eigMin_eq hP hQ]
  refine ⟨hB, hc_eq, fun {Ω} _ P _ k t g hindep hgauss ι_err θ hι hθ hk ht ↦ ?_⟩
  have hcard : Fintype.card (TensorIdx n) = ∏ j : Fin d, n j := card_tensorIdx n
  rw [← hcard] at ht
  exact prop_power_method_pac P B hB k t g hindep hgauss ι_err θ hι hθ hk ht

end TensorCompletionInstantiation

end Papers.arxiv_2609_38749

end

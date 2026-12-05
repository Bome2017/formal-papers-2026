module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishakh Bhattacharya, Arijit Chakrabarty,
   Rajat Subhra Hazra, "The Generalized Friendship Paradox for Eigenvectors", arXiv:2607.19549,
   https://arxiv.org/abs/2607.19549. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19549/README.md.
-/

public import Papers.arxiv_2607_19549.SpectralConvergence

/-!
# Eigenvector Convergence, Main Weak-Convergence Theorem, and EFP Significance

This module formalizes the principal eigenvector convergence and main distributional limit
theorems of *The Generalized Friendship Paradox for Eigenvectors* (`arXiv:2607.19549v1`,
Sections 2–3) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma 3.5**:
   $L^2[0, 1]$ convergence in probability of the normalized principal eigenvector step function
   `stepEigFn n G` to `φ` in both Models A and B via the rank-1 Davis–Kahan inequality.
2. **Theorem 2.1 and Equations (3.5)–(3.7)**:
   $L^1[0, 1]$ convergence of the step eigen-friendship bias,
   convergence for Lipschitz test functions, and weak convergence in
   probability `levyProkhorovDist (efpEmpiricalMeasure ...) (limitBiasMeasure ...) → 0`.
3. **Remarks after Theorem 2.1 (`EFP_Arxiv1.tex:897-924`)**:
   continuity of eigenfunctions and compact support of `limitBiasFn` for continuous graphons, and
   the EFP significance lower bound `(limitBiasMeasure ...).real (Set.Ici 0) ≥ 1 - (∫∫ W) / ρ`
   (Remark 3.2 `\label{EFP siginicance}`, Eq. (3.24) `\label{EFPSignificance1}`).

## Source correspondence

- `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`), Sections 2–3:
  - Lemma 3.5: `stepEigFn`, `part2_modelA`, `part2_modelB`.
  - Theorem 2.1 and Eqs. (3.5)–(3.7): `efpStepL1_tendsto_zero_modelA`,
    `efpStepL1_tendsto_zero_modelB`,
    `efpBoundedLipschitz_tendsto_modelA`, `efpBoundedLipschitz_tendsto_modelB`,
    `efpEmpiricalMeasure_weak_tendsto_modelA`, `efpEmpiricalMeasure_weak_tendsto_modelB`.
  - Remarks after Theorem 2.1 (`\label{EFP siginicance}`, Eq. (3.24) `\label{EFPSignificance1}`):
    `continuous_of_graphonOp_eigen`, `efpSignificance_bound`,
    `efpSignificance_of_integral_lt_half_rho`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology unitInterval

namespace Papers.arxiv_2607_19549

private lemma tendsto_zero_of_le_add₂ {p p₁ p₂ : ℕ → ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (ht₁ : Tendsto p₁ atTop (𝓝 0)) (ht₂ : Tendsto p₂ atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, p n ≤ p₁ n + p₂ n) :
    Tendsto p atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using ht₁.add ht₂) (Eventually.of_forall hp0) hle

private lemma tendsto_zero_of_le_add₃ {p p₁ p₂ p₃ : ℕ → ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (ht₁ : Tendsto p₁ atTop (𝓝 0)) (ht₂ : Tendsto p₂ atTop (𝓝 0))
    (ht₃ : Tendsto p₃ atTop (𝓝 0)) (hle : ∀ᶠ n in atTop, p n ≤ p₁ n + p₂ n + p₃ n) :
    Tendsto p atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (ht₁.add ht₂).add ht₃) (Eventually.of_forall hp0) hle

private lemma measureReal_union₃_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E₁ E₂ E₃ : Set α) :
    μ.real (E₁ ∪ E₂ ∪ E₃) ≤ μ.real E₁ + μ.real E₂ + μ.real E₃ :=
  (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)

/-! ### 1. Lemma 3.5: $L^2$ Eigenvector Convergence via Davis–Kahan -/

section Lemma35Part2

/-- Piecewise-constant step function `r_n(x) = principalEigenvector G (gridIdx n x)` on `I`. -/
@[expose] def stepEigFn (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : I) : ℝ :=
  principalEigenvector G (gridIdx n x)

theorem stepEigFn_def (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : I) :
    stepEigFn n G x = principalEigenvector G (gridIdx n x) :=
  rfl

@[simp]
theorem stepEigFn_apply (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : I) : stepEigFn n G x = principalEigenvector G (gridIdx n x) :=
  rfl

private lemma kernelOp_matrixKernel_sub_eq {n : ℕ} [NeZero n]
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) :
    kernelOp (matrixKernel n M₁ h₁) - kernelOp (matrixKernel n M₂ h₂) =
      kernelOp (matrixKernel n (M₁ - M₂) (h₁.sub h₂)) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (kernelOp (matrixKernel n M₁ h₁) u)
    (kernelOp (matrixKernel n M₂ h₂) u),
    coeFn_kernelOp (matrixKernel n M₁ h₁) u,
    coeFn_kernelOp (matrixKernel n M₂ h₂) u,
    coeFn_kernelOp (matrixKernel n (M₁ - M₂) (h₁.sub h₂)) u] with x hsub hker1 hker2 hker12
  rw [sub_apply, hsub, Pi.sub_apply, hker1, hker2, hker12]
  have hint1 : Integrable (fun y : I ↦ matrixKernel n M₁ h₁ x y * u y) volume := by
    obtain ⟨B, hB⟩ := (matrixKernel n M₁ h₁).exists_bound
    exact ((Lp.memLp u).integrable one_le_two).bdd_mul
      (((matrixKernel n M₁ h₁).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (c := B) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hB x y)
  have hint2 : Integrable (fun y : I ↦ matrixKernel n M₂ h₂ x y * u y) volume := by
    obtain ⟨B, hB⟩ := (matrixKernel n M₂ h₂).exists_bound
    exact ((Lp.memLp u).integrable one_le_two).bdd_mul
      (((matrixKernel n M₂ h₂).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (c := B) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hB x y)
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [matrixKernel_apply, Matrix.sub_apply]
  ring

private lemma kernelOp_matrixKernel_smul_eq {n : ℕ} [NeZero n]
    (c : ℝ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    c • kernelOp (matrixKernel n M hM) =
      kernelOp (matrixKernel n (c • M) (hM.smul c)) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c (kernelOp (matrixKernel n M hM) u),
    coeFn_kernelOp (matrixKernel n M hM) u,
    coeFn_kernelOp (matrixKernel n (c • M) (hM.smul c)) u] with x hsmul hker1 hker2
  rw [smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hker1, hker2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [matrixKernel_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma integral_stepEigFn_sub_phi_sq_le
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {T_hat : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)}
    {lamHat : ℝ} (hT_hat_symm : T_hat.IsSymmetric)
    (hu_eig : T_hat (stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G))) =
      lamHat • stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G)))
    (hhalf : |lamHat - ρ| ≤ γ / 2) :
    (∫ x : I, |stepEigFn n G x - φ x| ^ 2) ≤
      (2 * Real.sqrt 2 / γ * ‖T_hat - graphonOp W‖) ^ 2 := by
  rw [isGraphonSpectralSpec_def] at hspec
  rcases hspec with ⟨_, _, hφ_mem, _, hγ, hsimple, hgap, hφ_pos, hφ_norm, hφ_eig⟩
  let φLp : Lp ℝ 2 (volume : Measure I) := hφ_mem.toLp φ
  let u : Lp ℝ 2 (volume : Measure I) :=
    stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G))
  have hu_ae : u =ᵐ[volume] stepEigFn n G := coeFn_stepEmbed_inv_sqrt_smul n _
  have hu_norm : ‖u‖ = 1 :=
    stepEmbed_normalized_norm
      (by simpa only [Fintype.card_fin] using principalEigenvector_l2_norm G)
  have hφLp_norm : ‖φLp‖ = 1 := by
    have hsq : ‖φLp‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x : I ↦ inner ℝ (φLp x) (φLp x)) =ᵐ[volume] fun x : I ↦ (φ x) ^ 2 := by
        filter_upwards [hφ_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [integral_congr_ae hae, hφ_norm]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg φLp])
  have huφ_nn : 0 ≤ inner ℝ u φLp := by
    rw [L2.inner_def]
    have hae : (fun x : I ↦ inner ℝ (u x) (φLp x)) =ᵐ[volume]
        fun x : I ↦ stepEigFn n G x * φ x := by
      filter_upwards [hu_ae, hφ_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    exact integral_nonneg fun x ↦ mul_nonneg (principalEigenvector_nonneg G _) (hφ_pos x).le
  have hT_comp : IsCompactOperator (graphonOp W) :=
    isCompactOperator_kernelOp_of_continuous (M := W.toSymmKernel) hW
  have hdk := davis_kahan_rank_one_half_gap hT_comp (isSymmetric_graphonOp W) hT_hat_symm
    hγ hφLp_norm hφ_eig hsimple hgap hu_norm hu_eig huφ_nn hhalf
  have hint_eq : (∫ x : I, |stepEigFn n G x - φ x| ^ 2) = ‖u - φLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u φLp, hu_ae, hφ_mem.coeFn_toLp] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial, sq_abs, sq]
  rw [hint_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hdk 2

private lemma part2_lt_of_good_events
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ η : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    (hη : 0 < η) {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {T_hat : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I)}
    {lamHat : ℝ} (hT_hat_symm : T_hat.IsSymmetric)
    (hu_eig : T_hat (stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G))) =
      lamHat • stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G)))
    (hhalf : |lamHat - ρ| ≤ γ / 2)
    (hop_lt : ‖T_hat - graphonOp W‖ < 3 * (Real.sqrt η / (3 * (2 * Real.sqrt 2 / γ)))) :
    (∫ x : I, |stepEigFn n G x - φ x| ^ 2) < η := by
  have hγ : 0 < γ := ((isGraphonSpectralSpec_def W k_min ρ γ φ).mp hspec).2.2.choose_spec.2.1
  let c : ℝ := 2 * Real.sqrt 2 / γ
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := Real.sqrt η / (3 * c)
  have hdk := integral_stepEigFn_sub_phi_sq_le hW hspec G hT_hat_symm hu_eig hhalf
  have hprod_lt : c * ‖T_hat - graphonOp W‖ < Real.sqrt η := by
    calc c * ‖T_hat - graphonOp W‖ < c * (3 * δ) := mul_lt_mul_of_pos_left hop_lt hc_pos
      _ = Real.sqrt η := by dsimp only [δ]; field_simp [hc_pos.ne']
  have hsq_lt : (c * ‖T_hat - graphonOp W‖) ^ 2 < η := by
    calc (c * ‖T_hat - graphonOp W‖) ^ 2 < (Real.sqrt η) ^ 2 :=
          pow_lt_pow_left₀ hprod_lt (by positivity) (by norm_num)
      _ = η := Real.sq_sqrt hη.le
  exact hdk.trans_lt hsq_lt

private lemma kernelOp_adjMatrix_stepEmbed_eig (n : ℕ) [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ)))
      (stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G))) =
      (G.adjSpectralRadius / (n : ℝ)) •
        stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G)) := by
  have hsqrt_ne : Real.sqrt n ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  let z : Fin n → ℝ := (Real.sqrt n)⁻¹ • principalEigenvector G
  have hz_ne : z ≠ 0 := by
    intro h0
    have hnorm := principalEigenvector_l2_norm G
    have hr0 : principalEigenvector G = 0 := by
      ext i
      have hi := congrFun h0 i
      simp only [z, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero] at hi
      exact hi.resolve_left hsqrt_ne
    rw [hr0] at hnorm; simp at hnorm
  have hz_eig : G.adjMatrix ℝ *ᵥ z = G.adjSpectralRadius • z := by
    dsimp only [z]
    rw [Matrix.mulVec_smul, principalEigenvector_mulVec G, smul_comm]
  exact (kernelOp_matrixKernel_stepEmbed_of_mulVec_eq_smul
    (G.isSymm_adjMatrix (α := ℝ)) hz_ne hz_eig).1

private lemma norm_adjKernelOp_sub_gridKernelOp_lt {W : Graphon I (volume : Measure I)}
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {δ : ℝ}
    (h1 : ‖G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)‖ / (n : ℝ) < δ)
    (h1n : (n : ℝ)⁻¹ < δ) :
    ‖kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
      kernelOp (matrixKernel n (gridSampleMatrix W n) (isSymm_gridSampleMatrix W n))‖ < δ + δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [kernelOp_matrixKernel_sub_eq]
  refine (norm_kernelOp_matrixKernel_le _).trans_lt ?_
  generalize ha : ‖G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)‖ = a at h1 ⊢
  have hmat_tri : ‖G.adjMatrix ℝ - gridSampleMatrix W n‖ ≤ a + 1 := by
    calc ‖G.adjMatrix ℝ - gridSampleMatrix W n‖
        = ‖(G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)) +
            (meanAdjMatrix (modelAProb W n) - gridSampleMatrix W n)‖ := by rw [sub_add_sub_cancel]
      _ ≤ a + ‖meanAdjMatrix (modelAProb W n) - gridSampleMatrix W n‖ := by
          rw [← ha]
          exact norm_add_le (G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n))
            (meanAdjMatrix (modelAProb W n) - gridSampleMatrix W n)
      _ ≤ a + 1 := add_le_add_right (norm_meanAdjMatrix_sub_gridSampleMatrix_le W n) a
  calc ‖G.adjMatrix ℝ - gridSampleMatrix W n‖ / (n : ℝ)
      ≤ (a + 1) / (n : ℝ) := div_le_div_of_nonneg_right hmat_tri hn_pos.le
    _ = a / (n : ℝ) + (n : ℝ)⁻¹ := by rw [add_div, one_div]
    _ < δ + δ := add_lt_add h1 h1n

private lemma norm_invSmul_adjKernelOp_sub_orderStatKernelOp_lt
    {W : Graphon I (volume : Measure I)} {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ε : I} (hε_pos : 0 < (ε : ℝ))
    (x : Fin n → I) {δ : ℝ}
    (h1 : ‖G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n ε x)‖ /
      ((n : ℝ) * (ε : ℝ)) < δ)
    (h1n : (n : ℝ)⁻¹ < δ) :
    ‖((ε : ℝ))⁻¹ • kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
      kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
        (isSymm_orderStatSampleMatrix W n x))‖ < δ + δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [kernelOp_matrixKernel_smul_eq, kernelOp_matrixKernel_sub_eq]
  refine (norm_kernelOp_matrixKernel_le _).trans_lt ?_
  have hmat_eq : ((ε : ℝ))⁻¹ • G.adjMatrix ℝ - orderStatSampleMatrix W n x =
      ((ε : ℝ))⁻¹ • (G.adjMatrix ℝ - (ε : ℝ) • orderStatSampleMatrix W n x) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
  rw [hmat_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos)]
  generalize ha : ‖G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n ε x)‖ = a at h1 ⊢
  have hmat_tri : ‖G.adjMatrix ℝ - (ε : ℝ) • orderStatSampleMatrix W n x‖ ≤ a + (ε : ℝ) := by
    calc ‖G.adjMatrix ℝ - (ε : ℝ) • orderStatSampleMatrix W n x‖
        = ‖(G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n ε x)) +
            (meanAdjMatrix (modelBProb W n ε x) - (ε : ℝ) • orderStatSampleMatrix W n x)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ a + ‖meanAdjMatrix (modelBProb W n ε x) - (ε : ℝ) • orderStatSampleMatrix W n x‖ := by
          rw [← ha]
          exact norm_add_le (G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n ε x))
            (meanAdjMatrix (modelBProb W n ε x) - (ε : ℝ) • orderStatSampleMatrix W n x)
      _ ≤ a + (ε : ℝ) :=
          add_le_add_right (norm_meanAdjMatrix_sub_smul_orderStatSampleMatrix_le W n ε x) a
  calc ((ε : ℝ))⁻¹ * ‖G.adjMatrix ℝ - (ε : ℝ) • orderStatSampleMatrix W n x‖ / (n : ℝ)
      ≤ ((ε : ℝ))⁻¹ * (a + (ε : ℝ)) / (n : ℝ) := by gcongr
    _ = a / ((n : ℝ) * (ε : ℝ)) + (n : ℝ)⁻¹ := by
        field_simp [hn_pos.ne', hε_pos.ne']
    _ < δ + δ := add_lt_add h1 h1n

/-- **Lemma 3.5, Model A**:
$\int_0^1 |r_n(x) - \phi(x)|^2 \, dx \to 0$ in probability as $n \to \infty$. -/
theorem part2_modelA
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ ∫ x : I, |stepEigFn n G x - φ x| ^ 2})
      atTop (𝓝 0) := by
  classical
  have hspec' := (isGraphonSpectralSpec_def W k_min ρ γ φ).mp hspec
  have hγ : 0 < γ := hspec'.2.2.choose_spec.2.1
  have htop : topEigVal (graphonOp W) = ρ := hspec'.2.2.choose_spec.1
  let c : ℝ := 2 * Real.sqrt 2 / γ
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := Real.sqrt η / (3 * c)
  have hδ_pos : 0 < δ := by positivity
  have heig := largestEigenvalueConvergence_modelA hW (half_pos hγ)
  rw [htop] at heig
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (norm_gridKernelOp_sub_graphonOp_tendsto hW) δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
  refine tendsto_zero_of_le_add₂
    (fun n ↦ by split_ifs <;> positivity)
    (concentrationAroundMean_modelA (W := W) hδ_pos) heig ?_
  filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1n : (n : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hn_pos hδ_pos]
    simpa only [one_div] using
      hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn_ge)))
  have hker_n : ‖kernelOp (matrixKernel n (gridSampleMatrix W n) (isSymm_gridSampleMatrix W n)) -
      graphonOp W‖ < δ := by
    simpa [hn, Real.dist_eq] using
      hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn_ge))
  let μ := modelACanonicalMeasure W n
  let E1 : Set (SimpleGraph (Fin n)) :=
    {G | δ ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)‖ / (n : ℝ)}
  let E2 : Set (SimpleGraph (Fin n)) :=
    {G | γ / 2 ≤ |G.adjSpectralRadius / (n : ℝ) - ρ|}
  refine (measureReal_mono fun G hG ↦ ?_).trans (measureReal_union_le E1 E2)
  simp only [Set.mem_ofPred_eq, Set.mem_union, E1, E2] at hG ⊢
  by_cases h1 : δ ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelAProb W n)‖ / (n : ℝ)
  · exact Or.inl h1
  · by_cases h2 : γ / 2 ≤ |G.adjSpectralRadius / (n : ℝ) - ρ|
    · exact Or.inr h2
    · exfalso; push Not at h1 h2
      have h1_op := norm_adjKernelOp_sub_gridKernelOp_lt G h1 h1n
      have htot_op :
          ‖kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
            graphonOp W‖ < 3 * δ := by
        have htri :
            ‖kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
              graphonOp W‖ ≤
            ‖kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
              kernelOp (matrixKernel n (gridSampleMatrix W n) (isSymm_gridSampleMatrix W n))‖ +
            ‖kernelOp (matrixKernel n (gridSampleMatrix W n) (isSymm_gridSampleMatrix W n)) -
              graphonOp W‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le
            (kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
              kernelOp (matrixKernel n (gridSampleMatrix W n) (isSymm_gridSampleMatrix W n)))
            (kernelOp (matrixKernel n (gridSampleMatrix W n) (isSymm_gridSampleMatrix W n)) -
              graphonOp W)
        linarith [htri, h1_op, hker_n]
      have hlt := part2_lt_of_good_events hW hspec hη G
        (isSymmetric_kernelOp _) (kernelOp_adjMatrix_stepEmbed_eig n G) h2.le htot_op
      exact not_le.mpr hlt hG

/-- **Lemma 3.5, Model B**:
$\int_0^1 |r_n(x) - \phi(x)|^2 \, dx \to 0$ in probability as $n \to \infty$ when
`IsSparseSequence ε ξ` (`4 < ξ`). -/
theorem part2_modelB
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ ∫ x : I, |stepEigFn n p.2 x - φ x| ^ 2})
      atTop (𝓝 0) := by
  classical
  have hspec' := (isGraphonSpectralSpec_def W k_min ρ γ φ).mp hspec
  have hγ : 0 < γ := hspec'.2.2.choose_spec.2.1
  have htop : topEigVal (graphonOp W) = ρ := hspec'.2.2.choose_spec.1
  let c : ℝ := 2 * Real.sqrt 2 / γ
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := Real.sqrt η / (3 * c)
  have hδ_pos : 0 < δ := by positivity
  have heig := largestEigenvalueConvergence_modelB hW hε (half_pos hγ)
  rw [htop] at heig
  obtain ⟨N_pos, hN_pos⟩ := eventually_atTop.mp hε.2.1
  obtain ⟨N_n, hN_n⟩ := exists_nat_gt (1 / δ)
  refine tendsto_zero_of_le_add₃
    (fun n ↦ by split_ifs <;> positivity)
    (concentrationAroundMean_modelB (W := W) hε hδ_pos)
    (norm_orderStatKernelOp_sub_graphonOp_tendsto hW hδ_pos) heig ?_
  filter_upwards [eventually_ge_atTop (max (max N_pos N_n) 1)] with n hn_ge
  have hn : n ≠ 0 := by omega
  simp only [hn, ↓reduceDIte]
  have : NeZero n := ⟨hn⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < (ε n : ℝ) :=
    hN_pos n ((le_max_left N_pos N_n).trans ((le_max_left _ 1).trans hn_ge))
  have hscale_pos : 0 < (n : ℝ) * (ε n : ℝ) := mul_pos hn_pos hε_pos
  have h1n : (n : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hn_pos hδ_pos]
    simpa only [one_div] using hN_n.trans_le
      (Nat.cast_le.mpr ((le_max_right N_pos N_n).trans ((le_max_left _ 1).trans hn_ge)))
  let μX := Measure.pi (fun _ : Fin n ↦ (volume : Measure I))
  let κ := modelBEdgeKernel W n (ε n)
  let E1 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
    {p | δ ≤ ‖p.2.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) p.1)‖ /
      ((n : ℝ) * (ε n : ℝ))}
  let A2 : Set (Fin n → I) :=
    {x | δ ≤ ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
      (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖}
  let E3 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
    {p | γ / 2 ≤ |p.2.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)) - ρ|}
  have hsub :
      {p : (Fin n → I) × SimpleGraph (Fin n) | η ≤ ∫ x : I, |stepEigFn n p.2 x - φ x| ^ 2} ⊆
        E1 ∪ (A2 ×ˢ Set.univ) ∪ E3 := by
    rintro ⟨x, G⟩ hp
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
      E1, A2, E3] at hp ⊢
    by_cases h1 : δ ≤ ‖G.adjMatrix ℝ - meanAdjMatrix (modelBProb W n (ε n) x)‖ /
        ((n : ℝ) * (ε n : ℝ))
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : δ ≤ ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
          (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : γ / 2 ≤ |G.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ)) - ρ|
        · exact Or.inr h3
        · exfalso; push Not at h1 h2 h3
          have hT_hat_symm :
              (((ε n : ℝ))⁻¹ •
                kernelOp (matrixKernel n (G.adjMatrix ℝ)
                  (G.isSymm_adjMatrix (α := ℝ)))).IsSymmetric :=
            (isSymmetric_kernelOp _).smul (star_trivial _)
          have hu_eig :
              (((ε n : ℝ))⁻¹ •
                  kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))))
                (stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G))) =
                (G.adjSpectralRadius / ((n : ℝ) * (ε n : ℝ))) •
                  stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G)) := by
            rw [smul_apply, kernelOp_adjMatrix_stepEmbed_eig n G, smul_smul]
            congr 1; field_simp [hn_pos.ne', hε_pos.ne']
          have h1_op := norm_invSmul_adjKernelOp_sub_orderStatKernelOp_lt G hε_pos x h1 h1n
          have htot_op :
              ‖((ε n : ℝ))⁻¹ •
                  kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
                graphonOp W‖ < 3 * δ := by
            have htri :
                ‖((ε n : ℝ))⁻¹ •
                    kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
                  graphonOp W‖ ≤
                ‖((ε n : ℝ))⁻¹ •
                    kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
                  kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
                    (isSymm_orderStatSampleMatrix W n x))‖ +
                ‖kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
                    (isSymm_orderStatSampleMatrix W n x)) - graphonOp W‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le
                (((ε n : ℝ))⁻¹ •
                    kernelOp (matrixKernel n (G.adjMatrix ℝ) (G.isSymm_adjMatrix (α := ℝ))) -
                  kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
                    (isSymm_orderStatSampleMatrix W n x)))
                (kernelOp (matrixKernel n (orderStatSampleMatrix W n x)
                    (isSymm_orderStatSampleMatrix W n x)) - graphonOp W)
            linarith [htri, h1_op, h2]
          have hlt := part2_lt_of_good_events hW hspec hη G hT_hat_symm hu_eig h3.le htot_op
          exact not_le.mpr hlt hp
  have hA2_eq : (μX ⊗ₘ κ).real (A2 ×ˢ Set.univ) = μX.real A2 := by
    rw [Measure.real_def, Measure.compProd_apply_prod
      (measurableSet_orderStatKernelOp_ge W n δ) MeasurableSet.univ]
    simp only [Measure.real_def, measure_univ, setLIntegral_const, one_mul]
    rfl
  calc (μX ⊗ₘ κ).real {p | η ≤ ∫ x : I, |stepEigFn n p.2 x - φ x| ^ 2}
      ≤ (μX ⊗ₘ κ).real (E1 ∪ (A2 ×ˢ Set.univ) ∪ E3) := measureReal_mono hsub
    _ ≤ (μX ⊗ₘ κ).real E1 + (μX ⊗ₘ κ).real (A2 ×ˢ Set.univ) + (μX ⊗ₘ κ).real E3 :=
        measureReal_union₃_le (μX ⊗ₘ κ) E1 (A2 ×ˢ Set.univ) E3
    _ = (μX ⊗ₘ κ).real E1 + μX.real A2 + (μX ⊗ₘ κ).real E3 := by rw [hA2_eq]

end Lemma35Part2

/-! ### 2. Theorem 2.1 and Equations (3.5)–(3.7) -/

section MainTheoremSection

private lemma integral_mul_le_sqrt_mul_sqrt {f g : I → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : I, f x * g x ≤ Real.sqrt (∫ x : I, (f x) ^ 2) * Real.sqrt (∫ x : I, (g x) ^ 2) := by
  have hinner : ∫ x : I, f x * g x = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_sq (u : I → ℝ) (hu : MemLp u 2 volume) :
      ‖hu.toLp u‖ = Real.sqrt (∫ x : I, (u x) ^ 2) := by
    have hsq : ‖hu.toLp u‖ ^ 2 = ∫ x : I, (u x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hinner, ← hnorm_sq f hf, ← hnorm_sq g hg]
  exact real_inner_le_norm (hf.toLp f) (hg.toLp g)

private lemma integral_stepEfpBias_sub_limitBiasFn_le
    {W : Graphon I (volume : Measure I)} {k_min ρ : ℝ}
    (hk_pos : 0 < k_min) (hk_le : ∀ x : I, k_min ≤ degreeFun W x) (hρ_pos : 0 < ρ)
    {φ : I → ℝ} (hφ_meas : Measurable φ) (hφ_norm : ∫ x : I, (φ x) ^ 2 = 1)
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg_ne : ∀ i : Fin n, G.degree i ≠ 0) :
    (∫ x : I, |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|) ≤
      Real.sqrt
        (∫ x : I, |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2) +
      (ρ / k_min + 1) * Real.sqrt (∫ x : I, |stepEigFn n G x - φ x| ^ 2) := by
  have hint_φ2 : Integrable (fun x : I ↦ (φ x) ^ 2) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hφ_norm; norm_num at hφ_norm
  have hφ_mem : MemLp φ 2 volume :=
    (memLp_two_iff_integrable_sq hφ_meas.aestronglyMeasurable).mpr hint_φ2
  let a : I → ℝ := fun x ↦
    |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x|
  let b : I → ℝ := fun x ↦ stepEigFn n G x
  let d : I → ℝ := fun x ↦ |stepEigFn n G x - φ x|
  have ha_meas : Measurable a :=
    Continuous.measurable (f := fun r : ℝ ↦ |r|) continuous_abs |>.comp
      ((measurable_const.div ((measurable_of_finite (fun i : Fin n ↦ (G.degree i : ℝ))).comp
        (measurable_gridIdx n))).sub (measurable_const.div (measurable_degreeFun W)))
  have hb_meas : Measurable b :=
    (measurable_of_finite (fun i : Fin n ↦ principalEigenvector G i)).comp (measurable_gridIdx n)
  have ha_mem : MemLp a 2 volume := by
    let B : ℝ :=
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
        G.adjSpectralRadius / (G.degree i : ℝ)) + ρ / k_min
    refine MemLp.of_bound ha_meas.aestronglyMeasurable B (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h1 : 0 ≤ G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) :=
      div_nonneg G.adjSpectralRadius_nonneg (Nat.cast_nonneg _)
    have h1_le := Finset.le_sup' (fun i : Fin n ↦ G.adjSpectralRadius / (G.degree i : ℝ))
      (Finset.mem_univ (gridIdx n x))
    have h2 : 0 ≤ ρ / degreeFun W x := div_nonneg hρ_pos.le (lt_of_lt_of_le hk_pos (hk_le x)).le
    have h2_le := div_le_div_of_nonneg_left hρ_pos.le hk_pos (hk_le x)
    dsimp only [a, B]; rw [abs_le]; constructor <;> linarith
  have hb_mem : MemLp b 2 volume := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ principalEigenvector G i
    refine MemLp.of_bound hb_meas.aestronglyMeasurable B (ae_of_all _ fun x ↦ ?_)
    dsimp only [b, stepEigFn_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (principalEigenvector_nonneg G _)]
    exact Finset.le_sup' (fun i : Fin n ↦ principalEigenvector G i) (Finset.mem_univ _)
  have hd_mem : MemLp d 2 volume := (hb_mem.sub hφ_mem).norm
  have hb_sq : ∫ x : I, (b x) ^ 2 = 1 := by
    have hae : (fun x : I ↦ (b x) ^ 2) =ᵐ[volume]
        fun x : I ↦
          (stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G)) x) ^ 2 := by
      filter_upwards [coeFn_stepEmbed_inv_sqrt_smul n (principalEigenvector G)] with x hx
      dsimp only [b, stepEigFn_apply]; rw [hx]
    rw [integral_congr_ae hae]
    have hnorm := stepEmbed_normalized_norm
      (by simpa only [Fintype.card_fin] using principalEigenvector_l2_norm G)
    have hinner :
        (∫ x : I, (stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G)) x) ^ 2) =
        ‖stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • principalEigenvector G))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, sq]
    rw [hinner, hnorm, one_pow]
  have hab_int : Integrable (fun x : I ↦ a x * b x) volume := ha_mem.integrable_mul hb_mem
  have hd_int : Integrable d volume := hd_mem.integrable one_le_two
  have hcs1 : ∫ x : I, a x * b x ≤ Real.sqrt (∫ x : I, (a x) ^ 2) := by
    have h1 := integral_mul_le_sqrt_mul_sqrt ha_mem hb_mem
    rwa [hb_sq, Real.sqrt_one, mul_one] at h1
  have hcs2 : ∫ x : I, d x ≤ Real.sqrt (∫ x : I, (d x) ^ 2) := by
    simpa using integral_mul_le_sqrt_mul_sqrt hd_mem (memLp_const (1 : ℝ))
  have hpt : ∀ x : I,
      |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x| ≤
        a x * b x + (ρ / k_min + 1) * d x := by
    intro x
    rw [efpBias_eq_lambda_div_degree_sub (principalEigenvector_mulVec G) (hdeg_ne (gridIdx n x)),
      limitBiasFn_def]
    have halg : (G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - 1) *
          principalEigenvector G (gridIdx n x) - (ρ / degreeFun W x - 1) * φ x =
        (G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x) *
          stepEigFn n G x +
        (ρ / degreeFun W x - 1) * (stepEigFn n G x - φ x) := by
      dsimp only [stepEigFn]; ring
    have hk_coef : |ρ / degreeFun W x - 1| ≤ ρ / k_min + 1 := by
      have h1 : 0 ≤ ρ / degreeFun W x := div_nonneg hρ_pos.le (lt_of_lt_of_le hk_pos (hk_le x)).le
      have h2 := div_le_div_of_nonneg_left hρ_pos.le hk_pos (hk_le x)
      rw [abs_le]; constructor <;> linarith
    rw [halg]
    calc |(G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x) *
            stepEigFn n G x + (ρ / degreeFun W x - 1) * (stepEigFn n G x - φ x)|
        ≤ |(G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x) *
            stepEigFn n G x| +
          |(ρ / degreeFun W x - 1) * (stepEigFn n G x - φ x)| := abs_add_le _ _
      _ = a x * b x + |ρ / degreeFun W x - 1| * d x := by
          dsimp only [a, b, d, stepEigFn_apply]
          rw [abs_mul, abs_mul, abs_of_nonneg (principalEigenvector_nonneg G _)]
      _ ≤ a x * b x + (ρ / k_min + 1) * d x :=
          add_le_add_right (mul_le_mul_of_nonneg_right hk_coef (abs_nonneg _)) _
  have hint_lhs : Integrable
      (fun x : I ↦ |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|)
      volume := by
    refine (hab_int.add (hd_int.const_mul (ρ / k_min + 1))).mono'
      ((Continuous.measurable (f := fun r : ℝ ↦ |r|) continuous_abs |>.comp
        (((measurable_of_finite (fun i : Fin n ↦
          efpBias G (principalEigenvector G) i)).comp (measurable_gridIdx n)).sub
          (measurable_limitBiasFn W ρ hφ_meas))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact hpt x
  calc (∫ x : I, |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|)
      ≤ ∫ x : I, (a x * b x + (ρ / k_min + 1) * d x) :=
        integral_mono hint_lhs (hab_int.add (hd_int.const_mul _)) hpt
    _ = (∫ x : I, a x * b x) + (ρ / k_min + 1) * ∫ x : I, d x := by
        rw [integral_add hab_int (hd_int.const_mul _), integral_const_mul]
    _ ≤ Real.sqrt (∫ x : I, (a x) ^ 2) +
          (ρ / k_min + 1) * Real.sqrt (∫ x : I, (d x) ^ 2) :=
        add_le_add hcs1 (mul_le_mul_of_nonneg_left hcs2 (by positivity))

private lemma stepEfpBias_sub_limitBiasFn_lt_of_good_events
    {W : Graphon I (volume : Measure I)} {k_min ρ η : ℝ}
    (hk_pos : 0 < k_min) (hk_le : ∀ x : I, k_min ≤ degreeFun W x) (hρ_pos : 0 < ρ) (hη : 0 < η)
    {φ : I → ℝ} (hφ_meas : Measurable φ) (hφ_norm : ∫ x : I, (φ x) ^ 2 = 1)
    {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : ℝ}
    (h1 : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ |(G.degree i : ℝ) / s - degreeFun W (gridPoint n i)|) < k_min / 2)
    (h2 : (∫ x : I,
      |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2) <
      (η / 2) ^ 2)
    (h3 : (∫ x : I, |stepEigFn n G x - φ x| ^ 2) < (η / (2 * (ρ / k_min + 1))) ^ 2) :
    (∫ x : I, |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|) < η := by
  let C : ℝ := ρ / k_min + 1
  have hC_pos : 0 < C := by positivity
  rw [Finset.sup'_lt_iff] at h1
  have hdeg_ne : ∀ i : Fin n, G.degree i ≠ 0 := by
    intro i h0
    have hi := (abs_lt.mp (h1 i (Finset.mem_univ i))).1
    have hKi := hk_le (gridPoint n i)
    rw [h0, Nat.cast_zero, zero_div] at hi; linarith
  have hbound :=
    integral_stepEfpBias_sub_limitBiasFn_le hk_pos hk_le hρ_pos hφ_meas hφ_norm G hdeg_ne
  have hs1 : Real.sqrt (∫ x : I,
      |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2) < η / 2 := by
    calc Real.sqrt (∫ x : I,
          |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2)
        < Real.sqrt ((η / 2) ^ 2) :=
          Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) h2
      _ = η / 2 := Real.sqrt_sq (by positivity)
  have hs2 : Real.sqrt (∫ x : I, |stepEigFn n G x - φ x| ^ 2) < η / (2 * C) := by
    calc Real.sqrt (∫ x : I, |stepEigFn n G x - φ x| ^ 2)
        < Real.sqrt ((η / (2 * C)) ^ 2) :=
          Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) h3
      _ = η / (2 * C) := Real.sqrt_sq (by positivity)
  have hC_lt : C * Real.sqrt (∫ x : I, |stepEigFn n G x - φ x| ^ 2) < η / 2 := by
    calc C * Real.sqrt (∫ x : I, |stepEigFn n G x - φ x| ^ 2)
        < C * (η / (2 * C)) := mul_lt_mul_of_pos_left hs2 hC_pos
      _ = η / 2 := by field_simp [hC_pos.ne']
  calc (∫ x : I, |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|)
      ≤ Real.sqrt (∫ x : I,
          |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2) +
        C * Real.sqrt (∫ x : I, |stepEigFn n G x - φ x| ^ 2) := hbound
    _ < η / 2 + η / 2 := add_lt_add hs1 hC_lt
    _ = η := add_halves η

private lemma map_stepEfpBias_eq_efpEmpiricalMeasure (n : ℕ) [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (volume : Measure I).map (fun x : I ↦ efpBias G (principalEigenvector G) (gridIdx n x)) =
      (efpEmpiricalMeasure G (principalEigenvector G) : Measure ℝ) := by
  classical
  have hmeas : Measurable (fun x : I ↦ efpBias G (principalEigenvector G) (gridIdx n x)) :=
    (measurable_of_finite (fun i : Fin n ↦ efpBias G (principalEigenvector G) i)).comp
      (measurable_gridIdx n)
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre : ((fun x : I ↦ efpBias G (principalEigenvector G) (gridIdx n x)) ⁻¹' s) =
      ⋃ i ∈ (Finset.univ.filter (fun i : Fin n ↦ efpBias G (principalEigenvector G) i ∈ s)),
        gridInterval n i := by
    ext x
    simp only [Set.mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
      mem_gridInterval_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨gridIdx n x, hx, rfl⟩, fun ⟨i, hi, hxi⟩ ↦ by rwa [hxi]⟩
  rw [hpre, measure_biUnion_finset (fun i _ j _ hij ↦ pairwise_disjoint_gridInterval n hij)
    (fun i _ ↦ measurableSet_gridInterval n i)]
  have hval : (efpEmpiricalMeasure G (principalEigenvector G) : Measure ℝ) =
      ((Fintype.card (Fin n) : ℝ≥0∞)⁻¹) •
        ∑ i : Fin n, Measure.dirac (efpBias G (principalEigenvector G) i) := rfl
  rw [hval, smul_apply, Fintype.card_fin, smul_eq_mul]
  have hdir_sum :
      (∑ i : Fin n, Measure.dirac (efpBias G (principalEigenvector G) i)) s =
        ∑ i : Fin n, Measure.dirac (efpBias G (principalEigenvector G) i) s := by simp
  rw [hdir_sum, Finset.mul_sum]
  have hsum_filter :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ efpBias G (principalEigenvector G) i ∈ s),
        (volume : Measure I) (gridInterval n i)) =
      ∑ i : Fin n,
        if efpBias G (principalEigenvector G) i ∈ s then ENNReal.ofReal ((n : ℝ)⁻¹) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [volume_gridInterval]
  rw [hsum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ hs]
  by_cases hi : efpBias G (principalEigenvector G) i ∈ s
  · simp [hi, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos n))]
  · simp [hi]

private lemma isGraphonSpectralSpec_basic {W : Graphon I (volume : Measure I)}
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ) :
    0 < ρ ∧ Measurable φ ∧ (∫ x : I, (φ x) ^ 2 = 1) ∧ 0 < k_min ∧
      ∀ x : I, k_min ≤ degreeFun W x := by
  have hspec' := (isGraphonSpectralSpec_def W k_min ρ γ φ).mp hspec
  exact ⟨hspec.rho_pos, hspec.measurable_phi, hspec'.2.2.choose_spec.2.2.2.2.2.1,
    hspec'.1.1, hspec'.1.2⟩

/-- **Equation (3.7), Model A**:
$\int_0^1 |\Delta_n^I(x) - (\rho / K(x) - 1)\phi(x)| \, dx \to 0$ in probability as $n \to \infty$.
-/
theorem efpStepL1_tendsto_zero_modelA
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ ∫ x : I,
              |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|})
      atTop (𝓝 0) := by
  classical
  obtain ⟨hρ_pos, hφ_meas, hφ_norm, hk_pos, hk_le⟩ := isGraphonSpectralSpec_basic hspec
  let C : ℝ := ρ / k_min + 1
  have hC_pos : 0 < C := by positivity
  refine tendsto_zero_of_le_add₃
    (fun n ↦ by split_ifs <;> positivity)
    (degMaxDev_modelA hW (half_pos hk_pos))
    (part1_modelA hW hspec (by positivity : 0 < (η / 2) ^ 2))
    (part2_modelA hW hspec (by positivity : 0 < (η / (2 * C)) ^ 2))
    (Eventually.of_forall fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    let μ := modelACanonicalMeasure W n
    let E1 : Set (SimpleGraph (Fin n)) :=
      {G | k_min / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin n ↦ |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|}
    let E2 : Set (SimpleGraph (Fin n)) :=
      {G | (η / 2) ^ 2 ≤ ∫ x : I,
        |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2}
    let E3 : Set (SimpleGraph (Fin n)) :=
      {G | (η / (2 * C)) ^ 2 ≤ ∫ x : I, |stepEigFn n G x - φ x| ^ 2}
    refine (measureReal_mono fun G hG ↦ ?_).trans (measureReal_union₃_le μ E1 E2 E3)
    simp only [Set.mem_ofPred_eq, Set.mem_union, E1, E2, E3] at hG ⊢
    by_cases h1 : k_min / 2 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin n ↦ |(G.degree i : ℝ) / (n : ℝ) - degreeFun W (gridPoint n i)|
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : (η / 2) ^ 2 ≤ ∫ x : I,
          |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : (η / (2 * C)) ^ 2 ≤ ∫ x : I, |stepEigFn n G x - φ x| ^ 2
        · exact Or.inr h3
        · exfalso; push Not at h1 h2 h3
          exact not_le.mpr (stepEfpBias_sub_limitBiasFn_lt_of_good_events hk_pos hk_le hρ_pos hη
            hφ_meas hφ_norm G h1 h2 h3) hG

/-- **Equation (3.7), Model B**:
$\int_0^1 |\Delta_n^I(x) - (\rho / K(x) - 1)\phi(x)| \, dx \to 0$ in probability as $n \to \infty$
when `IsSparseSequence ε ξ` (`4 < ξ`). -/
theorem efpStepL1_tendsto_zero_modelB
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ ∫ x : I,
              |efpBias p.2 (principalEigenvector p.2) (gridIdx n x) - limitBiasFn W ρ φ x|})
      atTop (𝓝 0) := by
  classical
  obtain ⟨hρ_pos, hφ_meas, hφ_norm, hk_pos, hk_le⟩ := isGraphonSpectralSpec_basic hspec
  let C : ℝ := ρ / k_min + 1
  have hC_pos : 0 < C := by positivity
  refine tendsto_zero_of_le_add₃
    (fun n ↦ by split_ifs <;> positivity)
    (degMaxDev_modelB hW hε (half_pos hk_pos))
    (part1_modelB hW hspec hε (by positivity : 0 < (η / 2) ^ 2))
    (part2_modelB hW hspec hε (by positivity : 0 < (η / (2 * C)) ^ 2))
    (Eventually.of_forall fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    let μ := (Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ modelBEdgeKernel W n (ε n)
    let E1 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
      {p | k_min / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
        |(p.2.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|}
    let E2 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
      {p | (η / 2) ^ 2 ≤ ∫ x : I,
        |p.2.adjSpectralRadius / (p.2.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2}
    let E3 : Set ((Fin n → I) × SimpleGraph (Fin n)) :=
      {p | (η / (2 * C)) ^ 2 ≤ ∫ x : I, |stepEigFn n p.2 x - φ x| ^ 2}
    refine (measureReal_mono fun p hp ↦ ?_).trans (measureReal_union₃_le μ E1 E2 E3)
    rcases p with ⟨x, G⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, E1, E2, E3] at hp ⊢
    by_cases h1 : k_min / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
        |(G.degree i : ℝ) / ((n : ℝ) * (ε n : ℝ)) - degreeFun W (gridPoint n i)|
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : (η / 2) ^ 2 ≤ ∫ x : I,
          |G.adjSpectralRadius / (G.degree (gridIdx n x) : ℝ) - ρ / degreeFun W x| ^ 2
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : (η / (2 * C)) ^ 2 ≤ ∫ x : I, |stepEigFn n G x - φ x| ^ 2
        · exact Or.inr h3
        · exfalso; push Not at h1 h2 h3
          exact not_le.mpr (stepEfpBias_sub_limitBiasFn_lt_of_good_events hk_pos hk_le hρ_pos hη
            hφ_meas hφ_norm G h1 h2 h3) hp

private lemma integrable_lipschitz_comp_limitBiasFn
    {W : Graphon I (volume : Measure I)} {k_min ρ γ : ℝ} {φ : I → ℝ}
    (hspec : IsGraphonSpectralSpec W k_min ρ γ φ) {F : ℝ → ℝ} {K_F : ℝ≥0}
    (hF : LipschitzWith K_F F) :
    Integrable (F ∘ limitBiasFn W ρ φ) volume := by
  obtain ⟨hρ_pos, hφ_meas, hφ_norm, hk_pos, hk_le⟩ := isGraphonSpectralSpec_basic hspec
  have hint_φ2 : Integrable (fun x : I ↦ (φ x) ^ 2) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hφ_norm; norm_num at hφ_norm
  have hφ_int : Integrable φ volume :=
    ((memLp_two_iff_integrable_sq hφ_meas.aestronglyMeasurable).mpr hint_φ2).integrable one_le_two
  have hh_int : Integrable (limitBiasFn W ρ φ) volume := by
    refine (hφ_int.norm.const_mul (ρ / k_min + 1)).mono'
      (measurable_limitBiasFn W ρ hφ_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, limitBiasFn_def, abs_mul]
    have hk_coef : |ρ / degreeFun W x - 1| ≤ ρ / k_min + 1 := by
      have h1 : 0 ≤ ρ / degreeFun W x := div_nonneg hρ_pos.le (lt_of_lt_of_le hk_pos (hk_le x)).le
      have h2 := div_le_div_of_nonneg_left hρ_pos.le hk_pos (hk_le x)
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right hk_coef (abs_nonneg _)
  refine ((integrable_const (|F 0|)).add (hh_int.norm.const_mul (K_F : ℝ))).mono'
    (hF.continuous.measurable.comp (measurable_limitBiasFn W ρ hφ_meas)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hdist := hF.dist_le_mul (limitBiasFn W ρ φ x) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
  rw [Function.comp_apply, Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have htri := abs_sub_abs_le_abs_sub (F (limitBiasFn W ρ φ x)) (F 0)
  rw [Real.norm_eq_abs]
  linarith

private lemma integrable_stepEfpBias_sub_limitBiasFn
    {W : Graphon I (volume : Measure I)} {k_min ρ γ : ℝ} {φ : I → ℝ}
    (hspec : IsGraphonSpectralSpec W k_min ρ γ φ) (n : ℕ) [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Integrable (fun x : I ↦
      |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|) volume := by
  let fn : I → ℝ := fun x ↦ efpBias G (principalEigenvector G) (gridIdx n x)
  have hfn_meas : Measurable fn :=
    (measurable_of_finite (fun i : Fin n ↦ efpBias G (principalEigenvector G) i)).comp
      (measurable_gridIdx n)
  have hfn_id : Integrable fn volume := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
      |efpBias G (principalEigenvector G) i|
    refine Integrable.of_bound hfn_meas.aestronglyMeasurable B (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.le_sup'
      (fun i : Fin n ↦ |efpBias G (principalEigenvector G) i|) (Finset.mem_univ _)
  have hh_id : Integrable (limitBiasFn W ρ φ) volume := by
    simpa using integrable_lipschitz_comp_limitBiasFn hspec LipschitzWith.id
  exact (hfn_id.sub hh_id).abs

private lemma abs_avg_efpBias_sub_integral_le_lipschitz
    {W : Graphon I (volume : Measure I)} {k_min ρ γ : ℝ} {φ : I → ℝ}
    (hspec : IsGraphonSpectralSpec W k_min ρ γ φ) {F : ℝ → ℝ} {K_F : ℝ≥0}
    (hF : LipschitzWith K_F F) (n : ℕ) [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, F (efpBias G (principalEigenvector G) i) -
        ∫ x : I, F (limitBiasFn W ρ φ x)| ≤
      (K_F : ℝ) *
        ∫ x : I, |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x| := by
  let fn : I → ℝ := fun x ↦ efpBias G (principalEigenvector G) (gridIdx n x)
  have hfn_meas : Measurable fn :=
    (measurable_of_finite (fun i : Fin n ↦ efpBias G (principalEigenvector G) i)).comp
      (measurable_gridIdx n)
  have havg_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, F (efpBias G (principalEigenvector G) i) =
      ∫ x : I, F (fn x) := by
    have hint1 : (n : ℝ)⁻¹ * ∑ i : Fin n, F (efpBias G (principalEigenvector G) i) =
        ∫ t, F t ∂(efpEmpiricalMeasure G (principalEigenvector G) : Measure ℝ) := by
      rw [integral_efpEmpiricalMeasure, Fintype.card_fin]
    rw [hint1, ← map_stepEfpBias_eq_efpEmpiricalMeasure n G,
      integral_map hfn_meas.aemeasurable hF.continuous.aestronglyMeasurable]
  have hfn_int : Integrable (F ∘ fn) volume := by
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
      |F (efpBias G (principalEigenvector G) i)|
    refine Integrable.of_bound (hF.continuous.measurable.comp hfn_meas).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ ?_)
    rw [Function.comp_apply, Real.norm_eq_abs]
    exact Finset.le_sup' (fun i : Fin n ↦ |F (efpBias G (principalEigenvector G) i)|)
      (Finset.mem_univ _)
  rw [havg_eq]
  exact abs_integral_sub_integral_le_lipschitz hF hfn_int
    (integrable_lipschitz_comp_limitBiasFn hspec hF)
    (integrable_stepEfpBias_sub_limitBiasFn hspec n G)

/-- **Equation (3.5), Model A**:
for any Lipschitz function `F : ℝ → ℝ`,
`n⁻¹ ∑_{i=1}^n F(\Delta_{i,n}^E) → ∫_0^1 F((\rho / K(x) - 1)\phi(x)) dx` in probability. -/
theorem efpBoundedLipschitz_tendsto_modelA
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {F : ℝ → ℝ} {K_F : ℝ≥0} (hF : LipschitzWith K_F F)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, F (efpBias G (principalEigenvector G) i) -
              ∫ x : I, F (limitBiasFn W ρ φ x)|})
      atTop (𝓝 0) := by
  classical
  by_cases hK0 : K_F = 0
  · subst hK0
    refine tendsto_const_nhds.congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      have : NeZero n := ⟨hn⟩
      have hemp : {G : SimpleGraph (Fin n) |
          η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, F (efpBias G (principalEigenvector G) i) -
            ∫ x : I, F (limitBiasFn W ρ φ x)|} = ∅ := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hle := abs_avg_efpBias_sub_integral_le_lipschitz hspec hF n G
        simp only [NNReal.coe_zero, zero_mul] at hle; linarith
      simp [hemp]
  · have hK_pos : 0 < (K_F : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (efpStepL1_tendsto_zero_modelA hW hspec (by positivity : 0 < η / (K_F : ℝ)))
      (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) (Eventually.of_forall fun n ↦ ?_)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      have : NeZero n := ⟨hn⟩
      refine measureReal_mono fun G hG ↦ ?_
      simp only [Set.mem_ofPred_eq] at hG ⊢
      have hle := abs_avg_efpBias_sub_integral_le_lipschitz hspec hF n G
      rw [div_le_iff₀ hK_pos]; linarith

/-- **Equation (3.5), Model B**:
for any Lipschitz function `F : ℝ → ℝ`,
`n⁻¹ ∑_{i=1}^n F(\Delta_{i,n}^E) → ∫_0^1 F((\rho / K(x) - 1)\phi(x)) dx` in probability when
`IsSparseSequence ε ξ` (`4 < ξ`). -/
theorem efpBoundedLipschitz_tendsto_modelB
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ)
    {F : ℝ → ℝ} {K_F : ℝ≥0} (hF : LipschitzWith K_F F)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, F (efpBias p.2 (principalEigenvector p.2) i) -
              ∫ x : I, F (limitBiasFn W ρ φ x)|})
      atTop (𝓝 0) := by
  classical
  by_cases hK0 : K_F = 0
  · subst hK0
    refine tendsto_const_nhds.congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      have : NeZero n := ⟨hn⟩
      have hemp : {p : (Fin n → I) × SimpleGraph (Fin n) |
          η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, F (efpBias p.2 (principalEigenvector p.2) i) -
            ∫ x : I, F (limitBiasFn W ρ φ x)|} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hle := abs_avg_efpBias_sub_integral_le_lipschitz hspec hF n p.2
        simp only [NNReal.coe_zero, zero_mul] at hle; linarith
      simp [hemp]
  · have hK_pos : 0 < (K_F : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (efpStepL1_tendsto_zero_modelB hW hspec hε (by positivity : 0 < η / (K_F : ℝ)))
      (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) (Eventually.of_forall fun n ↦ ?_)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      have : NeZero n := ⟨hn⟩
      refine measureReal_mono fun p hp ↦ ?_
      simp only [Set.mem_ofPred_eq] at hp ⊢
      have hle := abs_avg_efpBias_sub_integral_le_lipschitz hspec hF n p.2
      rw [div_le_iff₀ hK_pos]; linarith

private lemma levyProkhorovDist_efpEmpiricalMeasure_le_sqrt_stepL1
    {W : Graphon I (volume : Measure I)} {k_min ρ γ : ℝ} {φ : I → ℝ}
    (hspec : IsGraphonSpectralSpec W k_min ρ γ φ) (hφ_meas : Measurable φ)
    (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    levyProkhorovDist
      (efpEmpiricalMeasure G (principalEigenvector G) : Measure ℝ)
      (limitBiasMeasure W ρ φ hφ_meas : Measure ℝ) ≤
      Real.sqrt
        (∫ x : I, |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|) := by
  have hfn_meas : Measurable (fun x : I ↦ efpBias G (principalEigenvector G) (gridIdx n x)) :=
    (measurable_of_finite (fun i : Fin n ↦ efpBias G (principalEigenvector G) i)).comp
      (measurable_gridIdx n)
  rw [← map_stepEfpBias_eq_efpEmpiricalMeasure n G, limitBiasMeasure_toMeasure]
  refine levyProkhorovDist_map_le_sqrt_lintegral hfn_meas (measurable_limitBiasFn W ρ hφ_meas)
    (integrable_stepEfpBias_sub_limitBiasFn hspec n G) (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- **Theorem 2.1, Model A**:
weak convergence in probability of the empirical eigen-friendship bias distribution
`efpEmpiricalMeasure G (principalEigenvector G)` to `limitBiasMeasure W ρ φ hφ_meas` in the
Lévy–Prokhorov metric. -/
theorem efpEmpiricalMeasure_weak_tendsto_modelA
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    (hφ_meas : Measurable φ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        (modelACanonicalMeasure W n).real
          {G : SimpleGraph (Fin n) | by
            classical
            exact η ≤ levyProkhorovDist
              (efpEmpiricalMeasure G (principalEigenvector G) : Measure ℝ)
              (limitBiasMeasure W ρ φ hφ_meas : Measure ℝ)})
      atTop (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (efpStepL1_tendsto_zero_modelA hW hspec (sq_pos_of_pos hη))
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) (Eventually.of_forall fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    refine measureReal_mono fun G hG ↦ ?_
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have hle_sqrt :=
      hG.trans (levyProkhorovDist_efpEmpiricalMeasure_le_sqrt_stepL1 hspec hφ_meas n G)
    calc η ^ 2 ≤ (Real.sqrt (∫ x : I,
          |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x|)) ^ 2 :=
          pow_le_pow_left₀ hη.le hle_sqrt 2
      _ = ∫ x : I, |efpBias G (principalEigenvector G) (gridIdx n x) - limitBiasFn W ρ φ x| :=
          Real.sq_sqrt (integral_nonneg fun _ ↦ abs_nonneg _)

/-- **Theorem 2.1, Model B**:
weak convergence in probability of the empirical eigen-friendship bias distribution
`efpEmpiricalMeasure G (principalEigenvector G)` to `limitBiasMeasure W ρ φ hφ_meas` in the
Lévy–Prokhorov metric when `IsSparseSequence ε ξ` (`4 < ξ`). -/
theorem efpEmpiricalMeasure_weak_tendsto_modelB
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    (hφ_meas : Measurable φ)
    {ε : ℕ → I} {ξ : ℝ} (hε : IsSparseSequence ε ξ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      if hn : n = 0 then 0 else
        have : NeZero n := ⟨hn⟩
        ((Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ⊗ₘ
          modelBEdgeKernel W n (ε n)).real
          {p : (Fin n → I) × SimpleGraph (Fin n) | by
            classical
            exact η ≤ levyProkhorovDist
              (efpEmpiricalMeasure p.2 (principalEigenvector p.2) : Measure ℝ)
              (limitBiasMeasure W ρ φ hφ_meas : Measure ℝ)})
      atTop (𝓝 0) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (efpStepL1_tendsto_zero_modelB hW hspec hε (sq_pos_of_pos hη))
    (Eventually.of_forall fun n ↦ by split_ifs <;> positivity) (Eventually.of_forall fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceDIte]
    have : NeZero n := ⟨hn⟩
    refine measureReal_mono fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp ⊢
    have hle_sqrt :=
      hp.trans (levyProkhorovDist_efpEmpiricalMeasure_le_sqrt_stepL1 hspec hφ_meas n p.2)
    calc η ^ 2 ≤ (Real.sqrt (∫ x : I,
          |efpBias p.2 (principalEigenvector p.2) (gridIdx n x) - limitBiasFn W ρ φ x|)) ^ 2 :=
          pow_le_pow_left₀ hη.le hle_sqrt 2
      _ = ∫ x : I, |efpBias p.2 (principalEigenvector p.2) (gridIdx n x) - limitBiasFn W ρ φ x| :=
          Real.sq_sqrt (integral_nonneg fun _ ↦ abs_nonneg _)

end MainTheoremSection

/-! ### 3. Remarks after Theorem 2.1 (`EFP_Arxiv1.tex:897-924`) -/

section PostTheoremRemarks

/-- **Remark after Theorem 2.1 (`EFP_Arxiv1.tex:897-909`), continuity and compact range**:
1. When `W` is continuous, `ρ ≠ 0`, and `graphonOp W φLp = ρ • φLp`, the function
   `x ↦ ρ⁻¹ * ∫ y : I, W x y * φLp y` is continuous on `I` and agrees a.e. with `φLp`.
2. When an integrable function `φ : I → ℝ` satisfies the pointwise eigenfunction equation
   `∀ x : I, ρ * φ x = ∫ y : I, W x y * φ y`, `φ` is continuous on `I`; if moreover
   `∀ x : I, degreeFun W x ≠ 0`, then `Set.range (limitBiasFn W ρ φ)` is compact. -/
theorem continuous_of_graphonOp_eigen
    {W : Graphon I (volume : Measure I)}
    (hW : Continuous (Function.uncurry (W : I → I → ℝ)))
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    (∀ φLp : Lp ℝ 2 (volume : Measure I), graphonOp W φLp = ρ • φLp →
      Continuous (fun x : I ↦ ρ⁻¹ * ∫ y : I, W x y * φLp y) ∧
        (fun x : I ↦ ρ⁻¹ * ∫ y : I, W x y * φLp y) =ᵐ[volume] φLp) ∧
    (∀ φ : I → ℝ, Integrable φ volume → (∀ x : I, ρ * φ x = ∫ y : I, W x y * φ y) →
      Continuous φ ∧
        ((∀ x : I, degreeFun W x ≠ 0) → IsCompact (Set.range (limitBiasFn W ρ φ)))) := by
  refine ⟨fun φLp heig ↦ ?_, fun φ hφ_int hφ_eq ↦ ?_⟩
  · refine ⟨continuous_const.mul
      (continuous_graphon_integral hW ((Lp.memLp φLp).integrable one_le_two)), ?_⟩
    filter_upwards [coeFn_graphonOp W φLp, Lp.coeFn_smul ρ φLp] with x h1 h2
    rw [heig, h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1, inv_mul_cancel_left₀ hρ]
  · have hφ_formula : φ = fun x : I ↦ ρ⁻¹ * ∫ y : I, W x y * φ y := by
      ext x; rw [← hφ_eq x, inv_mul_cancel_left₀ hρ]
    have hφ_cont : Continuous φ := by
      rw [hφ_formula]
      exact continuous_const.mul (continuous_graphon_integral hW hφ_int)
    refine ⟨hφ_cont, fun hk_ne ↦ isCompact_range ?_⟩
    exact ((continuous_const.div (continuous_degreeFun hW) hk_ne).sub continuous_const).mul hφ_cont

/-- **Remark 3.2 (`\label{EFP siginicance}`, `EFP_Arxiv1.tex:911-924`)**:
under Assumptions A1–A3 (`IsGraphonSpectralSpec W k_min ρ γ φ`), the limiting eigen-friendship bias
law satisfies
`(limitBiasMeasure W ρ φ hφ_meas : Measure ℝ).real (Set.Ici 0) ≥ 1 - (∫ p : I × I, W p.1 p.2) / ρ`.
-/
theorem efpSignificance_bound
    {W : Graphon I (volume : Measure I)}
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    (hφ_meas : Measurable φ) :
    1 - (∫ p : I × I, W p.1 p.2) / ρ ≤
      (limitBiasMeasure W ρ φ hφ_meas : Measure ℝ).real (Set.Ici 0) := by
  have hρ_pos : 0 < ρ := hspec.rho_pos
  rw [isGraphonSpectralSpec_def] at hspec
  rcases hspec with ⟨⟨hk_pos, hk_le⟩, _, _, _, _, _, _, hφ_pos, _, _⟩
  have hpre : (limitBiasFn W ρ φ) ⁻¹' Set.Ici (0 : ℝ) = {x : I | ρ < degreeFun W x}ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, limitBiasFn_def, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_lt]
    have hdeg_pos : 0 < degreeFun W x := lt_of_lt_of_le hk_pos (hk_le x)
    rw [mul_nonneg_iff_of_pos_right (hφ_pos x), sub_nonneg, one_le_div hdeg_pos]
  have hmeas_gt : MeasurableSet {x : I | ρ < degreeFun W x} :=
    measurableSet_Ioi.preimage (measurable_degreeFun W)
  have hlaw : (limitBiasMeasure W ρ φ hφ_meas : Measure ℝ).real (Set.Ici 0) =
      1 - (volume : Measure I).real {x : I | ρ < degreeFun W x} := by
    rw [limitBiasMeasure_toMeasure, Measure.real_def,
      Measure.map_apply (measurable_limitBiasFn W ρ hφ_meas) measurableSet_Ici, hpre,
      ← Measure.real_def, measureReal_compl hmeas_gt, probReal_univ]
  have hint_K : Integrable (degreeFun W) volume :=
    Integrable.of_bound (measurable_degreeFun W).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (degreeFun_nonneg W x)]
        exact degreeFun_le_one W x)
  have hmarkov : (volume : Measure I).real {x : I | ρ < degreeFun W x} ≤
      (∫ p : I × I, W p.1 p.2) / ρ := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ degreeFun_nonneg W x) hint_K ρ
    rw [integral_degreeFun] at hm
    have hmul : ρ * (volume : Measure I).real {x : I | ρ < degreeFun W x} ≤
        ∫ p : I × I, W p.1 p.2 := by
      refine (mul_le_mul_of_nonneg_left (measureReal_mono fun _ hx ↦ ?_) hρ_pos.le).trans hm
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact le_of_lt hx
    exact (le_div_iff₀' hρ_pos).mpr hmul
  linarith

/-- **Equation (3.24) (`\label{EFPSignificance1}`, `EFP_Arxiv1.tex:920-923`)**:
if `∫ p : I × I, W p.1 p.2 < ρ / 2`, then EFP significance holds strictly:
`(1 : ℝ) / 2 < (limitBiasMeasure W ρ φ hφ_meas : Measure ℝ).real (Set.Ici 0)`. -/
theorem efpSignificance_of_integral_lt_half_rho
    {W : Graphon I (volume : Measure I)}
    {k_min ρ γ : ℝ} {φ : I → ℝ} (hspec : IsGraphonSpectralSpec W k_min ρ γ φ)
    (hφ_meas : Measurable φ)
    (hint : ∫ p : I × I, W p.1 p.2 < ρ / 2) :
    (1 : ℝ) / 2 < (limitBiasMeasure W ρ φ hφ_meas : Measure ℝ).real (Set.Ici 0) := by
  have hρ_pos : 0 < ρ := hspec.rho_pos
  have hb := efpSignificance_bound hspec hφ_meas
  have hdiv : (∫ p : I × I, W p.1 p.2) / ρ < 1 / 2 := by
    rw [div_lt_iff₀ hρ_pos]; linarith
  linarith

end PostTheoremRemarks

end Papers.arxiv_2607_19549

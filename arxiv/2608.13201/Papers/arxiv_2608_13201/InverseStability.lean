module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.WellPosedness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local and Global Strong Monotonicity and Inverse Lipschitz Stability (Theorem 6.1)

Local and global strong monotonicity of the feature-moment map and inverse Lipschitz stability
of the `Q`-space inverse map on off-gauge, quotient, and full-rank domains (`thm:T3`,
Assumption `asm:pos`) for `arXiv:2608.13201v1` under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2608_13201
open Matrix Filter
open scoped InnerProductSpace Topology Matrix.Norms.Elementwise

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

variable {F K : ℕ} {C : Mat K} {a b : Fin K → ℝ} {ε ε' : ℝ} {Φ : Fin F → Mat K}
  {θ θ' : ParamSpace F}

private theorem ha_pos_entry (hab : IsPositiveMarginalPair a b) (i : Fin K) : 0 < a i :=
  (isPositiveMarginal_iff.mp (isPositiveMarginalPair_iff.mp hab).1).1 i

/-! ### Theorem 6.1(a)–(b): Local and Global Strong Monotonicity & Inverse Lipschitz Stability -/

/-- Feature-reweighted conditional moment operator `Φᵀ S_a vec(Q) ∈ ℝ^F` inverting `Q ↦ M(θ)`. -/
noncomputable def qMomentMap (Φ : Fin F → Mat K) (a : Fin K → ℝ) (q : Mat K) : ParamSpace F :=
  ((featureCLM Φ).adjoint.comp (invRowScaleCLM a)) (vecEquiv K q)

theorem qMomentMap_def (Φ : Fin F → Mat K) (a : Fin K → ℝ) (q : Mat K) :
    qMomentMap Φ a q = ((featureCLM Φ).adjoint.comp (invRowScaleCLM a)) (vecEquiv K q) := by rfl

theorem qMomentMap_paramCondOp (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (θ : ParamSpace F) (ε : ℝ) :
    qMomentMap Φ a (paramCondOp Φ a b θ ε) = featureMomentMap Φ a b ε θ := by
  rw [qMomentMap_def, ContinuousLinearMap.comp_apply, paramCondOp_def, ← rowScaleCLM_vecEquiv]
  have hinv : invRowScaleCLM a (rowScaleCLM a (vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε))) =
      vecEquiv K (sinkhornPlan (paramCost Φ θ) a b ε) := by
    ext p; simp [mul_div_cancel₀ _ (ha_pos_entry hab p.1).ne']
  rw [hinv, ← featureMomentMap_eq_adjoint]

theorem norm_qMomentMap_sub_le (Φ : Fin F → Mat K) (a : Fin K → ℝ) (q₁ q₂ : Mat K) :
    ‖qMomentMap Φ a q₁ - qMomentMap Φ a q₂‖ ≤
      ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖ * frobNorm (q₁ - q₂) := by
  rw [qMomentMap_def, qMomentMap_def, ← map_sub, ← map_sub, frobNorm_def]
  exact ContinuousLinearMap.le_opNorm _ _

/-- `Q`-space inverse map `Ψ = Ψ_M ∘ (Φᵀ S_a vec(·))` on `ParamSpace F`. -/
noncomputable def qSpaceInvMap (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (S : Set (ParamSpace F)) (q : Mat K) : ParamSpace F :=
  Function.invFunOn (featureMomentMap Φ a b ε) S (qMomentMap Φ a q)

/-- `Q`-space inverse map `Ψ` on the off-gauge subspace `offGaugeSubspace Φ`. -/
noncomputable def offGaugeQSpaceInvMap (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (S : Set (offGaugeSubspace Φ)) (q : Mat K) : offGaugeSubspace Φ :=
  Function.invFunOn (offGaugeMomentMap Φ a b ε) S
    ((offGaugeSubspace Φ).orthogonalProjectionOnto (qMomentMap Φ a q))

/-- `Q`-space inverse map `Ψ` on the gauge-quotient space `ParamSpace F ⧸ gaugeKernel Φ`. -/
noncomputable def quotQSpaceInvMap (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (S : Set (ParamSpace F ⧸ gaugeKernel Φ)) (q : Mat K) : ParamSpace F ⧸ gaugeKernel Φ :=
  Function.invFunOn (quotFeatureMomentMap Φ a b ε) S ((gaugeKernel Φ).mkQ (qMomentMap Φ a q))

private theorem strongMonotone_segment_ftc (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) {K_set : Set (ParamSpace F)} (hconv : Convex ℝ K_set) {μ : ℝ}
    (hμ : ∀ x ∈ K_set, ∀ v : ParamSpace F,
      μ * ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2 ≤ ⟪v, momentJacobianCLM Φ a b x ε v⟫_ℝ)
    {θ θ' : ParamSpace F} (hθ : θ ∈ K_set) (hθ' : θ' ∈ K_set) :
    μ * ‖(offGaugeSubspace Φ).starProjection (θ - θ')‖ ^ 2 ≤
      ⟪featureMomentMap Φ a b ε θ - featureMomentMap Φ a b ε θ', θ - θ'⟫_ℝ := by
  let v := θ - θ'
  let γ : ℝ → ParamSpace F := fun t ↦ (1 - t) • θ' + t • θ
  let φ : ℝ → ℝ := fun t ↦ ⟪featureMomentMap Φ a b ε (γ t), v⟫_ℝ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K_set := fun t ht ↦
    hconv hθ' hθ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have heq : γ = fun s : ℝ ↦ θ' + s • v := by ext s i; simp [γ, v]; ring
    rw [heq]; exact (((hasDerivAt_id t).smul_const v).const_add θ').congr_deriv (one_smul ℝ v)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪v, momentJacobianCLM Φ a b (γ t) ε v⟫_ℝ t := fun t ↦ by
    have heq : φ = fun s : ℝ ↦ (innerSL ℝ v) (featureMomentMap Φ a b ε (γ s)) := by
      ext s; exact real_inner_comm _ _
    rw [heq]
    have h := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((hasFDerivAt_featureMomentMap Φ hab hε (γ t)).comp_hasDerivAt t (hγ_deriv t))
    exact h.congr_deriv (by rw [coe_innerSL_apply])
  have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪v, momentJacobianCLM Φ a b (γ t) ε v⟫_ℝ)
      MeasureTheory.volume 0 1 := by
    have hcont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (continuous_const.inner
      (((continuous_momentJacobianCLM Φ hab hε).comp hcont_γ).clm_apply
        continuous_const)).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, ⟪v, momentJacobianCLM Φ a b (γ t) ε v⟫_ℝ = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t) hint
  have hφ_sub : φ 1 - φ 0 = ⟪featureMomentMap Φ a b ε θ - featureMomentMap Φ a b ε θ', v⟫_ℝ := by
    have h1 : γ 1 = θ := by simp [γ]
    have h0 : γ 0 = θ' := by simp [γ]
    change ⟪featureMomentMap Φ a b ε (γ 1), v⟫_ℝ - ⟪featureMomentMap Φ a b ε (γ 0), v⟫_ℝ = _
    rw [h1, h0, inner_sub_left]
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    intervalIntegrable_const hint (fun t ht ↦ hμ (γ t) (hγ_mem t ht) v)
  have hconst : ∫ _ in (0 : ℝ)..1, μ * ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2 =
      μ * ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2 := by simp
  rw [hftc, hφ_sub, hconst] at hmono
  exact hmono

private theorem reverse_lipschitz_and_inv_of_strongMonotone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E → E} {S : Set E} {γ : ℝ} (hγ : 0 < γ)
    (hmono : ∀ x ∈ S, ∀ y ∈ S, γ * ‖x - y‖ ^ 2 ≤ ⟪M x - M y, x - y⟫_ℝ) :
    (∀ x ∈ S, ∀ y ∈ S, γ * ‖x - y‖ ≤ ‖M x - M y‖) ∧
      Set.InjOn M S ∧
      (∀ x ∈ S, Function.invFunOn M S (M x) = x) ∧
      (∀ y₁ ∈ M '' S, ∀ y₂ ∈ M '' S,
        ‖Function.invFunOn M S y₁ - Function.invFunOn M S y₂‖ ≤ γ⁻¹ * ‖y₁ - y₂‖) := by
  have hrev : ∀ x ∈ S, ∀ y ∈ S, γ * ‖x - y‖ ≤ ‖M x - M y‖ := by
    intro x hx y hy; rcases eq_or_ne x y with rfl | hxy; · simp
    have hn : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have h1 := hmono x hx y hy; have h2 := real_inner_le_norm (M x - M y) (x - y)
    nlinarith
  have hinj : Set.InjOn M S := by
    intro x hx y hy heq
    have h1 := hrev x hx y hy; rw [heq, sub_self, norm_zero] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  have hleft : ∀ x ∈ S, Function.invFunOn M S (M x) = x := fun _ hx ↦
    hinj.leftInvOn_invFunOn hx
  have hinv_lip : ∀ y₁ ∈ M '' S, ∀ y₂ ∈ M '' S,
      ‖Function.invFunOn M S y₁ - Function.invFunOn M S y₂‖ ≤ γ⁻¹ * ‖y₁ - y₂‖ := by
    rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩
    rw [hleft x₁ hx₁, hleft x₂ hx₂, inv_mul_eq_div, le_div_iff₀' hγ]
    exact hrev x₁ hx₁ x₂ hx₂
  exact ⟨hrev, hinj, hleft, hinv_lip⟩

private theorem planMin_image_pos_of_isCompact
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ x, 0 < f x) {S : Set X} (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    0 < sInf (f '' S) := by
  obtain ⟨x₀, _, hx₀_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
  exact lt_of_lt_of_le (hf_pos x₀)
    (le_csInf (hS_ne.image f) (by rintro _ ⟨x, hx, rfl⟩; exact hx₀_min hx))

private theorem qSpace_lipschitz_le {π_min ε lam γ opNorm : ℝ}
    (hpi : 0 < π_min) (hε : 0 < ε) (hlam : 0 < lam) (hop : 0 ≤ opNorm)
    (hγ : (π_min / ε) * lam ≤ γ) :
    opNorm * γ⁻¹ ≤ (ε * opNorm) / (π_min * lam) := by
  have hden : 0 < (π_min / ε) * lam := mul_pos (div_pos hpi hε) hlam
  have hinv : γ⁻¹ ≤ ε / (π_min * lam) :=
    (inv_anti₀ hden hγ).trans_eq (by field_simp)
  calc opNorm * γ⁻¹ ≤ opNorm * (ε / (π_min * lam)) := mul_le_mul_of_nonneg_left hinv hop
    _ = (ε * opNorm) / (π_min * lam) := by ring

private theorem qSpace_inv_lipschitz_aux {E : Type*} [NormedAddCommGroup E]
    {M : E → E} {Q : E → Mat K} {proj : ParamSpace F → E}
    {S : Set E} {γ opNorm : ℝ} (hγ : 0 < γ)
    (hM_eq : ∀ x, proj (qMomentMap Φ a (Q x)) = M x)
    (hM_lip : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖M x₁ - M x₂‖ ≤ opNorm * frobNorm (Q x₁ - Q x₂))
    (hleft : ∀ x ∈ S, Function.invFunOn M S (M x) = x)
    (hinv_lip : ∀ y₁ ∈ M '' S, ∀ y₂ ∈ M '' S,
      ‖Function.invFunOn M S y₁ - Function.invFunOn M S y₂‖ ≤ γ⁻¹ * ‖y₁ - y₂‖) :
    let Ψ_Q := fun q ↦ Function.invFunOn M S (proj (qMomentMap Φ a q))
    (∀ x ∈ S, Ψ_Q (Q x) = x) ∧
      (∀ q₁ ∈ Q '' S, ∀ q₂ ∈ Q '' S,
        ‖Ψ_Q q₁ - Ψ_Q q₂‖ ≤ (opNorm * γ⁻¹) * frobNorm (q₁ - q₂)) := by
  refine ⟨fun x hx ↦ by simp [hM_eq x, hleft x hx], ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  simp only [hM_eq]
  calc ‖Function.invFunOn M S (M x₁) - Function.invFunOn M S (M x₂)‖
      ≤ γ⁻¹ * ‖M x₁ - M x₂‖ :=
        hinv_lip _ (Set.mem_image_of_mem _ hx₁) _ (Set.mem_image_of_mem _ hx₂)
    _ ≤ γ⁻¹ * (opNorm * frobNorm (Q x₁ - Q x₂)) :=
        mul_le_mul_of_nonneg_left (hM_lip x₁ hx₁ x₂ hx₂) (inv_pos.mpr hγ).le
    _ = (opNorm * γ⁻¹) * frobNorm (Q x₁ - Q x₂) := by ring

/-- **Theorem 6.1(a) (`thm:T3`, off-gauge subspace form)**: local strong monotonicity and
inverse Lipschitz stability of `M` and `Q ↦ θ` on any compact convex subset `K_set` of
`offGaugeSubspace Φ = (𝒩_Φ)^⊥` (`offGaugeSubspace Φ ≠ ⊥`). -/
theorem thm_T3_local_offGauge (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (hne_sub : offGaugeSubspace Φ ≠ ⊥)
    {K_set : Set (offGaugeSubspace Φ)} (hK_comp : IsCompact K_set)
    (hK_conv : Convex ℝ K_set) (hK_ne : K_set.Nonempty) :
    let π_min_K := sInf ((fun θ : offGaugeSubspace Φ ↦
      planMin (sinkhornPlan (paramCost Φ θ.1) a b ε)) '' K_set)
    let γ_K := sInf ((fun θ : offGaugeSubspace Φ ↦
      minSingularValue (offGaugeMomentJacobianCLM Φ a b θ ε)) '' K_set)
    let Ψ_M := Function.invFunOn (offGaugeMomentMap Φ a b ε) K_set
    let Ψ_Q := offGaugeQSpaceInvMap Φ a b ε K_set
    let L_K := ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖ * γ_K⁻¹
    0 < π_min_K ∧
      (π_min_K / ε) * lambdaMinPos Φ ≤ γ_K ∧
      0 < γ_K ∧
      (∀ θ ∈ K_set, ∀ θ' ∈ K_set,
        γ_K * ‖θ - θ'‖ ^ 2 ≤
          ⟪offGaugeMomentMap Φ a b ε θ - offGaugeMomentMap Φ a b ε θ', θ - θ'⟫_ℝ) ∧
      (∀ θ ∈ K_set, ∀ θ' ∈ K_set,
        γ_K * ‖θ - θ'‖ ≤ ‖offGaugeMomentMap Φ a b ε θ - offGaugeMomentMap Φ a b ε θ'‖) ∧
      Set.InjOn (offGaugeMomentMap Φ a b ε) K_set ∧
      (∀ θ ∈ K_set, Ψ_M (offGaugeMomentMap Φ a b ε θ) = θ) ∧
      (∀ y₁ ∈ (offGaugeMomentMap Φ a b ε) '' K_set,
        ∀ y₂ ∈ (offGaugeMomentMap Φ a b ε) '' K_set,
        ‖Ψ_M y₁ - Ψ_M y₂‖ ≤ γ_K⁻¹ * ‖y₁ - y₂‖) ∧
      (∀ θ ∈ K_set, Ψ_Q (paramCondOp Φ a b θ.1 ε) = θ) ∧
      (∀ q₁ ∈ (fun θ : offGaugeSubspace Φ ↦ paramCondOp Φ a b θ.1 ε) '' K_set,
        ∀ q₂ ∈ (fun θ : offGaugeSubspace Φ ↦ paramCondOp Φ a b θ.1 ε) '' K_set,
        ‖Ψ_Q q₁ - Ψ_Q q₂‖ ≤ L_K * frobNorm (q₁ - q₂)) ∧
      L_K ≤ (ε * ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖) /
        (π_min_K * lambdaMinPos Φ) := by
  have := hab.neZero_K
  have : Nonempty (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) :=
    Fin.pos_iff_nonempty.mp
      (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne_sub))
  intro π_min_K γ_K Ψ_M Ψ_Q L_K
  have hpi_pos : 0 < π_min_K := planMin_image_pos_of_isCompact
    ((continuous_planMin_sinkhornPlan_paramCost Φ hab hε).comp continuous_subtype_val)
    (fun θ ↦ planMin_sinkhornPlan_pos (paramCost Φ θ.1) hab hε) hK_comp hK_ne
  have hpi_bdd : BddBelow ((fun θ : offGaugeSubspace Φ ↦
      planMin (sinkhornPlan (paramCost Φ θ.1) a b ε)) '' K_set) :=
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact (planMin_sinkhornPlan_pos (paramCost Φ θ.1) hab hε).le⟩
  have hγ_ge : (π_min_K / ε) * lambdaMinPos Φ ≤ γ_K := by
    refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (csInf_le hpi_bdd ⟨θ, hθ, rfl⟩) hε.le)
      (lambdaMinPos_nonneg Φ)).trans
      (minSingularValue_offGaugeMomentJacobianCLM_ge Φ hab hε θ hne_sub)
  have hγ_pos : 0 < γ_K := lt_of_lt_of_le
    (mul_pos (div_pos hpi_pos hε) (lambdaMinPos_pos Φ hne_sub)) hγ_ge
  have hγ_bdd : BddBelow ((fun θ : offGaugeSubspace Φ ↦
      minSingularValue (offGaugeMomentJacobianCLM Φ a b θ ε)) '' K_set) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; dsimp only; rw [minSingularValue_def]; exact Real.sqrt_nonneg _⟩
  have hmono : ∀ θ ∈ K_set, ∀ θ' ∈ K_set,
      γ_K * ‖θ - θ'‖ ^ 2 ≤
        ⟪offGaugeMomentMap Φ a b ε θ - offGaugeMomentMap Φ a b ε θ', θ - θ'⟫_ℝ := by
    intro θ hθ θ' hθ'
    have hpt : ∀ x ∈ (Subtype.val '' K_set : Set (ParamSpace F)), ∀ v : ParamSpace F,
        γ_K * ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2 ≤
          ⟪v, momentJacobianCLM Φ a b x ε v⟫_ℝ := by
      rintro _ ⟨x, hx, rfl⟩ v
      let vp : offGaugeSubspace Φ := (offGaugeSubspace Φ).orthogonalProjectionOnto v
      have hvp_coe : (vp : ParamSpace F) = (offGaugeSubspace Φ).starProjection v := rfl
      obtain ⟨z, hz⟩ : (vp : ParamSpace F) ∈
          LinearMap.range (offGaugeBasisIsometry Φ).toLinearMap :=
        (range_offGaugeBasisIsometry Φ).symm ▸ vp.2
      change offGaugeBasisIsometry Φ z = (vp : ParamSpace F) at hz
      have hdiff_ker : v - (vp : ParamSpace F) ∈ gaugeKernel Φ := by
        rw [hvp_coe, ← Submodule.orthogonal_orthogonal (gaugeKernel Φ), ← offGaugeSubspace_def]
        exact Submodule.sub_starProjection_mem_orthogonal v
      have hJ_ker : ∀ w ∈ gaugeKernel Φ, momentJacobianCLM Φ a b x.1 ε w = 0 := fun w hw ↦ by
        rw [momentJacobianCLM_apply, (planSensitivityCLM_eq_zero_iff hab hε (featureCLM Φ w)).mpr
          (vecTangentProjCLM_eq_zero_iff.mpr (mem_gaugeKernel_iff_featureCLM.mp hw)), map_zero]
      have hinner_v : ⟪v, momentJacobianCLM Φ a b x.1 ε v⟫_ℝ =
          ⟪(vp : ParamSpace F), momentJacobianCLM Φ a b x.1 ε (vp : ParamSpace F)⟫_ℝ := by
        have hsub : v = (vp : ParamSpace F) + (v - (vp : ParamSpace F)) := by abel
        conv_lhs => rw [hsub]
        rw [map_add, hJ_ker _ hdiff_ker, add_zero, inner_add_left]
        have h0 : ⟪v - (vp : ParamSpace F), momentJacobianCLM Φ a b x.1 ε vp⟫_ℝ = 0 := by
          rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right,
            momentJacobianCLM_adjoint, hJ_ker _ hdiff_ker, inner_zero_right]
        rw [h0, add_zero]
      have hinner_z : ⟪(vp : ParamSpace F), momentJacobianCLM Φ a b x.1 ε (vp : ParamSpace F)⟫_ℝ =
          ⟪z, offGaugeMomentJacobianCLM Φ a b x ε z⟫_ℝ := by
        rw [← hz, offGaugeMomentJacobianCLM_apply, ← LinearIsometry.coe_toContinuousLinearMap,
          ContinuousLinearMap.adjoint_inner_right]
      have hquad := minSingularValue_mul_norm_sq_le_of_selfAdjoint_nonneg
        (offGaugeMomentJacobianCLM Φ a b x ε)
        (by
          rw [offGaugeMomentJacobianCLM_def, ContinuousLinearMap.adjoint_comp,
            ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
            momentJacobianCLM_adjoint, ContinuousLinearMap.comp_assoc])
        (fun w ↦ by
          rw [offGaugeMomentJacobianCLM_apply, ← LinearIsometry.coe_toContinuousLinearMap,
            ContinuousLinearMap.adjoint_inner_right]
          exact inner_momentJacobianCLM_nonneg Φ hab hε x.1 (offGaugeBasisIsometry Φ w)) z
      have hznorm : ‖z‖ = ‖(offGaugeSubspace Φ).starProjection v‖ := by
        rw [← (offGaugeBasisIsometry Φ).norm_map z, hz, hvp_coe]
      rw [hinner_v, hinner_z, ← hznorm]
      exact (mul_le_mul_of_nonneg_right (csInf_le hγ_bdd ⟨x, hx, rfl⟩) (sq_nonneg _)).trans hquad
    have hftc := strongMonotone_segment_ftc Φ hab hε
      (hK_conv.linear_image (offGaugeSubspace Φ).subtype) hpt
      (Set.mem_image_of_mem _ hθ) (Set.mem_image_of_mem _ hθ')
    have hproj_diff : (offGaugeSubspace Φ).starProjection (θ.1 - θ'.1) = θ.1 - θ'.1 :=
      Submodule.starProjection_eq_self_iff.mpr ((offGaugeSubspace Φ).sub_mem θ.2 θ'.2)
    rw [inner_offGaugeMomentMap_sub hab, ← Submodule.norm_coe, Submodule.coe_sub]
    change γ_K * ‖(offGaugeSubspace Φ).starProjection (θ.1 - θ'.1)‖ ^ 2 ≤
      ⟪featureMomentMap Φ a b ε θ.1 - featureMomentMap Φ a b ε θ'.1, θ.1 - θ'.1⟫_ℝ at hftc
    rwa [hproj_diff] at hftc
  obtain ⟨hrev, hinj, hleft, hinv_lip⟩ := reverse_lipschitz_and_inv_of_strongMonotone hγ_pos hmono
  obtain ⟨hq_left, hq_lip⟩ := qSpace_inv_lipschitz_aux (Φ := Φ) (a := a)
    (proj := fun v ↦ (offGaugeSubspace Φ).orthogonalProjectionOnto v) hγ_pos
    (fun θ ↦ by rw [qMomentMap_paramCondOp Φ hab θ.1 ε, ← offGaugeMomentMap_def])
    (fun θ₁ _ θ₂ _ ↦ by
      rw [norm_offGaugeMomentMap_sub hab, ← qMomentMap_paramCondOp Φ hab θ₁.1 ε,
        ← qMomentMap_paramCondOp Φ hab θ₂.1 ε]
      exact norm_qMomentMap_sub_le Φ a _ _) hleft hinv_lip
  exact ⟨hpi_pos, hγ_ge, hγ_pos, hmono, hrev, hinj, hleft, hinv_lip, hq_left, hq_lip,
    qSpace_lipschitz_le hpi_pos hε (lambdaMinPos_pos Φ hne_sub) (norm_nonneg _) hγ_ge⟩

/-- **Theorem 6.1(a) (`thm:T3`, quotient-space form)**: local strong monotonicity and inverse
Lipschitz stability on any compact convex subset `K_set ⊆ ParamSpace F ⧸ gaugeKernel Φ`. -/
theorem thm_T3_local_quotient (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (hne_sub : offGaugeSubspace Φ ≠ ⊥)
    {K_set : Set (ParamSpace F ⧸ gaugeKernel Φ)} (hK_comp : IsCompact K_set)
    (hK_conv : Convex ℝ K_set) (hK_ne : K_set.Nonempty) :
    let e := quotEquivOffGauge Φ
    let π_min_K := sInf ((fun q ↦ planMin (quotSinkhornPlan Φ a b ε q)) '' K_set)
    let γ_K := sInf ((fun q ↦
      minSingularValue (offGaugeMomentJacobianCLM Φ a b (e q) ε)) '' K_set)
    let Ψ_M := Function.invFunOn (quotFeatureMomentMap Φ a b ε) K_set
    let Ψ_Q := quotQSpaceInvMap Φ a b ε K_set
    let L_K := ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖ * γ_K⁻¹
    0 < π_min_K ∧
      (π_min_K / ε) * lambdaMinPos Φ ≤ γ_K ∧
      0 < γ_K ∧
      (∀ q ∈ K_set, ∀ q' ∈ K_set,
        γ_K * ‖q - q'‖ ^ 2 ≤
          ⟪quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q', q - q'⟫_ℝ) ∧
      (∀ q ∈ K_set, ∀ q' ∈ K_set,
        γ_K * ‖q - q'‖ ≤ ‖quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q'‖) ∧
      Set.InjOn (quotFeatureMomentMap Φ a b ε) K_set ∧
      (∀ q ∈ K_set, Ψ_M (quotFeatureMomentMap Φ a b ε q) = q) ∧
      (∀ y₁ ∈ (quotFeatureMomentMap Φ a b ε) '' K_set,
        ∀ y₂ ∈ (quotFeatureMomentMap Φ a b ε) '' K_set,
        ‖Ψ_M y₁ - Ψ_M y₂‖ ≤ γ_K⁻¹ * ‖y₁ - y₂‖) ∧
      (∀ q ∈ K_set, Ψ_Q (quotParamCondOp Φ hab hε q) = q) ∧
      (∀ q₁ ∈ (fun q ↦ quotParamCondOp Φ hab hε q) '' K_set,
        ∀ q₂ ∈ (fun q ↦ quotParamCondOp Φ hab hε q) '' K_set,
        ‖Ψ_Q q₁ - Ψ_Q q₂‖ ≤ L_K * frobNorm (q₁ - q₂)) ∧
      L_K ≤ (ε * ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖) /
        (π_min_K * lambdaMinPos Φ) := by
  intro e π_min_K γ_K Ψ_M Ψ_Q L_K
  let K_sub : Set (offGaugeSubspace Φ) := e '' K_set
  obtain ⟨hpi_pos, hγ_ge, hγ_pos, hmono_sub, _, _, _, _, _, _, hLK_le⟩ :=
    thm_T3_local_offGauge Φ hab hε hne_sub (hK_comp.image e.continuous)
      (hK_conv.linear_image e.toLinearEquiv.toLinearMap) (hK_ne.image e)
  have hpi_eq : sInf ((fun θ : offGaugeSubspace Φ ↦
      planMin (sinkhornPlan (paramCost Φ θ.1) a b ε)) '' K_sub) = π_min_K := by
    congr 1; ext r; simp [K_sub, e, quotSinkhornPlan_def]
  have hγ_eq : sInf ((fun θ : offGaugeSubspace Φ ↦
      minSingularValue (offGaugeMomentJacobianCLM Φ a b θ ε)) '' K_sub) = γ_K := by
    congr 1; ext r; simp [K_sub, e]
  rw [hpi_eq] at hpi_pos hγ_ge hLK_le
  rw [hγ_eq] at hγ_ge hγ_pos hmono_sub hLK_le
  have hmono : ∀ q ∈ K_set, ∀ q' ∈ K_set,
      γ_K * ‖q - q'‖ ^ 2 ≤
        ⟪quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q', q - q'⟫_ℝ := by
    intro q hq q' hq'
    have h1 := hmono_sub (e q) (Set.mem_image_of_mem e hq) (e q') (Set.mem_image_of_mem e hq')
    rw [inner_offGaugeMomentMap_sub hab] at h1
    rw [← map_sub e q q', e.norm_map] at h1
    rwa [inner_quotFeatureMomentMap_sub hab]
  have hrev : ∀ q ∈ K_set, ∀ q' ∈ K_set,
      γ_K * ‖q - q'‖ ≤ ‖quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q'‖ := by
    intro q hq q' hq'
    rcases eq_or_ne q q' with rfl | hne; · simp
    have hn : 0 < ‖q - q'‖ := by
      rw [← e.norm_map, map_sub]
      exact norm_sub_pos_iff.mpr fun h ↦ hne (e.injective h)
    have h1 := hmono q hq q' hq'
    have h2 := real_inner_le_norm
      (quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q') (q - q')
    set d := ‖q - q'‖
    set m := ‖quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q'‖
    nlinarith [h1, h2, hn]
  have hinj : Set.InjOn (quotFeatureMomentMap Φ a b ε) K_set := by
    intro q hq q' hq' heq
    have h1 := hrev q hq q' hq'; rw [heq, sub_self, norm_zero] at h1
    have hnorm0 : ‖e q - e q'‖ = 0 := by
      rw [← map_sub e q q', e.norm_map]
      have hle : γ_K * ‖q - q'‖ ≤ γ_K * 0 := by rw [mul_zero]; exact h1
      exact le_antisymm (le_of_mul_le_mul_left hle hγ_pos) (norm_nonneg _)
    exact e.injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  have hleft : ∀ q ∈ K_set, Function.invFunOn (quotFeatureMomentMap Φ a b ε) K_set
      (quotFeatureMomentMap Φ a b ε q) = q := fun _ hq ↦ hinj.leftInvOn_invFunOn hq
  have hinv_lip : ∀ y₁ ∈ (quotFeatureMomentMap Φ a b ε) '' K_set,
      ∀ y₂ ∈ (quotFeatureMomentMap Φ a b ε) '' K_set,
      ‖Function.invFunOn (quotFeatureMomentMap Φ a b ε) K_set y₁ -
          Function.invFunOn (quotFeatureMomentMap Φ a b ε) K_set y₂‖ ≤ γ_K⁻¹ * ‖y₁ - y₂‖ := by
    rintro y₁ ⟨q₁, hq₁, rfl⟩ y₂ ⟨q₂, hq₂, rfl⟩
    rw [hleft q₁ hq₁, hleft q₂ hq₂, inv_mul_eq_div, le_div_iff₀' hγ_pos]
    exact hrev q₁ hq₁ q₂ hq₂
  have hq_eq : ∀ q, (gaugeKernel Φ).mkQ (qMomentMap Φ a (quotParamCondOp Φ hab hε q)) =
      quotFeatureMomentMap Φ a b ε q := fun q ↦ by
    rw [quotParamCondOp_eq_condOp_quotSinkhornPlan Φ hab hε, quotSinkhornPlan_def,
      ← paramCondOp_def, qMomentMap_paramCondOp Φ hab, quotFeatureMomentMap_def]
  have hq_left : ∀ q ∈ K_set, Ψ_Q (quotParamCondOp Φ hab hε q) = q := fun q hq ↦ by
    simp [Ψ_Q, quotQSpaceInvMap, hq_eq q, hleft q hq]
  have hq_lip : ∀ q₁ ∈ (fun q ↦ quotParamCondOp Φ hab hε q) '' K_set,
      ∀ q₂ ∈ (fun q ↦ quotParamCondOp Φ hab hε q) '' K_set,
      ‖Ψ_Q q₁ - Ψ_Q q₂‖ ≤ L_K * frobNorm (q₁ - q₂) := by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    simp only [Ψ_Q, quotQSpaceInvMap, hq_eq]
    calc ‖Ψ_M (quotFeatureMomentMap Φ a b ε q₁) - Ψ_M (quotFeatureMomentMap Φ a b ε q₂)‖
        ≤ γ_K⁻¹ * ‖quotFeatureMomentMap Φ a b ε q₁ - quotFeatureMomentMap Φ a b ε q₂‖ :=
          hinv_lip _ (Set.mem_image_of_mem _ hq₁) _ (Set.mem_image_of_mem _ hq₂)
      _ ≤ γ_K⁻¹ * (‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖ *
            frobNorm (quotParamCondOp Φ hab hε q₁ - quotParamCondOp Φ hab hε q₂)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hγ_pos).le
          rw [norm_quotFeatureMomentMap_sub hab,
            ← qMomentMap_paramCondOp Φ hab ((quotEquivOffGauge Φ q₁).1) ε,
            ← qMomentMap_paramCondOp Φ hab ((quotEquivOffGauge Φ q₂).1) ε,
            paramCondOp_def, paramCondOp_def, ← quotSinkhornPlan_def, ← quotSinkhornPlan_def,
            ← quotParamCondOp_eq_condOp_quotSinkhornPlan Φ hab hε,
            ← quotParamCondOp_eq_condOp_quotSinkhornPlan Φ hab hε]
          exact norm_qMomentMap_sub_le Φ a _ _
      _ = L_K * frobNorm (quotParamCondOp Φ hab hε q₁ - quotParamCondOp Φ hab hε q₂) := by
          dsimp [L_K]; ring
  exact ⟨hpi_pos, hγ_ge, hγ_pos, hmono, hrev, hinj, hleft, hinv_lip, hq_left, hq_lip, hLK_le⟩

/-- **Theorem 6.1(a) (`thm:T3`, full-rank `ParamSpace F` form)**: local strong monotonicity and
inverse Lipschitz stability on any compact convex subset `K_set ⊆ ParamSpace F` under
`IsFullRankOffGauge Φ`. -/
theorem thm_T3_local [NeZero F] (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (hfull : IsFullRankOffGauge Φ)
    {K_set : Set (ParamSpace F)} (hK_comp : IsCompact K_set) (hK_conv : Convex ℝ K_set)
    (hK_ne : K_set.Nonempty) :
    let π_min_K := sInf ((fun θ ↦ planMin (sinkhornPlan (paramCost Φ θ) a b ε)) '' K_set)
    let γ_K := sInf ((fun θ ↦ minSingularValue (momentJacobianCLM Φ a b θ ε)) '' K_set)
    let Ψ_M := Function.invFunOn (featureMomentMap Φ a b ε) K_set
    let Ψ_Q := qSpaceInvMap Φ a b ε K_set
    let L_K := ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖ * γ_K⁻¹
    0 < π_min_K ∧
      (π_min_K / ε) * (cleanedGram Φ).lambdaMin ≤ γ_K ∧
      0 < γ_K ∧
      (∀ θ ∈ K_set, ∀ θ' ∈ K_set,
        γ_K * ‖θ - θ'‖ ^ 2 ≤
          ⟪featureMomentMap Φ a b ε θ - featureMomentMap Φ a b ε θ', θ - θ'⟫_ℝ) ∧
      (∀ θ ∈ K_set, ∀ θ' ∈ K_set,
        γ_K * ‖θ - θ'‖ ≤ ‖featureMomentMap Φ a b ε θ - featureMomentMap Φ a b ε θ'‖) ∧
      Set.InjOn (featureMomentMap Φ a b ε) K_set ∧
      (∀ θ ∈ K_set, Ψ_M (featureMomentMap Φ a b ε θ) = θ) ∧
      (∀ y₁ ∈ (featureMomentMap Φ a b ε) '' K_set,
        ∀ y₂ ∈ (featureMomentMap Φ a b ε) '' K_set,
        ‖Ψ_M y₁ - Ψ_M y₂‖ ≤ γ_K⁻¹ * ‖y₁ - y₂‖) ∧
      (∀ θ ∈ K_set, Ψ_Q (paramCondOp Φ a b θ ε) = θ) ∧
      (∀ q₁ ∈ (fun θ ↦ paramCondOp Φ a b θ ε) '' K_set,
        ∀ q₂ ∈ (fun θ ↦ paramCondOp Φ a b θ ε) '' K_set,
        ‖Ψ_Q q₁ - Ψ_Q q₂‖ ≤ L_K * frobNorm (q₁ - q₂)) ∧
      L_K ≤ (ε * ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖) /
        (π_min_K * (cleanedGram Φ).lambdaMin) := by
  have := hab.neZero_K
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero F)
  intro π_min_K γ_K Ψ_M Ψ_Q L_K
  have htop : offGaugeSubspace Φ = ⊤ := by
    rw [offGaugeSubspace_def, isFullRankOffGauge_iff.mp hfull, Submodule.bot_orthogonal_eq_top]
  have hpi_pos : 0 < π_min_K := planMin_image_pos_of_isCompact
    (continuous_planMin_sinkhornPlan_paramCost Φ hab hε)
    (fun θ ↦ planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε) hK_comp hK_ne
  have hpi_bdd : BddBelow ((fun θ ↦ planMin (sinkhornPlan (paramCost Φ θ) a b ε)) '' K_set) :=
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact (planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε).le⟩
  have hlam_pos : 0 < (cleanedGram Φ).lambdaMin := by
    rw [← lambdaMinPos_eq_lambdaMin_of_fullRank hfull]
    exact lambdaMinPos_pos Φ (htop ▸ top_ne_bot)
  have hγ_ge : (π_min_K / ε) * (cleanedGram Φ).lambdaMin ≤ γ_K := by
    refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (csInf_le hpi_bdd ⟨θ, hθ, rfl⟩) hε.le)
      hlam_pos.le).trans (minSingularValue_momentJacobianCLM_ge Φ hab hε θ)
  have hγ_pos : 0 < γ_K := lt_of_lt_of_le (mul_pos (div_pos hpi_pos hε) hlam_pos) hγ_ge
  have hγ_bdd : BddBelow ((fun θ ↦ minSingularValue (momentJacobianCLM Φ a b θ ε)) '' K_set) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; dsimp only; rw [minSingularValue_def]; exact Real.sqrt_nonneg _⟩
  have hmono : ∀ θ ∈ K_set, ∀ θ' ∈ K_set,
      γ_K * ‖θ - θ'‖ ^ 2 ≤
        ⟪featureMomentMap Φ a b ε θ - featureMomentMap Φ a b ε θ', θ - θ'⟫_ℝ := by
    intro θ hθ θ' hθ'
    have hpt : ∀ x ∈ K_set, ∀ v : ParamSpace F,
        γ_K * ‖(offGaugeSubspace Φ).starProjection v‖ ^ 2 ≤
          ⟪v, momentJacobianCLM Φ a b x ε v⟫_ℝ := by
      intro x hx v
      rw [Submodule.starProjection_eq_self_iff.mpr (htop ▸ Submodule.mem_top)]
      exact (mul_le_mul_of_nonneg_right (csInf_le hγ_bdd ⟨x, hx, rfl⟩) (sq_nonneg _)).trans
        (minSingularValue_mul_norm_sq_le_of_selfAdjoint_nonneg
          (momentJacobianCLM Φ a b x ε) (momentJacobianCLM_adjoint Φ a b x ε)
          (inner_momentJacobianCLM_nonneg Φ hab hε x) v)
    have hftc := strongMonotone_segment_ftc Φ hab hε hK_conv hpt hθ hθ'
    rwa [Submodule.starProjection_eq_self_iff.mpr (htop ▸ Submodule.mem_top)] at hftc
  obtain ⟨hrev, hinj, hleft, hinv_lip⟩ := reverse_lipschitz_and_inv_of_strongMonotone hγ_pos hmono
  obtain ⟨hq_left, hq_lip⟩ := qSpace_inv_lipschitz_aux (Φ := Φ) (a := a) (proj := id) hγ_pos
    (fun θ ↦ qMomentMap_paramCondOp Φ hab θ ε)
    (fun θ₁ _ θ₂ _ ↦ by
      rw [← qMomentMap_paramCondOp Φ hab θ₁ ε, ← qMomentMap_paramCondOp Φ hab θ₂ ε]
      exact norm_qMomentMap_sub_le Φ a _ _) hleft hinv_lip
  exact ⟨hpi_pos, hγ_ge, hγ_pos, hmono, hrev, hinj, hleft, hinv_lip, hq_left, hq_lip,
    qSpace_lipschitz_le hpi_pos hε hlam_pos (norm_nonneg _) hγ_ge⟩

/-- **Assumption 6.5 (`asm:pos`)**: compact convex domain `Θ ⊆ ParamSpace F ⧸ gaugeKernel Φ` with
uniformly positive Sinkhorn entries `π_min > 0` and positive off-gauge Gram eigenvalue
`λ_min^+(Σ) > 0`. -/
def IsCompactUniformDomain (Φ : Fin F → Mat K) (a b : Fin K → ℝ) (ε : ℝ)
    (Θ : Set (ParamSpace F ⧸ gaugeKernel Φ)) : Prop :=
  IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧
    0 < sInf ((fun q ↦ planMin (quotSinkhornPlan Φ a b ε q)) '' Θ) ∧
    offGaugeSubspace Φ ≠ ⊥ ∧ 0 < lambdaMinPos Φ

@[simp, grind =] theorem isCompactUniformDomain_iff (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (ε : ℝ) (Θ : Set (ParamSpace F ⧸ gaugeKernel Φ)) :
    IsCompactUniformDomain Φ a b ε Θ ↔
      IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧
        0 < sInf ((fun q ↦ planMin (quotSinkhornPlan Φ a b ε q)) '' Θ) ∧
        offGaugeSubspace Φ ≠ ⊥ ∧ 0 < lambdaMinPos Φ := by rfl

theorem isCompactUniformDomain_of_isCompact_convex_nonempty (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (hne_sub : offGaugeSubspace Φ ≠ ⊥)
    {Θ : Set (ParamSpace F ⧸ gaugeKernel Φ)} (hΘ_comp : IsCompact Θ)
    (hΘ_conv : Convex ℝ Θ) (hΘ_ne : Θ.Nonempty) :
    IsCompactUniformDomain Φ a b ε Θ := by
  have := hab.neZero_K
  exact ⟨hΘ_comp, hΘ_conv, hΘ_ne,
    planMin_image_pos_of_isCompact (continuous_planMin_quotSinkhornPlan hab hε)
      (fun q ↦ by
        rw [quotSinkhornPlan_def]
        exact planMin_sinkhornPlan_pos (paramCost Φ ((quotEquivOffGauge Φ q).1)) hab hε)
      hΘ_comp hΘ_ne,
    hne_sub, lambdaMinPos_pos Φ hne_sub⟩

/-- **Theorem 6.1(b) (`thm:T3`, global quotient-space form under Assumption `asm:pos`)**:
uniform strong monotonicity, moment-map inverse Lipschitz modulus `L = γ⁻¹`, and `Q`-space
inverse Lipschitz bound `L_Θ` on a compact convex domain `Θ`. -/
theorem thm_T3_global_quotient (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) {Θ : Set (ParamSpace F ⧸ gaugeKernel Φ)}
    (hΘ : IsCompactUniformDomain Φ a b ε Θ) :
    let e := quotEquivOffGauge Φ
    let π_min := sInf ((fun q ↦ planMin (quotSinkhornPlan Φ a b ε q)) '' Θ)
    let γ := sInf ((fun q ↦
      minSingularValue (offGaugeMomentJacobianCLM Φ a b (e q) ε)) '' Θ)
    let L := γ⁻¹
    let Ψ_M := Function.invFunOn (quotFeatureMomentMap Φ a b ε) Θ
    let Ψ_Q := quotQSpaceInvMap Φ a b ε Θ
    let L_Θ := ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖ * γ⁻¹
    (π_min / ε) * lambdaMinPos Φ ≤ γ ∧
      0 < γ ∧
      L ≤ ε / (π_min * lambdaMinPos Φ) ∧
      (∀ q ∈ Θ, ∀ q' ∈ Θ,
        γ * ‖q - q'‖ ^ 2 ≤
          ⟪quotFeatureMomentMap Φ a b ε q - quotFeatureMomentMap Φ a b ε q', q - q'⟫_ℝ) ∧
      (∀ y₁ ∈ (quotFeatureMomentMap Φ a b ε) '' Θ,
        ∀ y₂ ∈ (quotFeatureMomentMap Φ a b ε) '' Θ,
        ‖Ψ_M y₁ - Ψ_M y₂‖ ≤ L * ‖y₁ - y₂‖) ∧
      (∀ q ∈ Θ, Ψ_Q (quotParamCondOp Φ hab hε q) = q) ∧
      (∀ q₁ ∈ (fun q ↦ quotParamCondOp Φ hab hε q) '' Θ,
        ∀ q₂ ∈ (fun q ↦ quotParamCondOp Φ hab hε q) '' Θ,
        ‖Ψ_Q q₁ - Ψ_Q q₂‖ ≤ L_Θ * frobNorm (q₁ - q₂)) ∧
      L_Θ ≤ (ε * ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖) /
        (π_min * lambdaMinPos Φ) := by
  rcases hΘ with ⟨hΘ_comp, hΘ_conv, hΘ_ne, hpi_pos, hne_sub, hlam_pos⟩
  obtain ⟨_, hγ_ge, hγ_pos, hmono, _, _, _, hinv_lip, hq_left, hq_lip, hL_le⟩ :=
    thm_T3_local_quotient Φ hab hε hne_sub hΘ_comp hΘ_conv hΘ_ne
  have hL_bound := by simpa using qSpace_lipschitz_le hpi_pos hε hlam_pos zero_le_one hγ_ge
  exact ⟨hγ_ge, hγ_pos, hL_bound, hmono, hinv_lip, hq_left, hq_lip, hL_le⟩

/-- **Theorem 6.1(b) (`thm:T3`, global full-rank `ParamSpace F` form)**: uniform strong
monotonicity and `Q`-space inverse Lipschitz bound on compact convex `Θ ⊆ ParamSpace F`. -/
theorem thm_T3_global [NeZero F] (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (hfull : IsFullRankOffGauge Φ)
    {Θ : Set (ParamSpace F)} (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ_ne : Θ.Nonempty) :
    let π_min := sInf ((fun θ ↦ planMin (sinkhornPlan (paramCost Φ θ) a b ε)) '' Θ)
    let γ := sInf ((fun θ ↦ minSingularValue (momentJacobianCLM Φ a b θ ε)) '' Θ)
    let L := γ⁻¹
    let Ψ_M := Function.invFunOn (featureMomentMap Φ a b ε) Θ
    let Ψ_Q := qSpaceInvMap Φ a b ε Θ
    let L_Θ := ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖ * γ⁻¹
    0 < π_min ∧
      (π_min / ε) * (cleanedGram Φ).lambdaMin ≤ γ ∧
      0 < γ ∧
      L ≤ ε / (π_min * (cleanedGram Φ).lambdaMin) ∧
      (∀ θ ∈ Θ, ∀ θ' ∈ Θ,
        γ * ‖θ - θ'‖ ^ 2 ≤
          ⟪featureMomentMap Φ a b ε θ - featureMomentMap Φ a b ε θ', θ - θ'⟫_ℝ) ∧
      (∀ y₁ ∈ (featureMomentMap Φ a b ε) '' Θ,
        ∀ y₂ ∈ (featureMomentMap Φ a b ε) '' Θ,
        ‖Ψ_M y₁ - Ψ_M y₂‖ ≤ L * ‖y₁ - y₂‖) ∧
      (∀ θ ∈ Θ, Ψ_Q (paramCondOp Φ a b θ ε) = θ) ∧
      (∀ q₁ ∈ (fun θ ↦ paramCondOp Φ a b θ ε) '' Θ,
        ∀ q₂ ∈ (fun θ ↦ paramCondOp Φ a b θ ε) '' Θ,
        ‖Ψ_Q q₁ - Ψ_Q q₂‖ ≤ L_Θ * frobNorm (q₁ - q₂)) ∧
      L_Θ ≤ (ε * ‖(featureCLM Φ).adjoint.comp (invRowScaleCLM a)‖) /
        (π_min * (cleanedGram Φ).lambdaMin) := by
  have := hab.neZero_K
  obtain ⟨hpi_pos, hγ_ge, hγ_pos, hmono, _, _, _, hinv_lip, hq_left, hq_lip, hL_le⟩ :=
    thm_T3_local Φ hab hε hfull hΘ_comp hΘ_conv hΘ_ne
  have hlam_pos : 0 < (cleanedGram Φ).lambdaMin := by
    rw [← lambdaMinPos_eq_lambdaMin_of_fullRank hfull]
    refine lambdaMinPos_pos Φ ?_
    rw [offGaugeSubspace_def, isFullRankOffGauge_iff.mp hfull, Submodule.bot_orthogonal_eq_top]
    exact top_ne_bot
  have hL_bound := by simpa using qSpace_lipschitz_le hpi_pos hε hlam_pos zero_le_one hγ_ge
  exact ⟨hpi_pos, hγ_ge, hγ_pos, hL_bound, hmono, hinv_lip, hq_left, hq_lip, hL_le⟩


end Papers.arxiv_2608_13201

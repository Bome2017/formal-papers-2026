module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Ahmad Edalatpanah, "The Awareness
   Logic of Ambiguity (ALA): Triadic Interpretive States and Their Structure-Preserving
   Operational Core", arXiv:2608.15093 (v1), https://arxiv.org/abs/2608.15093v1, DOI:
   https://doi.org/10.22105/jfea.2026.582827.2294. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15093.ScalarProjection
public import Mathlib.Data.Fin.VecNotation

/-!
# Operational Diagnostics, Clinical Stress Testing, and Projection Separation

This module formalizes Section 10 and Appendix A of Edalatpanah's *The Awareness Logic of
Ambiguity (ALA)* (`arXiv:2608.15093v1`), covering the role-accounting limitation of fixed
bivariate support--quality representations, the clinical support--permission stress test, the
restraint-sensitive projection family and threshold calibration, role-separated context
perturbation diagnostics, linear projection separation and equalizing weight sets over the open
probability simplex $\Delta_+^2$, and coordinate-deletion role collapse.

## Main declarations

- `bivariate_role_accounting_equal`, `bivariate_distinction_requires_role_shift`,
  `ala_distinguishes_restraint_shift`, `bivariate_role_accounting_limitation`: role-accounting
  limitation of fixed bivariate support--quality representations compared with triadic ALA states.
- `clinicalFollowUpState`, `clinicalInterventionState`, `clinical_contrast_bivariate_limitation`:
  the clinical follow-up and invasive-intervention contrast $A_F = (0.94, 0.90, 0.15)$ versus
  $A_I = (0.94, 0.90, 0.95)$ with $A_I \prec_{\mathcal{A}} A_F$.
- `restraintFamilyProj`, `coe_restraintFamilyProj`, `isWeaklyAdmissible_restraintFamilyProj`,
  `restraintFamilyProj_eq_weightedProj`, `isStrictlyAdmissible_restraintFamilyProj`: the
  restraint-sensitive scalar interface family
  $\phi_\alpha(A) = (1 - \alpha)(\eta_\theta \theta_A + \eta_\sigma \sigma_A) +
  \alpha(1 - \gamma_A)$.
- `restraintFamilyProj_eq_sub`, `restraintFamilyProj_le_threshold_iff`,
  `calibrationThreshold_mem_Icc`, `clinical_stress_test_calibration`: commitment-threshold
  calibration of $\alpha$ and exact verification of the clinical stress-test readout values
  $0.878$ and $0.398$ under $w = (0.20, 0.20, 0.60)$.
- `roleFactorized_context_perturbation`: invariance of valuation $\theta_A$ and monotonicity of
  contextual alignment $\sigma_A$ under purely contextual degradation for role-factorized
  assessments.
- `positiveLinearProjSet`, `weightedProj_eq_iff_linear_diff`, `eq_of_forall_weightedProj_eq`,
  `forall_weightedProj_eq_iff`, `equalizingWeights`,
  `equalizingWeights_nonempty_iff_incomparable`: projection diagnostics over
  $\Phi_{\mathrm{lin}}$, universal indiscernibility equivalence with exact ALA state equality,
  and characterization of nonemptiness of the equalizing weight set $\Omega(A, B)$ by cognitive
  incomparability.
- `not_injective_deleteTheta`, `not_injective_deleteSigma`, `not_injective_deleteGamma`,
  `not_injective_weightedProj`, `exists_weightedProj_eq_sup_ne`: non-injectivity and role collapse
  under single-coordinate deletion and scalar projection.

## Source correspondence

From `ALA_arXiv_mathGM_FINAL.tex` (`arXiv:2608.15093v1`):

- Section 10.2--10.3:
  `bivariate_role_accounting_equal`, `bivariate_distinction_requires_role_shift`,
  `ala_distinguishes_restraint_shift`, `bivariate_role_accounting_limitation`,
  `clinicalFollowUpState`, `clinicalInterventionState`, `clinical_contrast_bivariate_limitation`.
- Section 10.3 (Restraint-sensitive projection family and Remark on calibration from a commitment
  threshold): `restraintFamilyProj`, `coe_restraintFamilyProj`,
  `isWeaklyAdmissible_restraintFamilyProj`, `restraintFamilyProj_eq_weightedProj`,
  `isStrictlyAdmissible_restraintFamilyProj`, `restraintFamilyProj_eq_sub`,
  `restraintFamilyProj_le_threshold_iff`, `calibrationThreshold_mem_Icc`,
  `clinical_stress_test_calibration`.
- Appendix A.1: `roleFactorized_context_perturbation`.
- Appendix A.2: `positiveLinearProjSet`,
  `positiveLinearProjSet_subset_strictlyAdmissibleSet`, `weightedProj_eq_iff_linear_diff`,
  `eq_of_forall_weightedProj_eq`, `forall_weightedProj_eq_iff`, `equalizingWeights`,
  `mem_equalizingWeights_iff`, `mem_equalizingWeights_iff_linear_diff`, `equalizingWeights_symm`,
  `equalizingWeights_self`, `equalizingWeights_eq_empty_of_lt`,
  `equalizingWeights_nonempty_iff_incomparable`.
- Appendix A.3: `not_injective_deleteTheta`,
  `not_injective_deleteSigma`, `not_injective_deleteGamma`, `not_injective_weightedProj`,
  `exists_weightedProj_eq_sup_ne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15093

/-! ### Role-Accounting Limitation of Fixed Bivariate Representations -/

/-- If a fixed bivariate representation $\mathcal{F}(s) = (u(s), v(s))$ preserves its native
support and quality roles (so $u$ depends only on predicate-directed support and $v$ depends only
on evidential or contextual quality), then any two scenarios sharing the same support and quality
receive the identical bivariate representation $\mathcal{F}(s_1) = \mathcal{F}(s_2)$. -/
theorem bivariate_role_accounting_equal {S : Type*}
    (support quality : S → unitInterval) (u v : S → unitInterval)
    (hu : ∀ a b, support a = support b → u a = u b)
    (hv : ∀ a b, quality a = quality b → v a = v b)
    {s₁ s₂ : S} (hsup : support s₁ = support s₂) (hqual : quality s₁ = quality s₂) :
    (u s₁, v s₁) = (u s₂, v s₂) :=
  Prod.ext (hu s₁ s₂ hsup) (hv s₁ s₂ hqual)

/-- If a bivariate representation $\mathcal{F}(s) = (u(s), v(s))$ distinguishes two scenarios
$s_1, s_2$ internally ($\mathcal{F}(s_1) \ne \mathcal{F}(s_2)$), then at least one of its two
coordinates must differ across $s_1$ and $s_2$. -/
theorem bivariate_distinction_requires_role_shift {S : Type*}
    (u v : S → unitInterval) {s₁ s₂ : S} (hne : (u s₁, v s₁) ≠ (u s₂, v s₂)) :
    u s₁ ≠ u s₂ ∨ v s₁ ≠ v s₂ := by
  by_contra h
  push Not at h
  exact hne (Prod.ext h.1 h.2)

/-- A triadic ALA state representation $(\theta, \sigma, \gamma)$ internally distinguishes any two
scenarios whose epistemic restraint coordinates differ, regardless of whether support and quality
coincide. -/
theorem ala_distinguishes_restraint_shift {S : Type*}
    (support quality restraint : S → unitInterval) {s₁ s₂ : S}
    (hrest : restraint s₁ ≠ restraint s₂) :
    (⟨support s₁, quality s₁, restraint s₁⟩ : ALAState) ≠
      ⟨support s₂, quality s₂, restraint s₂⟩ := by
  intro heq
  exact hrest (congrArg TypedALAState.gamma heq)

/-- **Role-accounting limitation of fixed bivariate support--quality representations**: when two
scenarios $s_1, s_2$ share the same support and quality but differ in epistemic restraint, (1) any
role-preserving bivariate representation assigns them identical pairs, (2) any internal bivariate
distinction forces at least one native coordinate to shift (violating role preservation), whereas
(3) the triadic ALA state natively distinguishes them. -/
theorem bivariate_role_accounting_limitation {S : Type*}
    (support quality restraint : S → unitInterval) (u v : S → unitInterval)
    {s₁ s₂ : S} (hsup : support s₁ = support s₂) (hqual : quality s₁ = quality s₂)
    (hrest : restraint s₁ ≠ restraint s₂) :
    ((∀ a b, support a = support b → u a = u b) →
      (∀ a b, quality a = quality b → v a = v b) → (u s₁, v s₁) = (u s₂, v s₂)) ∧
    ((u s₁, v s₁) ≠ (u s₂, v s₂) →
      (u s₁ ≠ u s₂ ∨ v s₁ ≠ v s₂) ∧
      (¬ (∀ a b, support a = support b → u a = u b) ∨
       ¬ (∀ a b, quality a = quality b → v a = v b))) ∧
    (⟨support s₁, quality s₁, restraint s₁⟩ : ALAState) ≠
      ⟨support s₂, quality s₂, restraint s₂⟩ := by
  refine ⟨fun hu hv ↦ bivariate_role_accounting_equal support quality u v hu hv hsup hqual,
    fun hne ↦ ⟨bivariate_distinction_requires_role_shift u v hne, ?_⟩,
    ala_distinguishes_restraint_shift support quality restraint hrest⟩
  by_contra h
  push Not at h
  exact hne (bivariate_role_accounting_equal support quality u v h.1 h.2 hsup hqual)

/-! ### Clinical Support--Permission Contrast -/

/-- The lower-commitment clinical follow-up state $A_F = (0.94, 0.90, 0.15) =
(47/50, 9/10, 3/20)$. -/
noncomputable def clinicalFollowUpState : ALAState :=
  ⟨⟨47 / 50, by norm_num, by norm_num⟩,
   ⟨9 / 10, by norm_num, by norm_num⟩,
   ⟨3 / 20, by norm_num, by norm_num⟩⟩

/-- The high-stakes clinical invasive-intervention state $A_I = (0.94, 0.90, 0.95) =
(47/50, 9/10, 19/20)$. -/
noncomputable def clinicalInterventionState : ALAState :=
  ⟨⟨47 / 50, by norm_num, by norm_num⟩,
   ⟨9 / 10, by norm_num, by norm_num⟩,
   ⟨19 / 20, by norm_num, by norm_num⟩⟩

@[simp]
lemma coe_clinicalFollowUpState_theta : (clinicalFollowUpState.theta : ℝ) = 47 / 50 := rfl

@[simp]
lemma coe_clinicalFollowUpState_sigma : (clinicalFollowUpState.sigma : ℝ) = 9 / 10 := rfl

@[simp]
lemma coe_clinicalFollowUpState_gamma : (clinicalFollowUpState.gamma : ℝ) = 3 / 20 := rfl

@[simp]
lemma coe_clinicalInterventionState_theta : (clinicalInterventionState.theta : ℝ) = 47 / 50 := rfl

@[simp]
lemma coe_clinicalInterventionState_sigma : (clinicalInterventionState.sigma : ℝ) = 9 / 10 := rfl

@[simp]
lemma coe_clinicalInterventionState_gamma : (clinicalInterventionState.gamma : ℝ) = 19 / 20 := rfl

/-- The clinical intervention state $A_I = (0.94, 0.90, 0.95)$ is strictly dominated in the
cognitive order by the follow-up state $A_F = (0.94, 0.90, 0.15)$, solely due to its higher
epistemic restraint. -/
theorem clinicalInterventionState_lt_clinicalFollowUpState :
    clinicalInterventionState < clinicalFollowUpState := by
  rw [ala_lt_iff_coords]
  refine ⟨⟨le_rfl, le_rfl, ?_⟩, Or.inr (Or.inr ?_)⟩
  · change (3 / 20 : ℝ) ≤ 19 / 20; norm_num
  · change (3 / 20 : ℝ) < 19 / 20; norm_num

/-- Instantiation of the bivariate role-accounting limitation on the clinical contrast
$A_F = (0.94, 0.90, 0.15)$ versus $A_I = (0.94, 0.90, 0.95)$: the two states share identical
valuation and contextual alignment, satisfy $A_I \prec_{\mathcal{A}} A_F$, collapse under any
support--quality role-preserving bivariate representation, and are strictly separated by every
strictly admissible scalar projection. -/
theorem clinical_contrast_bivariate_limitation :
    clinicalFollowUpState.theta = clinicalInterventionState.theta ∧
    clinicalFollowUpState.sigma = clinicalInterventionState.sigma ∧
    clinicalInterventionState < clinicalFollowUpState ∧
    (∀ (u v : ALAState → unitInterval),
      (∀ A B, A.theta = B.theta → u A = u B) →
      (∀ A B, A.sigma = B.sigma → v A = v B) →
      (u clinicalFollowUpState, v clinicalFollowUpState) =
        (u clinicalInterventionState, v clinicalInterventionState)) ∧
    (∀ φ : ALAState → unitInterval, IsStrictlyAdmissible φ →
      φ clinicalInterventionState < φ clinicalFollowUpState) := by
  refine ⟨rfl, rfl, clinicalInterventionState_lt_clinicalFollowUpState, ?_, ?_⟩
  · intro u v hu hv
    exact bivariate_role_accounting_equal TypedALAState.theta TypedALAState.sigma
      u v hu hv rfl rfl
  · intro φ hφ
    exact order_unanimity_lt clinicalInterventionState_lt_clinicalFollowUpState hφ

/-! ### Restraint-Sensitive Projection Family and Threshold Calibration -/

/-- The order-aligned, restraint-sensitive scalar projection family
$\phi_\alpha(A) = (1 - \alpha)(\eta_\theta \theta_A + \eta_\sigma \sigma_A) +
\alpha (1 - \gamma_A)$ for $\alpha \in [0, 1]$ and nonnegative support weights
$\eta_\theta + \eta_\sigma = 1$. -/
def restraintFamilyProj (α ηθ ησ : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hηθ : 0 ≤ ηθ) (hησ : 0 ≤ ησ) (hη : ηθ + ησ = 1) (A : ALAState) : unitInterval :=
  ⟨(1 - α) * (ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) + α * (1 - (A.gamma : ℝ)),
    by
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
      have hS0 : 0 ≤ ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ) :=
        add_nonneg (mul_nonneg hηθ (unitInterval.nonneg A.theta))
          (mul_nonneg hησ (unitInterval.nonneg A.sigma))
      have hR0 : 0 ≤ 1 - (A.gamma : ℝ) := sub_nonneg.mpr (unitInterval.le_one A.gamma)
      exact add_nonneg (mul_nonneg h1α hS0) (mul_nonneg hα.1 hR0),
    by
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
      have hθ1 : ηθ * (A.theta : ℝ) ≤ ηθ := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (unitInterval.le_one A.theta) hηθ
      have hσ1 : ησ * (A.sigma : ℝ) ≤ ησ := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (unitInterval.le_one A.sigma) hησ
      have hS1 : ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ) ≤ 1 := by linarith
      have hR1 : 1 - (A.gamma : ℝ) ≤ 1 := by linarith [unitInterval.nonneg A.gamma]
      have hterm1 : (1 - α) * (ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) ≤ 1 - α := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hS1 h1α
      have hterm2 : α * (1 - (A.gamma : ℝ)) ≤ α := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hR1 hα.1
      linarith⟩

@[simp]
lemma coe_restraintFamilyProj (α ηθ ησ : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hηθ : 0 ≤ ηθ) (hησ : 0 ≤ ησ) (hη : ηθ + ησ = 1) (A : ALAState) :
    (restraintFamilyProj α ηθ ησ hα hηθ hησ hη A : ℝ) =
      (1 - α) * (ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) + α * (1 - (A.gamma : ℝ)) := rfl

/-- Every member of the restraint-sensitive projection family $\phi_\alpha$ is weakly admissible
on $(\mathcal{A}, \preceq_{\mathcal{A}})$. -/
theorem isWeaklyAdmissible_restraintFamilyProj (α ηθ ησ : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hηθ : 0 ≤ ηθ) (hησ : 0 ≤ ησ) (hη : ηθ + ησ = 1) :
    IsWeaklyAdmissible (restraintFamilyProj α ηθ ησ hα hηθ hησ hη) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hcθ : Continuous (fun A : ALAState ↦ (A.theta : ℝ)) :=
      continuous_subtype_val.comp TypedALAState.continuous_theta
    have hcσ : Continuous (fun A : ALAState ↦ (A.sigma : ℝ)) :=
      continuous_subtype_val.comp TypedALAState.continuous_sigma
    have hcγ : Continuous (fun A : ALAState ↦ (A.gamma : ℝ)) :=
      continuous_subtype_val.comp TypedALAState.continuous_gamma
    exact (continuous_const.mul ((continuous_const.mul hcθ).add (continuous_const.mul hcσ))).add
      (continuous_const.mul (continuous_const.sub hcγ))
  · ext
    simp [ala_bot_eq]
  · ext
    simp only [coe_restraintFamilyProj, ala_top_eq, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one,
      sub_zero]
    rw [hη]
    ring
  · intro A B hAB
    change (restraintFamilyProj α ηθ ησ hα hηθ hησ hη A : ℝ) ≤
      (restraintFamilyProj α ηθ ησ hα hηθ hησ hη B : ℝ)
    simp only [coe_restraintFamilyProj]
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hθ : (A.theta : ℝ) ≤ (B.theta : ℝ) := hAB.1
    have hσ : (A.sigma : ℝ) ≤ (B.sigma : ℝ) := hAB.2.1
    have hγ : (B.gamma : ℝ) ≤ (A.gamma : ℝ) := hAB.2.2
    have hS : ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ) ≤
        ηθ * (B.theta : ℝ) + ησ * (B.sigma : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hθ hηθ) (mul_le_mul_of_nonneg_left hσ hησ)
    have hR : 1 - (A.gamma : ℝ) ≤ 1 - (B.gamma : ℝ) := by linarith
    exact add_le_add (mul_le_mul_of_nonneg_left hS h1α) (mul_le_mul_of_nonneg_left hR hα.1)

/-- When $0 < \alpha < 1$ and $\eta_\theta, \eta_\sigma > 0$, the restraint-sensitive projection
$\phi_\alpha$ coincides pointwise with the positive weighted order-aligned projection
$\phi_w$ for $w = ((1 - \alpha)\eta_\theta, (1 - \alpha)\eta_\sigma, \alpha) \in \Delta_+^2$. -/
theorem restraintFamilyProj_eq_weightedProj (α ηθ ησ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hηθ : 0 < ηθ) (hησ : 0 < ησ) (hη : ηθ + ησ = 1) :
    ∃ hw : (![(1 - α) * ηθ, (1 - α) * ησ, α] : Fin 3 → ℝ) ∈ openSimplex 3,
      ∀ A : ALAState,
        restraintFamilyProj α ηθ ησ (Set.mem_Icc.mpr ⟨hα0.le, hα1.le⟩)
            hηθ.le hησ.le hη A =
          weightedProj ![(1 - α) * ηθ, (1 - α) * ησ, α] hw A := by
  have hw : (![(1 - α) * ηθ, (1 - α) * ησ, α] : Fin 3 → ℝ) ∈ openSimplex 3 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact mul_pos (sub_pos.mpr hα1) hηθ
      · exact mul_pos (sub_pos.mpr hα1) hησ
      · exact hα0
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      nlinarith
  refine ⟨hw, fun A ↦ ?_⟩
  ext
  simp only [coe_restraintFamilyProj, coe_weightedProj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- For interior parameters $0 < \alpha < 1$ and $\eta_\theta, \eta_\sigma > 0$, the
restraint-sensitive projection $\phi_\alpha$ is strictly admissible. -/
theorem isStrictlyAdmissible_restraintFamilyProj (α ηθ ησ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hηθ : 0 < ηθ) (hησ : 0 < ησ) (hη : ηθ + ησ = 1) :
    IsStrictlyAdmissible
      (restraintFamilyProj α ηθ ησ (Set.mem_Icc.mpr ⟨hα0.le, hα1.le⟩)
        hηθ.le hησ.le hη) := by
  obtain ⟨hw, heq⟩ := restraintFamilyProj_eq_weightedProj α ηθ ησ hα0 hα1 hηθ hησ hη
  have hfun : restraintFamilyProj α ηθ ησ (Set.mem_Icc.mpr ⟨hα0.le, hα1.le⟩) hηθ.le hησ.le hη =
      weightedProj ![(1 - α) * ηθ, (1 - α) * ησ, α] hw := funext heq
  rw [hfun]
  exact isStrictlyAdmissible_weightedProj _ hw

/-- Difference form of the restraint-sensitive projection:
$\phi_\alpha(A_H) = S_H - \alpha (S_H - R_H)$, where
$S_H = \eta_\theta \theta_{A_H} + \eta_\sigma \sigma_{A_H}$ and $R_H = 1 - \gamma_{A_H}$. -/
theorem restraintFamilyProj_eq_sub (α ηθ ησ : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hηθ : 0 ≤ ηθ) (hησ : 0 ≤ ησ) (hη : ηθ + ησ = 1) (A : ALAState) :
    (restraintFamilyProj α ηθ ησ hα hηθ hησ hη A : ℝ) =
      (ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) -
        α * ((ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) - (1 - (A.gamma : ℝ))) := by
  simp only [coe_restraintFamilyProj]
  ring

/-- **Commitment-threshold calibration equivalence**: whenever the reference support score
$S_H = \eta_\theta \theta_{A_H} + \eta_\sigma \sigma_{A_H}$ strictly exceeds released
permissiveness $R_H = 1 - \gamma_{A_H}$, enforcing $\phi_\alpha(A_H) \le \tau$ is equivalent to
choosing $\alpha \ge (S_H - \tau) / (S_H - R_H)$. -/
theorem restraintFamilyProj_le_threshold_iff (α ηθ ησ τ : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hηθ : 0 ≤ ηθ) (hησ : 0 ≤ ησ) (hη : ηθ + ησ = 1) (A : ALAState)
    (hSR : 1 - (A.gamma : ℝ) < ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) :
    (restraintFamilyProj α ηθ ησ hα hηθ hησ hη A : ℝ) ≤ τ ↔
      ((ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) - τ) /
        ((ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) - (1 - (A.gamma : ℝ))) ≤ α := by
  rw [restraintFamilyProj_eq_sub]
  have hpos : 0 < (ηθ * (A.theta : ℝ) + ησ * (A.sigma : ℝ)) - (1 - (A.gamma : ℝ)) :=
    sub_pos.mpr hSR
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- When a commitment threshold $\tau$ lies in the interval $[R_H, S_H]$ with $R_H < S_H$, the
calibrated lower bound $(S_H - \tau) / (S_H - R_H)$ lies in $[0, 1]$, guaranteeing existence of
an admissible restraint weight $\alpha \in [0, 1]$. -/
theorem calibrationThreshold_mem_Icc {S R τ : ℝ} (hSR : R < S) (hRτ : R ≤ τ) (hτS : τ ≤ S) :
    (S - τ) / (S - R) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < S - R := sub_pos.mpr hSR
  refine ⟨div_nonneg (sub_nonneg.mpr hτS) hpos.le, ?_⟩
  rw [div_le_one hpos]
  linarith

/-- **Clinical stress-test calibration verification**: for $A_F = (0.94, 0.90, 0.15)$,
$A_I = (0.94, 0.90, 0.95)$, equal support weights $\eta_\theta = \eta_\sigma = 0.50$, commitment
threshold $\tau = 0.40$, and calibrated restraint weight $\alpha = 0.60$, we have
$A_I \prec_{\mathcal{A}} A_F$, $S_H = 0.92$, $R_H = 0.05$, the exact calibration lower bound
$(S_H - \tau) / (S_H - R_H) = 52/87 < 3/5$, $\phi_\alpha(A_F) = 439/500 = 0.878 > 0.40$,
$\phi_\alpha(A_I) = 199/500 = 0.398 \le 0.40$, and $\phi_\alpha$ agrees everywhere with
$\phi_w$ for $w = (0.20, 0.20, 0.60)$. -/
theorem clinical_stress_test_calibration :
    let A_F : ALAState := clinicalFollowUpState
    let A_I : ALAState := clinicalInterventionState
    let ηθ : ℝ := 1 / 2
    let ησ : ℝ := 1 / 2
    let τ : ℝ := 2 / 5
    let α : ℝ := 3 / 5
    let S_H : ℝ := ηθ * (A_I.theta : ℝ) + ησ * (A_I.sigma : ℝ)
    let R_H : ℝ := 1 - (A_I.gamma : ℝ)
    A_I < A_F ∧
    S_H = 23 / 25 ∧
    R_H = 1 / 20 ∧
    (S_H - τ) / (S_H - R_H) = 52 / 87 ∧
    (S_H - τ) / (S_H - R_H) < α ∧
    ∃ (hα : α ∈ Set.Icc (0 : ℝ) 1) (hηθ : 0 ≤ ηθ) (hησ : 0 ≤ ησ) (hη : ηθ + ησ = 1)
      (hw : (![(1 : ℝ) / 5, 1 / 5, 3 / 5] : Fin 3 → ℝ) ∈ openSimplex 3),
      (restraintFamilyProj α ηθ ησ hα hηθ hησ hη A_F : ℝ) = 439 / 500 ∧
      τ < (restraintFamilyProj α ηθ ησ hα hηθ hησ hη A_F : ℝ) ∧
      (restraintFamilyProj α ηθ ησ hα hηθ hησ hη A_I : ℝ) = 199 / 500 ∧
      (restraintFamilyProj α ηθ ησ hα hηθ hησ hη A_I : ℝ) ≤ τ ∧
      ∀ A : ALAState,
        restraintFamilyProj α ηθ ησ hα hηθ hησ hη A =
          weightedProj ![(1 : ℝ) / 5, 1 / 5, 3 / 5] hw A := by
  intro A_F A_I ηθ ησ τ α S_H R_H
  have hS : S_H = 23 / 25 := by
    simp only [S_H, ηθ, ησ, A_I, coe_clinicalInterventionState_theta,
      coe_clinicalInterventionState_sigma]
    norm_num
  have hR : R_H = 1 / 20 := by
    simp only [R_H, A_I, coe_clinicalInterventionState_gamma]
    norm_num
  have hratio : (S_H - τ) / (S_H - R_H) = 52 / 87 := by
    rw [hS, hR]
    norm_num [τ]
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hηθ : 0 ≤ ηθ := by norm_num [ηθ]
  have hησ : 0 ≤ ησ := by norm_num [ησ]
  have hη : ηθ + ησ = 1 := by norm_num [ηθ, ησ]
  have hw : (![(1 : ℝ) / 5, 1 / 5, 3 / 5] : Fin 3 → ℝ) ∈ openSimplex 3 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]
  refine ⟨clinicalInterventionState_lt_clinicalFollowUpState, hS, hR, hratio,
    by rw [hratio]; norm_num [α], hα, hηθ, hησ, hη, hw, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [coe_restraintFamilyProj, α, ηθ, ησ, A_F, coe_clinicalFollowUpState_theta,
      coe_clinicalFollowUpState_sigma, coe_clinicalFollowUpState_gamma]
    norm_num
  · simp only [coe_restraintFamilyProj, τ, α, ηθ, ησ, A_F, coe_clinicalFollowUpState_theta,
      coe_clinicalFollowUpState_sigma, coe_clinicalFollowUpState_gamma]
    norm_num
  · simp only [coe_restraintFamilyProj, α, ηθ, ησ, A_I, coe_clinicalInterventionState_theta,
      coe_clinicalInterventionState_sigma, coe_clinicalInterventionState_gamma]
    norm_num
  · simp only [coe_restraintFamilyProj, τ, α, ηθ, ησ, A_I, coe_clinicalInterventionState_theta,
      coe_clinicalInterventionState_sigma, coe_clinicalInterventionState_gamma]
    norm_num
  · intro A
    ext
    simp only [coe_restraintFamilyProj, coe_weightedProj, α, ηθ, ησ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring

/-! ### Role-Separated Context Perturbation Diagnostic -/

/-- **Role-separated elicitation diagnostic**: for a role-factorized ALA assessment `μ`, holding
the evaluated object `x` and perspective `p` fixed while degrading the interpretive context from
`c` to `c' ≤ c` leaves the primitive valuation coordinate $\theta_A$ unchanged; if contextual
alignment is monotone in context adequacy, then $\sigma_A(x, c', p) \le \sigma_A(x, c, p)$. -/
theorem roleFactorized_context_perturbation {X C P : Type*} [Preorder C]
    {μ : ALAAssessment X C P} (hfac : IsRoleFactorized μ)
    (x : X) (p : P) {c c' : C} (hdeg : c' ≤ c)
    (hmono : Monotone (fun ctx : C ↦ μ.sigma (x, ctx, p))) :
    μ.theta (x, c', p) = μ.theta (x, c, p) ∧
      μ.sigma (x, c', p) ≤ μ.sigma (x, c, p) := by
  rcases hfac with ⟨θf, _, _, hμ⟩
  refine ⟨?_, hmono hdeg⟩
  simp only [ALAAssessment.theta_apply, hμ]

/-! ### Linear Projection Separation and Equalizing Weight Diagnostics -/

/-- The positive linear order-aligned projection family
$\Phi_{\mathrm{lin}} = \{ \phi_w : w \in \Delta_+^2 \}$. -/
def positiveLinearProjSet : Set (ALAState → unitInterval) :=
  {φ | ∃ (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3), φ = weightedProj w hw}

/-- Membership characterization for the positive linear projection family
$\Phi_{\mathrm{lin}}$. -/
lemma mem_positiveLinearProjSet {φ : ALAState → unitInterval} :
    φ ∈ positiveLinearProjSet ↔
      ∃ (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3), φ = weightedProj w hw :=
  Iff.rfl

/-- Every projection in the positive linear family $\Phi_{\mathrm{lin}}$ is strictly admissible:
$\Phi_{\mathrm{lin}} \subseteq \Phi_{\mathrm{adm}}$. -/
theorem positiveLinearProjSet_subset_strictlyAdmissibleSet :
    positiveLinearProjSet ⊆ strictlyAdmissibleSet := by
  rintro φ ⟨w, hw, rfl⟩
  exact isStrictlyAdmissible_weightedProj w hw

/-- Linear difference characterization of equality under a positive weighted projection $\phi_w$:
$\phi_w(A) = \phi_w(B)$ iff $w_\theta \Delta_\theta + w_\sigma \Delta_\sigma + w_\rho \Delta_\rho
= 0$, where $\Delta_\theta = \theta_A - \theta_B$, $\Delta_\sigma = \sigma_A - \sigma_B$, and
$\Delta_\rho = (1 - \gamma_A) - (1 - \gamma_B)$. -/
lemma weightedProj_eq_iff_linear_diff {w : Fin 3 → ℝ} (hw : w ∈ openSimplex 3) {A B : ALAState} :
    weightedProj w hw A = weightedProj w hw B ↔
      w 0 * ((A.theta : ℝ) - (B.theta : ℝ)) +
      w 1 * ((A.sigma : ℝ) - (B.sigma : ℝ)) +
      w 2 * ((1 - (A.gamma : ℝ)) - (1 - (B.gamma : ℝ))) = 0 := by
  rw [Subtype.ext_iff, coe_weightedProj, coe_weightedProj]
  constructor <;> intro h <;> linarith

/-- **Universal indiscernibility implies exact equality**: if two ALA states $A, B$ have equal
images under every positive weighted order-aligned projection $\phi_w$ ($w \in \Delta_+^2$), then
$A = B$. -/
theorem eq_of_forall_weightedProj_eq {A B : ALAState}
    (h : ∀ (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3),
      weightedProj w hw A = weightedProj w hw B) :
    A = B := by
  have hw0 : (![(1 : ℝ) / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ∈ openSimplex 3 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]
  have hw1 : (![(1 : ℝ) / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) ∈ openSimplex 3 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]
  have hw2 : (![(1 : ℝ) / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) ∈ openSimplex 3 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]
  have heq0 := (weightedProj_eq_iff_linear_diff hw0).mp (h _ hw0)
  have heq1 := (weightedProj_eq_iff_linear_diff hw1).mp (h _ hw1)
  have heq2 := (weightedProj_eq_iff_linear_diff hw2).mp (h _ hw2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at heq0 heq1 heq2
  ext
  · linarith
  · linarith
  · linarith

/-- Universal indiscernibility under the positive linear projection family $\Phi_{\mathrm{lin}}$
is equivalent to exact equality of ALA states. -/
theorem forall_weightedProj_eq_iff {A B : ALAState} :
    (∀ (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3),
      weightedProj w hw A = weightedProj w hw B) ↔ A = B :=
  ⟨eq_of_forall_weightedProj_eq, fun h _ _ ↦ by rw [h]⟩

/-- The equalizing weight set $\Omega(A, B) \subseteq \Delta_+^2$ consisting of all open-simplex
weight vectors $w$ whose linear order-aligned projection $\phi_w$ assigns the same scalar value to
$A$ and $B$. -/
def equalizingWeights (A B : ALAState) : Set (Fin 3 → ℝ) :=
  {w | ∃ hw : w ∈ openSimplex 3, weightedProj w hw A = weightedProj w hw B}

/-- Membership characterization for the equalizing weight set $\Omega(A, B)$. -/
lemma mem_equalizingWeights_iff {A B : ALAState} {w : Fin 3 → ℝ} :
    w ∈ equalizingWeights A B ↔
      ∃ hw : w ∈ openSimplex 3, weightedProj w hw A = weightedProj w hw B :=
  Iff.rfl

/-- Explicit linear-equation form of membership in $\Omega(A, B)$: $w \in \Omega(A, B)$ iff
$w \in \Delta_+^2$ and $w_\theta \Delta_\theta + w_\sigma \Delta_\sigma + w_\rho \Delta_\rho = 0$.
-/
lemma mem_equalizingWeights_iff_linear_diff {A B : ALAState} {w : Fin 3 → ℝ} :
    w ∈ equalizingWeights A B ↔
      w ∈ openSimplex 3 ∧
        w 0 * ((A.theta : ℝ) - (B.theta : ℝ)) +
        w 1 * ((A.sigma : ℝ) - (B.sigma : ℝ)) +
        w 2 * ((1 - (A.gamma : ℝ)) - (1 - (B.gamma : ℝ))) = 0 := by
  constructor
  · rintro ⟨hw, heq⟩
    exact ⟨hw, (weightedProj_eq_iff_linear_diff hw).mp heq⟩
  · rintro ⟨hw, hlin⟩
    exact ⟨hw, (weightedProj_eq_iff_linear_diff hw).mpr hlin⟩

/-- Symmetry of the equalizing weight set: $\Omega(A, B) = \Omega(B, A)$. -/
lemma equalizingWeights_symm (A B : ALAState) :
    equalizingWeights A B = equalizingWeights B A := by
  ext w
  simp only [mem_equalizingWeights_iff, eq_comm]

/-- For identical states, every open-simplex weight equalizes them:
$\Omega(A, A) = \Delta_+^2$. -/
lemma equalizingWeights_self (A : ALAState) :
    equalizingWeights A A = openSimplex 3 := by
  ext w
  simp [equalizingWeights]

/-- If one state strictly dominates another in the cognitive order ($A \prec_{\mathcal{A}} B$),
then every positive linear projection preserves the strict inequality and the equalizing weight
set $\Omega(A, B)$ is empty. -/
theorem equalizingWeights_eq_empty_of_lt {A B : ALAState} (h : A < B) :
    equalizingWeights A B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, heq⟩
  have hlt := order_unanimity_lt h (isStrictlyAdmissible_weightedProj w hw)
  exact hlt.ne heq

/-- Given $p > 0$, $q < 0$, and arbitrary $r \in \mathbb{R}$, there exist strictly positive real
weights $a, b, c$ summing to $1$ with $a p + b q + c r = 0$. -/
private lemma exists_pos_triple_ortho {p q : ℝ} (r : ℝ) (hp : 0 < p) (hq : q < 0) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ a * p + b * q + c * r = 0 := by
  set u := (-q) * (r ^ 2 + 1 - r)
  set v := p * (r ^ 2 + 1 + r)
  set t := 2 * p * (-q)
  have hu : 0 < u := mul_pos (neg_pos.mpr hq) (by nlinarith [sq_nonneg (r - 1 / 2)])
  have hv : 0 < v := mul_pos hp (by nlinarith [sq_nonneg (r + 1 / 2)])
  have ht : 0 < t := by nlinarith
  set s := u + v + t
  have hs : 0 < s := by linarith
  refine ⟨u / s, v / s, t / s, div_pos hu hs, div_pos hv hs, div_pos ht hs, ?_, ?_⟩
  · field_simp [hs.ne']
    ring
  · field_simp [hs.ne']
    simp only [u, v, t]
    ring

private lemma mkWeight_mem_openSimplex {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) :
    (![a, b, c] : Fin 3 → ℝ) ∈ openSimplex 3 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · simpa [Fin.sum_univ_three] using hsum

private lemma exists_pos_weights_ortho_three {d₀ d₁ d₂ : ℝ}
    (hpos : 0 < d₀ ∨ 0 < d₁ ∨ 0 < d₂) (hneg : d₀ < 0 ∨ d₁ < 0 ∨ d₂ < 0) :
    ∃ w : Fin 3 → ℝ, w ∈ openSimplex 3 ∧ w 0 * d₀ + w 1 * d₁ + w 2 * d₂ = 0 := by
  rcases hpos with h0 | h1 | h2 <;> rcases hneg with k0 | k1 | k2
  · linarith
  · obtain ⟨a, b, c, ha, hb, hc, hsum, hortho⟩ := exists_pos_triple_ortho d₂ h0 k1
    exact ⟨![a, b, c], mkWeight_mem_openSimplex ha hb hc hsum, by simpa using hortho⟩
  · obtain ⟨a, b, c, ha, hb, hc, hsum, hortho⟩ := exists_pos_triple_ortho d₁ h0 k2
    exact ⟨![a, c, b], mkWeight_mem_openSimplex ha hc hb (by linarith), by simp; linarith⟩
  · obtain ⟨a, b, c, ha, hb, hc, hsum, hortho⟩ := exists_pos_triple_ortho d₂ h1 k0
    exact ⟨![b, a, c], mkWeight_mem_openSimplex hb ha hc (by linarith), by simp; linarith⟩
  · linarith
  · obtain ⟨a, b, c, ha, hb, hc, hsum, hortho⟩ := exists_pos_triple_ortho d₀ h1 k2
    exact ⟨![c, a, b], mkWeight_mem_openSimplex hc ha hb (by linarith), by simp; linarith⟩
  · obtain ⟨a, b, c, ha, hb, hc, hsum, hortho⟩ := exists_pos_triple_ortho d₁ h2 k0
    exact ⟨![b, c, a], mkWeight_mem_openSimplex hb hc ha (by linarith), by simp; linarith⟩
  · obtain ⟨a, b, c, ha, hb, hc, hsum, hortho⟩ := exists_pos_triple_ortho d₀ h2 k1
    exact ⟨![c, b, a], mkWeight_mem_openSimplex hc hb ha (by linarith), by simp; linarith⟩
  · linarith

/-- **Equalizing-set diagnostic characterization**: for distinct ALA states $A \ne B$, the
equalizing weight set $\Omega(A, B) \subseteq \Delta_+^2$ is nonempty if and only if $A$ and $B$
are incomparable in the cognitive order ($A \parallel_{\mathcal{A}} B$). -/
theorem equalizingWeights_nonempty_iff_incomparable {A B : ALAState} (hne : A ≠ B) :
    (equalizingWeights A B).Nonempty ↔ Incomparable A B := by
  constructor
  · rintro ⟨w, hw, heq⟩
    refine ⟨fun hAB ↦ ?_, fun hBA ↦ ?_⟩
    · have hlt := order_unanimity_lt (lt_of_le_of_ne hAB hne)
        (isStrictlyAdmissible_weightedProj w hw)
      exact hlt.ne heq
    · have hlt := order_unanimity_lt (lt_of_le_of_ne hBA hne.symm)
        (isStrictlyAdmissible_weightedProj w hw)
      exact hlt.ne heq.symm
  · rintro ⟨hAB, hBA⟩
    have hpos :
        0 < (A.theta : ℝ) - (B.theta : ℝ) ∨
        0 < (A.sigma : ℝ) - (B.sigma : ℝ) ∨
        0 < (1 - (A.gamma : ℝ)) - (1 - (B.gamma : ℝ)) := by
      by_contra h
      push Not at h
      apply hAB
      exact ⟨show (A.theta : ℝ) ≤ (B.theta : ℝ) by linarith,
             show (A.sigma : ℝ) ≤ (B.sigma : ℝ) by linarith,
             show (B.gamma : ℝ) ≤ (A.gamma : ℝ) by linarith⟩
    have hneg :
        (A.theta : ℝ) - (B.theta : ℝ) < 0 ∨
        (A.sigma : ℝ) - (B.sigma : ℝ) < 0 ∨
        (1 - (A.gamma : ℝ)) - (1 - (B.gamma : ℝ)) < 0 := by
      by_contra h
      push Not at h
      apply hBA
      exact ⟨show (B.theta : ℝ) ≤ (A.theta : ℝ) by linarith,
             show (B.sigma : ℝ) ≤ (A.sigma : ℝ) by linarith,
             show (A.gamma : ℝ) ≤ (B.gamma : ℝ) by linarith⟩
    obtain ⟨w, hw, hlin⟩ := exists_pos_weights_ortho_three hpos hneg
    exact ⟨w, (mem_equalizingWeights_iff_linear_diff).mpr ⟨hw, hlin⟩⟩

/-! ### Coordinate Deletion and Role Collapse -/

/-- Deleting the valuation coordinate $\theta$ collapses distinct ALA states sharing the same
contextual alignment and epistemic restraint. -/
theorem not_injective_deleteTheta :
    ¬ Function.Injective (fun A : ALAState ↦ (A.sigma, A.gamma)) := by
  intro hinj
  have heq : (⟨0, 0, 0⟩ : ALAState) = ⟨1, 0, 0⟩ := hinj rfl
  have hθ := congrArg TypedALAState.theta heq
  exact zero_ne_one hθ

/-- Deleting the contextual alignment coordinate $\sigma$ collapses distinct ALA states sharing
the same valuation and epistemic restraint. -/
theorem not_injective_deleteSigma :
    ¬ Function.Injective (fun A : ALAState ↦ (A.theta, A.gamma)) := by
  intro hinj
  have heq : (⟨0, 0, 0⟩ : ALAState) = ⟨0, 1, 0⟩ := hinj rfl
  have hσ := congrArg TypedALAState.sigma heq
  exact zero_ne_one hσ

/-- Deleting the epistemic restraint coordinate $\gamma$ collapses distinct ALA states sharing
the same valuation and contextual alignment (including lower-commitment and higher-commitment
interfaces with identical support profiles). -/
theorem not_injective_deleteGamma :
    ¬ Function.Injective (fun A : ALAState ↦ (A.theta, A.sigma)) := by
  intro hinj
  have heq : clinicalFollowUpState = clinicalInterventionState := hinj rfl
  exact clinicalInterventionState_lt_clinicalFollowUpState.ne' heq

/-- Every positive linear order-aligned scalar projection $\phi_w$ ($w \in \Delta_+^2$) is
non-injective: distinct triadic states can collapse to the same reported scalar value. -/
theorem not_injective_weightedProj (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3) :
    ¬ Function.Injective (weightedProj w hw) := by
  intro hinj
  have hw0_pos : 0 < w 0 := hw.1 0
  have hw1_pos : 0 < w 1 := hw.1 1
  have hw0_le : w 0 ≤ 1 := (openSimplex_lt_one hw (by norm_num) 0).le
  have hw1_le : w 1 ≤ 1 := (openSimplex_lt_one hw (by norm_num) 1).le
  let A : ALAState := ⟨⟨w 1, hw1_pos.le, hw1_le⟩, 0, 1⟩
  let B : ALAState := ⟨0, ⟨w 0, hw0_pos.le, hw0_le⟩, 1⟩
  have hproj : weightedProj w hw A = weightedProj w hw B := by
    ext
    simp only [coe_weightedProj, A, B, Set.Icc.coe_zero, Set.Icc.coe_one]
    ring
  have hAB : A = B := hinj hproj
  have hθ : (A.theta : ℝ) = (B.theta : ℝ) := congrArg (fun X ↦ (X.theta : ℝ)) hAB
  change w 1 = 0 at hθ
  linarith

/-- For every positive linear order-aligned scalar projection $\phi_w$ ($w \in \Delta_+^2$), there
exist distinct triadic ALA states $A \ne B$ with $\phi_w(A) = \phi_w(B)$ whose cognitive joins
with $A$ are strictly separated by $\phi_w$: $\phi_w(A \vee_{\mathcal{A}} A) <
\phi_w(A \vee_{\mathcal{A}} B)$. -/
theorem exists_weightedProj_eq_sup_ne (w : Fin 3 → ℝ) (hw : w ∈ openSimplex 3) :
    ∃ A B : ALAState,
      A ≠ B ∧
      weightedProj w hw A = weightedProj w hw B ∧
      weightedProj w hw (A ⊔ A) < weightedProj w hw (A ⊔ B) := by
  have hw0_pos : 0 < w 0 := hw.1 0
  have hw1_pos : 0 < w 1 := hw.1 1
  have hw0_le : w 0 ≤ 1 := (openSimplex_lt_one hw (by norm_num) 0).le
  have hw1_le : w 1 ≤ 1 := (openSimplex_lt_one hw (by norm_num) 1).le
  let x : unitInterval := ⟨w 1, hw1_pos.le, hw1_le⟩
  let y : unitInterval := ⟨w 0, hw0_pos.le, hw0_le⟩
  let A : ALAState := ⟨x, 0, 1⟩
  let B : ALAState := ⟨0, y, 1⟩
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro hAB
    have hθ : (A.theta : ℝ) = (B.theta : ℝ) := congrArg (fun X ↦ (X.theta : ℝ)) hAB
    change w 1 = 0 at hθ
    linarith
  · ext
    simp only [coe_weightedProj, A, B, x, y, Set.Icc.coe_zero, Set.Icc.coe_one]
    ring
  · change (weightedProj w hw (A ⊔ A) : ℝ) < (weightedProj w hw (A ⊔ B) : ℝ)
    simp only [sup_idem, ala_sup_eq, coe_weightedProj, A, B]
    rw [max_eq_left (unitInterval.nonneg' (t := x)),
      max_eq_right (unitInterval.nonneg' (t := y)), min_self]
    have hprod : 0 < w 0 * w 1 := mul_pos hw0_pos hw1_pos
    change w 0 * w 1 + w 1 * 0 + w 2 * (1 - 1) < w 0 * w 1 + w 1 * w 0 + w 2 * (1 - 1)
    linarith

end Papers.arxiv_2608_15093

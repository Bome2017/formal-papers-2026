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

public import Papers.arxiv_2609_38749.ExactOptimalRecoveryMatrix
public import Papers.arxiv_2609_38749.InaccurateLocalRecovery

/-!
# Generalized Power Method, Local SDP Upper Bound, Normal Equation, and `y = 0` Bridge

This module formalizes three bridges from Simon Foucart and Jingchun Shao, *Worst-Case Completion
of Tensors with Approximately Few ANOVA Terms* (`arXiv:2609.38749`), entirely under standard Lean
axioms:

- **Section 3.2 generalized power iteration (L1292–1302)**:
  `Papers.«arxiv-2609.38749».chebRadOp_rayleigh_quotient`,
  `Papers.«arxiv-2609.38749».chebRadOp_power_step_iff`,
  `Papers.«arxiv-2609.38749».chebRadOp_power_iterate`.
- **Section 4.1 Footnote 4 (`U ↦ Id`) & Beck–Eldar / Foucart local SDP upper bound (L1477–1503)**:
  `Papers.«arxiv-2609.38749».targetValueSet_reduce_U_eq`,
  `Papers.«arxiv-2609.38749».inaccurateLWCE_reduce_U_eq`,
  `Papers.«arxiv-2609.38749».sq_norm_sub_le_local_sdp_bound`,
  `Papers.«arxiv-2609.38749».inaccurateLWCE_sq_le_local_sdp`,
  `Papers.«arxiv-2609.38749».forall_local_sdp_quad_iff_fromBlocks_posSemidef`,
  `Papers.«arxiv-2609.38749».chebyshevRadius_compound_matrix_sq_le_sInf_fromBlocks`.
- **Section 4.3 normal equation (L1886–1888) and `y = 0` global-equals-local error bridge
  (L2065–2067)**:
  `Papers.«arxiv-2609.38749».twoProjOp_trajectory_eq_adjoint`,
  `Papers.«arxiv-2609.38749».twoProjOp_regMap_eq_adjoint`,
  `Papers.«arxiv-2609.38749».isChebyshevCenter_targetValueSet_zero`,
  `Papers.«arxiv-2609.38749».chebyshevRadius_targetValueSet_zero_eq_inaccurateLWCE`,
  `Papers.«arxiv-2609.38749».chebyshevRadius_targetValueSet_zero_eq_realIntrinsicRecoveryError`,
  `Papers.«arxiv-2609.38749».chebyshevRadius_compound_le_zero`,
  `Papers.«arxiv-2609.38749».thmNov2_sextic_at_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38749

open Matrix NumericalAnalysis.OptimalRecovery Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

/-! ### 1. Section 3.2 Generalized Power Iteration for `chebRadOp` -/

section GeneralizedPowerMethod

variable {F H Y G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

private lemma norm_chebRadSqrtEquiv_sq (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (u : LinearMap.ker Λ.toLinearMap) :
    let W := LinearMap.ker Λ.toLinearMap
    let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
    let TW : W →L[ℝ] H := T.comp W.subtypeL
    let B : W →ₗ[ℝ] W := (TW.adjoint ∘L TW).toLinearMap
    let E := chebRadSqrtEquiv T Λ hker
    ‖E u‖ ^ 2 = ⟪B u, u⟫_ℝ := by
  intro W _ TW B E
  rw [← real_inner_self_eq_norm_sq]
  have hsym : ⟪E (E u), u⟫_ℝ = ⟪E u, E u⟫_ℝ := chebRadSqrtEquiv_isSymmetric T Λ hker (E u) u
  rw [← hsym, chebRadSqrtEquiv_sq_apply]

private lemma inner_chebRadOp_apply_chebRadSqrtEquiv (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (u v : LinearMap.ker Λ.toLinearMap) :
    let W := LinearMap.ker Λ.toLinearMap
    let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
    let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
    let A : W →ₗ[ℝ] W := (ΓW.adjoint ∘L ΓW).toLinearMap
    let E := chebRadSqrtEquiv T Λ hker
    ⟪chebRadOp T Λ Γ hker (E u), E v⟫_ℝ = ⟪A u, v⟫_ℝ := by
  intro W _ ΓW A E
  have hsym : ⟪E (chebRadOp T Λ Γ hker (E u)), v⟫_ℝ = ⟪chebRadOp T Λ Γ hker (E u), E v⟫_ℝ :=
    chebRadSqrtEquiv_isSymmetric T Λ hker (chebRadOp T Λ Γ hker (E u)) v
  rw [← hsym, chebRadSqrtEquiv_apply_chebRadOp]

/-- **Section 3.2 generalized Rayleigh quotient (`OR_ANOVA.tex` L1292–1301)**: for
`E = B^{1/2} = chebRadSqrtEquiv T Λ hker`, `A = Γ|_W^* Γ|_W`, and `B = T|_W^* T|_W`,
the generalized Rayleigh quotient `⟪A u, u⟫ / ⟪B u, u⟫` equals the Rayleigh quotient of
`R = chebRadOp T Λ Γ hker = B^{-1/2} A B^{-1/2}` at `E u`. -/
theorem chebRadOp_rayleigh_quotient (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (u : LinearMap.ker Λ.toLinearMap) :
    let W := LinearMap.ker Λ.toLinearMap
    let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
    let TW : W →L[ℝ] H := T.comp W.subtypeL
    let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
    let A : W →ₗ[ℝ] W := (ΓW.adjoint ∘L ΓW).toLinearMap
    let B : W →ₗ[ℝ] W := (TW.adjoint ∘L TW).toLinearMap
    let E := chebRadSqrtEquiv T Λ hker
    ⟪A u, u⟫_ℝ / ⟪B u, u⟫_ℝ = ⟪chebRadOp T Λ Γ hker (E u), E u⟫_ℝ / ‖E u‖ ^ 2 := by
  intro W _ TW ΓW A B E
  rw [inner_chebRadOp_apply_chebRadSqrtEquiv, norm_chebRadSqrtEquiv_sq]

/-- **Section 3.2 generalized power-method step equivalence (L1301)**:
`B x' = A x` holds if and only if `E x' = chebRadOp T Λ Γ hker (E x)`. -/
theorem chebRadOp_power_step_iff (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (x x' : LinearMap.ker Λ.toLinearMap) :
    let W := LinearMap.ker Λ.toLinearMap
    let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
    let TW : W →L[ℝ] H := T.comp W.subtypeL
    let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
    let A : W →ₗ[ℝ] W := (ΓW.adjoint ∘L ΓW).toLinearMap
    let B : W →ₗ[ℝ] W := (TW.adjoint ∘L TW).toLinearMap
    let E := chebRadSqrtEquiv T Λ hker
    B x' = A x ↔ E x' = chebRadOp T Λ Γ hker (E x) := by
  intro W _ TW ΓW A B E
  rw [← chebRadSqrtEquiv_sq_apply T Λ hker x', ← chebRadSqrtEquiv_apply_chebRadOp T Λ Γ hker x]
  exact E.injective.eq_iff

/-- **Multi-step generalized power-iteration equivalence (L1301)**: if `B x(t + 1) = A x(t)`
for all `t`, then `E (x t) = (chebRadOp T Λ Γ hker ^ t) (E (x 0))` and the `B`-Rayleigh
quotient `⟪B (x t), x 0⟫ / ⟪B (x 0), x 0⟫` equals `⟪R^t (E (x 0)), E (x 0)⟫ / ‖E (x 0)‖^2`. -/
theorem chebRadOp_power_iterate (T : F →L[ℝ] H) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (x : ℕ → LinearMap.ker Λ.toLinearMap)
    (hstep : ∀ t : ℕ,
      let W := LinearMap.ker Λ.toLinearMap
      let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
      let TW : W →L[ℝ] H := T.comp W.subtypeL
      let ΓW : W →L[ℝ] G := Γ.comp W.subtypeL
      (TW.adjoint ∘L TW).toLinearMap (x (t + 1)) = (ΓW.adjoint ∘L ΓW).toLinearMap (x t))
    (t : ℕ) :
    let W := LinearMap.ker Λ.toLinearMap
    let _ : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
    let TW : W →L[ℝ] H := T.comp W.subtypeL
    let B : W →ₗ[ℝ] W := (TW.adjoint ∘L TW).toLinearMap
    let E := chebRadSqrtEquiv T Λ hker
    let R := chebRadOp T Λ Γ hker
    E (x t) = (R ^ t) (E (x 0)) ∧
      ⟪B (x t), x 0⟫_ℝ / ⟪B (x 0), x 0⟫_ℝ = ⟪(R ^ t) (E (x 0)), E (x 0)⟫_ℝ / ‖E (x 0)‖ ^ 2 := by
  intro W _ TW B E R
  have hpow : E (x t) = (R ^ t) (E (x 0)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : E (x (t + 1)) = R (E (x t)) :=
        (chebRadOp_power_step_iff T Λ Γ hker (x t) (x (t + 1))).mp (hstep t)
      rw [pow_succ', mul_apply_eq_comp, h1, ih]
  refine ⟨hpow, ?_⟩
  have hinner : ⟪B (x t), x 0⟫_ℝ = ⟪E (x t), E (x 0)⟫_ℝ := by
    rw [← chebRadSqrtEquiv_sq_apply T Λ hker (x t)]
    exact chebRadSqrtEquiv_isSymmetric T Λ hker (E (x t)) (x 0)
  rw [hinner, hpow, norm_chebRadSqrtEquiv_sq]

end GeneralizedPowerMethod

/-! ### 2. Section 4.1 Footnote 4 Reduction and Beck–Eldar / Foucart Local SDP Bound -/

section LocalSDPAndFootnote4

variable {F Y G H₁ H₂ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- **Section 4.1, Footnote 4 (L1477–1479)**: reducing an arbitrary noise-shaping operator `U`
to the identity by replacing `(y, Λ)` with `(U y, U ∘L Λ)` preserves the target value fiber. -/
theorem targetValueSet_reduce_U_eq (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (y : Y) :
    targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) y =
      targetValueSet (compoundTargetMap H₂ Γ) (compoundInfoMap (U.comp Λ))
        (compoundModelSet T (ContinuousLinearMap.id ℝ H₂)) (U y) := by
  rw [targetValueSet_compound_eq, targetValueSet_compound_eq]
  ext g'
  simp only [Set.mem_ofPred_eq, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ← map_sub]

/-- **Section 4.1, Footnote 4 (L1477–1479)** for `inaccurateLWCE`:
`inaccurateLWCE T U Λ Γ y g = inaccurateLWCE T id (U ∘L Λ) Γ (U y) g`. -/
theorem inaccurateLWCE_reduce_U_eq (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y)
    (Γ : F →L[ℝ] G) (y : Y) (g : G) :
    inaccurateLWCE T U Λ Γ y g =
      inaccurateLWCE T (ContinuousLinearMap.id ℝ H₂) (U.comp Λ) Γ (U y) g := by
  rw [inaccurateLWCE_eq_toReal_chebyshevEccentricity,
    inaccurateLWCE_eq_toReal_chebyshevEccentricity, targetValueSet_reduce_U_eq]

end LocalSDPAndFootnote4

section LocalSDPHilbert

variable {F Y G H₁ H₂ : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Hilbert-space local SDP energy identity (`OR_ANOVA.tex` L1488–1503)**: if
`‖Γ h‖² ≤ a ‖T h‖² + b ‖U (Λ h)‖²`, the shifted quadratic bound holds with parameter `t`, and
`f₀` satisfies the `(a, b)` normal equation at `y`, then for any `f` with `‖T f‖ ≤ 1` and
`‖U (y - Λ f)‖ ≤ 1`, `‖Γ f - Γ f₀‖² ≤ a + b - b ‖U y‖² + t`. -/
theorem sq_norm_sub_le_local_sdp_bound
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    {y : Y} {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquad : ∀ h : F, ‖Γ h‖ ^ 2 ≤ a * ‖T h‖ ^ 2 + b * ‖U (Λ h)‖ ^ 2)
    (hsdp : ∀ (h : F) (α : ℝ),
      0 ≤ a * ‖T h‖ ^ 2 + b * ‖U (Λ h)‖ ^ 2 + 2 * α * (b * ⟪U y, U (Λ h)⟫_ℝ) + α ^ 2 * t)
    {f₀ : F}
    (hEL : ∀ w : F, a * ⟪T f₀, T w⟫_ℝ + b * ⟪U (Λ f₀), U (Λ w)⟫_ℝ = b * ⟪U y, U (Λ w)⟫_ℝ)
    {f : F} (hfT : ‖T f‖ ≤ 1) (hfU : ‖U (y - Λ f)‖ ≤ 1) :
    ‖Γ f - Γ f₀‖ ^ 2 ≤ a + b - b * ‖U y‖ ^ 2 + t := by
  have hT_exp : ‖T (f - f₀)‖ ^ 2 =
      ‖T f‖ ^ 2 - 2 * ⟪T f₀, T f⟫_ℝ + ‖T f₀‖ ^ 2 := by
    rw [map_sub, norm_sub_sq_real, real_inner_comm]
  have hUΛ_exp : ‖U (Λ (f - f₀))‖ ^ 2 =
      ‖U (Λ f)‖ ^ 2 - 2 * ⟪U (Λ f₀), U (Λ f)⟫_ℝ + ‖U (Λ f₀)‖ ^ 2 := by
    rw [map_sub, map_sub, norm_sub_sq_real, real_inner_comm]
  have hU_y : ‖U (y - Λ f)‖ ^ 2 = ‖U y‖ ^ 2 - 2 * ⟪U y, U (Λ f)⟫_ℝ + ‖U (Λ f)‖ ^ 2 := by
    rw [map_sub, norm_sub_sq_real]
  have hEL_f := hEL f
  have hEL_f0 := hEL f₀
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hEL_f0
  have ht_ge : a * ‖T f₀‖ ^ 2 + b * ‖U (Λ f₀)‖ ^ 2 ≤ t := by
    have h0 := hsdp f₀ (-1)
    linarith [hEL_f0]
  have hid : a * ‖T (f - f₀)‖ ^ 2 + b * ‖U (Λ (f - f₀))‖ ^ 2 =
      a * ‖T f‖ ^ 2 + b * ‖U (y - Λ f)‖ ^ 2 - b * ‖U y‖ ^ 2 +
        (a * ‖T f₀‖ ^ 2 + b * ‖U (Λ f₀)‖ ^ 2) := by
    rw [hT_exp, hUΛ_exp, hU_y]
    linear_combination -2 * hEL_f
  have hT1 : ‖T f‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr hfT
  have hU1 : ‖U (y - Λ f)‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr hfU
  have hΓ : ‖Γ f - Γ f₀‖ ^ 2 ≤ a * ‖T (f - f₀)‖ ^ 2 + b * ‖U (Λ (f - f₀))‖ ^ 2 := by
    rw [← map_sub Γ f f₀]; exact hquad (f - f₀)
  nlinarith

/-- **Local worst-case error SDP upper bound (`OR_ANOVA.tex` L1488–1503)**: for feasible `y`
and `σ = b / (a + b)` (`0 < a`, `0 < b`), the candidate Chebyshev center `Γ (regMap ... y)`
satisfies `(inaccurateLWCE T U Λ Γ y (Γ f₀))² ≤ a + b - b ‖U y‖² + t`. -/
theorem inaccurateLWCE_sq_le_local_sdp [CompleteSpace F] [CompleteSpace Y]
    [CompleteSpace H₁] [CompleteSpace H₂]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖)
    {y : Y} (hfeas : ∃ f : F, ‖T f‖ ≤ 1 ∧ ‖U (y - Λ f)‖ ≤ 1)
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hquad : ∀ h : F, ‖Γ h‖ ^ 2 ≤ a * ‖T h‖ ^ 2 + b * ‖U (Λ h)‖ ^ 2)
    (hsdp : ∀ (h : F) (α : ℝ),
      0 ≤ a * ‖T h‖ ^ 2 + b * ‖U (Λ h)‖ ^ 2 + 2 * α * (b * ⟪U y, U (Λ h)⟫_ℝ) + α ^ 2 * t) :
    let σ : ℝ := b / (a + b)
    have hσ : σ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hb (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    let f₀ : F := regMap T U Λ hcoerc hσ y
    (inaccurateLWCE T U Λ Γ y (Γ f₀)) ^ 2 ≤ a + b - b * ‖U y‖ ^ 2 + t := by
  intro σ hσ f₀
  have hEL_reg := (isRegMinimizer_iff_eulerLagrange T U Λ ⟨hσ.1.le, hσ.2.le⟩ y f₀).mp
    (isRegMinimizer_regMap T U Λ hcoerc hσ y)
  have ha_eq : (a + b) * (1 - σ) = a := by
    dsimp [σ]; field_simp [show a + b ≠ 0 by linarith]; ring
  have hb_eq : (a + b) * σ = b := by
    dsimp [σ]; field_simp [show a + b ≠ 0 by linarith]
  have hEL : ∀ w : F, a * ⟪T f₀, T w⟫_ℝ + b * ⟪U (Λ f₀), U (Λ w)⟫_ℝ = b * ⟪U y, U (Λ w)⟫_ℝ :=
    fun w ↦ by
      have hw := hEL_reg w
      have hw' : a * ⟪T f₀, T w⟫_ℝ - b * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ = 0 := by
        calc a * ⟪T f₀, T w⟫_ℝ - b * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ
          _ = (a + b) * ((1 - σ) * ⟪T f₀, T w⟫_ℝ - σ * ⟪U (y - Λ f₀), U (Λ w)⟫_ℝ) := by
              rw [mul_sub, ← mul_assoc, ha_eq, ← mul_assoc, hb_eq]
          _ = 0 := by rw [hw, mul_zero]
      rw [map_sub, inner_sub_left] at hw'
      linarith
  have hpt : ∀ f : F, ‖T f‖ ≤ 1 → ‖U (y - Λ f)‖ ≤ 1 →
      ‖Γ f - Γ f₀‖ ^ 2 ≤ a + b - b * ‖U y‖ ^ 2 + t := fun f hfT hfU ↦
    sq_norm_sub_le_local_sdp_bound T U Λ Γ ha.le hb.le hquad hsdp hEL hfT hfU
  obtain ⟨f₁, hf₁T, hf₁U⟩ := hfeas
  have hrhs_nn : 0 ≤ a + b - b * ‖U y‖ ^ 2 + t := (sq_nonneg _).trans (hpt f₁ hf₁T hf₁U)
  set R : ℝ := Real.sqrt (a + b - b * ‖U y‖ ^ 2 + t)
  have hle : inaccurateLWCE T U Λ Γ y (Γ f₀) ≤ R := by
    rw [inaccurateLWCE_def]
    refine csSup_le ⟨‖Γ f₁ - Γ f₀‖, f₁, hf₁T, hf₁U, rfl⟩ ?_
    rintro r ⟨f, hfT, hfU, rfl⟩
    exact Real.le_sqrt_of_sq_le (hpt f hfT hfU)
  have hsq : (inaccurateLWCE T U Λ Γ y (Γ f₀)) ^ 2 ≤ R ^ 2 :=
    sq_le_sq' (by linarith [inaccurateLWCE_nonneg T U Λ Γ y (Γ f₀)]) hle
  rwa [Real.sq_sqrt hrhs_nn] at hsq

section MatrixLocalSDP

variable {n m g h₁ h₂ : Type*}

private lemma dot_transpose_mul_mulVec' [Fintype n] [Fintype m] [Fintype g]
    (X : Matrix g n ℝ) (Y : Matrix g m ℝ) (u : n → ℝ) (v : m → ℝ) :
    u ⬝ᵥ (Xᵀ * Y) *ᵥ v = (X *ᵥ u) ⬝ᵥ (Y *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma norm_sq_matCLM_eq' [Fintype n] [DecidableEq n] [Fintype h₁]
    (M : Matrix h₁ n ℝ) (x : EuclideanSpace ℝ n) :
    ‖matCLM M x‖ ^ 2 = x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by
  rw [matCLM_apply, ← real_inner_self_eq_norm_sq, Matrix.toLpLin_apply]
  have hinner : ⟪WithLp.toLp 2 (M *ᵥ x.ofLp), WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ =
      (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply]; simp [dotProduct, sq]
  rw [hinner, dot_transpose_mul_mulVec']

/-- **Block-matrix PSD equivalence for the local SDP constraint (`OR_ANOVA.tex` L1495–1500)**
on `EuclideanSpace`. -/
theorem forall_local_sdp_quad_iff_fromBlocks_posSemidef [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype h₁] [Fintype h₂]
    (T : Matrix h₁ n ℝ) (U : Matrix h₂ m ℝ) (Λ : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (a b t : ℝ) :
    (∀ (h : EuclideanSpace ℝ n) (α : ℝ),
      0 ≤ a * ‖matCLM T h‖ ^ 2 + b * ‖matCLM U (matCLM Λ h)‖ ^ 2 +
        2 * α * (b * ⟪matCLM U y, matCLM U (matCLM Λ h)⟫_ℝ) + α ^ 2 * t) ↔
      (Matrix.fromBlocks (a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ))
        (Matrix.of fun i (_ : Unit) ↦ (b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))) i)
        (Matrix.of fun (_ : Unit) j ↦ (b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))) j)
        (Matrix.of fun (_ _ : Unit) ↦ t)).PosSemidef := by
  let M : Matrix n n ℝ := a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ)
  let v : n → ℝ := b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))
  let vCol : Matrix n Unit ℝ := Matrix.of fun i (_ : Unit) ↦ v i
  let vRow : Matrix Unit n ℝ := Matrix.of fun (_ : Unit) j ↦ v j
  let Bmat : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
    Matrix.fromBlocks M vCol vRow (Matrix.of fun (_ _ : Unit) ↦ t)
  have hM_symm : M.IsSymm :=
    (by simp only [IsSymm, transpose_smul, transpose_mul, transpose_transpose] :
      (a • (Tᵀ * T)).IsSymm).add
      (by simp only [IsSymm, transpose_smul, transpose_mul, transpose_transpose, Matrix.mul_assoc] :
        (b • (Λᵀ * (Uᵀ * U) * Λ)).IsSymm)
  have hB_symm : Bmat.IsSymm := Matrix.IsSymm.fromBlocks hM_symm rfl (by ext ⟨⟩ ⟨⟩; rfl)
  have hquad_M : ∀ h : EuclideanSpace ℝ n,
      h.ofLp ⬝ᵥ M *ᵥ h.ofLp = a * ‖matCLM T h‖ ^ 2 + b * ‖matCLM U (matCLM Λ h)‖ ^ 2 :=
    fun h ↦ by
      have hUΛ : ‖matCLM U (matCLM Λ h)‖ ^ 2 = h.ofLp ⬝ᵥ (Λᵀ * (Uᵀ * U) * Λ) *ᵥ h.ofLp := by
        rw [norm_sq_matCLM_eq' U (matCLM Λ h)]
        have hΛ : (matCLM Λ h).ofLp = Λ *ᵥ h.ofLp := by
          rw [matCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
        rw [hΛ]; symm
        rw [Matrix.mul_assoc Λᵀ, dot_transpose_mul_mulVec', ← Matrix.mulVec_mulVec]
      rw [norm_sq_matCLM_eq' T h, hUΛ]
      simp only [M, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hdot_v : ∀ h : EuclideanSpace ℝ n,
      h.ofLp ⬝ᵥ v = b * ⟪matCLM U y, matCLM U (matCLM Λ h)⟫_ℝ := fun h ↦ by
    have hΛ : (matCLM Λ h).ofLp = Λ *ᵥ h.ofLp := by
      rw [matCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    have hinner : ⟪matCLM U y, matCLM U (matCLM Λ h)⟫_ℝ =
        (U *ᵥ y.ofLp) ⬝ᵥ (U *ᵥ (Λ *ᵥ h.ofLp)) := by
      rw [matCLM_apply, matCLM_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
        PiLp.inner_apply, hΛ]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hvec : h.ofLp ⬝ᵥ (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp))) =
        (U *ᵥ y.ofLp) ⬝ᵥ (U *ᵥ (Λ *ᵥ h.ofLp)) := by
      rw [dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    rw [hinner, ← hvec]
    simp only [v, dotProduct_smul, smul_eq_mul]
  have hquad_B : ∀ (h : EuclideanSpace ℝ n) (α : ℝ),
      (h.ofLp ⊕ᵥ fun _ : Unit ↦ α) ⬝ᵥ Bmat *ᵥ (h.ofLp ⊕ᵥ fun _ : Unit ↦ α) =
        a * ‖matCLM T h‖ ^ 2 + b * ‖matCLM U (matCLM Λ h)‖ ^ 2 +
          2 * α * (b * ⟪matCLM U y, matCLM U (matCLM Λ h)⟫_ℝ) + α ^ 2 * t := fun h α ↦ by
    have hl : (h.ofLp ⊕ᵥ fun _ : Unit ↦ α) ∘ Sum.inl = h.ofLp := rfl
    have hr : (h.ofLp ⊕ᵥ fun _ : Unit ↦ α) ∘ Sum.inr = fun _ : Unit ↦ α := rfl
    change (h.ofLp ⊕ᵥ fun _ : Unit ↦ α) ⬝ᵥ
        Matrix.fromBlocks M vCol vRow (Matrix.of fun (_ _ : Unit) ↦ t) *ᵥ
          (h.ofLp ⊕ᵥ fun _ : Unit ↦ α) = _
    rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim, hl, hr, dotProduct_add, dotProduct_add]
    have hc1 : h.ofLp ⬝ᵥ vCol *ᵥ (fun _ : Unit ↦ α) = α * (h.ofLp ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, vCol, Matrix.of_apply, Fintype.sum_unique, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hc2 : (fun _ : Unit ↦ α) ⬝ᵥ vRow *ᵥ h.ofLp = α * (h.ofLp ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, vRow, Matrix.of_apply, Fintype.sum_unique, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hc3 : (fun _ : Unit ↦ α) ⬝ᵥ (Matrix.of fun (_ _ : Unit) ↦ t) *ᵥ (fun _ : Unit ↦ α) =
        α ^ 2 * t := by
      simp [dotProduct, mulVec]; ring
    rw [hquad_M, hc1, hc2, hc3, hdot_v]; ring
  change _ ↔ Bmat.PosSemidef
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, and_iff_right hB_symm]
  constructor
  · intro h z
    let h' : EuclideanSpace ℝ n := WithLp.toLp 2 (z ∘ Sum.inl)
    let α : ℝ := z (Sum.inr ())
    have hz : z = h'.ofLp ⊕ᵥ fun _ : Unit ↦ α := by ext (i | ⟨⟩) <;> rfl
    rw [hz, star_trivial, hquad_B h' α]
    exact h h' α
  · intro h h' α
    have hz := h (h'.ofLp ⊕ᵥ fun _ : Unit ↦ α)
    rwa [star_trivial, hquad_B h' α] at hz

/-- **Matrix SDP upper bound on the minimal squared local worst-case error
(`OR_ANOVA.tex` L1488–1500)** on `EuclideanSpace` over nonnegative dual variables `a, b ≥ 0`. -/
theorem chebyshevRadius_compound_matrix_sq_le_sInf_fromBlocks [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype g] [Fintype h₁] [Fintype h₂]
    (T : Matrix h₁ n ℝ) (U : Matrix h₂ m ℝ) (Λ : Matrix m n ℝ) (Γ : Matrix g n ℝ)
    (hker : LinearMap.ker (matCLM T).toLinearMap ⊓
      LinearMap.ker ((matCLM U).comp (matCLM Λ)).toLinearMap = ⊥)
    {y : EuclideanSpace ℝ m}
    (hfeas : ∃ f : EuclideanSpace ℝ n, ‖matCLM T f‖ ≤ 1 ∧ ‖matCLM U (y - matCLM Λ f)‖ ≤ 1)
    (hne : {v : ℝ | ∃ (a b t : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
      Γᵀ * Γ ≤ a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ) ∧
      (Matrix.fromBlocks (a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ))
        (Matrix.of fun i (_ : Unit) ↦ (b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))) i)
        (Matrix.of fun (_ : Unit) j ↦ (b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))) j)
        (Matrix.of fun (_ _ : Unit) ↦ t)).PosSemidef ∧
      v = a + b - b * ‖matCLM U y‖ ^ 2 + t}.Nonempty) :
    (chebyshevRadius (targetValueSet (compoundTargetMap (EuclideanSpace ℝ m) (matCLM Γ))
        (compoundInfoMap (matCLM Λ)) (compoundModelSet (matCLM T) (matCLM U)) y)) ^ 2 ≤
      sInf {v : ℝ | ∃ (a b t : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
        Γᵀ * Γ ≤ a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ) ∧
        (Matrix.fromBlocks (a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ))
          (Matrix.of fun i (_ : Unit) ↦ (b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))) i)
          (Matrix.of fun (_ : Unit) j ↦ (b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))) j)
          (Matrix.of fun (_ _ : Unit) ↦ t)).PosSemidef ∧
        v = a + b - b * ‖matCLM U y‖ ^ 2 + t} := by
  have hcoerc := exists_coercive_of_finiteDimensional (matCLM T) (matCLM U) (matCLM Λ) hker
  let S_y := targetValueSet (compoundTargetMap (EuclideanSpace ℝ m) (matCLM Γ))
    (compoundInfoMap (matCLM Λ)) (compoundModelSet (matCLM T) (matCLM U)) y
  have hbdd_Sy : Bornology.IsBounded S_y := by
    obtain ⟨d, hd_pos, hd⟩ := hcoerc
    refine Metric.isBounded_closedBall.subset
      (t := Metric.closedBall (0 : EuclideanSpace ℝ g)
        (‖matCLM Γ‖ * (max 1 (‖matCLM U y‖ + 1) / d))) fun g' hg' ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [S_y] at hg'
    rw [targetValueSet_compound_eq] at hg'
    obtain ⟨f, hfT, hfU, rfl⟩ := hg'
    have hUΛf : ‖matCLM U (matCLM Λ f)‖ ≤ ‖matCLM U y‖ + 1 := by
      calc ‖matCLM U (matCLM Λ f)‖
          = ‖matCLM U y - matCLM U (y - matCLM Λ f)‖ := by
            rw [← map_sub, sub_sub_cancel]
        _ ≤ ‖matCLM U y‖ + ‖matCLM U (y - matCLM Λ f)‖ := norm_sub_le _ _
        _ ≤ ‖matCLM U y‖ + 1 := add_le_add le_rfl hfU
    have hf_le : ‖f‖ ≤ max 1 (‖matCLM U y‖ + 1) / d := by
      rw [le_div_iff₀ hd_pos, mul_comm]
      exact (hd f).trans (max_le_max hfT hUΛf)
    calc ‖matCLM Γ f‖ ≤ ‖matCLM Γ‖ * ‖f‖ := (matCLM Γ).le_opNorm f
      _ ≤ ‖matCLM Γ‖ * (max 1 (‖matCLM U y‖ + 1) / d) :=
          mul_le_mul_of_nonneg_left hf_le (norm_nonneg _)
  have hpoint : ∀ v ∈ {v : ℝ | ∃ (a b t : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
      Γᵀ * Γ ≤ a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ) ∧
      (Matrix.fromBlocks (a • (Tᵀ * T) + b • (Λᵀ * (Uᵀ * U) * Λ))
        (Matrix.of fun i (_ : Unit) ↦ (b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))) i)
        (Matrix.of fun (_ : Unit) j ↦ (b • (Λᵀ *ᵥ (Uᵀ *ᵥ (U *ᵥ y.ofLp)))) j)
        (Matrix.of fun (_ _ : Unit) ↦ t)).PosSemidef ∧
      v = a + b - b * ‖matCLM U y‖ ^ 2 + t},
      (chebyshevRadius S_y) ^ 2 ≤ v := by
    rintro v ⟨a, b, t, ha, hb, hquadM, hsdpM, rfl⟩
    have hquad := (forall_sq_norm_comp_le_iff_matrix_le T U Λ Γ a b).mpr hquadM
    have hsdp := (forall_local_sdp_quad_iff_fromBlocks_posSemidef T U Λ y a b t).mpr hsdpM
    have hδ_bound : ∀ δ : ℝ, 0 < δ →
        (chebyshevRadius S_y) ^ 2 ≤ a + b - b * ‖matCLM U y‖ ^ 2 + t + 2 * δ := by
      intro δ hδ
      let a' := a + δ
      let b' := b + δ
      let t' := t + δ * ‖matCLM U y‖ ^ 2
      have ha' : 0 < a' := by linarith
      have hb' : 0 < b' := by linarith
      have hquad' : ∀ h : EuclideanSpace ℝ n,
          ‖matCLM Γ h‖ ^ 2 ≤ a' * ‖matCLM T h‖ ^ 2 + b' * ‖matCLM U (matCLM Λ h)‖ ^ 2 :=
        fun h ↦ by
          have h0 := hquad h
          nlinarith [sq_nonneg ‖matCLM T h‖, sq_nonneg ‖matCLM U (matCLM Λ h)‖]
      have hsdp' : ∀ (h : EuclideanSpace ℝ n) (α : ℝ),
          0 ≤ a' * ‖matCLM T h‖ ^ 2 + b' * ‖matCLM U (matCLM Λ h)‖ ^ 2 +
            2 * α * (b' * ⟪matCLM U y, matCLM U (matCLM Λ h)⟫_ℝ) + α ^ 2 * t' :=
        fun h α ↦ by
          have h0 := hsdp h α
          have hsq_u : 0 ≤ ‖matCLM U (matCLM Λ h) + α • matCLM U y‖ ^ 2 := sq_nonneg _
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            inner_smul_right] at hsq_u
          have hT : 0 ≤ δ * ‖matCLM T h‖ ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
          have hU : 0 ≤ δ * (‖matCLM U (matCLM Λ h)‖ ^ 2 +
              2 * (α * ⟪matCLM U (matCLM Λ h), matCLM U y⟫_ℝ) +
              α ^ 2 * ‖matCLM U y‖ ^ 2) := mul_nonneg hδ.le hsq_u
          rw [real_inner_comm] at hU
          dsimp only [a', b', t']
          linarith
      let σ' : ℝ := b' / (a' + b')
      have hσ' : σ' ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hb' (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      let g0 : EuclideanSpace ℝ g :=
        matCLM Γ (regMap (matCLM T) (matCLM U) (matCLM Λ) hcoerc hσ' y)
      have hrad_le : chebyshevRadius S_y ≤
          inaccurateLWCE (matCLM T) (matCLM U) (matCLM Λ) (matCLM Γ) y g0 := by
        rw [inaccurateLWCE_eq_toReal_chebyshevEccentricity, chebyshevRadius_def]
        exact ENNReal.toReal_mono (chebyshevEccentricity_lt_top_of_isBounded hbdd_Sy g0).ne
          (chebyshevERadius_le_chebyshevEccentricity S_y g0)
      have hsq1 : (chebyshevRadius S_y) ^ 2 ≤
          (inaccurateLWCE (matCLM T) (matCLM U) (matCLM Λ) (matCLM Γ) y g0) ^ 2 :=
        sq_le_sq' (by linarith [chebyshevRadius_nonneg S_y,
          inaccurateLWCE_nonneg (matCLM T) (matCLM U) (matCLM Λ) (matCLM Γ) y g0]) hrad_le
      have hsq2 := inaccurateLWCE_sq_le_local_sdp (matCLM T) (matCLM U) (matCLM Λ) (matCLM Γ)
        hcoerc hfeas ha' hb' hquad' hsdp'
      have hid : a' + b' - b' * ‖matCLM U y‖ ^ 2 + t' =
          a + b - b * ‖matCLM U y‖ ^ 2 + t + 2 * δ := by
        dsimp only [a', b', t']; ring
      exact hsq1.trans (hid ▸ hsq2)
    by_contra hlt
    push Not at hlt
    have hδ : 0 < ((chebyshevRadius S_y) ^ 2 - (a + b - b * ‖matCLM U y‖ ^ 2 + t)) / 4 := by
      linarith
    linarith [hδ_bound _ hδ]
  exact le_csInf hne hpoint

end MatrixLocalSDP

end LocalSDPHilbert

/-! ### 3. Section 4.3 Normal Equation and `y = 0` Local-Equals-Global Bridge -/

section NormalEquationAndZeroObservation

variable {F Y G H₁ H₂ : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Section 4.3 normal equation (`OR_ANOVA.tex` L1886–1888)**: along the regularized
trajectory `f_{y, τ} = τ • u₀ + v₀`, `twoProjOp V (ker Λ) τ f_{y, τ} = τ • Λ^* y`. -/
theorem twoProjOp_trajectory_eq_adjoint [FiniteDimensional ℝ F]
    (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (τ : ℝ) (y : Y) :
    let u₀ := trajectoryU V Λ hΛ hVW y
    let v₀ := trajectoryV V Λ hΛ hVW y
    twoProjOp V (LinearMap.ker Λ.toLinearMap) τ (τ • u₀ + v₀) = τ • Λ.adjoint y := by
  intro u₀ v₀
  let W := LinearMap.ker Λ.toLinearMap
  have : CompleteSpace W := Λ.isClosed_ker.completeSpace_coe
  have hPW : Wᗮ.starProjection = Λ.adjoint.comp Λ := starProjection_ker_orthogonal_eq Λ hΛ
  have hPV : Vᗮ.starProjection (τ • u₀ + v₀) = τ • u₀ := by
    rw [map_add, map_smul,
      Submodule.starProjection_eq_self_iff.mpr (trajectoryU_mem_orthogonal V Λ hΛ hVW y),
      Submodule.starProjection_orthogonal_apply_eq_zero (trajectoryV_mem V Λ hΛ hVW y), add_zero]
  have hΛu₀ : Λ.adjoint (Λ u₀) = u₀ := by
    rw [← ContinuousLinearMap.comp_apply, ← hPW]
    exact Submodule.starProjection_eq_self_iff.mpr (trajectoryU_mem_ker_orthogonal V Λ hΛ hVW y)
  have hΛv₀ : Λ v₀ = y - Λ u₀ := by
    have hy := apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y
    rw [map_add] at hy
    exact eq_sub_of_add_eq' hy
  rw [twoProjOp_apply, hPV, hPW, ContinuousLinearMap.comp_apply, map_add, map_smul, hΛv₀,
    map_add, map_smul, map_sub, hΛu₀]
  module

/-- Normal-equation form for `regMap` at parameter `σ`:
`twoProjOp V (ker Λ) (tauOfSigma ε η σ) (regMap ...) = tauOfSigma ε η σ • Λ^* y`. -/
theorem twoProjOp_regMap_eq_adjoint [FiniteDimensional ℝ F]
    (V : Submodule ℝ F) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖Vᗮ.starProjection f‖ ‖Λ f‖)
    {ε η σ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (y : Y) :
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    let fσ := regMap T U Λ (coercive_smul_of_coercive _ _ Λ hε hη hcoerc) hσ y
    twoProjOp V (LinearMap.ker Λ.toLinearMap) (tauOfSigma ε η σ) fσ =
      tauOfSigma ε η σ • Λ.adjoint y := by
  intro T U fσ
  let τ := tauOfSigma ε η σ
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := tauOfSigma_mem_Ioo hε hη hσ
  have hfσ : fσ = τ • trajectoryU V Λ hΛ hVW y + trajectoryV V Λ hΛ hVW y := by
    dsimp [fσ, T, U, τ]
    rw [regMap_smul_eq_tauOfSigma Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη hσ hcoerc]
    exact (eq_regMap_of_isRegMinimizer Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hcoerc hτ
      (isRegMinimizer_trajectory V Λ hΛ (trajectoryU_mem_orthogonal V Λ hΛ hVW y)
        (trajectoryU_mem_range_adjoint V Λ hΛ hVW y) (trajectoryV_mem V Λ hΛ hVW y)
        (apply_trajectoryU_add_trajectoryV V Λ hΛ hVW y) ⟨hτ.1.le, hτ.2.le⟩)).symm
  rw [hfσ]
  exact twoProjOp_trajectory_eq_adjoint V Λ hΛ hVW τ y

omit [CompleteSpace F] [CompleteSpace Y] in
/-- At `y = 0`, the compound target value fiber `S_0` is nonempty, symmetric, and has
Chebyshev center `0`. -/
theorem isChebyshevCenter_targetValueSet_zero
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) :
    let S_0 := targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) 0
    (0 : G) ∈ S_0 ∧ (∀ w ∈ S_0, -w ∈ S_0) ∧ IsChebyshevCenter S_0 0 := by
  intro S_0
  have h0 : (0 : G) ∈ S_0 := by
    dsimp only [S_0]
    rw [targetValueSet_compound_eq]
    exact ⟨0, by simp, by simp, by simp⟩
  have hsym : ∀ w ∈ S_0, -w ∈ S_0 := by
    intro w hw
    dsimp only [S_0] at hw ⊢
    rw [targetValueSet_compound_eq] at hw ⊢
    obtain ⟨f, hfT, hfU, rfl⟩ := hw
    refine ⟨-f, by simpa using hfT, ?_, by simp⟩
    simpa [sub_eq_add_neg, map_neg, norm_neg] using hfU
  have hcheb : IsChebyshevCenter S_0 0 := by
    rw [isChebyshevCenter_iff_forall_le]
    intro g
    have h2_le : (2 : ℝ≥0∞) * chebyshevEccentricity S_0 0 ≤
        (2 : ℝ≥0∞) * chebyshevEccentricity S_0 g := by
      rw [chebyshevEccentricity_def, ENNReal.mul_iSup]
      refine iSup_le fun w ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hw ↦ ?_
      have h2 : (2 : ℝ≥0∞) * edist (0 : G) w = edist w (-w) := by
        rw [edist_dist, edist_dist, dist_zero_left, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w,
          norm_smul, Real.norm_of_nonneg zero_le_two, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
      calc (2 : ℝ≥0∞) * edist (0 : G) w = edist w (-w) := h2
        _ ≤ edist w g + edist g (-w) := edist_triangle w g (-w)
        _ ≤ chebyshevEccentricity S_0 g + chebyshevEccentricity S_0 g :=
            add_le_add (by rw [edist_comm]; exact edist_le_chebyshevEccentricity hw g)
              (edist_le_chebyshevEccentricity (hsym w hw) g)
        _ = 2 * chebyshevEccentricity S_0 g := (two_mul _).symm
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).mp h2_le
  exact ⟨h0, hsym, hcheb⟩

omit [CompleteSpace F] [CompleteSpace Y] in
/-- At `y = 0`, the Chebyshev radius equals the local worst-case error at `g = 0`. -/
theorem chebyshevRadius_targetValueSet_zero_eq_inaccurateLWCE
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) :
    chebyshevRadius (targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ)
        (compoundModelSet T U) 0) =
      inaccurateLWCE T U Λ Γ 0 0 := by
  have ⟨_, _, hcheb⟩ := isChebyshevCenter_targetValueSet_zero T U Λ Γ
  rw [inaccurateLWCE_eq_toReal_chebyshevEccentricity, chebyshevRadius_def, ← hcheb]

/-- **Section 4.3 `y = 0` minimal global equals minimal local worst-case error
(`OR_ANOVA.tex` L2065–2067)**: in general Hilbert spaces under Footnote 5 coercivity, the
Chebyshev radius at `y = 0` equals `realIntrinsicRecoveryError` (and
`inaccurateLWCE ... 0 0`). -/
theorem chebyshevRadius_targetValueSet_zero_eq_realIntrinsicRecoveryError
    [CompleteSpace H₁] [CompleteSpace H₂]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖) :
    chebyshevRadius (targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ)
        (compoundModelSet T U) 0) =
      realIntrinsicRecoveryError (compoundTargetMap Y Γ) (compoundInfoMap Λ)
        (compoundModelSet T U) := by
  let S_0 := targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) 0
  let P_sq := {r : ℝ | ∃ f : F, ‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1 ∧ r = ‖Γ f‖ ^ 2}
  have hBdd := bddAbove_sq_norm_comp_of_coercive T U Λ Γ hcoerc
  have hleast := isLeast_sProcedure_two_sq_norm_comp
    T.toLinearMap U.toLinearMap Λ.toLinearMap Γ.toLinearMap hBdd
  have hsInf_eq : sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
      ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2} = sSup P_sq :=
    hleast.csInf_eq
  have hrad_sq : (chebyshevRadius S_0) ^ 2 = sSup P_sq := by
    rw [chebyshevRadius_targetValueSet_zero_eq_inaccurateLWCE, inaccurateLWCE_def]
    let P1 := {r : ℝ | ∃ f : F, ‖T f‖ ≤ 1 ∧ ‖U (0 - Λ f)‖ ≤ 1 ∧ r = ‖Γ f - 0‖}
    have hP1_ne : P1.Nonempty := ⟨0, 0, by simp, by simp, by simp⟩
    have hBdd1 : BddAbove P1 := by
      obtain ⟨M, hM⟩ := hBdd
      refine ⟨Real.sqrt (max M 0), ?_⟩
      rintro r ⟨f, hfT, hfU, rfl⟩
      rw [sub_zero]
      refine Real.le_sqrt_of_sq_le ((hM ⟨f, (sq_le_one_iff₀ (norm_nonneg _)).mpr hfT,
        (sq_le_one_iff₀ (norm_nonneg _)).mpr (by simpa [zero_sub, norm_neg] using hfU), rfl⟩).trans
        (le_max_left M 0))
    have hP_eq : ∀ f : F, (‖T f‖ ≤ 1 ∧ ‖U (0 - Λ f)‖ ≤ 1) ↔
        (‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1) := fun f ↦ by
      simp only [zero_sub, map_neg, norm_neg, sq_le_one_iff₀ (norm_nonneg _)]
    have hPsq_ne : P_sq.Nonempty := ⟨0, 0, by simp, by simp, by simp⟩
    refine le_antisymm ?_ ?_
    · have hle : sSup P1 ≤ Real.sqrt (sSup P_sq) := by
        refine csSup_le hP1_ne ?_
        rintro r ⟨f, hfT, hfU, rfl⟩
        rw [sub_zero]
        have hmem := ((hP_eq f).mp ⟨hfT, hfU⟩)
        exact Real.le_sqrt_of_sq_le (le_csSup hBdd ⟨f, hmem.1, hmem.2, rfl⟩)
      have hP1_nn : 0 ≤ sSup P1 := Real.sSup_nonneg (s := P1) (by
        rintro r ⟨_, _, _, rfl⟩; exact norm_nonneg _)
      have hPsq_nn : 0 ≤ sSup P_sq := Real.sSup_nonneg (s := P_sq) (by
        rintro r ⟨_, _, _, rfl⟩; exact sq_nonneg _)
      have hs := sq_le_sq' (by linarith [Real.sqrt_nonneg (sSup P_sq), hP1_nn]) hle
      rwa [Real.sq_sqrt hPsq_nn] at hs
    · refine csSup_le hPsq_ne ?_
      rintro r ⟨f, hfT, hfU, rfl⟩
      have hmem := (hP_eq f).mpr ⟨hfT, hfU⟩
      have h1 : ‖Γ f‖ ≤ sSup P1 := le_csSup hBdd1 ⟨f, hmem.1, hmem.2, by simp⟩
      exact sq_le_sq' (by linarith [norm_nonneg (Γ f)]) h1
  have hsq : (chebyshevRadius S_0) ^ 2 =
      (realIntrinsicRecoveryError (compoundTargetMap Y Γ) (compoundInfoMap Λ)
        (compoundModelSet T U)) ^ 2 := by
    rw [realIntrinsicRecoveryError_compound_sq_eq_sInf T U Λ Γ hcoerc, hsInf_eq, hrad_sq]
  exact (sq_eq_sq₀ (chebyshevRadius_nonneg S_0) (realIntrinsicRecoveryError_nonneg _ _ _)).mp hsq

/-- For every `y`, `chebyshevRadius S_y ≤ chebyshevRadius S_0` under Footnote 5 coercivity. -/
theorem chebyshevRadius_compound_le_zero [CompleteSpace H₁] [CompleteSpace H₂]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G)
    (hcoerc : ∃ δ : ℝ, 0 < δ ∧ ∀ f : F, δ * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖) (y : Y) :
    chebyshevRadius (targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ)
        (compoundModelSet T U) y) ≤
      chebyshevRadius (targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ)
        (compoundModelSet T U) 0) := by
  rw [chebyshevRadius_targetValueSet_zero_eq_realIntrinsicRecoveryError T U Λ Γ hcoerc,
    realIntrinsicRecoveryError_def, intrinsicRecoveryError_eq_infoERadius, chebyshevRadius_def]
  have hne_top :
      infoERadius (compoundTargetMap Y Γ) (compoundInfoMap Λ) (compoundModelSet T U) ≠ ⊤ := by
    rw [← intrinsicRecoveryError_eq_infoERadius,
      intrinsicRecoveryError_compound_eq_ofReal T U Λ Γ hcoerc]
    exact ENNReal.ofReal_ne_top
  rw [infoERadius_def] at hne_top ⊢
  by_cases hy : y ∈ compoundInfoMap Λ '' compoundModelSet T U
  · exact ENNReal.toReal_mono hne_top (le_iSup₂ (f := fun z _ ↦
      chebyshevERadius (targetValueSet (compoundTargetMap Y Γ) (compoundInfoMap Λ)
        (compoundModelSet T U) z)) y hy)
  · rw [targetValueSet_eq_empty_of_notMem _ hy, chebyshevERadius_empty, ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg

/-- **Section 4.3 `y = 0` specialization of Theorem 7 (`OR_ANOVA.tex` L2065–2076, L2145)**:
at `y = 0`, `δ = 0`, and the squared minimal global worst-case error equals
`foucartDualObj V (ker Λ) ε η 0 τs` at the unique root `τs` of `sexticVal c ε η 0 τs = 0`
satisfying `twoProjMinEig V (ker Λ) τs * rDenom ε η 0 τs = rNum ε η τs`. -/
theorem thmNov2_sextic_at_zero [FiniteDimensional ℝ F]
    (V : Submodule ℝ F) (hV : V ≠ ⊥) (Λ : F →L[ℝ] Y)
    (hΛ : Λ.comp Λ.adjoint = ContinuousLinearMap.id ℝ Y)
    (hVW : V ⊓ LinearMap.ker Λ.toLinearMap = ⊥) (hW : LinearMap.ker Λ.toLinearMap ≠ ⊥)
    (hnot : ¬ (V ⟂ LinearMap.ker Λ.toLinearMap))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let W := LinearMap.ker Λ.toLinearMap
    let c := twoProjConst V W
    let T := ε⁻¹ • Vᗮ.starProjection
    let U := η⁻¹ • ContinuousLinearMap.id ℝ Y
    ∃ τs : ℝ,
      (∀ τ : ℝ, τ ∈ Set.uIcc (1 / 2 : ℝ) (ε / (ε + η)) ∧
        sexticVal c ε η 0 τ = 0 ↔ τ = τs) ∧
      twoProjMinEig V W τs * rDenom ε η 0 τs = rNum ε η τs ∧
      (realIntrinsicRecoveryError (compoundTargetMap Y (ContinuousLinearMap.id ℝ F))
        (compoundInfoMap Λ) (compoundModelSet T U)) ^ 2 =
        foucartDualObj V W ε η 0 τs := by
  intro W c T U
  have hcoerc : ∃ d : ℝ, 0 < d ∧ ∀ f : F, d * ‖f‖ ≤ max ‖T f‖ ‖U (Λ f)‖ :=
    coercive_smul_of_coercive Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ hε hη
      (exists_coercive_of_finiteDimensional Vᗮ.starProjection (ContinuousLinearMap.id ℝ Y) Λ
        (by simpa [ContinuousLinearMap.id_comp] using
          ker_starProjection_orthogonal_inter_ker_eq_bot V Λ hVW))
  have hδ0 : inaccurateDelta V Λ 0 = 0 := by
    rw [inaccurateDelta_eq_norm_trajectoryU V Λ hΛ hVW 0,
      (trajectoryU_eq_zero_iff V Λ hΛ hVW 0).mpr ⟨0, V.zero_mem, map_zero Λ⟩, norm_zero]
  have hδ : inaccurateDelta V Λ 0 ≤ ε + η := by rw [hδ0]; linarith
  obtain ⟨τs, hτs_iff, _, _, heq, _, _, _, hrad_sq, _, _⟩ :=
    thmNov2_sextic V hV Λ hΛ hVW hW hnot hε hη hδ
  rw [hδ0] at hτs_iff heq hrad_sq
  have hrad_eq := chebyshevRadius_targetValueSet_zero_eq_realIntrinsicRecoveryError T U Λ
    (ContinuousLinearMap.id ℝ F) hcoerc
  exact ⟨τs, hτs_iff, heq, by rw [← hrad_eq]; exact hrad_sq⟩

end NormalEquationAndZeroObservation

end Papers.arxiv_2609_38749

end

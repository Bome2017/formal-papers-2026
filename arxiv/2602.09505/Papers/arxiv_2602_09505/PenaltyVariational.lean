module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Sæbye Carøe, Mirza
   Karamehmedović, Pierre Maréchal, "Interpolating between Tikhonov regularization and
   spectral cutoff", arXiv:2602.09505 (v1), https://arxiv.org/abs/2602.09505v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09505.InterpolatingFilters
public import Papers.arxiv_2602_09505.PenaltyOperators

/-!
# Variational Optimality and Non-Generalized-Tikhonov Scaling

This module formalizes under standard Lean axioms the unique variational characterization of the
interpolating spectral reconstruction `f_α = V [σ⁻¹ q_τ(α, σ)] W* g` as the global minimizer of
`(1 / 2) ‖g - T f‖² + (1 / 2) ‖H_α f‖²` on `D(H_α)`, together with the non-membership of the
family `(q_τ)_{τ > 0}` in the generalized Tikhonov class with `α`-linear penalty weight. It also
re-exports `InterpolatingFilters` and `PenaltyOperators`.

## Main declarations

* `Papers.arxiv_2602_09505.interpObjective`, `Papers.arxiv_2602_09505.interpMinimizer`,
  `Papers.arxiv_2602_09505.normal_eq_interpMinimizer`,
  `Papers.arxiv_2602_09505.interpObjective_sub_minimizer`,
  `Papers.arxiv_2602_09505.existsUnique_isLeast_interpObjective`: the variational objective
  `(1 / 2) ‖g - T f‖² + (1 / 2) ‖H_α f‖²`, spectral reconstruction `f_α`, normal equation
  `(T* T + H_α* H_α) f_α = T* g`, exact quadratic excess identity, and global existence and strict
  uniqueness of the minimizer.
* `Papers.arxiv_2602_09505.not_exists_linear_alpha_penalty`: for `τ > 0` on a nontrivial Hilbert
  space `F`, `‖H_α f‖²` is not of the generalized Tikhonov form `α · P(f)` for any `α`-independent
  functional `P`.

## Source correspondence

Corresponds to `arXiv:2602.09505v1` (`main.tex`, lines 660–710):
* Section 2.2: `interpObjective`, `interpMinimizer`,
  `normal_eq_interpMinimizer`, `existsUnique_isLeast_interpObjective`,
  `not_exists_linear_alpha_penalty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2602_09505

/-! ### Variational minimization and non-generalized-Tikhonov scaling -/

section VariationalObjectiveDef

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {T : F →L[𝕜] G}

/-- The Tikhonov–cutoff interpolating variational objective
`J_{τ, α, g}(f) = (1 / 2) ‖g - T f‖² + (1 / 2) ‖H_α f‖²` on `D(H_α)`. -/
def interpObjective (E : SingularValueExpansion T) (τ α : ℝ) (g : G)
    (f : (penaltyOp E τ α).domain) : ℝ :=
  1 / 2 * ‖g - T (f : F)‖ ^ 2 + 1 / 2 * ‖penaltyOp E τ α f‖ ^ 2

/-- Definitional formula for `interpObjective`. -/
theorem interpObjective_def (E : SingularValueExpansion T) (τ α : ℝ) (g : G)
    (f : (penaltyOp E τ α).domain) :
    interpObjective E τ α g f =
      1 / 2 * ‖g - T (f : F)‖ ^ 2 + 1 / 2 * ‖penaltyOp E τ α f‖ ^ 2 :=
  rfl

end VariationalObjectiveDef

section VariationalOptimality

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {T : F →L[𝕜] G}

private lemma memLp_two_mul_of_ae_bound {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {ψ : M → 𝕜} (hψ_meas : AEStronglyMeasurable ψ μ) {C : ℝ} (hbound : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C)
    (w : Lp 𝕜 2 μ) : MemLp (fun x ↦ ψ x * w x) 2 μ := by
  have hψ : MemLp ψ ∞ μ := memLp_top_of_bound hψ_meas C hbound
  exact (Lp.memLp (l2BoundedMult μ ψ hψ w)).ae_eq (l2BoundedMult_apply_ae μ ψ hψ w)

omit [CompleteSpace F] [CompleteSpace G] in
/-- Essential boundedness of the spectral reconstruction multiplier
`x ↦ ((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : 𝕜)` for `0 ≤ τ` and `0 < α`. -/
theorem memLp_inv_σ_mul_interpFilter (E : SingularValueExpansion T) {τ α : ℝ}
    (hτ : 0 ≤ τ) (hα : 0 < α) :
    MemLp (fun x ↦ (((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : ℝ) : 𝕜)) ∞ E.μ := by
  have hmeas_real : Measurable (fun x ↦ (E.σ x)⁻¹ * interpFilter τ α (E.σ x)) :=
    E.measurable_σ.inv.mul ((measurable_interpFilter τ α).comp E.measurable_σ)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : ℝ) : 𝕜)) E.μ :=
    (RCLike.continuous_ofReal.measurable.comp hmeas_real).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (1 / Real.sqrt α) ?_
  filter_upwards [E.ae_pos_σ] with x hpos
  have hq := interpFilter_le_inv_sqrt_mul hτ hα hpos.le
  rw [abs_of_nonneg (interpFilter_nonneg τ α (E.σ x))] at hq
  have hnonneg : 0 ≤ (E.σ x)⁻¹ * interpFilter τ α (E.σ x) :=
    mul_nonneg (inv_nonneg.mpr hpos.le) (interpFilter_nonneg τ α (E.σ x))
  rw [RCLike.norm_ofReal, abs_of_nonneg hnonneg]
  calc (E.σ x)⁻¹ * interpFilter τ α (E.σ x)
      ≤ (E.σ x)⁻¹ * (1 / Real.sqrt α * E.σ x) :=
        mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hpos.le)
    _ = 1 / Real.sqrt α := by field_simp [hpos.ne']

/-- The spectral candidate reconstruction `f_α = V [σ⁻¹ q_τ(α, σ)] W* g` for `0 ≤ τ` and
`0 < α`. -/
def interpMinimizer (E : SingularValueExpansion T) (τ : ℝ) (hτ : 0 ≤ τ)
    (α : ℝ) (hα : 0 < α) (g : G) : F :=
  E.V (l2BoundedMult E.μ (fun x ↦ (((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : ℝ) : 𝕜))
    (memLp_inv_σ_mul_interpFilter E hτ hα)
    (E.W.toContinuousLinearMap.adjoint g))

omit [CompleteSpace F] in
/-- Definitional formula for `interpMinimizer`. -/
theorem interpMinimizer_def (E : SingularValueExpansion T) (τ : ℝ) (hτ : 0 ≤ τ)
    (α : ℝ) (hα : 0 < α) (g : G) :
    interpMinimizer E τ hτ α hα g =
      E.V (l2BoundedMult E.μ (fun x ↦ (((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : ℝ) : 𝕜))
        (memLp_inv_σ_mul_interpFilter E hτ hα)
        (E.W.toContinuousLinearMap.adjoint g)) :=
  rfl

omit [CompleteSpace F] in
/-- Almost-everywhere spectral formula
`(V* f_α)(x) = σ(x)⁻¹ q_τ(α, σ(x)) (W* g)(x)`. -/
theorem symm_V_interpMinimizer_ae (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) :
    ∀ᵐ x ∂E.μ,
      (E.V.symm (interpMinimizer E τ hτ α hα g)) x =
        (((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : ℝ) : 𝕜) *
          (E.W.toContinuousLinearMap.adjoint g) x := by
  rw [interpMinimizer_def, E.V.symm_apply_apply]
  exact l2BoundedMult_apply_ae E.μ _ _ (E.W.toContinuousLinearMap.adjoint g)

private lemma rpow_one_add_half_sq {u τ : ℝ} (hu : 0 ≤ u) :
    (u ^ (1 + τ / 2)) ^ 2 = u ^ (2 + τ) := by
  rw [← Real.rpow_natCast (u ^ (1 + τ / 2)) 2, ← Real.rpow_mul hu]
  congr 1
  ring

private lemma penalty_mult_interpFilter_eq {s τ α : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s) :
    s ^ (-(τ / 2)) * (s⁻¹ * interpFilter τ α s) =
      s ^ (1 + τ / 2) / (s ^ (2 + τ) + Real.sqrt α ^ (2 + τ)) := by
  rw [interpFilter_eq_rpow_div hτ hs.le, ← mul_assoc, ← mul_div_assoc]
  congr 1
  rw [← Real.rpow_neg_one s, ← Real.rpow_add hs, ← Real.rpow_add hs]
  congr 1
  ring

omit [CompleteSpace F] in
/-- Every spectral reconstruction `interpMinimizer E τ hτ α hα g` belongs to the domain of
`penaltyOp E τ α` (equivalently `penaltyDomain E τ`). -/
theorem interpMinimizer_mem_penaltyDomain (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) :
    interpMinimizer E τ hτ α hα g ∈ (penaltyOp E τ α).domain := by
  let w : Lp 𝕜 2 E.μ := E.W.toContinuousLinearMap.adjoint g
  let ψ : E.M → 𝕜 := fun x ↦
    ((E.σ x ^ (-(τ / 2)) * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x)) : ℝ) : 𝕜)
  have hψ_meas_real :
      Measurable (fun x ↦ E.σ x ^ (-(τ / 2)) * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x))) :=
    (E.measurable_σ.pow_const (-(τ / 2))).mul
      (E.measurable_σ.inv.mul ((measurable_interpFilter τ α).comp E.measurable_σ))
  have hψ_meas : AEStronglyMeasurable ψ E.μ :=
    (RCLike.continuous_ofReal.measurable.comp hψ_meas_real).aestronglyMeasurable
  let a : ℝ := Real.sqrt α
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have hv_pos : 0 < a ^ (1 + τ / 2) := Real.rpow_pos_of_pos ha _
  have hbound : ∀ᵐ x ∂E.μ, ‖ψ x‖ ≤ 1 / (2 * a ^ (1 + τ / 2)) := by
    filter_upwards [E.ae_pos_σ] with x hpos
    dsimp only [ψ]
    rw [RCLike.norm_ofReal, penalty_mult_interpFilter_eq hτ hpos]
    let u : ℝ := E.σ x ^ (1 + τ / 2)
    let v : ℝ := a ^ (1 + τ / 2)
    have hu : 0 < u := Real.rpow_pos_of_pos hpos _
    have hdenom : E.σ x ^ (2 + τ) + a ^ (2 + τ) = u ^ 2 + v ^ 2 := by
      rw [rpow_one_add_half_sq hpos.le, rpow_one_add_half_sq ha.le]
    rw [hdenom, abs_of_nonneg (div_nonneg hu.le (by positivity)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
    nlinarith
  have hmem : MemLp (fun x ↦ ψ x * w x) 2 E.μ :=
    memLp_two_mul_of_ae_bound hψ_meas hbound w
  refine hmem.ae_eq ?_
  filter_upwards [symm_V_interpMinimizer_ae E hτ hα g] with x hx
  have hx' : (E.V.symm.toLinearMap (interpMinimizer E τ hτ α hα g)) x =
      (((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : ℝ) : 𝕜) * w x := hx
  dsimp only [ψ]
  rw [hx']
  simp only [RCLike.ofReal_mul]
  ring

omit [CompleteSpace F] in
/-- Applying `penaltyOp E τ α` to `interpMinimizer E τ hτ α hα g` yields a vector in
`(penaltyOp E τ α).domain` (and therefore in `(penaltyOp E τ α).adjoint.domain`). -/
theorem penaltyOp_interpMinimizer_mem_domain (E : SingularValueExpansion T) {τ : ℝ}
    (hτ : 0 ≤ τ) {α : ℝ} (hα : 0 < α) (g : G) :
    penaltyOp E τ α ⟨interpMinimizer E τ hτ α hα g,
      interpMinimizer_mem_penaltyDomain E hτ hα g⟩ ∈ (penaltyOp E τ α).domain := by
  let f₀ : (penaltyOp E τ α).domain :=
    ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩
  let w : Lp 𝕜 2 E.μ := E.W.toContinuousLinearMap.adjoint g
  let a : ℝ := Real.sqrt α
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  let ψ : E.M → 𝕜 := fun x ↦
    ((E.σ x ^ (-(τ / 2)) * (a ^ (1 + τ / 2) *
      (E.σ x ^ (-(τ / 2)) * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x)))) : ℝ) : 𝕜)
  have hψ_meas_real :
      Measurable (fun x ↦ E.σ x ^ (-(τ / 2)) * (a ^ (1 + τ / 2) *
        (E.σ x ^ (-(τ / 2)) * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x))))) :=
    (E.measurable_σ.pow_const (-(τ / 2))).mul <|
      measurable_const.mul <|
        (E.measurable_σ.pow_const (-(τ / 2))).mul
          (E.measurable_σ.inv.mul ((measurable_interpFilter τ α).comp E.measurable_σ))
  have hψ_meas : AEStronglyMeasurable ψ E.μ :=
    (RCLike.continuous_ofReal.measurable.comp hψ_meas_real).aestronglyMeasurable
  let Cσ : ℝ := max 0 (eLpNormEssSup E.σ E.μ).toReal
  have ha_pow : 0 < a ^ (1 + τ / 2) := Real.rpow_pos_of_pos ha _
  have hbound : ∀ᵐ x ∂E.μ, ‖ψ x‖ ≤ a ^ (1 + τ / 2) / a ^ (2 + τ) * Cσ := by
    filter_upwards [E.ae_pos_σ, ae_σ_le_toReal_eLpNormEssSup E] with x hpos hle
    dsimp only [ψ]
    rw [RCLike.norm_ofReal, penalty_mult_interpFilter_eq hτ hpos]
    have hnum_eq :
        E.σ x ^ (-(τ / 2)) * (a ^ (1 + τ / 2) * (E.σ x ^ (1 + τ / 2) /
          (E.σ x ^ (2 + τ) + a ^ (2 + τ)))) =
          a ^ (1 + τ / 2) * E.σ x / (E.σ x ^ (2 + τ) + a ^ (2 + τ)) := by
      have hprod : E.σ x ^ (-(τ / 2)) * E.σ x ^ (1 + τ / 2) = E.σ x := by
        rw [← Real.rpow_add hpos]
        have hexp : -(τ / 2) + (1 + τ / 2) = 1 := by ring
        rw [hexp, Real.rpow_one]
      calc E.σ x ^ (-(τ / 2)) * (a ^ (1 + τ / 2) * (E.σ x ^ (1 + τ / 2) /
            (E.σ x ^ (2 + τ) + a ^ (2 + τ))))
          = a ^ (1 + τ / 2) * (E.σ x ^ (-(τ / 2)) * E.σ x ^ (1 + τ / 2)) /
              (E.σ x ^ (2 + τ) + a ^ (2 + τ)) := by ring
        _ = a ^ (1 + τ / 2) * E.σ x / (E.σ x ^ (2 + τ) + a ^ (2 + τ)) := by rw [hprod]
    rw [hnum_eq]
    have ha2 : 0 < a ^ (2 + τ) := Real.rpow_pos_of_pos ha _
    have hs2 : 0 ≤ E.σ x ^ (2 + τ) := Real.rpow_nonneg hpos.le _
    rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
    calc a ^ (1 + τ / 2) * E.σ x / (E.σ x ^ (2 + τ) + a ^ (2 + τ))
        ≤ a ^ (1 + τ / 2) * E.σ x / a ^ (2 + τ) :=
          div_le_div_of_nonneg_left (by positivity) ha2 (by linarith)
      _ = a ^ (1 + τ / 2) / a ^ (2 + τ) * E.σ x := by ring
      _ ≤ a ^ (1 + τ / 2) / a ^ (2 + τ) * Cσ :=
          mul_le_mul_of_nonneg_left (hle.trans (le_max_right 0 _)) (by positivity)
  have hmem : MemLp (fun x ↦ ψ x * w x) 2 E.μ :=
    memLp_two_mul_of_ae_bound hψ_meas hbound w
  refine hmem.ae_eq ?_
  filter_upwards [Lp.coeFn_smul ((a ^ (1 + τ / 2) : ℝ) : 𝕜) (E.V.symm (penaltyOpUnit E τ f₀)),
    symm_V_penaltyOpUnit_ae E τ f₀, symm_V_interpMinimizer_ae E hτ hα g] with
    x hsmul hunit hf₀
  have hpen : (E.V.symm.toLinearMap (penaltyOp E τ α f₀)) x =
      ((a ^ (1 + τ / 2) : ℝ) : 𝕜) *
        (((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) * (E.V.symm (f₀ : F)) x) := by
    change (E.V.symm (penaltyOp E τ α f₀)) x = _
    rw [penaltyOp_apply, map_smul]
    exact hsmul.trans (by rw [Pi.smul_apply, smul_eq_mul, hunit])
  dsimp only [ψ]
  rw [hpen, hf₀]
  dsimp only [w]
  simp only [RCLike.ofReal_mul]
  ring

/-- Membership of `penaltyOp E τ α ⟨f_α, _⟩` in `(penaltyOp E τ α).adjoint.domain`. -/
theorem penaltyOp_interpMinimizer_mem_adjoint_domain (E : SingularValueExpansion T) {τ : ℝ}
    (hτ : 0 ≤ τ) {α : ℝ} (hα : 0 < α) (g : G) :
    penaltyOp E τ α ⟨interpMinimizer E τ hτ α hα g,
      interpMinimizer_mem_penaltyDomain E hτ hα g⟩ ∈ (penaltyOp E τ α).adjoint.domain := by
  rw [adjoint_penaltyOp E hτ hα]
  exact penaltyOp_interpMinimizer_mem_domain E hτ hα g

/-- **Normal equation (self-adjoint form).** For `0 ≤ τ`, `0 < α`, and `g : G`, the spectral
reconstruction `f_α = interpMinimizer E τ hτ α hα g` satisfies
`T* (T f_α) + H_α (H_α f_α) = T* g`. -/
theorem normal_eq_selfAdjoint_interpMinimizer (E : SingularValueExpansion T) {τ : ℝ}
    (hτ : 0 ≤ τ) {α : ℝ} (hα : 0 < α) (g : G) :
    let f₀ : (penaltyOp E τ α).domain :=
      ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩
    T.adjoint (T (f₀ : F)) +
      penaltyOp E τ α ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_domain E hτ hα g⟩ =
      T.adjoint g := by
  intro f₀
  let h₀ : (penaltyOp E τ α).domain :=
    ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_domain E hτ hα g⟩
  let w : Lp 𝕜 2 E.μ := E.W.toContinuousLinearMap.adjoint g
  let a : ℝ := Real.sqrt α
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  apply E.V.symm.injective
  rw [map_add]
  have hTT :
      E.V.symm (T.adjoint (T (f₀ : F))) =
        l2BoundedMult E.μ (fun x ↦ ((E.σ x ^ 2 : ℝ) : 𝕜)) E.memLp_σ_sq (E.V.symm (f₀ : F)) := by
    have h := DFunLike.congr_fun (E.adjoint_comp_self_eq E.memLp_σ_sq) (f₀ : F)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, E.V.symm_apply_apply] using
      congrArg E.V.symm h
  have hTg : E.V.symm (T.adjoint g) = E.multOp w := by
    have h := DFunLike.congr_fun E.adjoint_eq g
    simpa only [w, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, E.V.symm_apply_apply] using
      congrArg E.V.symm h
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (E.V.symm (T.adjoint (T (f₀ : F))))
    (E.V.symm (penaltyOp E τ α h₀)),
    hTT ▸ l2BoundedMult_apply_ae E.μ (fun x ↦ ((E.σ x ^ 2 : ℝ) : 𝕜)) E.memLp_σ_sq
      (E.V.symm (f₀ : F)),
    Lp.coeFn_smul ((a ^ (1 + τ / 2) : ℝ) : 𝕜) (E.V.symm (penaltyOpUnit E τ h₀)),
    symm_V_penaltyOpUnit_ae E τ h₀,
    Lp.coeFn_smul ((a ^ (1 + τ / 2) : ℝ) : 𝕜) (E.V.symm (penaltyOpUnit E τ f₀)),
    symm_V_penaltyOpUnit_ae E τ f₀,
    symm_V_interpMinimizer_ae E hτ hα g,
    hTg ▸ E.multOp_apply_ae w,
    E.ae_pos_σ] with x hadd hTTx hsmul_h₀ hunit_h₀ hsmul_f₀ hunit_f₀ hf₀ hTgx hpos
  have hpen_f₀ :
      (E.V.symm (h₀ : F)) x =
        ((a ^ (1 + τ / 2) : ℝ) : 𝕜) *
          (((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) * (E.V.symm (f₀ : F)) x) := by
    change (E.V.symm (penaltyOp E τ α f₀)) x = _
    rw [penaltyOp_apply, map_smul]
    exact hsmul_f₀.trans (by rw [Pi.smul_apply, smul_eq_mul, hunit_f₀])
  have hpen_h₀ :
      (E.V.symm (penaltyOp E τ α h₀)) x =
        ((a ^ (1 + τ / 2) : ℝ) : 𝕜) *
          (((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) * (E.V.symm (h₀ : F)) x) := by
    rw [penaltyOp_apply, map_smul]
    exact hsmul_h₀.trans (by rw [Pi.smul_apply, smul_eq_mul, hunit_h₀])
  rw [hadd, Pi.add_apply, hTTx, hpen_h₀, hpen_f₀, hf₀, hTgx]
  have hreal :
      E.σ x ^ 2 * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x)) +
        a ^ (1 + τ / 2) * (E.σ x ^ (-(τ / 2)) *
          (a ^ (1 + τ / 2) * (E.σ x ^ (-(τ / 2)) * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x))))) =
        E.σ x := by
    have h1 : E.σ x ^ 2 * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x)) =
        E.σ x * (E.σ x ^ (2 + τ) / (E.σ x ^ (2 + τ) + a ^ (2 + τ))) := by
      rw [interpFilter_eq_rpow_div hτ hpos.le]
      field_simp [hpos.ne']
      rfl
    have h2 :
        a ^ (1 + τ / 2) * (E.σ x ^ (-(τ / 2)) *
          (a ^ (1 + τ / 2) * (E.σ x ^ (-(τ / 2)) * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x))))) =
          E.σ x * (a ^ (2 + τ) / (E.σ x ^ (2 + τ) + a ^ (2 + τ))) := by
      rw [penalty_mult_interpFilter_eq hτ hpos]
      have ha_sq : a ^ (1 + τ / 2) * a ^ (1 + τ / 2) = a ^ (2 + τ) := by
        rw [← sq, rpow_one_add_half_sq ha.le]
      have hs_prod : E.σ x ^ (-(τ / 2)) * E.σ x ^ (1 + τ / 2) = E.σ x := by
        rw [← Real.rpow_add hpos]
        have hexp : -(τ / 2) + (1 + τ / 2) = 1 := by ring
        rw [hexp, Real.rpow_one]
      calc a ^ (1 + τ / 2) * (E.σ x ^ (-(τ / 2)) *
            (a ^ (1 + τ / 2) * (E.σ x ^ (1 + τ / 2) / (E.σ x ^ (2 + τ) + a ^ (2 + τ)))))
          = (a ^ (1 + τ / 2) * a ^ (1 + τ / 2)) *
              (E.σ x ^ (-(τ / 2)) * E.σ x ^ (1 + τ / 2)) /
              (E.σ x ^ (2 + τ) + a ^ (2 + τ)) := by ring
        _ = E.σ x * (a ^ (2 + τ) / (E.σ x ^ (2 + τ) + a ^ (2 + τ))) := by
            rw [ha_sq, hs_prod]; ring
    have hdenom_pos : 0 < E.σ x ^ (2 + τ) + a ^ (2 + τ) :=
      add_pos (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos ha _)
    rw [h1, h2, ← mul_add, ← add_div, div_self hdenom_pos.ne', mul_one]
  have hcast := congrArg (fun r : ℝ ↦ (r : 𝕜)) hreal
  dsimp only [w]
  calc ((E.σ x ^ 2 : ℝ) : 𝕜) * ((((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : ℝ) : 𝕜) *
          (E.W.toContinuousLinearMap.adjoint g) x) +
        ((a ^ (1 + τ / 2) : ℝ) : 𝕜) * (((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) *
          (((a ^ (1 + τ / 2) : ℝ) : 𝕜) * (((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) *
            ((((E.σ x)⁻¹ * interpFilter τ α (E.σ x) : ℝ) : 𝕜) *
              (E.W.toContinuousLinearMap.adjoint g) x))))
      = (((E.σ x ^ 2 * ((E.σ x)⁻¹ * interpFilter τ α (E.σ x)) +
          a ^ (1 + τ / 2) * (E.σ x ^ (-(τ / 2)) *
            (a ^ (1 + τ / 2) * (E.σ x ^ (-(τ / 2)) *
              ((E.σ x)⁻¹ * interpFilter τ α (E.σ x)))))) : ℝ) : 𝕜) *
          (E.W.toContinuousLinearMap.adjoint g) x := by
        simp only [RCLike.ofReal_add, RCLike.ofReal_mul]
        ring
    _ = (E.σ x : 𝕜) * (E.W.toContinuousLinearMap.adjoint g) x := by rw [hcast]

/-- **Normal equation (`(T* T + H_α* H_α) f_α = T* g`).** For `0 ≤ τ`, `0 < α`, and `g : G`,
`interpMinimizer E τ hτ α hα g` satisfies the operator normal equation with
`(penaltyOp E τ α).adjoint`. -/
theorem normal_eq_interpMinimizer (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) :
    let f₀ : (penaltyOp E τ α).domain :=
      ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩
    T.adjoint (T (f₀ : F)) +
      (penaltyOp E τ α).adjoint
        ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_adjoint_domain E hτ hα g⟩ =
      T.adjoint g := by
  intro f₀
  have heq :
      (penaltyOp E τ α).adjoint
          ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_adjoint_domain E hτ hα g⟩ =
        penaltyOp E τ α ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_domain E hτ hα g⟩ := by
    exact LinearPMap.dExt_iff.mp (adjoint_penaltyOp E hτ hα) |>.2 rfl
  rw [heq]
  exact normal_eq_selfAdjoint_interpMinimizer E hτ hα g

/-- First-order variational orthogonality identity: for every `v ∈ D(H_α)`,
`⟪T f_α - g, T v⟫ + ⟪H_α f_α, H_α v⟫ = 0`. -/
theorem eulerLagrange_interpMinimizer (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) (v : (penaltyOp E τ α).domain) :
    let f₀ : (penaltyOp E τ α).domain :=
      ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩
    ⟪T (f₀ : F) - g, T (v : F)⟫_𝕜 + ⟪penaltyOp E τ α f₀, penaltyOp E τ α v⟫_𝕜 = 0 := by
  intro f₀
  have h1 : ⟪T (f₀ : F) - g, T (v : F)⟫_𝕜 =
      ⟪T.adjoint (T (f₀ : F)) - T.adjoint g, (v : F)⟫_𝕜 := by
    rw [← map_sub, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ⟪penaltyOp E τ α f₀, penaltyOp E τ α v⟫_𝕜 =
      ⟪(penaltyOp E τ α).adjoint
        ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_adjoint_domain E hτ hα g⟩,
        (v : F)⟫_𝕜 :=
    (((penaltyOp E τ α).adjoint_isFormalAdjoint (dense_domain_penaltyOp E hτ α))
      ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_adjoint_domain E hτ hα g⟩ v).symm
  rw [h1, h2, ← inner_add_left]
  have hnorm_eq := normal_eq_interpMinimizer E hτ hα g
  have hzero :
      T.adjoint (T (f₀ : F)) - T.adjoint g +
        (penaltyOp E τ α).adjoint
          ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_adjoint_domain E hτ hα g⟩ = 0 := by
    calc T.adjoint (T (f₀ : F)) - T.adjoint g +
          (penaltyOp E τ α).adjoint
            ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_adjoint_domain E hτ hα g⟩
        = (T.adjoint (T (f₀ : F)) +
            (penaltyOp E τ α).adjoint
              ⟨penaltyOp E τ α f₀, penaltyOp_interpMinimizer_mem_adjoint_domain E hτ hα g⟩) -
            T.adjoint g := by abel
      _ = T.adjoint g - T.adjoint g := by rw [hnorm_eq]
      _ = 0 := sub_self _
  rw [hzero, inner_zero_left]

/-- **Exact quadratic excess identity.** For every `f ∈ D(H_α)`, the excess objective above
`f_α = interpMinimizer E τ hτ α hα g` equals
`(1 / 2) ‖T (f - f_α)‖² + (1 / 2) ‖H_α (f - f_α)‖²`. -/
theorem interpObjective_sub_minimizer (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) (f : (penaltyOp E τ α).domain) :
    let f₀ : (penaltyOp E τ α).domain :=
      ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩
    interpObjective E τ α g f - interpObjective E τ α g f₀ =
      1 / 2 * ‖T ((f : F) - (f₀ : F))‖ ^ 2 +
        1 / 2 * ‖penaltyOp E τ α (f - f₀)‖ ^ 2 := by
  intro f₀
  let v : (penaltyOp E τ α).domain := f - f₀
  have hv_coe : (v : F) = (f : F) - (f₀ : F) := rfl
  have horth_re :
      RCLike.re ⟪T (f₀ : F) - g, T (v : F)⟫_𝕜 +
        RCLike.re ⟪penaltyOp E τ α f₀, penaltyOp E τ α v⟫_𝕜 = 0 := by
    rw [← map_add, eulerLagrange_interpMinimizer E hτ hα g v, map_zero]
  have hT_split : T (f : F) - g = (T (f₀ : F) - g) + T (v : F) := by
    rw [hv_coe, map_sub]
    abel
  have hH_split : penaltyOp E τ α f = penaltyOp E τ α f₀ + penaltyOp E τ α v := by
    have hf_eq : f = f₀ + v := by dsimp only [v]; abel
    conv_lhs => rw [hf_eq]
    exact (penaltyOp E τ α).map_add f₀ v
  have hnorm_T :
      ‖g - T (f : F)‖ ^ 2 =
        ‖g - T (f₀ : F)‖ ^ 2 + 2 * RCLike.re ⟪T (f₀ : F) - g, T (v : F)⟫_𝕜 +
          ‖T (v : F)‖ ^ 2 := by
    rw [norm_sub_rev g (T (f : F)), norm_sub_rev g (T (f₀ : F)), hT_split,
      norm_add_sq (𝕜 := 𝕜)]
  have hnorm_H :
      ‖penaltyOp E τ α f‖ ^ 2 =
        ‖penaltyOp E τ α f₀‖ ^ 2 +
          2 * RCLike.re ⟪penaltyOp E τ α f₀, penaltyOp E τ α v⟫_𝕜 +
          ‖penaltyOp E τ α v‖ ^ 2 := by
    rw [hH_split, norm_add_sq (𝕜 := 𝕜)]
  rw [interpObjective_def, interpObjective_def, hnorm_T, hnorm_H, ← hv_coe]
  linarith

/-- Global optimality inequality: `interpMinimizer E τ hτ α hα g` minimizes
`interpObjective E τ α g` over all `f ∈ D(H_α)`. -/
theorem interpMinimizer_le_interpObjective (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) (f : (penaltyOp E τ α).domain) :
    interpObjective E τ α g
        ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩ ≤
      interpObjective E τ α g f := by
  have hexcess := interpObjective_sub_minimizer E hτ hα g f
  dsimp only at hexcess
  have hnonneg :
      0 ≤ 1 / 2 * ‖T ((f : F) - interpMinimizer E τ hτ α hα g)‖ ^ 2 +
        1 / 2 * ‖penaltyOp E τ α
          (f - ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩)‖ ^
          2 := by
    positivity
  linarith

/-- Strict uniqueness of the objective value: `interpObjective E τ α g f` attains the minimum
value at `f_α` if and only if `f = ⟨f_α, _⟩`. -/
theorem interpObjective_eq_minimizer_iff (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) (f : (penaltyOp E τ α).domain) :
    interpObjective E τ α g f =
      interpObjective E τ α g
        ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩ ↔
      f = ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩ := by
  let f₀ : (penaltyOp E τ α).domain :=
    ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (interpObjective E τ α g) h⟩
  have hexcess := interpObjective_sub_minimizer E hτ hα g f
  dsimp only at hexcess
  rw [heq, sub_self] at hexcess
  have h1 : 0 ≤ ‖T ((f : F) - (f₀ : F))‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖penaltyOp E τ α (f - f₀)‖ ^ 2 := sq_nonneg _
  have hT_sq : ‖T ((f : F) - (f₀ : F))‖ ^ 2 = 0 := by linarith
  have hT_zero : T ((f : F) - (f₀ : F)) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hT_sq)
  rw [map_sub, sub_eq_zero] at hT_zero
  exact Subtype.ext (E.injective_T hT_zero)

/-- `interpObjective E τ α g ⟨f_α, _⟩` is the least element of the range of
`interpObjective E τ α g`. -/
theorem isLeast_interpObjective (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) :
    IsLeast (Set.range (interpObjective E τ α g))
      (interpObjective E τ α g
        ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact interpMinimizer_le_interpObjective E hτ hα g f

/-- Characterization of global minimizers: `f ∈ D(H_α)` minimizes `interpObjective E τ α g` over
`D(H_α)` if and only if `f = ⟨interpMinimizer E τ hτ α hα g, _⟩`. -/
theorem isMinimizer_interpObjective_iff (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) (f : (penaltyOp E τ α).domain) :
    (∀ h : (penaltyOp E τ α).domain, interpObjective E τ α g f ≤ interpObjective E τ α g h) ↔
      f = ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩ := by
  let f₀ : (penaltyOp E τ α).domain :=
    ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle : interpObjective E τ α g f = interpObjective E τ α g f₀ :=
      le_antisymm (hmin f₀) (interpMinimizer_le_interpObjective E hτ hα g f)
    exact (interpObjective_eq_minimizer_iff E hτ hα g f).mp hle
  · rintro rfl h
    exact interpMinimizer_le_interpObjective E hτ hα g h

/-- **Existence and strict uniqueness of the variational minimizer.** For `0 ≤ τ`, `0 < α`, and
`g : G`, there exists a unique `f* ∈ D(H_α)` whose objective value is the minimum of
`interpObjective E τ α g` over `D(H_α)`, namely `⟨interpMinimizer E τ hτ α hα g, _⟩`. -/
theorem existsUnique_isLeast_interpObjective (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα : 0 < α) (g : G) :
    ∃! f : (penaltyOp E τ α).domain,
      IsLeast (Set.range (interpObjective E τ α g)) (interpObjective E τ α g f) := by
  let f₀ : (penaltyOp E τ α).domain :=
    ⟨interpMinimizer E τ hτ α hα g, interpMinimizer_mem_penaltyDomain E hτ hα g⟩
  refine ⟨f₀, isLeast_interpObjective E hτ hα g, fun f hf ↦ ?_⟩
  have hmin : ∀ h : (penaltyOp E τ α).domain,
      interpObjective E τ α g f ≤ interpObjective E τ α g h := fun h ↦ hf.2 ⟨h, rfl⟩
  exact (isMinimizer_interpObjective_iff E hτ hα g f).mp hmin

end VariationalOptimality

section NonGeneralizedTikhonov

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Nontrivial F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {T : F →L[𝕜] G}

/-- **Non-generalized-Tikhonov scaling theorem.** On a nontrivial Hilbert domain `F`, for any
strictly positive interpolation exponent `0 < τ`, there does not exist an `α`-independent penalty
functional `P : penaltyDomain E τ → ℝ` (even without assuming `0 ≤ P f`) such that
`‖penaltyOp E τ α f‖² = α * P f` for all `α > 0` and `f : penaltyDomain E τ`. -/
theorem not_exists_linear_alpha_penalty (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 < τ) :
    ¬ ∃ P : penaltyDomain E τ → ℝ,
        ∀ α > 0, ∀ f : penaltyDomain E τ, ‖penaltyOp E τ α f‖ ^ 2 = α * P f := by
  rintro ⟨P, hP⟩
  obtain ⟨φ, hφ⟩ := exists_ne (0 : F)
  obtain ⟨hf, hHf⟩ :=
    (penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ.le (penaltyInvOp E τ hτ.le φ) φ).mpr rfl
  let f₀ : penaltyDomain E τ := ⟨penaltyInvOp E τ hτ.le φ, hf⟩
  have hnorm_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ)
  have hunit_sq : ‖penaltyOpUnit E τ f₀‖ ^ 2 = ‖φ‖ ^ 2 := by
    change ‖penaltyOpUnit E τ ⟨penaltyInvOp E τ hτ.le φ, hf⟩‖ ^ 2 = ‖φ‖ ^ 2
    rw [hHf]
  have h1 := hP 1 zero_lt_one f₀
  rw [norm_sq_penaltyOp E τ zero_lt_one f₀, Real.one_rpow, one_mul, one_mul, hunit_sq] at h1
  have h2 := hP 2 zero_lt_two f₀
  rw [norm_sq_penaltyOp E τ zero_lt_two f₀, hunit_sq, ← h1] at h2
  have hpow_eq : (2 : ℝ) ^ (1 + τ / 2) = 2 :=
    mul_right_cancel₀ hnorm_pos.ne' h2
  have hpow_gt : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ (1 + τ / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  rw [Real.rpow_one] at hpow_gt
  linarith

/-- Nonnegative-functional specialization of `not_exists_linear_alpha_penalty`: for `0 < τ` on a
nontrivial Hilbert space `F`, no nonnegative `α`-independent penalty functional
`P : penaltyDomain E τ → ℝ` satisfies `‖penaltyOp E τ α f‖² = α * P f` for all `α > 0`. -/
theorem not_exists_nonneg_linear_alpha_penalty (E : SingularValueExpansion T) {τ : ℝ}
    (hτ : 0 < τ) :
    ¬ ∃ P : penaltyDomain E τ → ℝ,
        (∀ f : penaltyDomain E τ, 0 ≤ P f) ∧
        ∀ α > 0, ∀ f : penaltyDomain E τ, ‖penaltyOp E τ α f‖ ^ 2 = α * P f := by
  rintro ⟨P, _, hP⟩
  exact not_exists_linear_alpha_penalty E hτ ⟨P, hP⟩

end NonGeneralizedTikhonov

end Papers.arxiv_2602_09505

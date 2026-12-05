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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_09505.PseudoinverseRegularization

/-!
# Unbounded Spectral Penalty Operators and Closedness

This module formalizes under standard Lean axioms the unbounded spectral penalty operators `H`
and `H_α` associated with a singular value expansion `T = W [σ] V*`, together with the bounded
inverse operator `H⁻¹ = V [σ^(τ/2)] V*`, maximal spectral domain `D(H)`, exact inverse graph
characterization, closedness, domain density, and self-adjointness.

## Main declarations

* `Papers.arxiv_2602_09505.penaltyInvOp`, `Papers.arxiv_2602_09505.penaltyDomain`,
  `Papers.arxiv_2602_09505.penaltyOpUnit`, `Papers.arxiv_2602_09505.penaltyOp`: the bounded
  inverse operator `H⁻¹ = V [σ^(τ/2)] V*`, maximal spectral domain `D(H)`, unit penalty operator
  `H = V [σ^(-τ/2)] V*`, and scaled penalty operator `H_α = V [√α (√α / σ)^(τ/2)] V*`.
* `Papers.arxiv_2602_09505.penaltyOpUnit_eq_iff_eq_penaltyInvOp`,
  `Papers.arxiv_2602_09505.isClosed_penaltyOpUnit`,
  `Papers.arxiv_2602_09505.dense_penaltyDomain`,
  `Papers.arxiv_2602_09505.adjoint_penaltyOpUnit`,
  `Papers.arxiv_2602_09505.isClosed_penaltyOp`,
  `Papers.arxiv_2602_09505.adjoint_penaltyOp`: exact inverse graph characterization, closedness,
  domain density, and self-adjointness of `H` and `H_α`.

## Source correspondence

Corresponds to `arXiv:2602.09505v1` (`main.tex`, lines 660–685 and
974–1024):
* Section 2.2: `penaltyOp`.
* Appendix A: `penaltyInvOp`, `penaltyDomain`, `penaltyOpUnit`,
  `penaltyOpUnit_eq_iff_eq_penaltyInvOp`, `isClosed_penaltyOpUnit`, `isClosed_penaltyOp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2602_09505

/-! ### Unbounded spectral penalty operators `H` and `H_α` and closedness -/

section PenaltyOperators

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {T : F →L[𝕜] G}

/-- Almost-everywhere upper bound on `E.σ` by its finite essential supremum. -/
theorem ae_σ_le_toReal_eLpNormEssSup (E : SingularValueExpansion T) :
    ∀ᵐ x ∂E.μ, E.σ x ≤ (eLpNormEssSup E.σ E.μ).toReal := by
  have htop : eLpNormEssSup E.σ E.μ < ∞ := by
    rw [← eLpNorm_exponent_top E.memLp_σ.aestronglyMeasurable]
    exact E.memLp_σ.eLpNorm_lt_top
  filter_upwards [ae_le_eLpNormEssSup (f := E.σ) (μ := E.μ)] with x hx
  have hnorm : ‖E.σ x‖ ≤ (eLpNormEssSup E.σ E.μ).toReal := by
    have h1 := ENNReal.toReal_mono htop.ne hx
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ← Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hnorm)

/-- For every `0 ≤ p`, the nonnegative real power `x ↦ E.σ x ^ p` is essentially bounded on
`E.μ`. -/
theorem memLp_rpow_σ (E : SingularValueExpansion T) {p : ℝ} (hp : 0 ≤ p) :
    MemLp (fun x ↦ E.σ x ^ p) ∞ E.μ := by
  let B : ℝ := max 1 (eLpNormEssSup E.σ E.μ).toReal
  have hmeas : AEStronglyMeasurable (fun x ↦ E.σ x ^ p) E.μ :=
    (E.measurable_σ.pow_const p).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (B ^ p) ?_
  filter_upwards [E.ae_pos_σ, ae_σ_le_toReal_eLpNormEssSup E] with x hpos hle
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le p)]
  exact Real.rpow_le_rpow hpos.le (hle.trans (le_max_right 1 _)) hp

/-- `AEMeasurable` property of `x ↦ ((E.σ x ^ p : ℝ) : 𝕜)` for any exponent `p : ℝ`. -/
theorem aemeasurable_ofReal_rpow_σ (E : SingularValueExpansion T) (p : ℝ) :
    AEMeasurable (fun x ↦ ((E.σ x ^ p : ℝ) : 𝕜)) E.μ :=
  (RCLike.continuous_ofReal.measurable.comp (E.measurable_σ.pow_const p)).aemeasurable

/-- The bounded inverse operator `H⁻¹ = V [σ^(τ/2)] V* : F →L[𝕜] F` associated with the singular
value expansion `E` and exponent `0 ≤ τ`. -/
def penaltyInvOp (E : SingularValueExpansion T) (τ : ℝ) (hτ : 0 ≤ τ) : F →L[𝕜] F :=
  (E.V : Lp 𝕜 2 E.μ →L[𝕜] F) ∘L
    l2BoundedMult E.μ (fun x ↦ ((E.σ x ^ (τ / 2) : ℝ) : 𝕜))
      (memLp_ofReal (memLp_rpow_σ E (div_nonneg hτ zero_le_two))) ∘L
    (E.V.symm : F →L[𝕜] Lp 𝕜 2 E.μ)

/-- Definitional formula for `penaltyInvOp`. -/
theorem penaltyInvOp_def (E : SingularValueExpansion T) (τ : ℝ) (hτ : 0 ≤ τ) :
    penaltyInvOp E τ hτ =
      (E.V : Lp 𝕜 2 E.μ →L[𝕜] F) ∘L
        l2BoundedMult E.μ (fun x ↦ ((E.σ x ^ (τ / 2) : ℝ) : 𝕜))
          (memLp_ofReal (memLp_rpow_σ E (div_nonneg hτ zero_le_two))) ∘L
        (E.V.symm : F →L[𝕜] Lp 𝕜 2 E.μ) :=
  rfl

/-- Almost-everywhere spectral action `(V* (H⁻¹ φ))(x) = σ(x)^(τ/2) (V* φ)(x)`. -/
theorem symm_V_penaltyInvOp_ae (E : SingularValueExpansion T) (τ : ℝ) (hτ : 0 ≤ τ) (φ : F) :
    ∀ᵐ x ∂E.μ,
      (E.V.symm (penaltyInvOp E τ hτ φ)) x =
        ((E.σ x ^ (τ / 2) : ℝ) : 𝕜) * (E.V.symm φ) x := by
  rw [penaltyInvOp_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
  exact l2BoundedMult_apply_ae E.μ _ _ (E.V.symm φ)

/-- Strict a.e. positivity of `E.σ` makes `penaltyInvOp E τ hτ` injective on `F`. -/
theorem injective_penaltyInvOp (E : SingularValueExpansion T) (τ : ℝ) (hτ : 0 ≤ τ) :
    Function.Injective (penaltyInvOp E τ hτ) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  apply E.V.symm.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [symm_V_penaltyInvOp_ae E τ hτ φ, Lp.coeFn_zero 𝕜 2 E.μ, E.ae_pos_σ] with
    x hmul hzero hpos
  rw [hφ, map_zero, hzero, Pi.zero_apply] at hmul
  have hpow_ne : ((E.σ x ^ (τ / 2) : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos (τ / 2)).ne'
  rw [(mul_eq_zero.mp hmul.symm).resolve_left hpow_ne, hzero, Pi.zero_apply]

/-- Maximal spectral domain `D(H) = {f ∈ F | σ^(-τ/2) V* f ∈ L²(μ)}` of the unbounded penalty
operator. -/
def penaltyDomain (E : SingularValueExpansion T) (τ : ℝ) : Submodule 𝕜 F :=
  (l2UnboundedMultDomain E.μ (fun x ↦ ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜))).comap
    E.V.symm.toLinearMap

@[simp, grind =]
theorem mem_penaltyDomain_iff (E : SingularValueExpansion T) (τ : ℝ) (f : F) :
    f ∈ penaltyDomain E τ ↔
      MemLp (fun x ↦ ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) * (E.V.symm f) x) 2 E.μ :=
  Iff.rfl

/-- The unbounded unit penalty operator `H = H_1 = V [σ^(-τ/2)] V* : F →ₗ.[𝕜] F` on
`penaltyDomain E τ`. -/
def penaltyOpUnit (E : SingularValueExpansion T) (τ : ℝ) : F →ₗ.[𝕜] F where
  domain := penaltyDomain E τ
  toFun :=
    let mult := l2UnboundedMult E.μ (fun x ↦ ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜))
      (aemeasurable_ofReal_rpow_σ E (-(τ / 2)))
    let toDom : penaltyDomain E τ →ₗ[𝕜] mult.domain :=
      (E.V.symm.toLinearMap.comp (penaltyDomain E τ).subtype).codRestrict mult.domain
        (fun f ↦ f.2)
    E.V.toLinearMap.comp (mult.toFun.comp toDom)

@[simp, grind =]
theorem penaltyOpUnit_domain (E : SingularValueExpansion T) (τ : ℝ) :
    (penaltyOpUnit E τ).domain = penaltyDomain E τ :=
  rfl

/-- Definitional action of `penaltyOpUnit` via `l2UnboundedMult`. -/
theorem penaltyOpUnit_apply (E : SingularValueExpansion T) (τ : ℝ)
    (f : (penaltyOpUnit E τ).domain) :
    penaltyOpUnit E τ f =
      E.V (l2UnboundedMult E.μ (fun x ↦ ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜))
        (aemeasurable_ofReal_rpow_σ E (-(τ / 2))) ⟨E.V.symm (f : F), f.2⟩) :=
  rfl

/-- Almost-everywhere spectral formula `(V* (H f))(x) = σ(x)^(-τ/2) (V* f)(x)` for `f ∈ D(H)`. -/
theorem symm_V_penaltyOpUnit_ae (E : SingularValueExpansion T) (τ : ℝ)
    (f : (penaltyOpUnit E τ).domain) :
    ∀ᵐ x ∂E.μ,
      (E.V.symm (penaltyOpUnit E τ f)) x =
        ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) * (E.V.symm (f : F)) x := by
  rw [penaltyOpUnit_apply, E.V.symm_apply_apply]
  exact l2UnboundedMult_apply_ae E.μ _ _ ⟨E.V.symm (f : F), f.2⟩

/-- Exact inverse graph equivalence: for `0 ≤ τ` and any `f, φ : F`, `f` belongs to
`penaltyDomain E τ` with `H f = φ` if and only if `f = H⁻¹ φ`. -/
theorem penaltyOpUnit_eq_iff_eq_penaltyInvOp (E : SingularValueExpansion T) {τ : ℝ}
    (hτ : 0 ≤ τ) (f φ : F) :
    (∃ hf : f ∈ penaltyDomain E τ, penaltyOpUnit E τ ⟨f, hf⟩ = φ) ↔
      f = penaltyInvOp E τ hτ φ := by
  constructor
  · rintro ⟨hf, rfl⟩
    apply E.V.symm.injective
    apply Lp.ext
    filter_upwards [symm_V_penaltyInvOp_ae E τ hτ (penaltyOpUnit E τ ⟨f, hf⟩),
      symm_V_penaltyOpUnit_ae E τ ⟨f, hf⟩, E.ae_pos_σ] with x hinv hunit hpos
    rw [hinv, hunit, ← mul_assoc]
    have hcancel : E.σ x ^ (τ / 2) * E.σ x ^ (-(τ / 2)) = 1 := by
      rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
    have hcancel_k :
        ((E.σ x ^ (τ / 2) : ℝ) : 𝕜) * ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) = 1 := by
      exact_mod_cast hcancel
    rw [hcancel_k, one_mul]
  · rintro rfl
    have hae :
        (fun x ↦ ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) * (E.V.symm (penaltyInvOp E τ hτ φ)) x) =ᵐ[E.μ]
          (E.V.symm φ) := by
      filter_upwards [symm_V_penaltyInvOp_ae E τ hτ φ, E.ae_pos_σ] with x hinv hpos
      rw [hinv, ← mul_assoc]
      have hcancel : E.σ x ^ (-(τ / 2)) * E.σ x ^ (τ / 2) = 1 := by
        rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
      have hcancel_k :
          ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) * ((E.σ x ^ (τ / 2) : ℝ) : 𝕜) = 1 := by
        exact_mod_cast hcancel
      rw [hcancel_k, one_mul]
    have hf : penaltyInvOp E τ hτ φ ∈ penaltyDomain E τ :=
      (Lp.memLp (E.V.symm φ)).ae_eq hae.symm
    refine ⟨hf, E.V.symm.injective (Lp.ext ?_)⟩
    filter_upwards [symm_V_penaltyOpUnit_ae E τ ⟨penaltyInvOp E τ hτ φ, hf⟩, hae] with x h1 h2
    exact h1.trans h2

/-- Characterization of the graph of `penaltyOpUnit E τ` as the flipped graph of the continuous
linear operator `penaltyInvOp E τ hτ`. -/
theorem mem_graph_penaltyOpUnit_iff (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ)
    (p : F × F) :
    p ∈ (penaltyOpUnit E τ).graph ↔ p.1 = penaltyInvOp E τ hτ p.2 := by
  rw [LinearPMap.mem_graph_iff, ← penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ p.1 p.2]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl, hval⟩
    exact ⟨hf, hval⟩
  · rintro ⟨hf, hval⟩
    exact ⟨⟨p.1, hf⟩, rfl, hval⟩

/-- For `0 ≤ τ`, `penaltyDomain E τ` equals the range of the bounded inverse
`penaltyInvOp E τ hτ`. -/
theorem penaltyDomain_eq_range_penaltyInvOp (E : SingularValueExpansion T) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    penaltyDomain E τ = (penaltyInvOp E τ hτ).range := by
  ext f
  rw [LinearMap.mem_range]
  constructor
  · intro hf
    exact ⟨penaltyOpUnit E τ ⟨f, hf⟩,
      ((penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ f _).mp ⟨hf, rfl⟩).symm⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨hf, _⟩ := (penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ _ φ).mpr rfl
    exact hf

/-- Surjectivity of `penaltyOpUnit E τ` onto `F` for `0 ≤ τ`. -/
theorem surjective_penaltyOpUnit (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ) :
    Function.Surjective (penaltyOpUnit E τ) := fun φ ↦ by
  obtain ⟨hf, hval⟩ := (penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ _ φ).mpr rfl
  exact ⟨⟨penaltyInvOp E τ hτ φ, hf⟩, hval⟩

/-- For `0 ≤ τ`, the range of `penaltyOpUnit E τ` is the whole Hilbert space `F`. -/
theorem range_penaltyOpUnit (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ) :
    LinearMap.range (penaltyOpUnit E τ).toFun = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_penaltyOpUnit E hτ)

/-- Injectivity of `penaltyOpUnit E τ` for every `τ : ℝ`. -/
theorem injective_penaltyOpUnit (E : SingularValueExpansion T) (τ : ℝ) :
    Function.Injective (penaltyOpUnit E τ) := by
  intro f g hfg
  rw [← sub_eq_zero]
  have hsub : penaltyOpUnit E τ (f - g) = 0 := by
    rw [(penaltyOpUnit E τ).map_sub, hfg, sub_self]
  apply Subtype.ext
  apply E.V.symm.injective
  rw [Submodule.coe_zero, map_zero]
  apply Lp.ext
  filter_upwards [symm_V_penaltyOpUnit_ae E τ (f - g), Lp.coeFn_zero 𝕜 2 E.μ, E.ae_pos_σ] with
    x hmul hzero hpos
  rw [hsub, map_zero, hzero, Pi.zero_apply] at hmul
  have hpow_ne : ((E.σ x ^ (-(τ / 2)) : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos (-(τ / 2))).ne'
  rw [(mul_eq_zero.mp hmul.symm).resolve_left hpow_ne, hzero, Pi.zero_apply]

/-- Trivial kernel `(penaltyOpUnit E τ).ker = ⊥` for every `τ : ℝ`. -/
theorem ker_penaltyOpUnit (E : SingularValueExpansion T) (τ : ℝ) :
    (penaltyOpUnit E τ).ker = ⊥ :=
  LinearPMap.ker_eq_bot.mpr (injective_penaltyOpUnit E τ)

/-- **Closedness of the unit penalty operator `H`.** For `0 ≤ τ`, `penaltyOpUnit E τ` is a closed
unbounded linear operator on `F`. -/
theorem isClosed_penaltyOpUnit (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ) :
    (penaltyOpUnit E τ).IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph :
      ((penaltyOpUnit E τ).graph : Set (F × F)) =
        {p : F × F | p.1 = penaltyInvOp E τ hτ p.2} := by
    ext p
    exact mem_graph_penaltyOpUnit_iff E hτ p
  rw [hgraph]
  exact isClosed_eq continuous_fst ((penaltyInvOp E τ hτ).continuous.comp continuous_snd)

/-- The scaled unbounded penalty operator
`H_α = (√α)^(1 + τ/2) • H = V [√α (√α / σ)^(τ/2)] V*` on `penaltyDomain E τ`. -/
def penaltyOp (E : SingularValueExpansion T) (τ α : ℝ) : F →ₗ.[𝕜] F :=
  ((Real.sqrt α ^ (1 + τ / 2) : ℝ) : 𝕜) • penaltyOpUnit E τ

/-- Definitional formula for `penaltyOp`. -/
theorem penaltyOp_def (E : SingularValueExpansion T) (τ α : ℝ) :
    penaltyOp E τ α = ((Real.sqrt α ^ (1 + τ / 2) : ℝ) : 𝕜) • penaltyOpUnit E τ :=
  rfl

@[simp, grind =]
theorem penaltyOp_domain (E : SingularValueExpansion T) (τ α : ℝ) :
    (penaltyOp E τ α).domain = penaltyDomain E τ :=
  rfl

@[simp]
theorem penaltyOp_one (E : SingularValueExpansion T) (τ : ℝ) :
    penaltyOp E τ 1 = penaltyOpUnit E τ := by
  rw [penaltyOp_def, Real.sqrt_one, Real.one_rpow, RCLike.ofReal_one, one_smul]

/-- Pointwise action `penaltyOp E τ α f = (√α)^(1 + τ/2) • penaltyOpUnit E τ f`. -/
theorem penaltyOp_apply (E : SingularValueExpansion T) (τ α : ℝ)
    (f : (penaltyOp E τ α).domain) :
    penaltyOp E τ α f =
      ((Real.sqrt α ^ (1 + τ / 2) : ℝ) : 𝕜) • penaltyOpUnit E τ f :=
  rfl

/-- Almost-everywhere spectral formula `(V* (H_α f))(x) = √α (√α / σ(x))^(τ/2) (V* f)(x)` for
`0 < α` and `f ∈ D(H_α)`. -/
theorem symm_V_penaltyOp_ae (E : SingularValueExpansion T) {τ α : ℝ} (hα : 0 < α)
    (f : (penaltyOp E τ α).domain) :
    ∀ᵐ x ∂E.μ,
      (E.V.symm (penaltyOp E τ α f)) x =
        ((Real.sqrt α * (Real.sqrt α / E.σ x) ^ (τ / 2) : ℝ) : 𝕜) *
          (E.V.symm (f : F)) x := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [penaltyOp_apply, map_smul]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt α ^ (1 + τ / 2) : ℝ) : 𝕜)
    (E.V.symm (penaltyOpUnit E τ f)), symm_V_penaltyOpUnit_ae E τ f, E.ae_pos_σ] with
    x hsmul hunit hpos
  rw [hsmul, Pi.smul_apply, hunit, smul_eq_mul, ← mul_assoc]
  congr 1
  have hscalar :
      Real.sqrt α ^ (1 + τ / 2) * E.σ x ^ (-(τ / 2)) =
        Real.sqrt α * (Real.sqrt α / E.σ x) ^ (τ / 2) := by
    rw [Real.rpow_add hsqrt 1 (τ / 2), Real.rpow_one, mul_assoc, Real.rpow_neg hpos.le,
      ← div_eq_mul_inv, Real.div_rpow hsqrt.le hpos.le]
  exact_mod_cast hscalar

/-- Norm scaling `‖H_α f‖ = (√α)^(1 + τ/2) ‖H f‖` for `0 < α`. -/
theorem norm_penaltyOp (E : SingularValueExpansion T) (τ : ℝ) {α : ℝ} (hα : 0 < α)
    (f : (penaltyOp E τ α).domain) :
    ‖penaltyOp E τ α f‖ = Real.sqrt α ^ (1 + τ / 2) * ‖penaltyOpUnit E τ f‖ := by
  have hpos : 0 < Real.sqrt α ^ (1 + τ / 2) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) _
  rw [penaltyOp_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos]

/-- Squared-norm scaling `‖H_α f‖² = α^(1 + τ/2) ‖H f‖²` for `0 < α`. -/
theorem norm_sq_penaltyOp (E : SingularValueExpansion T) (τ : ℝ) {α : ℝ} (hα : 0 < α)
    (f : (penaltyOp E τ α).domain) :
    ‖penaltyOp E τ α f‖ ^ 2 = α ^ (1 + τ / 2) * ‖penaltyOpUnit E τ f‖ ^ 2 := by
  rw [norm_penaltyOp E τ hα f, mul_pow]
  congr 1
  have hsqrt : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  rw [← Real.rpow_natCast (Real.sqrt α ^ (1 + τ / 2)) 2, ← Real.rpow_mul hsqrt,
    mul_comm (1 + τ / 2) ((2 : ℕ) : ℝ), Real.rpow_mul hsqrt, Real.rpow_natCast,
    Real.sq_sqrt hα.le]

/-- Injectivity of `penaltyOp E τ α` for `0 < α`. -/
theorem injective_penaltyOp (E : SingularValueExpansion T) (τ : ℝ) {α : ℝ} (hα : 0 < α) :
    Function.Injective (penaltyOp E τ α) := by
  intro f g hfg
  rw [← sub_eq_zero]
  have hsub : penaltyOp E τ α (f - g) = 0 := by
    rw [(penaltyOp E τ α).map_sub, hfg, sub_self]
  have hc : ((Real.sqrt α ^ (1 + τ / 2) : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) (1 + τ / 2)).ne'
  rw [penaltyOp_apply, smul_eq_zero] at hsub
  exact injective_penaltyOpUnit E τ
    ((hsub.resolve_left hc).trans (penaltyOpUnit E τ).map_zero.symm)

/-- **Closedness of `H_α`.** For `0 ≤ τ` and `0 < α`, `penaltyOp E τ α` is a closed unbounded
linear operator on `F`. -/
theorem isClosed_penaltyOp (E : SingularValueExpansion T) {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) :
    (penaltyOp E τ α).IsClosed := by
  let c : 𝕜 := ((Real.sqrt α ^ (1 + τ / 2) : ℝ) : 𝕜)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) (1 + τ / 2)).ne'
  rw [LinearPMap.IsClosed]
  have hgraph :
      ((penaltyOp E τ α).graph : Set (F × F)) =
        {p : F × F | p.1 = penaltyInvOp E τ hτ (c⁻¹ • p.2)} := by
    ext p
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, LinearPMap.mem_graph_iff,
      ← penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ p.1 (c⁻¹ • p.2)]
    constructor
    · rintro ⟨⟨f, hf⟩, rfl, hval⟩
      refine ⟨hf, ?_⟩
      have hval' : c • penaltyOpUnit E τ ⟨p.1, hf⟩ = p.2 := hval
      rw [← hval', inv_smul_smul₀ hc]
    · rintro ⟨hf, hval⟩
      refine ⟨⟨p.1, hf⟩, rfl, ?_⟩
      change c • penaltyOpUnit E τ ⟨p.1, hf⟩ = p.2
      rw [hval, smul_inv_smul₀ hc]
  rw [hgraph]
  exact isClosed_eq continuous_fst
    ((penaltyInvOp E τ hτ).continuous.comp (continuous_const.smul continuous_snd))

end PenaltyOperators

section PenaltyOperatorsAdjoint

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {T : F →L[𝕜] G}

/-- The bounded inverse `penaltyInvOp E τ hτ` equals its Hilbert-space adjoint. -/
@[simp]
theorem adjoint_penaltyInvOp (E : SingularValueExpansion T) (τ : ℝ) (hτ : 0 ≤ τ) :
    (penaltyInvOp E τ hτ).adjoint = penaltyInvOp E τ hτ := by
  rw [penaltyInvOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.adjoint_eq_symm, l2BoundedMult_ofReal_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- Self-adjointness of `penaltyInvOp E τ hτ` on `F`. -/
theorem isSelfAdjoint_penaltyInvOp (E : SingularValueExpansion T) (τ : ℝ) (hτ : 0 ≤ τ) :
    _root_.IsSelfAdjoint (penaltyInvOp E τ hτ) := by
  rw [_root_.IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_penaltyInvOp]

/-- For `0 ≤ τ`, `penaltyDomain E τ` is dense in the complete Hilbert space `F`. -/
theorem dense_penaltyDomain (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ) :
    Dense (penaltyDomain E τ : Set F) := by
  have horth : (penaltyDomain E τ)ᗮ = ⊥ := by
    rw [penaltyDomain_eq_range_penaltyInvOp E hτ, ContinuousLinearMap.orthogonal_range,
      adjoint_penaltyInvOp, LinearMap.ker_eq_bot]
    exact injective_penaltyInvOp E τ hτ
  have htop : (penaltyDomain E τ).topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff).mpr horth
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- For `0 ≤ τ`, the domain of `penaltyOp E τ α` is dense in `F`. -/
theorem dense_domain_penaltyOp (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ) (α : ℝ) :
    Dense ((penaltyOp E τ α).domain : Set F) :=
  dense_penaltyDomain E hτ

/-- For `0 ≤ τ`, `penaltyOpUnit E τ` is self-adjoint:
`(penaltyOpUnit E τ).adjoint = penaltyOpUnit E τ`. -/
@[simp]
theorem adjoint_penaltyOpUnit (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ) :
    (penaltyOpUnit E τ).adjoint = penaltyOpUnit E τ := by
  let H := penaltyOpUnit E τ
  let B := penaltyInvOp E τ hτ
  have hdense : Dense (H.domain : Set F) := dense_penaltyDomain E hτ
  have hformal : H.IsFormalAdjoint H := fun x y ↦ by
    have hx : (x : F) = B (H x) :=
      (penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ (x : F) (H x)).mp ⟨x.2, rfl⟩
    have hy : (y : F) = B (H y) :=
      (penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ (y : F) (H y)).mp ⟨y.2, rfl⟩
    calc ⟪H x, (y : F)⟫_𝕜 = ⟪H x, B (H y)⟫_𝕜 := by rw [← hy]
      _ = ⟪B.adjoint (H x), H y⟫_𝕜 := (B.adjoint_inner_left (H y) (H x)).symm
      _ = ⟪B (H x), H y⟫_𝕜 := by rw [adjoint_penaltyInvOp]
      _ = ⟪(x : F), H y⟫_𝕜 := by rw [← hx]
  have hle : H ≤ H.adjoint := hformal.le_adjoint hdense
  have hdom_le : H.adjoint.domain ≤ H.domain := fun y hy ↦ by
    let z : F := H.adjoint ⟨y, hy⟩
    have hy_eq : y = B z := by
      refine ext_inner_right 𝕜 fun φ ↦ ?_
      obtain ⟨hBφ, hHBφ⟩ := (penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ (B φ) φ).mpr rfl
      let x : H.domain := ⟨B φ, hBφ⟩
      have hadj := (H.adjoint_isFormalAdjoint hdense) ⟨y, hy⟩ x
      calc ⟪y, φ⟫_𝕜 = ⟪y, H x⟫_𝕜 := by rw [← hHBφ]
        _ = ⟪z, B φ⟫_𝕜 := hadj.symm
        _ = ⟪B.adjoint z, φ⟫_𝕜 := (B.adjoint_inner_left φ z).symm
        _ = ⟪B z, φ⟫_𝕜 := by rw [adjoint_penaltyInvOp]
    obtain ⟨hyH, _⟩ := (penaltyOpUnit_eq_iff_eq_penaltyInvOp E hτ y z).mpr hy_eq
    exact hyH
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom_le)).symm

/-- Self-adjointness `_root_.IsSelfAdjoint (penaltyOpUnit E τ)` for `0 ≤ τ`. -/
theorem isSelfAdjoint_penaltyOpUnit (E : SingularValueExpansion T) {τ : ℝ} (hτ : 0 ≤ τ) :
    _root_.IsSelfAdjoint (penaltyOpUnit E τ) :=
  adjoint_penaltyOpUnit E hτ

/-- For `0 ≤ τ` and `0 < α`, `penaltyOp E τ α` is self-adjoint:
`(penaltyOp E τ α).adjoint = penaltyOp E τ α`. -/
@[simp]
theorem adjoint_penaltyOp (E : SingularValueExpansion T) {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) :
    (penaltyOp E τ α).adjoint = penaltyOp E τ α := by
  let r : ℝ := Real.sqrt α ^ (1 + τ / 2)
  have hr : (r : 𝕜) ≠ 0 := by
    dsimp only [r]
    exact_mod_cast (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) (1 + τ / 2)).ne'
  have hdense : Dense ((penaltyOp E τ α).domain : Set F) := dense_domain_penaltyOp E hτ α
  have hdense_unit : Dense ((penaltyOpUnit E τ).domain : Set F) := dense_penaltyDomain E hτ
  have hdom : (penaltyOp E τ α).adjoint.domain = (penaltyOp E τ α).domain := by
    ext y
    have hmem_iff : y ∈ (penaltyOp E τ α).domain ↔ y ∈ (penaltyOpUnit E τ).adjoint.domain := by
      rw [adjoint_penaltyOpUnit E hτ]
      rfl
    rw [LinearPMap.mem_adjoint_domain_iff, hmem_iff, LinearPMap.mem_adjoint_domain_iff]
    let gα : (penaltyDomain E τ) → 𝕜 := fun x ↦ ⟪y, penaltyOp E τ α x⟫_𝕜
    let g₁ : (penaltyDomain E τ) → 𝕜 := fun x ↦ ⟪y, penaltyOpUnit E τ x⟫_𝕜
    have hfun : gα = (r : 𝕜) • g₁ := by
      ext x
      exact inner_smul_right _ _ _
    constructor
    · intro (hcont : Continuous gα)
      have hinv : Continuous ((r : 𝕜)⁻¹ • gα) := hcont.const_smul (r : 𝕜)⁻¹
      rw [hfun, inv_smul_smul₀ hr] at hinv
      exact hinv
    · intro (hcont : Continuous g₁)
      change Continuous gα
      rw [hfun]
      exact hcont.const_smul (r : 𝕜)
  refine LinearPMap.ext hdom fun y hy₁ hy₂ ↦ ?_
  refine LinearPMap.adjoint_apply_eq hdense ⟨y, hy₁⟩ fun x ↦ ?_
  have hy_adj : y ∈ (penaltyOpUnit E τ).adjoint.domain := by
    rwa [adjoint_penaltyOpUnit E hτ]
  have hadj_unit :
      ⟪penaltyOpUnit E τ ⟨y, hy₂⟩, (x : F)⟫_𝕜 = ⟪y, penaltyOpUnit E τ x⟫_𝕜 := by
    have h1 := ((penaltyOpUnit E τ).adjoint_isFormalAdjoint hdense_unit) ⟨y, hy_adj⟩ x
    have h2 : (penaltyOpUnit E τ).adjoint ⟨y, hy_adj⟩ = penaltyOpUnit E τ ⟨y, hy₂⟩ :=
      LinearPMap.dExt_iff.mp (adjoint_penaltyOpUnit E hτ) |>.2 rfl
    rwa [h2] at h1
  calc ⟪penaltyOp E τ α ⟨y, hy₂⟩, (x : F)⟫_𝕜
      = ⟪(r : 𝕜) • penaltyOpUnit E τ ⟨y, hy₂⟩, (x : F)⟫_𝕜 := rfl
    _ = (r : 𝕜) * ⟪penaltyOpUnit E τ ⟨y, hy₂⟩, (x : F)⟫_𝕜 := by
        rw [inner_smul_left, RCLike.conj_ofReal]
    _ = (r : 𝕜) * ⟪y, penaltyOpUnit E τ x⟫_𝕜 := by rw [hadj_unit]
    _ = ⟪y, penaltyOp E τ α x⟫_𝕜 := by rw [penaltyOp_apply, inner_smul_right]

/-- Self-adjointness `_root_.IsSelfAdjoint (penaltyOp E τ α)` for `0 ≤ τ` and `0 < α`. -/
theorem isSelfAdjoint_penaltyOp (E : SingularValueExpansion T) {τ α : ℝ} (hτ : 0 ≤ τ)
    (hα : 0 < α) :
    _root_.IsSelfAdjoint (penaltyOp E τ α) :=
  adjoint_penaltyOp E hτ hα

end PenaltyOperatorsAdjoint

end Papers.arxiv_2602_09505

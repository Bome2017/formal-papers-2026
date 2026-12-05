module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Vali Siadat, Wilfredo Urbina-Romero,
   "Notes on Orlicz Spaces and Interpolation", arXiv:2610.38455,
   https://arxiv.org/abs/2610.38455v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrliczSobolev.Duality
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Probability.MarkovProcess.SuperPoincare
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2610_38455.YoungBanach

/-!
# Dual Orlicz Spaces, the $\Delta_2$-Condition, Riesz Representation, and Reflexivity

Formalization of Section 2 and Subsection 2.1 (reflexivity) of M. Vali Siadat &
W. Urbina-Romero, *Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`,
`OrliczSpacesVali.tex`), stated on canonical `PaperLib` carriers (`MeasureTheory.OrliczSpace`,
`MeasureTheory.orliczPairing`, `MeasureTheory.orliczClosurePairing`,
`MeasureTheory.SatisfiesDelta2`, `NormedSpace.inclusionInDoubleDualLi`).

## Main declarations

* `Papers.arxiv_2610_38455.dualFunctionalOfComplement`,
  `Papers.arxiv_2610_38455.dualFunctionalOfComplement_injective`,
  `Papers.arxiv_2610_38455.norm_dualFunctionalOfComplement_le`,
  `Papers.arxiv_2610_38455.norm_le_norm_dualFunctionalOfComplement`.
* `Papers.arxiv_2610_38455.SatisfiesPaperDelta2`,
  `Papers.arxiv_2610_38455.satisfiesPaperDelta2_iff_satisfiesDelta2`.
* `Papers.arxiv_2610_38455.riesz_orlicz_duality_rep`,
  `Papers.arxiv_2610_38455.riesz_orlicz_duality_equiv`,
  `Papers.arxiv_2610_38455.norm_riesz_orlicz_duality_equiv`,
  `Papers.arxiv_2610_38455.dual_orliczSpace_complete`.
* `Papers.arxiv_2610_38455.exists_not_mem_orliczClosure_of_not_delta2_volume`,
  `Papers.arxiv_2610_38455.exists_singular_dualFunctional_of_not_delta2_volume`,
  `Papers.arxiv_2610_38455.expSqNFunction`,
  `Papers.arxiv_2610_38455.isNFunction_expSqNFunction`,
  `Papers.arxiv_2610_38455.not_satisfiesDelta2_expSqNFunction`,
  `Papers.arxiv_2610_38455.exists_singular_dualFunctional_expSq_volume`.
* `Papers.arxiv_2610_38455.orliczSpace_reflexive_of_delta2`,
  `Papers.arxiv_2610_38455.delta2_of_orliczSpace_reflexive_volume`,
  `Papers.arxiv_2610_38455.orliczSpace_volume_reflexive_iff_delta2`,
  `Papers.arxiv_2610_38455.reflexive_expSqOrlicz_dirac_not_delta2`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Section 2 & §2.1,
lines 348–527):
* Theorem 5 (`OrliczSpacesVali.tex:353-380`): `dualFunctionalOfComplement`,
  `dualFunctionalOfComplement_apply`, `dualFunctionalOfComplement_injective`,
  `norm_dualFunctionalOfComplement_le`, `norm_le_norm_dualFunctionalOfComplement`.
* Definition 6 (`OrliczSpacesVali.tex:386-393`): `SatisfiesPaperDelta2`,
  `satisfiesPaperDelta2_iff_satisfiesDelta2`.
* Theorem 6 (`OrliczSpacesVali.tex:395-424`): `riesz_orlicz_duality_rep`,
  `riesz_orlicz_duality_equiv`, `norm_riesz_orlicz_duality_equiv`.
* Singular functionals remark (`OrliczSpacesVali.tex:426-431`):
  `exists_not_mem_orliczClosure_of_not_delta2_volume`,
  `exists_singular_dualFunctional_of_not_delta2_volume`,
  `expSqNFunction`, `isNFunction_expSqNFunction`, `not_satisfiesDelta2_expSqNFunction`,
  `exists_singular_dualFunctional_expSq_volume`.
* Theorem 7 (`OrliczSpacesVali.tex:435-506`): `dual_orliczSpace_complete`.
* Theorem 8 (`OrliczSpacesVali.tex:509-522`): `orliczSpace_reflexive_of_delta2`,
  `delta2_of_orliczSpace_reflexive_volume`, `orliczSpace_volume_reflexive_iff_delta2`,
  `reflexive_expSqOrlicz_dirac_not_delta2`.

## Formalization Notes

* Theorem 8 (`OrliczSpacesVali.tex:509-512`): States that `L^Φ(Ω)` is reflexive iff both `Φ` and
  `Ψ` satisfy the `Δ₂`-condition, without excluding purely atomic finite-support measures. On a
  singleton with Dirac measure `Measure.dirac ()`, `OrliczSpace ℝ expSqNFunction (Measure.dirac ())`
  for `expSqNFunction t = Real.exp (t ^ 2) - 1` is one-dimensional and reflexive
  (`reflexive_expSqOrlicz_dirac_not_delta2`) even though `expSqNFunction` fails `Δ₂`. Both
  sufficiency (for `σ`-finite `μ`) and necessity (for `(ℝ, volume)`) are proved.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_38455

private def orliczCast {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ₁ Φ₂ : ℝ → ℝ} (hEq : Φ₁ = Φ₂) [Fact (IsNFunction Φ₁)] [Fact (IsNFunction Φ₂)]
    {μ : Measure α} (u : OrliczSpace E Φ₁ μ) : OrliczSpace E Φ₂ μ :=
  ⟨(u : α →ₘ[μ] E), by subst hEq; exact u.prop⟩

private lemma orliczCast_coeFn {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ₁ Φ₂ : ℝ → ℝ} (hEq : Φ₁ = Φ₂) [Fact (IsNFunction Φ₁)] [Fact (IsNFunction Φ₂)]
    {μ : Measure α} (u : OrliczSpace E Φ₁ μ) :
    ((orliczCast hEq u : OrliczSpace E Φ₂ μ) : α → E) = (u : α → E) := rfl

private lemma norm_orliczCast {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {Φ₁ Φ₂ : ℝ → ℝ} (hEq : Φ₁ = Φ₂) [Fact (IsNFunction Φ₁)] [Fact (IsNFunction Φ₂)]
    {μ : Measure α} (u : OrliczSpace E Φ₁ μ) :
    ‖orliczCast hEq u‖ = ‖u‖ := by
  rw [OrliczSpace.norm_def, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def,
    orliczCast_coeFn]
  have hY : toYoungFunction Φ₂ = toYoungFunction Φ₁ := congrArg toYoungFunction hEq.symm
  rw [hY]

private lemma mem_orliczClosure_cast {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ₁ Φ₂ : ℝ → ℝ} (hEq : Φ₁ = Φ₂) [hF₁ : Fact (IsNFunction Φ₁)]
    [hF₂ : Fact (IsNFunction Φ₂)] {μ : Measure α} (u : OrliczSpace E Φ₁ μ)
    (hu : u ∈ orliczClosure E Φ₁ μ) :
    orliczCast hEq u ∈ orliczClosure E Φ₂ μ := by
  subst hEq; rw [Subsingleton.elim hF₂ hF₁]; exact hu

section DualEmbeddingAndDelta2

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α}

/-- For every `g ∈ OrliczSpace E (nComplement Φ) μ`, the integral pairing functional
`Λ_g(f) = ∫ x, ⟪f x, g x⟫ ∂μ` is bounded on `OrliczSpace E Φ μ`. -/
@[expose] def dualFunctionalOfComplement (g : OrliczSpace E (nComplement Φ) μ) :
    StrongDual ℝ (OrliczSpace E Φ μ) :=
  (OrliczSpace.orliczPairing (E := E) (Φ := Φ) (μ := μ)).flip g

/-- Pointwise evaluation of `dualFunctionalOfComplement`. -/
@[simp, grind =] theorem dualFunctionalOfComplement_apply
    (g : OrliczSpace E (nComplement Φ) μ) (f : OrliczSpace E Φ μ) :
    dualFunctionalOfComplement g f = ∫ x, ⟪f x, g x⟫ ∂μ := rfl

/-- Injectivity of `dualFunctionalOfComplement` on any `σ`-finite measure space (without `Δ₂`). -/
theorem dualFunctionalOfComplement_injective [SigmaFinite μ] :
    Function.Injective (dualFunctionalOfComplement (α := α) (E := E) (Φ := Φ) (μ := μ)) := by
  intro g₁ g₂ h
  apply OrliczSpace.orliczClosurePairing_injective (E := E) (Φ := nComplement Φ) (μ := μ)
  ext v
  let v' : OrliczSpace E Φ μ := orliczCast hΦ.out.nComplement_nComplement v.1
  have hv := DFunLike.congr_fun h v'
  simp only [dualFunctionalOfComplement_apply] at hv
  calc ∫ x, ⟪g₁ x, v.1 x⟫ ∂μ
      = ∫ x, ⟪v' x, g₁ x⟫ ∂μ := integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    _ = ∫ x, ⟪v' x, g₂ x⟫ ∂μ := hv
    _ = ∫ x, ⟪g₂ x, v.1 x⟫ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)

/-- Upper operator-norm bound `‖dualFunctionalOfComplement g‖ ≤ 2 * ‖g‖`. -/
theorem norm_dualFunctionalOfComplement_le (g : OrliczSpace E (nComplement Φ) μ) :
    ‖dualFunctionalOfComplement g‖ ≤ 2 * ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ by
    rw [dualFunctionalOfComplement_apply, Real.norm_eq_abs]
    exact (OrliczSpace.abs_integral_inner_le f g).trans_eq (by ring)

/-- Lower operator-norm bound `‖g‖ ≤ ‖dualFunctionalOfComplement g‖` for scalar `OrliczSpace ℝ` on
any measure space (without assuming `Δ₂`). -/
theorem norm_le_norm_dualFunctionalOfComplement
    (g : OrliczSpace ℝ (nComplement Φ) μ) :
    ‖g‖ ≤ ‖dualFunctionalOfComplement g‖ := by
  have hle_orlicz := (luxemburgNorm_le_paperOrliczNorm_le_two_mul hΦ.out.nComplement
    (OrliczSpace.memOrlicz g)).1
  have hdual_le : eOrliczDualNorm (toYoungFunction Φ) (g : α → ℝ) μ ≤
      ENNReal.ofReal ‖dualFunctionalOfComplement g‖ := by
    rw [eOrliczDualNorm_def]
    refine iSup_le fun h ↦ iSup_le fun hh ↦ iSup_le fun hmod ↦ ?_
    let hu := hh.aemeasurable.mk h
    let hg := (OrliczSpace.aestronglyMeasurable g).aemeasurable.mk g
    let hs : α → ℝ := fun x ↦ if 0 ≤ hu x * hg x then hu x else -hu x
    have hhs_meas : AEStronglyMeasurable hs μ :=
      (Measurable.ite (measurableSet_le measurable_const
        (hh.aemeasurable.measurable_mk.mul
          (OrliczSpace.aestronglyMeasurable g).aemeasurable.measurable_mk))
        hh.aemeasurable.measurable_mk hh.aemeasurable.measurable_mk.neg).aestronglyMeasurable
    have hmod_hs : orliczModular (toYoungFunction Φ) hs μ ≤ 1 := by
      refine (le_of_eq ?_).trans hmod
      rw [orliczModular_def, orliczModular_def]
      refine lintegral_congr_ae ?_
      filter_upwards [hh.aemeasurable.ae_eq_mk] with x hx
      have habs : ‖hs x‖₊ = ‖hu x‖₊ := by dsimp only [hs]; split_ifs <;> simp
      have hx' : hu x = h x := hx.symm
      rw [habs, hx']
    have hhs_lux : eLuxemburgNorm (toYoungFunction Φ) hs μ ≤ 1 :=
      (eLuxemburgNorm_le_one_iff hΦ.out.isYoungFunction hhs_meas).2 hmod_hs
    let hhs_mem : MemOrlicz (toYoungFunction Φ) hs μ :=
      memOrlicz_iff.2 ⟨hhs_meas, hhs_lux.trans_lt ENNReal.one_lt_top⟩
    let hhs_sp : OrliczSpace ℝ Φ μ := hhs_mem.toOrliczSpace hs
    have hhs_norm : ‖hhs_sp‖ ≤ 1 := by
      rw [OrliczSpace.norm_def, luxemburgNorm_def,
        eLuxemburgNorm_congr_ae (OrliczSpace.coeFn_toOrliczSpace hhs_mem)]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hhs_lux
    have hint : Integrable (fun x ↦ hs x * g x) μ :=
      (OrliczSpace.integrable_inner hhs_sp g).congr
        ((OrliczSpace.coeFn_toOrliczSpace hhs_mem).mono fun x hx ↦ by
          have hx' : hhs_sp x = hs x := hx
          simp [hx', mul_comm])
    have hae_eq : (fun x ↦ ‖h x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] (fun x ↦ ENNReal.ofReal (hs x * g x)) := by
      filter_upwards [hh.aemeasurable.ae_eq_mk,
        (OrliczSpace.aestronglyMeasurable g).aemeasurable.ae_eq_mk] with x h1 h2
      have hpos : hs x * g x = |h x| * |g x| := by
        have h1' : hs x * hg x = |hu x| * |hg x| := by
          dsimp only [hs]
          by_cases hsign : 0 ≤ hu x * hg x
          · simp only [hsign, ↓reduceIte]
            rw [← abs_mul, abs_of_nonneg hsign]
          · simp only [hsign, ↓reduceIte, neg_mul]
            rw [← abs_of_nonpos (le_of_not_ge hsign), abs_mul]
        have hx1 : hu x = h x := h1.symm
        have hx2 : hg x = g x := h2.symm
        calc hs x * g x = hs x * hg x := congrArg (hs x * ·) h2
          _ = |hu x| * |hg x| := h1'
          _ = |h x| * |g x| := by rw [hx1, hx2]
      rw [hpos, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
    have hnn : ∀ᵐ x ∂μ, 0 ≤ hs x * g x := by
      filter_upwards [hh.aemeasurable.ae_eq_mk,
        (OrliczSpace.aestronglyMeasurable g).aemeasurable.ae_eq_mk] with x _ h2
      have h0 : 0 ≤ hs x * hg x := by
        dsimp only [hs]
        by_cases hsign : 0 ≤ hu x * hg x
        · simp [hsign]
        · simp [hsign]; linarith [not_le.1 hsign]
      rwa [h2]
    calc ∫⁻ x, ‖h x‖ₑ * ‖g x‖ₑ ∂μ
        = ∫⁻ x, ENNReal.ofReal (hs x * g x) ∂μ := lintegral_congr_ae hae_eq
      _ = ENNReal.ofReal (∫ x, hs x * g x ∂μ) := (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      _ = ENNReal.ofReal (dualFunctionalOfComplement g hhs_sp) := by
          congr 1; refine integral_congr_ae
            ((OrliczSpace.coeFn_toOrliczSpace hhs_mem).symm.mono fun x hx ↦ ?_)
          have hx' : hs x = hhs_sp x := hx
          simp [hx', mul_comm]
      _ ≤ ENNReal.ofReal (‖dualFunctionalOfComplement g‖ * ‖hhs_sp‖) :=
          ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans ((dualFunctionalOfComplement g).le_opNorm hhs_sp))
      _ ≤ ENNReal.ofReal ‖dualFunctionalOfComplement g‖ :=
          ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) hhs_norm)
  refine hle_orlicz.trans ?_
  rw [paperOrliczNorm_def, orliczDualNorm_def, hΦ.out.nComplement_nComplement]
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hdual_le

/-- A function `Φ : ℝ≥0 → ℝ≥0∞` satisfies `SatisfiesPaperDelta2` if there exists `C > 0` such that
`Φ (2 * t) ≤ ENNReal.ofReal C * Φ t` for all `t ≥ 0`. -/
@[expose] def SatisfiesPaperDelta2 (Φ : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, Φ (2 * t) ≤ ENNReal.ofReal C * Φ t

/-- Equivalence between `SatisfiesPaperDelta2` and canonical `MeasureTheory.SatisfiesDelta2`. -/
theorem satisfiesPaperDelta2_iff_satisfiesDelta2 (Φ : ℝ≥0 → ℝ≥0∞) :
    SatisfiesPaperDelta2 Φ ↔ SatisfiesDelta2 Φ := by
  rw [satisfiesDelta2_iff]
  refine ⟨fun ⟨C, hC0, hC⟩ ↦ ⟨C.toNNReal, fun t ↦ ?_⟩,
    fun ⟨K, hK⟩ ↦ ⟨max (K : ℝ) 1, by positivity, fun t ↦ ?_⟩⟩
  · have hCnn : ENNReal.ofReal C = (C.toNNReal : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC0.le]
    simpa [hCnn] using hC t
  · have hle : (K : ℝ≥0∞) ≤ ENNReal.ofReal (max (K : ℝ) 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact (hK t).trans (mul_le_mul_of_nonneg_right hle zero_le)

end DualEmbeddingAndDelta2

section RieszDualityAndCompleteness

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α} [SigmaFinite μ]

omit [FiniteDimensional ℝ E] [SigmaFinite μ] in
private def topSubmoduleEquiv (S : Submodule ℝ (OrliczSpace E Φ μ)) (hS : S = ⊤) :
    OrliczSpace E Φ μ ≃L[ℝ] S :=
  { (LinearEquiv.ofTop S hS).symm with
    continuous_toFun := by
      change Continuous fun x : OrliczSpace E Φ μ ↦ (⟨x, hS ▸ Submodule.mem_top⟩ : S)
      exact continuous_induced_rng.2 continuous_id
    continuous_invFun := continuous_subtype_val }

omit [FiniteDimensional ℝ E] [SigmaFinite μ] in
private lemma topSubmoduleEquiv_apply (S : Submodule ℝ (OrliczSpace E Φ μ)) (hS : S = ⊤)
    (x : OrliczSpace E Φ μ) : ((topSubmoduleEquiv S hS x : S) : OrliczSpace E Φ μ) = x := rfl

omit [FiniteDimensional ℝ E] in
private lemma orliczClosure_eq_top_of_eq {Φ₁ Φ₂ : ℝ → ℝ} (hEq : Φ₁ = Φ₂)
    [hF₁ : Fact (IsNFunction Φ₁)] [hF₂ : Fact (IsNFunction Φ₂)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ₂)) :
    orliczClosure E Φ₁ μ = ⊤ := by
  subst hEq; rw [Subsingleton.elim hF₁ hF₂]; exact OrliczSpace.orliczClosure_eq_top hΔ2

omit [FiniteDimensional ℝ E] in
private lemma orlicz_pairing_via_topSubmodule
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) (g : OrliczSpace E (nComplement Φ) μ)
    (f : OrliczSpace E Φ μ) :
    let htop : orliczClosure E (nComplement (nComplement Φ)) μ = ⊤ :=
      orliczClosure_eq_top_of_eq hΦ.out.nComplement_nComplement hΔ2
    let eTop := topSubmoduleEquiv (orliczClosure E (nComplement (nComplement Φ)) μ) htop
    let f' : OrliczSpace E (nComplement (nComplement Φ)) μ :=
      orliczCast hΦ.out.nComplement_nComplement.symm f
    dualFunctionalOfComplement g f =
      OrliczSpace.orliczClosurePairing (E := E) (Φ := nComplement Φ) (μ := μ) g (eTop f') := by
  simp only [dualFunctionalOfComplement_apply, OrliczSpace.orliczClosurePairing_apply,
    topSubmoduleEquiv_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)

/-- If `μ` is `σ`-finite and `Φ` satisfies `Δ₂`, every `Λ ∈ (OrliczSpace E Φ μ)*` is uniquely
represented as `Λ(f) = ∫ ⟪f, g⟫ dμ` for some `g ∈ OrliczSpace E (nComplement Φ) μ` with
`‖g‖ ≤ ‖Λ‖`. -/
theorem riesz_orlicz_duality_rep (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (Λ : StrongDual ℝ (OrliczSpace E Φ μ)) :
    ∃! g : OrliczSpace E (nComplement Φ) μ,
      dualFunctionalOfComplement g = Λ ∧ ‖g‖ ≤ ‖Λ‖ := by
  let htop : orliczClosure E (nComplement (nComplement Φ)) μ = ⊤ :=
    orliczClosure_eq_top_of_eq hΦ.out.nComplement_nComplement hΔ2
  let eTop := topSubmoduleEquiv (orliczClosure E (nComplement (nComplement Φ)) μ) htop
  let castCLM : OrliczSpace E (nComplement (nComplement Φ)) μ →L[ℝ] OrliczSpace E Φ μ :=
    LinearMap.mkContinuous
      { toFun := orliczCast hΦ.out.nComplement_nComplement
        map_add' := fun u v ↦ OrliczSpace.ext <|
          (OrliczSpace.coeFn_add u v).trans (OrliczSpace.coeFn_add _ _).symm
        map_smul' := fun c u ↦ OrliczSpace.ext <|
          (OrliczSpace.coeFn_smul c u).trans (OrliczSpace.coeFn_smul _ _).symm }
      1 fun u ↦ by
        rw [one_mul]
        change ‖orliczCast hΦ.out.nComplement_nComplement u‖ ≤ ‖u‖
        exact (norm_orliczCast hΦ.out.nComplement_nComplement u).le
  let Λ' : StrongDual ℝ (orliczClosure E (nComplement (nComplement Φ)) μ) :=
    (Λ.comp castCLM).comp eTop.symm.toContinuousLinearMap
  have hΛ'_norm : ‖Λ'‖ ≤ ‖Λ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Λ) fun v ↦ by
      have h1 : ‖castCLM (eTop.symm v)‖ = ‖v‖ := by
        change ‖orliczCast hΦ.out.nComplement_nComplement (eTop.symm v)‖ = ‖v.1‖
        rw [norm_orliczCast]
        rfl
      exact (Λ.le_opNorm _).trans_eq (by simp [h1])
  obtain ⟨g, hg_eq, hg_norm⟩ :=
    OrliczSpace.exists_orliczClosurePairing_eq (Φ := nComplement Φ) Λ'
  have hg_dual : dualFunctionalOfComplement g = Λ := by
    ext f
    rw [orlicz_pairing_via_topSubmodule hΔ2 g f, hg_eq]
    simp only [Λ', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rfl
  refine ⟨g, ⟨hg_dual, hg_norm.trans hΛ'_norm⟩, ?_⟩
  rintro g₂ ⟨hg₂, _⟩
  exact dualFunctionalOfComplement_injective (hg₂.trans hg_dual.symm)

/-- Under `σ`-finite `μ` and `Δ₂(Φ)`, `dualFunctionalOfComplement` induces a continuous linear
equivalence `OrliczSpace E (nComplement Φ) μ ≃L[ℝ] StrongDual ℝ (OrliczSpace E Φ μ)`. -/
def riesz_orlicz_duality_equiv (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) :
    OrliczSpace E (nComplement Φ) μ ≃L[ℝ] StrongDual ℝ (OrliczSpace E Φ μ) :=
  let L : OrliczSpace E (nComplement Φ) μ →L[ℝ] StrongDual ℝ (OrliczSpace E Φ μ) :=
    (OrliczSpace.orliczPairing (E := E) (Φ := Φ) (μ := μ)).flip
  let invFun : StrongDual ℝ (OrliczSpace E Φ μ) → OrliczSpace E (nComplement Φ) μ :=
    fun Λ ↦ Classical.choose (riesz_orlicz_duality_rep hΔ2 Λ).exists
  have hinv : ∀ Λ, L (invFun Λ) = Λ ∧ ‖invFun Λ‖ ≤ ‖Λ‖ :=
    fun Λ ↦ Classical.choose_spec (riesz_orlicz_duality_rep hΔ2 Λ).exists
  let e : OrliczSpace E (nComplement Φ) μ ≃ₗ[ℝ] StrongDual ℝ (OrliczSpace E Φ μ) :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := L.map_smul
      invFun := invFun
      left_inv := fun g ↦ dualFunctionalOfComplement_injective (hinv (L g)).1
      right_inv := fun Λ ↦ (hinv Λ).1 }
  let invCLM : StrongDual ℝ (OrliczSpace E Φ μ) →L[ℝ] OrliczSpace E (nComplement Φ) μ :=
    LinearMap.mkContinuous e.symm.toLinearMap 1 fun Λ ↦ by
      rw [one_mul]; exact (hinv Λ).2
  { e with
    continuous_toFun := L.continuous
    continuous_invFun := invCLM.continuous }

/-- Two-sided norm equivalence `‖g‖ ≤ ‖riesz_orlicz_duality_equiv hΔ2 g‖ ≤ 2 * ‖g‖`. -/
theorem norm_riesz_orlicz_duality_equiv (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (g : OrliczSpace E (nComplement Φ) μ) :
    ‖g‖ ≤ ‖riesz_orlicz_duality_equiv hΔ2 g‖ ∧ ‖riesz_orlicz_duality_equiv hΔ2 g‖ ≤ 2 * ‖g‖ := by
  refine ⟨?_, norm_dualFunctionalOfComplement_le g⟩
  obtain ⟨g', hg'eq, hg'norm⟩ :=
    (riesz_orlicz_duality_rep hΔ2 (riesz_orlicz_duality_equiv hΔ2 g)).exists
  have hgg' : g = g' := dualFunctionalOfComplement_injective hg'eq.symm
  simpa only [← hgg'] using hg'norm

/-- The strong dual `StrongDual ℝ (OrliczSpace F Ψ ν)` is complete for any measure space `(β, ν)`
and any real $N$-function `Ψ`. -/
theorem dual_orliczSpace_complete {β F : Type*} [MeasurableSpace β] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ψ : ℝ → ℝ} [Fact (IsNFunction Ψ)] {ν : Measure β} :
    CompleteSpace (StrongDual ℝ (OrliczSpace F Ψ ν)) :=
  inferInstance

end RieszDualityAndCompleteness

section SingularFunctionalsAndReflexivity

private lemma span_indicatorConst_bounded_support {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)]
    {h : OrliczSpace (α := ℝ) ℝ Φ volume}
    (hh : h ∈ Submodule.span ℝ {f : OrliczSpace (α := ℝ) ℝ Φ volume |
      ∃ (s : Set ℝ) (hs : MeasurableSet s) (hμs : (volume : Measure ℝ) s ≠ ∞) (c : ℝ),
        f = OrliczSpace.indicatorConst hs hμs c}) :
    ∃ (B : Set ℝ) (M : ℝ), MeasurableSet B ∧ (volume : Measure ℝ) B ≠ ∞ ∧ 0 ≤ M ∧
      ((h : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict Bᶜ] 0) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), |h x| ≤ M := by
  induction hh using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨s, hs, hμs, c, rfl⟩
    refine ⟨s, |c|, hs, hμs, abs_nonneg c, ?_, ?_⟩
    · rw [EventuallyEq, ae_restrict_iff' hs.compl]
      filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := Φ) hs hμs c] with x hx hxs
      rw [hx, indicator_of_notMem hxs]; rfl
    · filter_upwards [OrliczSpace.coeFn_indicatorConst (Φ := Φ) hs hμs c] with x hx
      rw [hx]; by_cases hxs : x ∈ s <;> simp [hxs]
  | zero =>
    refine ⟨∅, 0, MeasurableSet.empty, by simp, le_rfl, ?_, ?_⟩
    · filter_upwards [ae_restrict_of_ae (OrliczSpace.coeFn_zero (E := ℝ) (Φ := Φ)
        (μ := (volume : Measure ℝ)))] with x hx
      exact hx
    · filter_upwards [OrliczSpace.coeFn_zero (E := ℝ) (Φ := Φ) (μ := (volume : Measure ℝ))]
        with x hx
      rw [hx, Pi.zero_apply, abs_zero]
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨Bx, Mx, hBx, hμx, hMx0, hBx0, hBxM⟩
    rcases ihy with ⟨By, My, hBy, hμy, hMy0, hBy0, hByM⟩
    refine ⟨Bx ∪ By, Mx + My, hBx.union hBy,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hμx, hμy⟩) (measure_union_le Bx By),
      add_nonneg hMx0 hMy0, ?_, ?_⟩
    · rw [EventuallyEq, ae_restrict_iff' (hBx.union hBy).compl]
      have hx' := (ae_restrict_iff' hBx.compl).1 hBx0
      have hy' := (ae_restrict_iff' hBy.compl).1 hBy0
      filter_upwards [OrliczSpace.coeFn_add x y, hx', hy'] with t ht hxt hyt hnot
      rw [mem_compl_iff, mem_union, not_or] at hnot
      rw [ht, Pi.add_apply, hxt hnot.1, hyt hnot.2, Pi.zero_apply, add_zero]
    · filter_upwards [OrliczSpace.coeFn_add x y, hBxM, hByM] with t ht hxt hyt
      rw [ht, Pi.add_apply]
      exact (abs_add_le _ _).trans (add_le_add hxt hyt)
  | smul r x _ ihx =>
    rcases ihx with ⟨Bx, Mx, hBx, hμx, hMx0, hBx0, hBxM⟩
    refine ⟨Bx, |r| * Mx, hBx, hμx, mul_nonneg (abs_nonneg r) hMx0, ?_, ?_⟩
    · rw [EventuallyEq, ae_restrict_iff' hBx.compl]
      have hx' := (ae_restrict_iff' hBx.compl).1 hBx0
      filter_upwards [OrliczSpace.coeFn_smul r x, hx'] with t ht hxt hnot
      rw [ht, Pi.smul_apply, smul_eq_mul, hxt hnot, Pi.zero_apply, mul_zero]
    · filter_upwards [OrliczSpace.coeFn_smul r x, hBxM] with t ht hxt
      rw [ht, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hxt (abs_nonneg r)

/-- On `(ℝ, volume)`, whenever an $N$-function `Φ` fails `Δ₂`, the Morse–Transue closure
`orliczClosure ℝ Φ volume` is a proper subspace of `OrliczSpace ℝ Φ volume`. -/
theorem exists_not_mem_orliczClosure_of_not_delta2_volume {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (hnot : ¬ SatisfiesDelta2 (toYoungFunction Φ)) :
    ∃ f₀ : OrliczSpace (α := ℝ) ℝ Φ volume, f₀ ∉ orliczClosure ℝ Φ volume := by
  have hex : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ (2 : ℝ) ^ (n + 2) * Φ t < Φ (2 * t) := by
    intro n
    by_contra! hall
    apply hnot
    rw [satisfiesDelta2_toYoungFunction_iff hΦ.out]
    refine ⟨(2 : ℝ) ^ (n + 2), by positivity, fun t ↦ ?_⟩
    by_cases ht0 : t = 0
    · simp [ht0, hΦ.out.map_zero]
    · have ht_pos : 0 < |t| := abs_pos.2 ht0
      have hle := hall |t| ht_pos
      rw [hΦ.out.abs t] at hle
      rwa [← hΦ.out.abs (2 * t), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  choose t ht_pos ht_lt using hex
  let w : ℕ → ℝ := fun n ↦ 1 / ((2 : ℝ) ^ (n + 1) * Φ (t n))
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by
    have := hΦ.out.pos_of_ne_zero (ht_pos n).ne'
    positivity
  let S : ℕ → ℝ := Nat.rec 0 (fun n s ↦ s + w n)
  have hS_succ : ∀ n, S (n + 1) = S n + w n := fun _ ↦ rfl
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
    rw [hS_succ]; linarith [hw_pos n]
  let A : ℕ → Set ℝ := fun n ↦ Ico (S n) (S (n + 1))
  have hA_meas : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ico
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    have hlt_disj : ∀ m n, m < n → Disjoint (A m) (A n) := fun m n hlt ↦ by
      rw [Set.disjoint_left]
      intro x hxm hxn
      have h1 : S (m + 1) ≤ S n := hS_mono (Nat.succ_le_of_lt hlt)
      linarith [hxm.2, hxn.1]
    intro m n hmn
    change Disjoint (A m) (A n)
    rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
    · exact hlt_disj m n hlt
    · exact absurd rfl hmn
    · exact (hlt_disj n m hgt).symm
  have hA_vol : ∀ n, (volume : Measure ℝ) (A n) = ENNReal.ofReal (w n) := fun n ↦ by
    rw [Real.volume_Ico, hS_succ, add_sub_cancel_left]
  let fn : ℕ → ℝ → ℝ := fun n x ↦ (A n).indicator (fun _ ↦ t n) x
  let f : ℝ → ℝ := fun x ↦ ∑' n, fn n x
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦ measurable_const.indicator (hA_meas n)
  have hf_eq_on : ∀ n {x : ℝ}, x ∈ A n → f x = t n := fun n x hx ↦ by
    have hsingle : ∀ k, fn k x = if k = n then t n else 0 := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; simp [fn, hx]
      · simp [fn, indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hA_disj hkn) hxk hx), hkn]
    simp_rw [f, hsingle]; exact tsum_ite_eq n (fun _ ↦ t n)
  have hf_eq_zero : ∀ {x : ℝ}, x ∉ ⋃ n, A n → f x = 0 := by
    intro x hx
    have h0 : ∀ n, fn n x = 0 := fun n ↦
      indicator_of_notMem (fun hxn ↦ hx (mem_iUnion.2 ⟨n, hxn⟩)) _
    simp [f, h0]
  have hf_meas : Measurable f := by
    refine measurable_of_tendsto_metrizable (f := fun N x ↦ ∑ n ∈ Finset.range N, fn n x)
      (fun N ↦ Finset.measurable_fun_sum (Finset.range N) fun n _ ↦ hfn_meas n) ?_
    rw [tendsto_pi_nhds]
    intro x
    by_cases hx : x ∈ ⋃ n, A n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN ↦ ?_
      rw [Finset.sum_eq_single n]
      · rw [hf_eq_on n hn]; simp [fn, hn]
      · intro k _ hkn
        exact indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hA_disj hkn) hxk hn) _
      · intro hnot; exact (hnot (Finset.mem_range.2 hN)).elim
    · refine tendsto_const_nhds.congr fun N ↦ ?_
      rw [Finset.sum_eq_zero fun n _ ↦ indicator_of_notMem (fun hxn ↦ hx (mem_iUnion.2 ⟨n, hxn⟩)) _,
        hf_eq_zero hx]
  have hmod_eq : ∀ c : ℝ, 0 < c →
      ∫⁻ x, toYoungFunction Φ (‖c • f x‖₊) ∂(volume : Measure ℝ) =
        ∑' n, ENNReal.ofReal (Φ (c * t n) * w n) := fun c hc ↦ by
    have hpt : (fun x ↦ toYoungFunction Φ (‖c • f x‖₊)) =
        fun x ↦ ∑' n, (A n).indicator (fun _ ↦ ENNReal.ofReal (Φ (c * t n))) x := by
      ext x
      by_cases hx : x ∈ ⋃ n, A n
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
        have hsum : (∑' k, (A k).indicator (fun _ ↦ ENNReal.ofReal (Φ (c * t k))) x) =
            ENNReal.ofReal (Φ (c * t n)) := by
          have hsingle : ∀ k, (A k).indicator (fun _ ↦ ENNReal.ofReal (Φ (c * t k))) x =
              if k = n then ENNReal.ofReal (Φ (c * t n)) else 0 := fun k ↦ by
            by_cases hkn : k = n
            · subst hkn; simp [hn]
            · simp [hkn, indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hA_disj hkn) hxk hn)]
          simp_rw [hsingle]; exact tsum_ite_eq n _
        rw [hsum, hf_eq_on n hn, toYoungFunction_apply]
        simp only [smul_eq_mul, nnNorm_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg hc.le,
          Real.norm_of_nonneg (ht_pos n).le]
      · simp only [hf_eq_zero hx, smul_zero, nnNorm_zero, toYoungFunction_apply, NNReal.coe_zero,
          hΦ.out.map_zero, ENNReal.ofReal_zero]
        have h0 : ∀ k, (A k).indicator (fun _ ↦ ENNReal.ofReal (Φ (c * t k))) x = 0 := fun k ↦
          indicator_of_notMem (fun hxk ↦ hx (mem_iUnion.2 ⟨k, hxk⟩)) _
        simp [h0]
    rw [hpt, lintegral_tsum fun n ↦ (measurable_const.indicator (hA_meas n)).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_indicator (hA_meas n), setLIntegral_const, hA_vol n,
      ENNReal.ofReal_mul (hΦ.out.nonneg _)]
  have hf_mod_lt : orliczModular (toYoungFunction Φ) f (volume : Measure ℝ) < ∞ := by
    rw [orliczModular_def]
    have h1 := hmod_eq 1 zero_lt_one
    simp only [one_smul, one_mul] at h1
    rw [h1]
    have hterm : ∀ n, ENNReal.ofReal (Φ (t n) * w n) = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := fun n ↦ by
      have hval : Φ (t n) * w n = (2⁻¹ : ℝ) ^ (n + 1) := by
        dsimp only [w]
        have hpos : Φ (t n) ≠ 0 := (hΦ.out.pos_of_ne_zero (ht_pos n).ne').ne'
        field_simp [hpos]
        rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      rw [hval, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two]
      norm_num
    simp_rw [hterm]
    have htsum : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
      calc (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1))
          = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := by
            simp_rw [pow_succ', ENNReal.tsum_mul_left]
        _ = (2 : ℝ≥0∞)⁻¹ * 2 := by
            rw [ENNReal.tsum_geometric]; norm_num [ENNReal.one_sub_inv_two]
        _ = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [htsum]; exact ENNReal.one_lt_top
  have hf_mem : MemOrlicz (toYoungFunction Φ) f (volume : Measure ℝ) :=
    memOrlicz_iff.2 ⟨hf_meas.aestronglyMeasurable,
      eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.out.isYoungFunction hf_mod_lt⟩
  let f₀ : OrliczSpace (α := ℝ) ℝ Φ volume := hf_mem.toOrliczSpace f
  refine ⟨f₀, fun hf_cl ↦ ?_⟩
  have hf_cl' : f₀ ∈ closure (Submodule.span ℝ {f : OrliczSpace (α := ℝ) ℝ Φ volume |
      ∃ (s : Set ℝ) (hs : MeasurableSet s) (hμs : (volume : Measure ℝ) s ≠ ∞) (c : ℝ),
        f = OrliczSpace.indicatorConst hs hμs c} : Set (OrliczSpace (α := ℝ) ℝ Φ volume)) :=
    hf_cl
  rw [Metric.mem_closure_iff] at hf_cl'
  obtain ⟨h, hh_span, hh_dist⟩ := hf_cl' (1 / 4) (by norm_num)
  obtain ⟨B, M, hB, hμB, hM0, hB0, hBM⟩ := span_indicatorConst_bounded_support hh_span
  have hdiff_lux : eLuxemburgNorm (toYoungFunction Φ) (f - ⇑h) (volume : Measure ℝ) ≤
      (1 / 4 : ℝ≥0) := by
    have heq : eLuxemburgNorm (toYoungFunction Φ) (f - ⇑h) (volume : Measure ℝ) = ‖f₀ - h‖ₑ := by
      rw [OrliczSpace.enorm_def]
      exact eLuxemburgNorm_congr_ae
        ((OrliczSpace.coeFn_toOrliczSpace hf_mem).symm.sub .rfl |>.trans
          (OrliczSpace.coeFn_sub f₀ h).symm)
    rw [heq, ← ofReal_norm, ← dist_eq_norm,
      show ((1 / 4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((1 / 4 : ℝ≥0) : ℝ) from
        ENNReal.ofReal_coe_nnreal.symm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hh_dist.le)
  have hdiff_mod : ∫⁻ x, toYoungFunction Φ (‖f x - h x‖₊ / (1 / 4 : ℝ≥0)) ∂(volume : Measure ℝ) ≤
      1 :=
    (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction
      (hf_meas.aestronglyMeasurable.sub (OrliczSpace.aestronglyMeasurable h))
      (by norm_num : (0 : ℝ≥0) < 1 / 4)).1 hdiff_lux
  have h2f_top : ∫⁻ x, toYoungFunction Φ (‖(2 : ℝ) • f x‖₊) ∂(volume : Measure ℝ) = ∞ := by
    rw [hmod_eq 2 zero_lt_two, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun R hR ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (R.toReal / 2)
    have hsum_le : (2 * N : ℝ≥0∞) ≤ ∑' n, ENNReal.ofReal (Φ (2 * t n) * w n) := by
      have hterm_ge : ∀ n, (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Φ (2 * t n) * w n) := fun n ↦ by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 < Φ (t n) := hΦ.out.pos_of_ne_zero (ht_pos n).ne'
        have hlt := ht_lt n
        dsimp only [w]
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        calc (2 : ℝ) * ((2 : ℝ) ^ (n + 1) * Φ (t n))
            = (2 : ℝ) ^ (n + 2) * Φ (t n) := by ring
          _ ≤ Φ (2 * t n) := hlt.le
      calc (2 * N : ℝ≥0∞) = ∑ _n ∈ Finset.range N, (2 : ℝ≥0∞) := by simp [mul_comm]
        _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (Φ (2 * t n) * w n) :=
            Finset.sum_le_sum fun n _ ↦ hterm_ge n
        _ ≤ ∑' n, ENNReal.ofReal (Φ (2 * t n) * w n) := sum_le_tsum _
    have hR_lt : R < (2 * N : ℝ≥0∞) := by
      have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith [ENNReal.toReal_nonneg (a := R)]
      rw [← ENNReal.ofReal_toReal (hR.trans_le le_top).ne,
        show (2 * N : ℝ≥0∞) = ENNReal.ofReal (2 * (N : ℝ)) by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff hN_pos).2 (by linarith)
    exact hR_lt.le.trans hsum_le
  have hae_bound : ∀ᵐ x ∂(volume : Measure ℝ),
      toYoungFunction Φ (‖(2 : ℝ) • f x‖₊) ≤
        toYoungFunction Φ (‖f x - h x‖₊ / (1 / 4 : ℝ≥0)) +
          B.indicator (fun _ ↦ ENNReal.ofReal (Φ (4 * M))) x := by
    have hBc := (ae_restrict_iff' hB.compl).1 hB0
    filter_upwards [hBc, hBM] with x hxBc hxM
    have h2f : ((‖(2 : ℝ) • f x‖₊ : ℝ≥0) : ℝ) = 2 * |f x| := by
      simp [smul_eq_mul, Real.norm_eq_abs]
    have hdiv : ((‖f x - h x‖₊ / (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = 4 * |f x - h x| := by
      simp [Real.norm_eq_abs]; ring
    rw [toYoungFunction_apply, toYoungFunction_apply, h2f, hdiv]
    by_cases hxB : x ∈ B
    · by_cases hfx : 2 * M ≤ |f x|
      · have hle : 2 * |f x| ≤ 4 * |f x - h x| := by
          have := abs_sub_abs_le_abs_sub (f x) (h x); linarith
        exact (ENNReal.ofReal_le_ofReal (hΦ.out.strictMonoOn_Ici.monotoneOn
          (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) hle)).trans le_self_add
      · have hle : 2 * |f x| ≤ 4 * M := by linarith [not_le.1 hfx]
        refine (ENNReal.ofReal_le_ofReal (hΦ.out.strictMonoOn_Ici.monotoneOn
          (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) hle)).trans ?_
        rw [indicator_of_mem hxB]; exact le_add_self
    · have hh0 : h x = 0 := hxBc hxB
      have hle : 2 * |f x| ≤ 4 * |f x - h x| := by
        rw [hh0, sub_zero]; linarith [abs_nonneg (f x)]
      exact (ENNReal.ofReal_le_ofReal (hΦ.out.strictMonoOn_Ici.monotoneOn
        (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) hle)).trans le_self_add
  have hfin_bound : ∫⁻ x, toYoungFunction Φ (‖(2 : ℝ) • f x‖₊) ∂(volume : Measure ℝ) < ∞ := by
    refine (lintegral_mono_ae hae_bound).trans_lt ?_
    rw [lintegral_add_right _ (measurable_const.indicator hB), lintegral_indicator hB,
      setLIntegral_const]
    exact ENNReal.add_lt_top.2 ⟨hdiff_mod.trans_lt ENNReal.one_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμB.lt_top⟩
  exact hfin_bound.ne h2f_top

private lemma exists_dual_eq_zero_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} (hS : IsClosed (S : Set E)) {x : E} (hx : x ∉ S) :
    ∃ Λ : StrongDual ℝ E, Λ x ≠ 0 ∧ ∀ v ∈ S, Λ v = 0 := by
  have hmk : S.mkQ x ≠ 0 := fun h ↦ hx ((Submodule.Quotient.mk_eq_zero S).1 h)
  obtain ⟨φ, _, hφx⟩ := exists_dual_vector ℝ (S.mkQ x) (norm_ne_zero_iff.2 hmk)
  let mkQL : E →L[ℝ] E ⧸ S :=
    LinearMap.mkContinuous S.mkQ 1 fun y ↦ by rw [one_mul]; exact Submodule.Quotient.norm_mk_le S y
  refine ⟨φ.comp mkQL, ?_, fun v hv ↦ ?_⟩
  · change φ (S.mkQ x) ≠ 0; rw [hφx]; exact norm_ne_zero_iff.2 hmk
  · change φ (Submodule.Quotient.mk v) = 0
    rw [(Submodule.Quotient.mk_eq_zero S).2 hv, map_zero]

private lemma dualFunctionalOfComplement_eq_zero_of_vanishes_orliczClosure
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    {Λ : StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume)}
    (hΛ : ∀ v ∈ orliczClosure ℝ Φ (volume : Measure ℝ), Λ v = 0)
    {g : OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume}
    (hg : dualFunctionalOfComplement g = Λ) : g = 0 := by
  apply OrliczSpace.orliczClosurePairing_injective (E := ℝ) (Φ := nComplement Φ)
    (μ := (volume : Measure ℝ))
  ext v
  let v' : OrliczSpace (α := ℝ) ℝ Φ volume := orliczCast hΦ.out.nComplement_nComplement v.1
  have hv' : v' ∈ orliczClosure ℝ Φ (volume : Measure ℝ) :=
    mem_orliczClosure_cast hΦ.out.nComplement_nComplement v.1 v.2
  have hv0 := hΛ v' hv'
  rw [← hg, dualFunctionalOfComplement_apply] at hv0
  rw [OrliczSpace.orliczClosurePairing_apply, OrliczSpace.orliczClosurePairing_apply]
  calc ∫ x, ⟪g x, v.1 x⟫ ∂(volume : Measure ℝ)
      = ∫ x, ⟪v' x, g x⟫ ∂(volume : Measure ℝ) :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    _ = 0 := hv0
    _ = ∫ x, ⟪(0 : OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume) x, v.1 x⟫
          ∂(volume : Measure ℝ) := by
        symm
        refine integral_eq_zero_of_ae ((OrliczSpace.coeFn_zero (E := ℝ) (Φ := nComplement Φ)
          (μ := (volume : Measure ℝ))).mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, Pi.zero_apply, inner_zero_left]

/-- Whenever an $N$-function `Φ` fails `Δ₂`, `StrongDual ℝ (OrliczSpace ℝ Φ volume)` strictly
contains the image of `OrliczSpace ℝ (nComplement Φ) volume` under `dualFunctionalOfComplement`. -/
theorem exists_singular_dualFunctional_of_not_delta2_volume {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] (hnot : ¬ SatisfiesDelta2 (toYoungFunction Φ)) :
    ∃ Λ : StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume),
      ∀ g : OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume,
        Λ ≠ dualFunctionalOfComplement g := by
  obtain ⟨f₀, hf₀⟩ := exists_not_mem_orliczClosure_of_not_delta2_volume (Φ := Φ) hnot
  obtain ⟨Λ, hΛf, hΛS⟩ := exists_dual_eq_zero_submodule isClosed_orliczClosure hf₀
  refine ⟨Λ, fun g hg ↦ ?_⟩
  have hg0 := dualFunctionalOfComplement_eq_zero_of_vanishes_orliczClosure hΛS hg.symm
  have h0 : dualFunctionalOfComplement (0 : OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume) = 0 := by
    ext f
    simp only [dualFunctionalOfComplement_apply, zero_apply]
    refine integral_eq_zero_of_ae ((OrliczSpace.coeFn_zero (E := ℝ) (Φ := nComplement Φ)
      (μ := (volume : Measure ℝ))).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx, Pi.zero_apply, inner_zero_right]
  rw [hg0, h0] at hg
  exact hΛf (by simp [hg])

/-- The exponential-quadratic $N$-function `Φ(t) = exp(t^2) - 1`. -/
@[expose] def expSqNFunction (t : ℝ) : ℝ := Real.exp (t ^ 2) - 1

/-- Definitional unfolding of `expSqNFunction`. -/
theorem expSqNFunction_def : expSqNFunction = fun t : ℝ ↦ Real.exp (t ^ 2) - 1 := rfl

/-- `expSqNFunction` is a canonical real $N$-function. -/
theorem isNFunction_expSqNFunction : IsNFunction expSqNFunction := by
  refine isNFunction_iff.2 ⟨fun t ↦ by simp [expSqNFunction], ?_, fun t ↦ ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, expSqNFunction]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      have h1 : b = 1 - a := by linarith
      subst h1; ring
    have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    have hc := convexOn_exp.2 (mem_univ (x ^ 2)) (mem_univ (y ^ 2)) ha hb hab
    simp only [smul_eq_mul] at hc
    have hle := (Real.exp_monotone hsq).trans hc
    linarith
  · simp only [expSqNFunction, sub_eq_zero, Real.exp_eq_one_iff, sq_eq_zero_iff]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝 0) by
        simpa using (continuousWithinAt_id.tendsto (x := (0 : ℝ))).const_mul (2 : ℝ)) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun t ht ↦
        div_nonneg (sub_nonneg.2 (Real.one_le_exp (sq_nonneg t))) ht.le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have ht2_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have hpos1 : 0 < 1 - t ^ 2 := sub_pos.2 ht2_lt
      have h1 : 1 - t ^ 2 ≤ (Real.exp (t ^ 2))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(t ^ 2))]
      have hmul : (1 - t ^ 2) * Real.exp (t ^ 2) ≤ 1 := by
        calc (1 - t ^ 2) * Real.exp (t ^ 2)
            ≤ (Real.exp (t ^ 2))⁻¹ * Real.exp (t ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
      have hexp : Real.exp (t ^ 2) ≤ (1 - t ^ 2)⁻¹ := by
        rw [inv_eq_one_div]; exact (le_div_iff₀' hpos1).2 hmul
      have hsub : Real.exp (t ^ 2) - 1 ≤ 2 * t ^ 2 := by
        have hge : 1 / 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        calc Real.exp (t ^ 2) - 1 ≤ (1 - t ^ 2)⁻¹ - 1 := by linarith
          _ = t ^ 2 / (1 - t ^ 2) := by field_simp; ring
          _ ≤ t ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hge
          _ = 2 * t ^ 2 := by ring
      dsimp only [expSqNFunction]
      rw [div_le_iff₀ ht.1]
      linarith [show 2 * t * t = 2 * t ^ 2 by ring]
  · refine tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      tendsto_id
    dsimp only [expSqNFunction, id_def]
    rw [le_div_iff₀ ht, sq]
    have hpow := Real.add_one_le_exp (t ^ 2)
    rw [sq] at hpow
    linarith

/-- `expSqNFunction` fails the `Δ₂`-condition. -/
theorem not_satisfiesDelta2_expSqNFunction :
    ¬ SatisfiesDelta2 (toYoungFunction expSqNFunction) := by
  rw [satisfiesDelta2_toYoungFunction_iff isNFunction_expSqNFunction]
  rintro ⟨K, _, hbd⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (Real.log (max K 1 + 2))
  have hexp_gt : max K 1 + 2 < Real.exp (t : ℝ) := by
    have := Real.exp_lt_exp.2 ht
    rwa [Real.exp_log (by positivity)] at this
  let u : ℝ := Real.sqrt (t : ℝ)
  have hu2 : u ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
  have hu2' : (2 * u) ^ 2 = 4 * (t : ℝ) := by rw [mul_pow, hu2]; ring
  have h1 : 1 < Real.exp (t : ℝ) := by linarith [le_max_right K 1]
  have h4 : (Real.exp (t : ℝ)) ^ 4 - 1 =
      (Real.exp (t : ℝ) - 1) *
        ((Real.exp (t : ℝ)) ^ 3 + (Real.exp (t : ℝ)) ^ 2 + Real.exp (t : ℝ) + 1) := by ring
  have hle := hbd u
  simp only [expSqNFunction, hu2', hu2] at hle
  rw [show (4 : ℝ) * (t : ℝ) = ((4 : ℕ) : ℝ) * (t : ℝ) by norm_num, Real.exp_nat_mul] at hle
  rw [h4] at hle
  have hsum_gt : K < (Real.exp (t : ℝ)) ^ 3 + (Real.exp (t : ℝ)) ^ 2 + Real.exp (t : ℝ) + 1 := by
    nlinarith [le_max_left K 1]
  nlinarith

/-- Concrete singular functional witness in `StrongDual ℝ (OrliczSpace ℝ expSqNFunction volume)`. -/
theorem exists_singular_dualFunctional_expSq_volume :
    let _ : Fact (IsNFunction expSqNFunction) := ⟨isNFunction_expSqNFunction⟩
    ∃ Λ : StrongDual ℝ (OrliczSpace (α := ℝ) ℝ expSqNFunction volume),
      ∀ g : OrliczSpace (α := ℝ) ℝ (nComplement expSqNFunction) volume,
        Λ ≠ dualFunctionalOfComplement g := by
  have : Fact (IsNFunction expSqNFunction) := ⟨isNFunction_expSqNFunction⟩
  exact exists_singular_dualFunctional_of_not_delta2_volume not_satisfiesDelta2_expSqNFunction

/-- If `(α, μ)` is `σ`-finite and both `Φ` and `nComplement Φ` satisfy the `Δ₂`-condition, then
`OrliczSpace E Φ μ` is reflexive. -/
theorem orliczSpace_reflexive_of_delta2 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α} [SigmaFinite μ]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (hΔ2c : SatisfiesDelta2 (toYoungFunction (nComplement Φ))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := OrliczSpace E Φ μ)) := by
  intro Ξ
  let e₁ := riesz_orlicz_duality_equiv (E := E) (Φ := Φ) (μ := μ) hΔ2
  let e₂ := riesz_orlicz_duality_equiv (E := E) (Φ := nComplement Φ) (μ := μ) hΔ2c
  let ξ : StrongDual ℝ (OrliczSpace E (nComplement Φ) μ) := Ξ.comp e₁.toContinuousLinearMap
  let f₀ : OrliczSpace E (nComplement (nComplement Φ)) μ := e₂.symm ξ
  let f : OrliczSpace E Φ μ := orliczCast hΦ.out.nComplement_nComplement f₀
  refine ⟨f, ?_⟩
  ext Λ
  let g : OrliczSpace E (nComplement Φ) μ := e₁.symm Λ
  have hΛ : Λ = e₁ g := (e₁.apply_symm_apply Λ).symm
  have hf₀_g : e₂ f₀ g = ξ g := DFunLike.congr_fun (e₂.apply_symm_apply ξ) g
  change Λ f = Ξ Λ
  rw [hΛ]
  calc e₁ g f = ∫ x, ⟪f x, g x⟫ ∂μ := rfl
    _ = ∫ x, ⟪g x, f₀ x⟫ ∂μ := integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    _ = e₂ f₀ g := rfl
    _ = ξ g := hf₀_g
    _ = Ξ (e₁ g) := rfl

private theorem delta2_self_of_orliczSpace_reflexive_volume {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)]
    (hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := OrliczSpace (α := ℝ) ℝ Φ volume))) :
    SatisfiesDelta2 (toYoungFunction Φ) := by
  by_contra hnot
  obtain ⟨f₀, hf₀⟩ := exists_not_mem_orliczClosure_of_not_delta2_volume (Φ := Φ) hnot
  obtain ⟨Λ₀, hΛ₀_ne, hΛ₀_cl⟩ := exists_dual_eq_zero_submodule isClosed_orliczClosure hf₀
  let J : OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume →L[ℝ]
      StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume) :=
    (OrliczSpace.orliczPairing (E := ℝ) (Φ := Φ) (μ := (volume : Measure ℝ))).flip
  have hJ_closed : IsClosed
      (LinearMap.range J.toLinearMap :
        Set (StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume))) := by
    refine IsSeqClosed.isClosed fun u Λ hu hΛ ↦ ?_
    choose g hg using hu
    have hcg : CauchySeq g := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hΛ.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
      rw [dist_eq_norm, dist_eq_norm, ← hg m, ← hg n, ← map_sub]
      exact norm_le_norm_dualFunctionalOfComplement (g m - g n)
    obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hcg
    have hJ_tend := (J.continuous.tendsto g₀).comp hg₀
    have hΛ_eq : Λ = J g₀ := tendsto_nhds_unique hΛ (hJ_tend.congr fun n ↦ hg n)
    exact ⟨g₀, hΛ_eq.symm⟩
  have hΛ₀_not : Λ₀ ∉ LinearMap.range J.toLinearMap := by
    rintro ⟨g, hg⟩
    have hg0 := dualFunctionalOfComplement_eq_zero_of_vanishes_orliczClosure hΛ₀_cl hg
    rw [hg0, map_zero] at hg
    exact hΛ₀_ne (by simp [← hg])
  obtain ⟨Ξ, hΞ_ne, hΞ_J⟩ := exists_dual_eq_zero_submodule hJ_closed hΛ₀_not
  obtain ⟨f, hf⟩ := hrefl Ξ
  have hpair0 : ∀ g : OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume, J g f = 0 := fun g ↦ by
    have h1 := hΞ_J (J g) ⟨g, rfl⟩
    rw [← hf] at h1; exact h1
  have hf0_eq : f = 0 := by
    apply OrliczSpace.orliczClosurePairing_injective (E := ℝ) (Φ := Φ)
      (μ := (volume : Measure ℝ))
    ext v
    simpa [J, real_inner_comm] using hpair0 v.1
  have hΞ0 : Ξ = 0 := by rw [← hf, hf0_eq, map_zero]
  exact hΞ_ne (by simp [hΞ0])

/-- On `(ℝ, volume)`, if `OrliczSpace ℝ Φ volume` is reflexive, then both `Φ` and `nComplement Φ`
satisfy `Δ₂`. -/
theorem delta2_of_orliczSpace_reflexive_volume {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := OrliczSpace (α := ℝ) ℝ Φ volume))) :
    SatisfiesDelta2 (toYoungFunction Φ) ∧ SatisfiesDelta2 (toYoungFunction (nComplement Φ)) := by
  have hΔ2 : SatisfiesDelta2 (toYoungFunction Φ) :=
    delta2_self_of_orliczSpace_reflexive_volume hrefl
  refine ⟨hΔ2, ?_⟩
  let e := riesz_orlicz_duality_equiv (E := ℝ) (Φ := Φ) (μ := (volume : Measure ℝ)) hΔ2
  have hdual_refl : Function.Surjective
      (NormedSpace.inclusionInDoubleDualLi ℝ
        (E := StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume))) := by
    intro Ψ
    let Λ : StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume) :=
      Ψ.comp (NormedSpace.inclusionInDoubleDualLi ℝ
        (E := OrliczSpace (α := ℝ) ℝ Φ volume)).toContinuousLinearMap
    refine ⟨Λ, ?_⟩
    ext φ
    obtain ⟨x, hx⟩ := hrefl φ
    change φ Λ = Ψ φ
    rw [← hx]
    rfl
  have hcomp_refl : Function.Surjective
      (NormedSpace.inclusionInDoubleDualLi ℝ
        (E := OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume)) := by
    intro Ξ
    let pre : StrongDual ℝ (StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume)) →L[ℝ]
        StrongDual ℝ (OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume) :=
      (ContinuousLinearMap.compL ℝ (OrliczSpace (α := ℝ) ℝ (nComplement Φ) volume)
        (StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume)) ℝ).flip e.toContinuousLinearMap
    let Ψ : StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume))) :=
      Ξ.comp pre
    obtain ⟨Λ, hΛ⟩ := hdual_refl Ψ
    refine ⟨e.symm Λ, ?_⟩
    ext θ
    let φ : StrongDual ℝ (StrongDual ℝ (OrliczSpace (α := ℝ) ℝ Φ volume)) :=
      θ.comp e.symm.toContinuousLinearMap
    have hpre : pre φ = θ := by ext y; simp [pre, φ]
    calc θ (e.symm Λ) = φ Λ := rfl
      _ = Ψ φ := DFunLike.congr_fun hΛ φ
      _ = Ξ (pre φ) := rfl
      _ = Ξ θ := by rw [hpre]
  exact delta2_self_of_orliczSpace_reflexive_volume hcomp_refl

/-- On `(ℝ, volume)`, `OrliczSpace ℝ Φ volume` is reflexive iff both `Φ` and `nComplement Φ`
satisfy `Δ₂`. -/
theorem orliczSpace_volume_reflexive_iff_delta2 {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] :
    Function.Surjective
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := OrliczSpace (α := ℝ) ℝ Φ volume)) ↔
      SatisfiesDelta2 (toYoungFunction Φ) ∧ SatisfiesDelta2 (toYoungFunction (nComplement Φ)) :=
  ⟨delta2_of_orliczSpace_reflexive_volume,
    fun ⟨h1, h2⟩ ↦ orliczSpace_reflexive_of_delta2 h1 h2⟩

/-- On `(Unit, Measure.dirac ())`, `OrliczSpace ℝ expSqNFunction (Measure.dirac ())` is reflexive
even though `expSqNFunction` fails the `Δ₂`-condition. -/
theorem reflexive_expSqOrlicz_dirac_not_delta2 :
    let _ : Fact (IsNFunction expSqNFunction) := ⟨isNFunction_expSqNFunction⟩
    Function.Surjective
      (NormedSpace.inclusionInDoubleDualLi ℝ
        (E := OrliczSpace ℝ expSqNFunction (Measure.dirac ()))) ∧
      ¬ SatisfiesDelta2 (toYoungFunction expSqNFunction) := by
  have : Fact (IsNFunction expSqNFunction) := ⟨isNFunction_expSqNFunction⟩
  refine ⟨?_, not_satisfiesDelta2_expSqNFunction⟩
  let u₀ : OrliczSpace ℝ expSqNFunction (Measure.dirac ()) :=
    OrliczSpace.indicatorConst MeasurableSet.univ (by simp) (1 : ℝ)
  have hu₀_val : u₀ () = 1 := by
    have hae := OrliczSpace.coeFn_indicatorConst (Φ := expSqNFunction)
      MeasurableSet.univ (by simp) (1 : ℝ) (μ := Measure.dirac ())
    simpa [Filter.EventuallyEq, MeasureTheory.ae_dirac_eq, u₀] using hae
  have hspan : ∀ f : OrliczSpace ℝ expSqNFunction (Measure.dirac ()), f = f () • u₀ := by
    intro f
    apply OrliczSpace.ext
    rw [Filter.EventuallyEq, MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    have hsm : (f () • u₀ : OrliczSpace ℝ expSqNFunction (Measure.dirac ())) () = f () * u₀ () := by
      have hae := OrliczSpace.coeFn_smul (f ()) u₀
      simpa [Filter.EventuallyEq, MeasureTheory.ae_dirac_eq] using hae
    rw [hsm, hu₀_val, mul_one]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hae := OrliczSpace.eq_zero_iff_ae_eq_zero.1 h0
    have h1 : u₀ () = 0 := by simpa [Filter.EventuallyEq, MeasureTheory.ae_dirac_eq] using hae
    linarith [hu₀_val]
  have hu₀_norm_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀_ne
  intro Ξ
  let φ₀LM : OrliczSpace ℝ expSqNFunction (Measure.dirac ()) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f ()
      map_add' := fun f g ↦ by
        have hae := OrliczSpace.coeFn_add f g
        simpa [Filter.EventuallyEq, MeasureTheory.ae_dirac_eq] using hae
      map_smul' := fun c f ↦ by
        have hae := OrliczSpace.coeFn_smul c f
        simpa [Filter.EventuallyEq, MeasureTheory.ae_dirac_eq] using hae }
  let φ₀ : StrongDual ℝ (OrliczSpace ℝ expSqNFunction (Measure.dirac ())) :=
    LinearMap.mkContinuous φ₀LM (‖u₀‖⁻¹) fun f ↦ by
      have hf_norm : ‖f‖ = |f ()| * ‖u₀‖ := by
        conv_lhs => rw [hspan f]
        rw [norm_smul, Real.norm_eq_abs]
      change |f ()| ≤ ‖u₀‖⁻¹ * ‖f‖
      rw [hf_norm]
      field_simp [hu₀_norm_pos.ne']
      rfl
  refine ⟨(Ξ φ₀) • u₀, ?_⟩
  ext Λ
  have hΛ : Λ = (Λ u₀) • φ₀ := by
    ext f
    conv_lhs => rw [hspan f]
    simp only [map_smul, smul_eq_mul, smul_apply]
    change f () * Λ u₀ = Λ u₀ * f ()
    ring
  change Λ ((Ξ φ₀) • u₀) = Ξ Λ
  rw [map_smul, smul_eq_mul]
  conv_rhs => rw [hΛ, map_smul, smul_eq_mul]
  ring

end SingularFunctionalsAndReflexivity

end Papers.arxiv_2610_38455

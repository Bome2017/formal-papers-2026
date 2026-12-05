module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2603_26901.Regression
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Newsvendor Regression and Conditional Quantile Unbiasedness

This module formalizes Example 4.1 (`\label{ex:newsvendor}`, Questions A and B) and Corollary
4.2 of Malandii and Uryasev (`arXiv:2603.26901v1`), using regular
conditional distributions (`ProbabilityTheory.condDistrib`) and measure disintegration
(`compProd_map_condDistrib`, `Measure.integral_compProd`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_26901.newsvendorPrice`: newsvendor selling price `δ = γ / (1 - α)`.
* `Papers.arxiv_2603_26901.newsvendor_order_policy_iff_isQROptimal`,
  `Papers.arxiv_2603_26901.newsvendor_no_context_quantile_rule`,
  `Papers.arxiv_2603_26901.newsvendor_realizable_conditional_quantile_rule`: Example 4.1
  Question A (`main.tex:955-974`), equivalence of (4.9) to `isQROptimal` at `α = 1 - γ / δ`,
  no-context newsvendor quantile rule `X ≡ 0 → c₀* ∈ VaR_α(Y)`, and realizable affine
  conditional-quantile recovery via `condDistrib`.
* `Papers.arxiv_2603_26901.newsvendor_pricing_equivalence`: Example 4.1 Question B
  (`main.tex:976-1002`), pricing consistency `δ = γ / (1 - α*) > γ` from a BMR target `x`.
* `Papers.arxiv_2603_26901.bmr_zero_iff_unbiased_l1`: Corollary 4.2 Part 1
  (`main.tex:1007-1013`), equivalence of SE regression (`x = 0`) with zero-mean `L¹` regression.
* `Papers.arxiv_2603_26901.bmr_zero_qr_var_of_isBMROptimal`,
  `Papers.arxiv_2603_26901.bmr_zero_conditional_quantile_unbiased`: Corollary 4.2 Part 2
  (`main.tex:1014-1018`), existence of `α ∈ (0, 1)` with `0 = 𝔼[Z_{f*}] ∈ VaR_α(Z_{f*})`,
  conditional quantile recovery and unbiasedness `𝔼[VaR_α(Y | X)] = 𝔼[Y]` (4.10) under
  realizability, and sharp strict-monotonicity equality `VaR_α(Z_{f*}) = {0}`.

## Source correspondence

* Example 4.1 Question A (`\label{ex:newsvendor}`, `main.tex:955-974`, eq. (4.9)):
  `newsvendor_order_policy_iff_isQROptimal`, `newsvendor_no_context_quantile_rule`,
  `newsvendor_realizable_conditional_quantile_rule`.
* Example 4.1 Question B (`\label{ex:newsvendor}`, `main.tex:976-1002`, eq. (4.10)):
  `newsvendorPrice`, `newsvendor_pricing_equivalence`.
* Corollary 4.2 (`\label{cor: unbiased l1}`, `main.tex:1007-1019`): `bmr_zero_iff_unbiased_l1`,
  `bmr_zero_qr_var_of_isBMROptimal`, `bmr_zero_conditional_quantile_unbiased`.

## Formalization notes

* Example 4.1 Question A (`main.tex:971`) and Corollary 4.2 (`main.tex:1014`) assert that any
  minimizer over `Lin(ℝ^d)` (or `𝒞`) satisfies `f*(X) ∈ q_α(Y | X)` a.s. (and
  `0 = VaR_α(Z_{f*})`), which omits realizability of the conditional `α`-quantile in `𝒞` and
  strict monotonicity of the residual CDF around `0`; and Example 4.1 Question B (`main.tex:988`)
  sets `α* := ℙ(Z_{f*} ≤ 0)` without excluding `ℙ(Z_{f*} ≤ 0) = 1`; see
  `Papers/arxiv_2603_26901/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2603_26901

/-! ### Conditional Quantile Disintegration and Example 4.1: Newsvendor Problem -/

section Newsvendor

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Newsvendor selling price `δ = γ / (1 - α)` induced by unit buying cost `γ` and quantile
level `α` (`main.tex:992`). -/
noncomputable def newsvendorPrice (γ α : ℝ) : ℝ := γ / (1 - α)

/-- Definitional equality for `newsvendorPrice`. -/
lemma newsvendorPrice_def (γ α : ℝ) : newsvendorPrice γ α = γ / (1 - α) := by rfl

/-- Pointwise evaluation of `newsvendorPrice`. -/
@[simp, grind =] lemma newsvendorPrice_apply (γ α : ℝ) :
    newsvendorPrice γ α = γ / (1 - α) := by rfl

private lemma integral_pinball_sub_eq_ruObj {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    ∫ y, (α * posPart (y - c) + (1 - α) * negPart (y - c)) ∂ν =
      (1 - α) * (c + (1 - α)⁻¹ * l1PosPartMean ν
          ((memLp_one_iff_integrable.mpr hν).toLp id - l1Const ν c)) -
        (1 - α) * l1Mean ν ((memLp_one_iff_integrable.mpr hν).toLp id) := by
  let Yν : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr hν).toLp id
  have hYν_ae : (Yν : ℝ → ℝ) =ᵐ[ν] id := (memLp_one_iff_integrable.mpr hν).coeFn_toLp
  have hsub_ae : ∀ᵐ y ∂ν, (Yν - l1Const ν c) y = y - c := by
    filter_upwards [Lp.coeFn_sub Yν (l1Const ν c), Lp.coeFn_const 1 ν c, hYν_ae] with y h1 h2 h3
    simp only [l1Const_apply, Function.const_apply] at h1 h2 ⊢
    rw [h1, Pi.sub_apply, h2, h3, id_eq]
  have hpos_eq : l1PosPartMean ν (Yν - l1Const ν c) = ∫ y, posPart (y - c) ∂ν := by
    rw [l1PosPartMean_apply]
    exact integral_congr_ae (hsub_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hneg_eq : l1NegPartMean ν (Yν - l1Const ν c) = ∫ y, negPart (y - c) ∂ν := by
    rw [l1NegPartMean_apply]
    exact integral_congr_ae (hsub_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hpos_int : Integrable (fun y : ℝ ↦ posPart (y - c)) ν :=
    (integrable_posPart_coeFn ν (Yν - l1Const ν c)).congr (hsub_ae.mono fun y hy ↦ by
      dsimp only; rw [hy])
  have hneg_int : Integrable (fun y : ℝ ↦ negPart (y - c)) ν :=
    (integrable_negPart_coeFn ν (Yν - l1Const ν c)).congr (hsub_ae.mono fun y hy ↦ by
      dsimp only; rw [hy])
  have hint_eq : ∫ y, (α * posPart (y - c) + (1 - α) * negPart (y - c)) ∂ν =
      α * l1PosPartMean ν (Yν - l1Const ν c) +
        (1 - α) * l1NegPartMean ν (Yν - l1Const ν c) := by
    rw [integral_add (hpos_int.const_mul α) (hneg_int.const_mul (1 - α)),
      integral_const_mul, integral_const_mul, hpos_eq, hneg_eq]
  rw [hint_eq, pinball_eq_posPart_sub, l1Mean_sub, l1Mean_l1Const]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  field_simp [h1α]
  ring

private lemma isMinOn_pinball_integral_iff_mem_quantile_Icc {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (c : ℝ) :
    IsMinOn (fun t : ℝ ↦ ∫ y, (α * posPart (y - t) + (1 - α) * negPart (y - t)) ∂ν)
      Set.univ c ↔
      c ∈ Set.Icc (ν.quantile α) (ν.upperQuantile α) := by
  let Yν : Lp ℝ 1 ν := (memLp_one_iff_integrable.mpr hν).toLp id
  have hYν_ae : (Yν : ℝ → ℝ) =ᵐ[ν] id := (memLp_one_iff_integrable.mpr hν).coeFn_toLp
  have hmap : ν.map Yν = ν := by
    rw [Measure.map_congr hYν_ae, Measure.map_id]
  have hvar : varInterval ν α Yν = Set.Icc (ν.quantile α) (ν.upperQuantile α) := by
    rw [varInterval_def, varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply,
      varUpper_apply, hmap]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [← hvar, ← isMinOn_ruObj_iff_mem_varInterval ν hα Yν c, isMinOn_univ_iff, isMinOn_univ_iff]
  simp_rw [integral_pinball_sub_eq_ruObj hν hα]
  constructor
  · intro h t
    have ht := h t
    exact le_of_mul_le_mul_left (by linarith : (1 - α) * _ ≤ (1 - α) * _) h1α
  · intro h t
    have hmul := mul_le_mul_of_nonneg_left (h t) h1α.le
    linarith

lemma ae_mem_condDistrib_quantile_of_isQROptimal [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (hXvec : Measurable Xvec)
    {𝒞 : Set ((Fin d → ℝ) → ℝ)} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {fStar q : (Fin d → ℝ) → ℝ} (hfStar_meas : Measurable fStar)
    (hqr : isQROptimal P Y Xvec 𝒞 α fStar) (hq_mem : q ∈ 𝒞) (hq_meas : Measurable q)
    (hq_lp : MemLp (fun ω ↦ q (Xvec ω)) 1 P)
    (hq_quant : ∀ᵐ x ∂(P.map Xvec),
      q x ∈ Set.Icc
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).quantile α)
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).upperQuantile α)) :
    ∀ᵐ ω ∂P,
      fStar (Xvec ω) ∈ Set.Icc
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile α)
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).upperQuantile α) := by
  let μX : Measure (Fin d → ℝ) := P.map Xvec
  let κ : Kernel (Fin d → ℝ) ℝ := ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P
  let ℓ : ℝ → ℝ := fun z ↦ α * posPart z + (1 - α) * negPart z
  have hcomp : μX ⊗ₘ κ = P.map (fun a ↦ (Xvec a, Y a)) :=
    ProbabilityTheory.compProd_map_condDistrib hXvec.aemeasurable (L1.aemeasurable_coeFn Y)
  have hℓ_cont : Continuous ℓ :=
    (continuous_const.mul continuous_posPart).add
      (continuous_const.mul continuous_negPart)
  have hdisint : ∀ (g : (Fin d → ℝ) → ℝ) (hg_meas : Measurable g)
      (hg_lp : MemLp (fun ω ↦ g (Xvec ω)) 1 P),
      Integrable (fun x ↦ ∫ y, ℓ (y - g x) ∂(κ x)) μX ∧
        ∫ x, (∫ y, ℓ (y - g x) ∂(κ x)) ∂μX =
          (1 - α) * quantileError P α (regResidual P Y Xvec g hg_lp) := by
    intro g hg_meas hg_lp
    let F : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ ℓ (p.2 - g p.1)
    have hF_meas : Measurable F :=
      hℓ_cont.measurable.comp (measurable_snd.sub (hg_meas.comp measurable_fst))
    have hF_intP : Integrable (fun ω ↦ ℓ (Y ω - g (Xvec ω))) P := by
      have hae : (fun ω ↦ ℓ ((regResidual P Y Xvec g hg_lp) ω)) =ᵐ[P]
          fun ω ↦ ℓ (Y ω - g (Xvec ω)) :=
        (regResidual_coeFn P Y Xvec g hg_lp).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
      exact (((integrable_posPart_coeFn P _).const_mul α).add
        ((integrable_negPart_coeFn P _).const_mul (1 - α))).congr hae
    have hF_int_comp : Integrable F (μX ⊗ₘ κ) := by
      rw [hcomp]
      exact (integrable_map_measure hF_meas.aestronglyMeasurable
        (hXvec.aemeasurable.prodMk (L1.aemeasurable_coeFn Y))).mpr hF_intP
    refine ⟨hF_int_comp.integral_compProd, ?_⟩
    rw [← Measure.integral_compProd hF_int_comp, hcomp,
      integral_map (hXvec.aemeasurable.prodMk (L1.aemeasurable_coeFn Y))
        hF_meas.aestronglyMeasurable]
    have hae_Z : (fun ω ↦ ℓ (Y ω - g (Xvec ω))) =ᵐ[P]
        fun ω ↦ ℓ ((regResidual P Y Xvec g hg_lp) ω) :=
      (regResidual_coeFn P Y Xvec g hg_lp).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
    rw [integral_congr_ae hae_Z]
    have hint_pin : ∫ ω, ℓ ((regResidual P Y Xvec g hg_lp) ω) ∂P =
        α * l1PosPartMean P (regResidual P Y Xvec g hg_lp) +
          (1 - α) * l1NegPartMean P (regResidual P Y Xvec g hg_lp) := by
      dsimp only [ℓ]
      rw [integral_add ((integrable_posPart_coeFn P _).const_mul α)
          ((integrable_negPart_coeFn P _).const_mul (1 - α)),
        integral_const_mul, integral_const_mul, ← l1PosPartMean_apply, ← l1NegPartMean_apply]
    rw [hint_pin, quantileError_apply]
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
    field_simp [h1α]
  rcases (isQROptimal_iff P Y Xvec 𝒞 α fStar).mp hqr with ⟨_, hfStar_lp, hqr_min⟩
  obtain ⟨hf_int_μX, hf_int_eq⟩ := hdisint fStar hfStar_meas hfStar_lp
  obtain ⟨hq_int_μX, hq_int_eq⟩ := hdisint q hq_meas hq_lp
  have hY_int_comp : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ p.2) (μX ⊗ₘ κ) := by
    rw [hcomp]
    exact (integrable_map_measure measurable_snd.aestronglyMeasurable
      (hXvec.aemeasurable.prodMk (L1.aemeasurable_coeFn Y))).mpr (L1.integrable_coeFn Y)
  have hcond_id_int : ∀ᵐ x ∂μX, Integrable id (κ x) := hY_int_comp.ae_of_compProd
  let diff : (Fin d → ℝ) → ℝ := fun x ↦
    (∫ y, ℓ (y - fStar x) ∂(κ x)) - (∫ y, ℓ (y - q x) ∂(κ x))
  have hdiff_nonneg : 0 ≤ᵐ[μX] diff := by
    filter_upwards [hcond_id_int, hq_quant] with x hx_int hqx
    have hmin_q := (isMinOn_pinball_integral_iff_mem_quantile_Icc hx_int hα (q x)).mpr hqx
    dsimp only [diff, Pi.zero_apply]
    exact sub_nonneg.mpr ((isMinOn_univ_iff.mp hmin_q) (fStar x))
  have hdiff_int_le : ∫ x, diff x ∂μX ≤ 0 := by
    dsimp only [diff]
    rw [integral_sub hf_int_μX hq_int_μX, hf_int_eq, hq_int_eq]
    have h1α : 0 ≤ 1 - α := (sub_pos.mpr hα.2).le
    have hle_q := hqr_min q hq_mem hq_lp
    linarith [mul_le_mul_of_nonneg_left hle_q h1α]
  have hdiff_int_zero : ∫ x, diff x ∂μX = 0 :=
    le_antisymm hdiff_int_le (integral_nonneg_of_ae hdiff_nonneg)
  have hdiff_ae0 : diff =ᵐ[μX] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hf_int_μX.sub hq_int_μX)).mp hdiff_int_zero
  have hae_map : ∀ᵐ x ∂μX, fStar x ∈ Set.Icc ((κ x).quantile α) ((κ x).upperQuantile α) := by
    filter_upwards [hcond_id_int, hq_quant, hdiff_ae0] with x hx_int hqx hdiff0
    have heq : (∫ y, ℓ (y - fStar x) ∂(κ x)) = ∫ y, ℓ (y - q x) ∂(κ x) := by
      dsimp only [diff, Pi.zero_apply] at hdiff0; linarith
    have hmin_q := (isMinOn_pinball_integral_iff_mem_quantile_Icc hx_int hα (q x)).mpr hqx
    have hmin_f : IsMinOn (fun t : ℝ ↦ ∫ y, ℓ (y - t) ∂(κ x)) Set.univ (fStar x) := by
      rw [isMinOn_univ_iff] at hmin_q ⊢
      intro t
      rw [heq]
      exact hmin_q t
    exact (isMinOn_pinball_integral_iff_mem_quantile_Icc hx_int hα (fStar x)).mp hmin_f
  exact ae_of_ae_map hXvec.aemeasurable hae_map

/-- **Example 4.1, Question A (Order Policy Equivalence)** (`\label{ex:newsvendor}`,
`main.tex:955-968`, eq. `\label{eq:newsvendor-pinball}`):
For buying cost `γ > 0` and selling price `δ > γ`, `α := 1 - γ / δ` lies in `(0, 1)`, and
an affine order policy `(c₀*, c*)` minimizes the expected newsvendor underage/overage loss (4.9)
over `Lin(ℝ^d)` if and only if `isQROptimal P Y Xvec (linClass d) (1 - γ / δ) (affineFn c₀* c*)`.
-/
theorem newsvendor_order_policy_iff_isQROptimal {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    {γ δ c₀Star : ℝ} (hγ : 0 < γ) (hδ : γ < δ) (cStar : Fin d → ℝ)
    (hfStar : MemLp (fun ω ↦ affineFn c₀Star cStar (Xvec ω)) 1 P) :
    (1 - γ / δ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((∀ (c₀ : ℝ) (c : Fin d → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
        ∫ ω, ((1 - γ / δ) * posPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω) +
            (γ / δ) * negPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω)) ∂P ≤
          ∫ ω, ((1 - γ / δ) * posPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω) +
              (γ / δ) * negPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω)) ∂P) ↔
        isQROptimal P Y Xvec (linClass d) (1 - γ / δ) (affineFn c₀Star cStar)) := by
  have hδ_pos : 0 < δ := hγ.trans hδ
  have hdiv_pos : 0 < γ / δ := div_pos hγ hδ_pos
  have hdiv_lt1 : γ / δ < 1 := (div_lt_one hδ_pos).mpr hδ
  have hαOpen : (1 - γ / δ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpin_eq : ∀ Z : Lp ℝ 1 P,
      ∫ ω, ((1 - γ / δ) * posPart (Z ω) + (γ / δ) * negPart (Z ω)) ∂P =
        (γ / δ) * quantileError P (1 - γ / δ) Z := by
    intro Z
    rw [integral_add ((integrable_posPart_coeFn P Z).const_mul _)
        ((integrable_negPart_coeFn P Z).const_mul _),
      integral_const_mul, integral_const_mul, ← l1PosPartMean_apply, ← l1NegPartMean_apply,
      quantileError_apply]
    have hsub : 1 - (1 - γ / δ) = γ / δ := by ring
    rw [hsub]
    field_simp [hdiv_pos.ne']
  refine ⟨hαOpen, ⟨fun hmin ↦ ?_, fun hqr c₀ c hf ↦ ?_⟩⟩
  · refine (isQROptimal_iff P Y Xvec (linClass d) (1 - γ / δ) _).mpr
      ⟨affineFn_mem_linClass c₀Star cStar, hfStar, fun f hfMem hf ↦ ?_⟩
    obtain ⟨c₀, c, rfl⟩ := mem_linClass_iff.mp hfMem
    have hle := hmin c₀ c hf
    rw [hpin_eq, hpin_eq] at hle
    exact le_of_mul_le_mul_left hle hdiv_pos
  · have hle := ((isQROptimal_iff P Y Xvec (linClass d) (1 - γ / δ) _).mp hqr).2.choose_spec
      (affineFn c₀ c) (affineFn_mem_linClass c₀ c) hf
    rw [hpin_eq, hpin_eq]
    exact mul_le_mul_of_nonneg_left hle hdiv_pos.le

/-- **Example 4.1, Question A (`Statistics.checkLoss` Equivalence)**:
equivalent statement of `newsvendor_order_policy_iff_isQROptimal` in terms of
`Statistics.checkLoss (1 - γ / δ)`. -/
theorem newsvendor_order_policy_checkLoss_iff_isQROptimal {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    {γ δ c₀Star : ℝ} (hγ : 0 < γ) (hδ : γ < δ) (cStar : Fin d → ℝ)
    (hfStar : MemLp (fun ω ↦ affineFn c₀Star cStar (Xvec ω)) 1 P) :
    (∀ (c₀ : ℝ) (c : Fin d → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      ∫ ω, Statistics.checkLoss (1 - γ / δ)
          ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω) ∂P ≤
        ∫ ω, Statistics.checkLoss (1 - γ / δ)
          ((regResidual P Y Xvec (affineFn c₀ c) hf) ω) ∂P) ↔
      isQROptimal P Y Xvec (linClass d) (1 - γ / δ) (affineFn c₀Star cStar) := by
  have hiff := (newsvendor_order_policy_iff_isQROptimal P Y Xvec hγ hδ cStar hfStar).2
  have hcongr : ∀ (Z : Lp ℝ 1 P),
      ∫ ω, Statistics.checkLoss (1 - γ / δ) (Z ω) ∂P =
        ∫ ω, ((1 - γ / δ) * posPart (Z ω) + (γ / δ) * negPart (Z ω)) ∂P := fun Z ↦ by
    rw [integral_checkLoss_eq_pinball,
      integral_add ((integrable_posPart_coeFn P Z).const_mul _)
        ((integrable_negPart_coeFn P Z).const_mul _),
      integral_const_mul, integral_const_mul, ← l1PosPartMean_apply, ← l1NegPartMean_apply]
    ring
  simp_rw [hcongr]
  exact hiff

/-- **Example 4.1, Question A (No-Context Newsvendor Quantile Rule)** (`\label{ex:newsvendor}`,
`main.tex:973`):
In the no-context case `X ≡ 0` a.s., an affine policy `(c₀*, c*)` minimizes the expected newsvendor
loss (4.9) at prices `0 < γ < δ` if and only if `c₀* ∈ VaR_{1 - γ / δ}(Y)`. -/
theorem newsvendor_no_context_quantile_rule [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (hX0 : Xvec =ᵐ[P] 0)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : γ < δ)
    (c₀Star : ℝ) (cStar : Fin d → ℝ)
    (hfStar : MemLp (fun ω ↦ affineFn c₀Star cStar (Xvec ω)) 1 P) :
    (∀ (c₀ : ℝ) (c : Fin d → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      ∫ ω, ((1 - γ / δ) * posPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω) +
          (γ / δ) * negPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω)) ∂P ≤
        ∫ ω, ((1 - γ / δ) * posPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω) +
            (γ / δ) * negPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω)) ∂P) ↔
      c₀Star ∈ varInterval P (1 - γ / δ) Y := by
  obtain ⟨hαOpen, hqr_iff⟩ :=
    newsvendor_order_policy_iff_isQROptimal P Y Xvec hγ hδ cStar hfStar
  have hres_eq : ∀ (c₀ : ℝ) (c : Fin d → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      regResidual P Y Xvec (affineFn c₀ c) hf = Y - l1Const P c₀ := by
    intro c₀ c hf
    rw [Lp.ext_iff]
    filter_upwards [regResidual_coeFn P Y Xvec (affineFn c₀ c) hf,
      Lp.coeFn_sub Y (l1Const P c₀), Lp.coeFn_const 1 P c₀, hX0] with ω hr hsub hc h0
    simp only [l1Const_apply, Function.const_apply] at hsub hc ⊢
    rw [hr, hsub, Pi.sub_apply, hc, h0, affineFn_apply]
    simp
  have hq_ru : ∀ (c₀ : ℝ) (c : Fin d → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      quantileError P (1 - γ / δ) (regResidual P Y Xvec (affineFn c₀ c) hf) =
        (c₀ + (1 - (1 - γ / δ))⁻¹ * l1PosPartMean P (Y - l1Const P c₀)) - l1Mean P Y := by
    intro c₀ c hf
    rw [hres_eq c₀ c hf]
    have hqr := quantileRegret_eq_quantileError_add_l1Mean P (ne_of_lt hαOpen.2) (Y - l1Const P c₀)
    rw [quantileRegret_apply, l1Mean_sub, l1Mean_l1Const] at hqr
    linarith
  rw [hqr_iff, isQROptimal_iff, ← isMinOn_ruObj_iff_mem_varInterval P hαOpen Y c₀Star,
    isMinOn_univ_iff]
  constructor
  · rintro ⟨_, _, hmin⟩ c₀
    have hf0 : MemLp (fun ω ↦ affineFn c₀ (0 : Fin d → ℝ) (Xvec ω)) 1 P := by
      have hae : (fun _ : Ω ↦ c₀) =ᵐ[P] fun ω ↦ affineFn c₀ (0 : Fin d → ℝ) (Xvec ω) :=
        Filter.Eventually.of_forall fun ω ↦ by simp [affineFn_apply]
      exact (memLp_const c₀).ae_eq hae
    have hle := hmin (affineFn c₀ 0) (affineFn_mem_linClass c₀ 0) hf0
    rw [hq_ru c₀Star cStar hfStar, hq_ru c₀ 0 hf0] at hle
    linarith
  · intro hmin
    refine ⟨affineFn_mem_linClass c₀Star cStar, hfStar, fun f hfMem hf ↦ ?_⟩
    obtain ⟨c₀, c, rfl⟩ := mem_linClass_iff.mp hfMem
    rw [hq_ru c₀Star cStar hfStar, hq_ru c₀ c hf]
    linarith [hmin c₀]

/-- **Example 4.1, Question A (Realizable Conditional Quantile Rule)** (`\label{ex:newsvendor}`,
`main.tex:971`):
Under `0 < γ < δ` and `Measurable Xvec`, if `(c₀*, c*)` minimizes (4.9) over `Lin(ℝ^d)` and an
affine conditional `(1 - γ / δ)`-quantile `q ∈ Lin(ℝ^d)` exists, then `c*ᵀ X + c₀*` lies in
`[q_{1 - γ/δ}^-(Y | X), q_{1 - γ/δ}^+(Y | X)]` almost surely. -/
theorem newsvendor_realizable_conditional_quantile_rule [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (hXvec : Measurable Xvec)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : γ < δ)
    (c₀Star : ℝ) (cStar : Fin d → ℝ)
    (hfStar : MemLp (fun ω ↦ affineFn c₀Star cStar (Xvec ω)) 1 P)
    (hmin : ∀ (c₀ : ℝ) (c : Fin d → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
      ∫ ω, ((1 - γ / δ) * posPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω) +
          (γ / δ) * negPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω)) ∂P ≤
        ∫ ω, ((1 - γ / δ) * posPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω) +
            (γ / δ) * negPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω)) ∂P)
    {q : (Fin d → ℝ) → ℝ} (hq_mem : q ∈ linClass d)
    (hq_lp : MemLp (fun ω ↦ q (Xvec ω)) 1 P)
    (hq_quant : ∀ᵐ x ∂(P.map Xvec),
      q x ∈ Set.Icc
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).quantile (1 - γ / δ))
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).upperQuantile (1 - γ / δ))) :
    ∀ᵐ ω ∂P,
      affineFn c₀Star cStar (Xvec ω) ∈ Set.Icc
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile (1 - γ / δ))
        ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).upperQuantile
          (1 - γ / δ)) := by
  obtain ⟨hαOpen, hqr_iff⟩ :=
    newsvendor_order_policy_iff_isQROptimal P Y Xvec hγ hδ cStar hfStar
  exact ae_mem_condDistrib_quantile_of_isQROptimal P Y Xvec hXvec hαOpen
    (measurable_affineFn c₀Star cStar) (hqr_iff.mp hmin) hq_mem
    (measurable_linClass hq_mem) hq_lp hq_quant

/-- **Example 4.1, Question B (Newsvendor Pricing from a Biased-Mean Target)**
(`\label{ex:newsvendor}`, `main.tex:976-1002`):
Given unit buying cost `γ > 0`, demand target `x ∈ ℝ`, and an affine policy `(c₀*, c*)` optimal
for BMR at target `x` whose residual `Z(c₀*, c*)` puts positive probability on both `{Z < 0}` and
`{0 < Z}`, there exists a minimax quantile level `α* ∈ (0, 1) ∩ [ℙ(Z < 0), ℙ(Z ≤ 0)]` such
that setting `δ = γ / (1 - α*)` yields `γ < δ`, `1 - γ / δ = α*`, and `(c₀*, c*)` minimizes the
expected newsvendor underage/overage loss `𝔼[(1 - γ/δ) Z₊ + (γ/δ) Z₋]` over all affine order
policies. -/
theorem newsvendor_pricing_equivalence [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    {γ x c₀Star : ℝ} (hγ : 0 < γ) (cStar : Fin d → ℝ)
    (hfStar : MemLp (fun ω ↦ affineFn c₀Star cStar (Xvec ω)) 1 P)
    (hbmr : isBMROptimal P Y Xvec (linClass d) x (affineFn c₀Star cStar))
    (hnegPos : 0 < P.real {ω | (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω < 0})
    (hposPos : 0 < P.real {ω | 0 < (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω}) :
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      αStar ∈ Set.Icc
          (P.real {ω | (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω < 0})
          (P.real {ω | (regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω ≤ 0}) ∧
        let δ := newsvendorPrice γ αStar
        γ < δ ∧ 1 - γ / δ = αStar ∧
          ∀ (c₀ : ℝ) (c : Fin d → ℝ) (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P),
            ∫ ω,
              ((1 - γ / δ) *
                  posPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω) +
                (γ / δ) *
                  negPart ((regResidual P Y Xvec (affineFn c₀Star cStar) hfStar) ω)) ∂P ≤
              ∫ ω,
                ((1 - γ / δ) * posPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω) +
                  (γ / δ) * negPart ((regResidual P Y Xvec (affineFn c₀ c) hf) ω)) ∂P := by
  obtain ⟨αStar, hαOpen, hloc, hqr_all⟩ :=
    bmr_subset_qr_interior P Y Xvec (linClass d) (convex_linClass d)
      (linClass_closed_add_const d) x hfStar hbmr hnegPos hposPos
  have hqr := (hqr_all (affineFn c₀Star cStar) hbmr).1
  refine ⟨αStar, hαOpen, hloc, ?_⟩
  intro δ
  have h1α_pos : 0 < 1 - αStar := sub_pos.mpr hαOpen.2
  have hγ_lt_δ : γ < δ := by
    dsimp only [δ]
    rw [newsvendorPrice_apply, lt_div_iff₀ h1α_pos]
    nlinarith [hαOpen.1]
  have hα_eq : 1 - γ / δ = αStar := by
    dsimp only [δ]
    rw [newsvendorPrice_apply]
    field_simp [h1α_pos.ne', hγ.ne']
    ring
  have hqr_δ : isQROptimal P Y Xvec (linClass d) (1 - γ / δ) (affineFn c₀Star cStar) := by
    rwa [hα_eq]
  exact ⟨hγ_lt_δ, hα_eq,
    ((newsvendor_order_policy_iff_isQROptimal P Y Xvec hγ hγ_lt_δ cStar hfStar).2).mpr hqr_δ⟩

end Newsvendor

/-! ### Corollary 4.2: Unbiased `L¹` Regression and Conditional Quantiles -/

section UnbiasedL1

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

lemma bmqError_zero_eq_half_norm_add_half_abs_mean (Z : Lp ℝ 1 P) :
    bmqError P 0 Z = ‖Z‖ / 2 + |l1Mean P Z| / 2 := by
  rw [bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero,
    max_eq_half_add_half_abs, l1Norm_eq_posPart_add_negPart, l1Mean_eq_posPart_sub_negPart,
    abs_sub_comm, add_comm (l1NegPartMean P Z) (l1PosPartMean P Z)]

lemma bmqError_zero_eq_half_norm_of_l1Mean_eq_zero {Z : Lp ℝ 1 P} (hmean : l1Mean P Z = 0) :
    bmqError P 0 Z = ‖Z‖ / 2 := by
  rw [bmqError_zero_eq_half_norm_add_half_abs_mean, hmean, abs_zero, zero_div, add_zero]

private lemma bmqError_zero_sub_mean_lt_of_pos [IsProbabilityMeasure P] {Z : Lp ℝ 1 P}
    (hpos : 0 < l1Mean P Z) :
    bmqError P 0 (Z - l1Const P (l1Mean P Z)) < bmqError P 0 Z := by
  let c := l1Mean P Z
  let Z' := Z - l1Const P c
  have hmean' : l1Mean P Z' = 0 := by
    dsimp only [Z']
    rw [l1Mean_sub, l1Mean_l1Const]
    dsimp only [c]
    ring
  have herr' : bmqError P 0 Z' = l1NegPartMean P Z' := by
    have hbal := l1Mean_eq_posPart_sub_negPart P Z'
    rw [bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero,
      show l1PosPartMean P Z' = l1NegPartMean P Z' by linarith, max_self]
  have herrZ : l1NegPartMean P Z + c ≤ bmqError P 0 Z := by
    have hbal := l1Mean_eq_posPart_sub_negPart P Z
    rw [bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero]
    exact (by dsimp only [c]; linarith : l1NegPartMean P Z + c ≤ l1PosPartMean P Z).trans
      (le_max_right _ _)
  let g : Ω → ℝ := fun ω ↦ c + negPart (Z ω) - negPart (Z' ω)
  have hg_int : Integrable g P :=
    ((integrable_const c).add (integrable_negPart_coeFn P Z)).sub
      (integrable_negPart_coeFn P Z')
  have hZ'_ae : ∀ᵐ ω ∂P, Z' ω = Z ω - c := by
    filter_upwards [Lp.coeFn_sub Z (l1Const P c), Lp.coeFn_const 1 P c] with ω hsub hconst
    dsimp only [Z']
    simp only [l1Const_apply, Function.const_apply] at hsub hconst ⊢
    rw [hsub, Pi.sub_apply, hconst]
  have hg_nonneg : 0 ≤ᵐ[P] g := by
    filter_upwards [hZ'_ae] with ω hZ'ω
    dsimp only [g]; rw [Pi.zero_apply, hZ'ω, negPart_apply, negPart_apply]
    rcases le_total (Z ω) 0 with hle | hgt
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]
      rcases le_total (Z ω) c with hlec | hgtc <;>
        [rw [max_eq_right (by linarith)]; rw [max_eq_left (by linarith)]] <;> linarith
  have hg_pos : 0 < ∫ ω, g ω ∂P := by
    by_contra hle
    have hae0 : g =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg_of_ae hg_nonneg))
    have hZ_nonpos : (Z : Ω → ℝ) ≤ᵐ[P] 0 := by
      filter_upwards [hae0, hZ'_ae] with ω hg0 hZ'ω
      rw [Pi.zero_apply] at hg0 ⊢
      by_contra hZpos; push Not at hZpos
      have hg_gt : 0 < g ω := by
        dsimp only [g]; rw [hZ'ω, negPart_apply, negPart_apply, max_eq_left (by linarith)]
        rcases le_total (Z ω) c with hlec | hgtc <;>
          [rw [max_eq_right (by linarith)]; rw [max_eq_left (by linarith)]] <;> linarith
      linarith
    have hmean_nonpos : l1Mean P Z ≤ 0 := by
      rw [l1Mean_apply]; exact integral_nonpos_of_ae hZ_nonpos
    linarith
  have hint_g : ∫ ω, g ω ∂P = c + l1NegPartMean P Z - l1NegPartMean P Z' := by
    dsimp only [g]
    rw [integral_sub (f := fun ω ↦ c + negPart (Z ω)) (g := fun ω ↦ negPart (Z' ω))
        ((integrable_const c).add (integrable_negPart_coeFn P Z)) (integrable_negPart_coeFn P Z'),
      integral_add (f := fun _ : Ω ↦ c) (g := fun ω ↦ negPart (Z ω))
        (integrable_const c) (integrable_negPart_coeFn P Z),
      integral_const, probReal_univ, one_smul, l1NegPartMean_apply, l1NegPartMean_apply]
  linarith

private lemma bmqError_zero_sub_mean_lt_of_ne_zero [IsProbabilityMeasure P] {Z : Lp ℝ 1 P}
    (hne : l1Mean P Z ≠ 0) :
    bmqError P 0 (Z - l1Const P (l1Mean P Z)) < bmqError P 0 Z := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < l1Mean P (-Z) := by rw [l1Mean_neg]; linarith
    have hlt := bmqError_zero_sub_mean_lt_of_pos P hpos'
    have herr_neg : ∀ W : Lp ℝ 1 P, bmqError P 0 (-W) = bmqError P 0 W := fun W ↦ by
      rw [bmqError_apply, bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero,
        sub_zero, sub_zero, l1NegPartMean_neg, l1PosPartMean_neg, max_comm]
    rw [l1Mean_neg, ← neg_sub_l1Const, herr_neg, herr_neg] at hlt
    exact hlt
  · exact bmqError_zero_sub_mean_lt_of_pos P hpos

/-- **Corollary 4.2 (Unbiased `L¹` Regression Equivalence)** (`\label{cor: unbiased l1}`,
`main.tex:1007-1019`):
For `x = 0` and any function class `𝒞` closed under adding constants, `f* ∈ 𝒞` minimizes the
SE error `bmqError P 0 (regResidual P Y Xvec f hf)` over `f ∈ 𝒞` if and only if `f*` is an
unbiased `L¹` minimizer: `𝔼[Z_{f*}] = 0` and `‖Z_{f*}‖₁ ≤ ‖Z_f‖₁` for every `f ∈ 𝒞` with
`𝔼[Z_f] = 0`. -/
theorem bmr_zero_iff_unbiased_l1 [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconst : ∀ f ∈ 𝒞, ∀ c : ℝ, (fun u ↦ f u + c) ∈ 𝒞)
    (fStar : (Fin d → ℝ) → ℝ) :
    isBMROptimal P Y Xvec 𝒞 0 fStar ↔
      (fStar ∈ 𝒞 ∧ ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
        l1Mean P (regResidual P Y Xvec fStar hfStar) = 0 ∧
        ∀ f ∈ 𝒞, ∀ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
          l1Mean P (regResidual P Y Xvec f hf) = 0 →
            ‖regResidual P Y Xvec fStar hfStar‖ ≤ ‖regResidual P Y Xvec f hf‖) := by
  rw [isBMROptimal_iff]
  constructor
  · rintro ⟨hfStarMem, hfStar, hmin⟩
    have hmeanStar : l1Mean P (regResidual P Y Xvec fStar hfStar) = 0 := by
      by_contra hne
      let c := l1Mean P (regResidual P Y Xvec fStar hfStar)
      have hfcMem : (fun u ↦ fStar u + c) ∈ 𝒞 := hconst fStar hfStarMem c
      have hfc : MemLp (fun ω ↦ fStar (Xvec ω) + c) 1 P := hfStar.add (memLp_const c)
      have hres_fc := regResidual_add_const P Y Xvec fStar hfStar c hfc
      have hlt := bmqError_zero_sub_mean_lt_of_ne_zero P hne
      rw [← hres_fc] at hlt
      exact not_lt_of_ge (hmin _ hfcMem hfc) hlt
    refine ⟨hfStarMem, hfStar, hmeanStar, fun f hfMem hf hmean_f ↦ ?_⟩
    have hle := hmin f hfMem hf
    rw [bmqError_zero_eq_half_norm_of_l1Mean_eq_zero P hmeanStar,
      bmqError_zero_eq_half_norm_of_l1Mean_eq_zero P hmean_f] at hle
    linarith
  · rintro ⟨hfStarMem, hfStar, hmeanStar, hmin⟩
    refine ⟨hfStarMem, hfStar, fun f hfMem hf ↦ ?_⟩
    set c := l1Mean P (regResidual P Y Xvec f hf)
    have hfcMem : (fun u ↦ f u + c) ∈ 𝒞 := hconst f hfMem c
    have hfc : MemLp (fun ω ↦ f (Xvec ω) + c) 1 P := hf.add (memLp_const c)
    have hres_fc := regResidual_add_const P Y Xvec f hf c hfc
    have hmean_fc : l1Mean P (regResidual P Y Xvec (fun u ↦ f u + c) hfc) = 0 := by
      rw [hres_fc, l1Mean_sub, l1Mean_l1Const]; ring
    have herr_fc_le : bmqError P 0 (regResidual P Y Xvec (fun u ↦ f u + c) hfc) ≤
        bmqError P 0 (regResidual P Y Xvec f hf) := by
      by_cases hc : c = 0
      · rw [hres_fc, hc, sub_l1Const_zero]
      · rw [hres_fc]; exact (bmqError_zero_sub_mean_lt_of_ne_zero P hc).le
    calc bmqError P 0 (regResidual P Y Xvec fStar hfStar)
        = ‖regResidual P Y Xvec fStar hfStar‖ / 2 :=
          bmqError_zero_eq_half_norm_of_l1Mean_eq_zero P hmeanStar
      _ ≤ ‖regResidual P Y Xvec (fun u ↦ f u + c) hfc‖ / 2 := by
          linarith [hmin _ hfcMem hfc hmean_fc]
      _ = bmqError P 0 (regResidual P Y Xvec (fun u ↦ f u + c) hfc) :=
          (bmqError_zero_eq_half_norm_of_l1Mean_eq_zero P hmean_fc).symm
      _ ≤ bmqError P 0 (regResidual P Y Xvec f hf) := herr_fc_le

/-- **Corollary 4.2 (Existence of `α ∈ (0, 1)` with `0 = 𝔼[Z_{f*}] ∈ VaR_α(Z_{f*})`)**
(`\label{cor: unbiased l1}`, `main.tex:1014-1018`):
Whenever `𝒞` is convex and closed under adding constants and `f* ∈ 𝒞` solves SE regression
(`x = 0`), there exists `α ∈ (0, 1)` such that `f*` solves QR at level `α`, `𝔼[Z_{f*}] = 0`, and
`0 ∈ varInterval P α Z_{f*}`. -/
theorem bmr_zero_qr_var_of_isBMROptimal [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ))
    (hconv : Convex ℝ 𝒞)
    (hconst : ∀ f ∈ 𝒞, ∀ c : ℝ, (fun u ↦ f u + c) ∈ 𝒞)
    {fStar : (Fin d → ℝ) → ℝ} (hopt : isBMROptimal P Y Xvec 𝒞 0 fStar) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      isQROptimal P Y Xvec 𝒞 α fStar ∧
      ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
        l1Mean P (regResidual P Y Xvec fStar hfStar) = 0 ∧
        (0 : ℝ) ∈ varInterval P α (regResidual P Y Xvec fStar hfStar) := by
  obtain ⟨hfStarMem, hfStar, hmeanStar, _⟩ :=
    (bmr_zero_iff_unbiased_l1 P Y Xvec 𝒞 hconst fStar).mp hopt
  let Z := regResidual P Y Xvec fStar hfStar
  by_cases hZ0 : (Z : Ω → ℝ) =ᵐ[P] 0
  · have hZ_eq0 : Z = 0 := Lp.ext_iff.mpr (hZ0.trans (Lp.coeFn_zero ℝ 1 P).symm)
    have hlt0 : P.real {ω | Z ω < 0} = 0 := by
      have hnull : P {ω | Z ω < 0} = 0 :=
        measure_mono_null (fun ω (hω : Z ω < 0) ↦ fun h0 ↦
          ne_of_lt hω (h0.trans (by rfl))) hZ0
      simp [Measure.real, hnull]
    have hle1 : P.real {ω | Z ω ≤ 0} = 1 := by
      have hcompl : {ω | Z ω ≤ 0}ᶜ = {ω | 0 < Z ω} := by ext ω; simp [not_le]
      have hnull : P ({ω | Z ω ≤ 0}ᶜ) = 0 := by
        rw [hcompl]
        exact measure_mono_null (fun ω (hω : 0 < Z ω) ↦ fun h0 ↦
          ne_of_gt hω (h0.trans (by rfl))) hZ0
      have hcreal : P.real ({ω | Z ω ≤ 0}ᶜ) = 0 := by simp [Measure.real, hnull]
      rw [measureReal_compl (measurableSet_le (L1.measurable_coeFn Z) measurable_const),
        probReal_univ] at hcreal
      linarith
    have hhalf_open : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hqr_half : isQROptimal P Y Xvec 𝒞 (1 / 2) fStar := by
      refine (isQROptimal_iff P Y Xvec 𝒞 (1 / 2) fStar).mpr ⟨hfStarMem, hfStar, fun f _ hf ↦ ?_⟩
      change quantileError P (1 / 2) Z ≤ quantileError P (1 / 2) (regResidual P Y Xvec f hf)
      have hq0 : quantileError P (1 / 2) Z = 0 := by
        rw [hZ_eq0, quantileError_apply, l1PosPartMean_zero, l1NegPartMean_zero, mul_zero,
          add_zero]
      have hq_nn : 0 ≤ quantileError P (1 / 2) (regResidual P Y Xvec f hf) := by
        rw [quantileError_apply]
        have hp := l1PosPartMean_nonneg P (regResidual P Y Xvec f hf)
        have hn := l1NegPartMean_nonneg P (regResidual P Y Xvec f hf)
        nlinarith
      linarith
    refine ⟨1 / 2, hhalf_open, hqr_half, hfStar, hmeanStar, ?_⟩
    exact (mem_varInterval_iff_mem_Icc_real P hhalf_open Z 0).mpr
      ⟨by rw [hlt0]; norm_num, by rw [hle1]; norm_num⟩
  · have hnegPos : 0 < P.real {ω | Z ω < 0} := by
      refine lt_of_le_of_ne measureReal_nonneg (Ne.symm fun h0 ↦ hZ0 ?_)
      have hnull : P {ω | Z ω < 0} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top P _)).mp h0
      have hnonneg : (0 : Ω → ℝ) ≤ᵐ[P] Z := by
        change ∀ᵐ ω ∂P, 0 ≤ Z ω
        rw [ae_iff]
        convert hnull using 2; ext ω; simp
      have hint0 : ∫ ω, Z ω ∂P = 0 := by rwa [← l1Mean_apply]
      exact (integral_eq_zero_iff_of_nonneg_ae hnonneg (L1.integrable_coeFn Z)).mp hint0
    have hposPos : 0 < P.real {ω | 0 < Z ω} := by
      refine lt_of_le_of_ne measureReal_nonneg (Ne.symm fun h0 ↦ hZ0 ?_)
      have hnull : P {ω | 0 < Z ω} = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top P _)).mp h0
      have hnonneg : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ -Z ω := by
        have hae : ∀ᵐ ω ∂P, Z ω ≤ 0 := by
          rw [ae_iff]; convert hnull using 2; ext ω; simp
        exact hae.mono fun _ h ↦ neg_nonneg.mpr h
      have hint0 : ∫ ω, (-Z ω) ∂P = 0 := by
        rw [integral_neg, ← l1Mean_apply, hmeanStar, neg_zero]
      have hneg0 : (fun ω ↦ -Z ω) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg (L1.integrable_coeFn Z).neg).mp hint0
      exact hneg0.mono fun ω h ↦ by rw [Pi.zero_apply] at h ⊢; linarith
    obtain ⟨α, hαOpen, _, hall⟩ :=
      bmr_subset_qr_interior P Y Xvec 𝒞 hconv hconst 0 hfStar hopt hnegPos hposPos
    obtain ⟨hqr, hloc_all⟩ := hall fStar hopt
    exact ⟨α, hαOpen, hqr, hfStar, hmeanStar, (hloc_all hfStar).2⟩

/-- **Corollary 4.2 (Conditional quantile recovery & unbiasedness, eq. 4.10)**
(`\label{cor: unbiased l1}`, `main.tex:1014-1018`):
When `𝒞` is convex, measurable, and closed under adding constants, `f* ∈ 𝒞` solves SE regression
(`x = 0`) over `𝒞`, and the conditional `α`-quantile of `Y` given `Xvec` is realizable in `𝒞` for
each `α ∈ (0, 1)`, there exists `α ∈ (0, 1)` such that:
1. `f*` solves QR at level `α`, `𝔼[Z_{f*}] = 0`, and `0 ∈ VaR_α(Z_{f*})`;
2. `f*(Xvec)` lies in the conditional `α`-quantile interval `[q_α^-(Y | Xvec), q_α^+(Y | Xvec)]`
   almost surely;
3. whenever the conditional `α`-quantile interval is a singleton `P.map Xvec`-a.e.,
   `f*(Xvec)` matches `(condDistrib Y Xvec P (Xvec ·)).quantile α` a.s. and
   `𝔼[(condDistrib Y Xvec P (Xvec ·)).quantile α] = 𝔼[Y]`;
4. whenever `(P.map Z_{f*}) {0} = 0` and `cdf (P.map Z_{f*})` is strictly increasing on its
   `(0, 1)`-locus, `varInterval P α Z_{f*} = {0}`. -/
theorem bmr_zero_conditional_quantile_unbiased [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) (hXvec : Measurable Xvec)
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) (h𝒞_meas : ∀ f ∈ 𝒞, Measurable f)
    (hconv : Convex ℝ 𝒞) (hconst : ∀ f ∈ 𝒞, ∀ c : ℝ, (fun u ↦ f u + c) ∈ 𝒞)
    (fStar : (Fin d → ℝ) → ℝ) (hopt : isBMROptimal P Y Xvec 𝒞 0 fStar)
    (hreal : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ q ∈ 𝒞, MemLp (fun ω ↦ q (Xvec ω)) 1 P ∧
      ∀ᵐ x ∂(P.map Xvec),
        q x ∈ Set.Icc
          ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).quantile α)
          ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).upperQuantile α)) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P,
      isQROptimal P Y Xvec 𝒞 α fStar ∧
      l1Mean P (regResidual P Y Xvec fStar hfStar) = 0 ∧
      (0 : ℝ) ∈ varInterval P α (regResidual P Y Xvec fStar hfStar) ∧
      (∀ᵐ ω ∂P,
        fStar (Xvec ω) ∈ Set.Icc
          ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile α)
          ((ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).upperQuantile α)) ∧
      ((∀ᵐ x ∂(P.map Xvec),
          (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).quantile α =
            (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P x).upperQuantile α) →
        ((fun ω ↦ fStar (Xvec ω)) =ᵐ[P]
          fun ω ↦ (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile α) ∧
        ∫ ω, (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile α ∂P =
          l1Mean P Y) ∧
      ((P.map (regResidual P Y Xvec fStar hfStar)) {0} = 0 →
        StrictMonoOn (cdf (P.map (regResidual P Y Xvec fStar hfStar)))
          (cdf (P.map (regResidual P Y Xvec fStar hfStar)) ⁻¹' Set.Ioo 0 1) →
        varInterval P α (regResidual P Y Xvec fStar hfStar) = {0}) := by
  obtain ⟨α, hαOpen, hqr, hfStar, hmeanStar, hvar⟩ :=
    bmr_zero_qr_var_of_isBMROptimal P Y Xvec 𝒞 hconv hconst hopt
  obtain ⟨q, hq_mem, hq_lp, hq_quant⟩ := hreal α hαOpen
  have hfStar_mem : fStar ∈ 𝒞 := ((isBMROptimal_iff P Y Xvec 𝒞 0 fStar).mp hopt).1
  have hfStar_ae_quant :=
    ae_mem_condDistrib_quantile_of_isQROptimal P Y Xvec hXvec hαOpen (h𝒞_meas fStar hfStar_mem)
      hqr hq_mem (h𝒞_meas q hq_mem) hq_lp hq_quant
  refine ⟨α, hαOpen, hfStar, hqr, hmeanStar, hvar, hfStar_ae_quant, fun huniq ↦ ?_,
    fun hnoAtom hmono ↦ ?_⟩
  · have huniq_P : ∀ᵐ ω ∂P,
        (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile α =
          (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).upperQuantile α :=
      ae_of_ae_map hXvec.aemeasurable huniq
    have hquant : (fun ω ↦ fStar (Xvec ω)) =ᵐ[P]
        fun ω ↦ (ProbabilityTheory.condDistrib (fun a ↦ Y a) Xvec P (Xvec ω)).quantile α := by
      filter_upwards [hfStar_ae_quant, huniq_P] with ω hmem hu
      rw [← hu, Set.Icc_self, Set.mem_singleton_iff] at hmem
      exact hmem
    have hf_int : Integrable (fun ω ↦ fStar (Xvec ω)) P := memLp_one_iff_integrable.mp hfStar
    have hmean_eq : ∫ ω, fStar (Xvec ω) ∂P = l1Mean P Y := by
      have hsub : ∫ ω, (Y ω - fStar (Xvec ω)) ∂P = 0 := by
        have hae := regResidual_coeFn P Y Xvec fStar hfStar
        rw [l1Mean_apply, integral_congr_ae hae] at hmeanStar
        exact hmeanStar
      rw [integral_sub (L1.integrable_coeFn Y) hf_int] at hsub
      rw [l1Mean_apply]
      linarith
    exact ⟨hquant, by rw [integral_congr_ae hquant.symm, hmean_eq]⟩
  · let Z := regResidual P Y Xvec fStar hfStar
    have hprob_map : IsProbabilityMeasure (P.map Z) := inferInstance
    have hIcc := (mem_varInterval_iff_mem_Icc_real P hαOpen Z 0).mp hvar
    have hpre0 : P.real {ω | Z ω = 0} = 0 := by
      have h0 : P ((Z : Ω → ℝ) ⁻¹' {0}) = 0 := by
        rw [← Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn Z)
          (measurableSet_singleton 0)]
        exact hnoAtom
      simp only [Measure.real]
      change (P ((Z : Ω → ℝ) ⁻¹' {0})).toReal = 0
      rw [h0, ENNReal.toReal_zero]
    have hlt_eq_le : P.real {ω | Z ω < 0} = P.real {ω | Z ω ≤ 0} := by
      have hsplit : {ω | Z ω ≤ 0} = {ω | Z ω < 0} ∪ {ω | Z ω = 0} := by
        ext ω; simp [le_iff_lt_or_eq]
      have hdisj : Disjoint {ω | Z ω < 0} {ω | Z ω = 0} :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ ne_of_lt h1 h2
      have hmeas0 : MeasurableSet {ω | Z ω = 0} :=
        (measurableSet_singleton (0 : ℝ)).preimage (L1.measurable_coeFn Z)
      rw [hsplit, measureReal_union hdisj hmeas0, hpre0, add_zero]
    have hcdf0 : cdf (P.map Z) 0 = α := by
      rw [Measure.cdf_map P Z (L1.aemeasurable_coeFn Z) 0]
      exact le_antisymm (hlt_eq_le ▸ hIcc.1) hIcc.2
    have hlo : varLower P α Z = 0 := by
      rw [varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply]
      exact (P.map Z).quantile_eq_of_cdf_eq hmono hcdf0 hαOpen
    have hhi : varUpper P α Z = 0 := by
      rw [varUpper_apply]
      exact (P.map Z).upperQuantile_eq_of_cdf_eq hmono hcdf0 hαOpen
    rw [varInterval_def, hlo, hhi, Set.Icc_self]

end UnbiasedL1

end Papers.arxiv_2603_26901

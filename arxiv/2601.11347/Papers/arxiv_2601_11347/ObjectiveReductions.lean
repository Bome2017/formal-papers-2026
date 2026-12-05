module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.LogLikelihoodFunctions
public import Papers.arxiv_2601_11347.OptimalityCriteria

/-!
# Reduction of GROW and REGROW Objectives to Convex Envelopes (arXiv:2601.11347)

Formalizes the reduction of `gro (pointMeanHyp a b μ₀) Q`,
`ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q`, and worst-case infima over
`pointMeanHyp a b μ` to the extended convex envelopes of `coinBetLog` and `coinBetLogRatio`, from
Section 3 (`\label{Sec:Results}`) and Appendix D of Sebastian Arnold and Eugenio Clerico,
*"Optimal e-values for testing the mean of a bounded random variable against a composite
alternative"* (`arXiv:2601.11347` v2).

## Main declarations

- `gro_pointMeanHyp_eq_sSup`, `ePower_coinBetEVar_sub_gro_pointMeanHyp`,
  `sInf_pointMeanHyp_ePower_coinBetEVar`, `sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 3 (`\label{Sec:Results}`) and Appendix D (`\label{eq:proof_REGROW_1}`)**:
  `gro_pointMeanHyp_eq_sSup`, `ePower_coinBetEVar_sub_gro_pointMeanHyp`,
  `sInf_pointMeanHyp_ePower_coinBetEVar`, `sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section ObjectiveReductions

private lemma ofReal_eq_ofReal_max (x : ℝ) :
    ENNReal.ofReal x = ENNReal.ofReal (max x 0) := by
  rcases le_total x 0 with h | h <;> simp [h]

/-- For measurable `f, g : Ω → EReal` with `eExpectation Q f = (t : EReal)` finite,
`eExpectation Q f - eExpectation Q g ≤ eExpectation Q (fun x ↦ f x - g x)`. -/
private lemma eExpectation_sub_le_eExpectation_fun_sub {Ω : Type*} [MeasurableSpace Ω]
    (Q : ProbabilityMeasure Ω) {f g : Ω → EReal} (hf : Measurable f) (hg : Measurable g)
    {t : ℝ} (hft : eExpectation Q f = (t : EReal))
    (hp2 : ∫⁻ x, (g x).toENNReal ∂(Q : Measure Ω) ≠ ⊤) :
    (t : EReal) - eExpectation Q g ≤ eExpectation Q (fun x ↦ f x - g x) := by
  set pos1 := ∫⁻ x, (f x).toENNReal ∂(Q : Measure Ω)
  set neg1 := ∫⁻ x, (-f x).toENNReal ∂(Q : Measure Ω)
  set pos2 := ∫⁻ x, (g x).toENNReal ∂(Q : Measure Ω)
  set neg2 := ∫⁻ x, (-g x).toENNReal ∂(Q : Measure Ω)
  set pos12 := ∫⁻ x, (f x - g x).toENNReal ∂(Q : Measure Ω)
  set neg12 := ∫⁻ x, (-(f x - g x)).toENNReal ∂(Q : Measure Ω)
  have hn1 : neg1 ≠ ⊤ := by
    dsimp only [eExpectation_def] at hft; split_ifs at hft with h
    · simp at hft
    · exact h
  have hp1 : pos1 ≠ ⊤ := by
    dsimp only [eExpectation_def] at hft
    rw [ite_eq_right hn1] at hft
    intro hpt
    change (pos1 : EReal) - (neg1 : EReal) = (t : EReal) at hft
    rw [hpt, EReal.coe_ennreal_top, EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hn1)] at hft
    simp at hft
  have hae_f_top : ∀ᵐ x ∂(Q : Measure Ω), f x ≠ ⊤ := by
    have hlt := ae_lt_top (measurable_ereal_toENNReal.comp hf) hp1
    refine hlt.mono fun x hx htop ↦ ?_
    dsimp only [Function.comp_apply] at hx
    rw [htop] at hx; exact lt_irrefl _ hx
  have hae_g_top : ∀ᵐ x ∂(Q : Measure Ω), g x ≠ ⊤ := by
    have hlt := ae_lt_top (measurable_ereal_toENNReal.comp hg) hp2
    refine hlt.mono fun x hx htop ↦ ?_
    dsimp only [Function.comp_apply] at hx
    rw [htop] at hx; exact lt_irrefl _ hx
  have hn12 : neg12 ≠ ⊤ := by
    have hle_n12 : neg12 ≤ neg1 + pos2 := by
      rw [← lintegral_add_left (f := fun x ↦ (-f x).toENNReal)
        (measurable_ereal_toENNReal.comp hf.neg)]
      refine lintegral_mono_ae (hae_f_top.mono fun x hfx ↦ ?_)
      cases hfx' : f x using EReal.rec with
      | top => exact absurd hfx' hfx
      | bot => simp
      | coe a₁ =>
        cases g x using EReal.rec with
        | bot | top => simp
        | coe a₂ =>
          simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    exact (hle_n12.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hn1, Ne.lt_top hp2⟩)).ne
  by_cases hn2 : neg2 = ⊤
  · rw [eExpectation_def, ite_eq_left hn2, sub_eq_add_neg, EReal.neg_bot,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    have hp12 : pos12 = ⊤ := by
      have hle_n2 : neg2 ≤ pos12 + neg1 := by
        rw [← lintegral_add_left (f := fun x ↦ (f x - g x).toENNReal)
          (measurable_ereal_toENNReal.comp (hf.sub hg))]
        refine lintegral_mono_ae (hae_f_top.mono fun x hfx ↦ ?_)
        cases hfx' : f x using EReal.rec with
        | top => exact absurd hfx' hfx
        | bot => simp
        | coe a₁ =>
          cases g x using EReal.rec with
          | bot | top => simp
          | coe a₂ =>
            simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
            exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
      by_contra hp12_ne
      rw [hn2] at hle_n2
      exact not_lt_of_ge hle_n2 (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hp12_ne, Ne.lt_top hn1⟩)
    rw [eExpectation_def, ite_eq_right hn12]
    dsimp only [pos12] at hp12
    rw [hp12, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hn12)]
  · have hp12 : pos12 ≠ ⊤ := by
      have hle_p12 : pos12 ≤ pos1 + neg2 := by
        rw [← lintegral_add_left (f := fun x ↦ (f x).toENNReal)
          (measurable_ereal_toENNReal.comp hf)]
        refine lintegral_mono_ae (hae_g_top.mono fun x hgx ↦ ?_)
        cases f x using EReal.rec with
        | bot | top => simp
        | coe a₁ =>
          cases hgx' : g x using EReal.rec with
          | top => exact absurd hgx' hgx
          | bot => simp
          | coe a₂ =>
            simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
            exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
      exact (hle_p12.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hp1, Ne.lt_top hn2⟩)).ne
    have hsum_id : pos12 + neg1 + pos2 = neg12 + pos1 + neg2 := by
      rw [← lintegral_add_left (f := fun x ↦ (f x - g x).toENNReal)
          (measurable_ereal_toENNReal.comp (hf.sub hg)),
        ← lintegral_add_left (f := fun x ↦ (f x - g x).toENNReal + (-f x).toENNReal)
          ((measurable_ereal_toENNReal.comp (hf.sub hg)).add
            (measurable_ereal_toENNReal.comp hf.neg)),
        ← lintegral_add_left (f := fun x ↦ (-(f x - g x)).toENNReal)
          (measurable_ereal_toENNReal.comp (hf.sub hg).neg),
        ← lintegral_add_left (f := fun x ↦ (-(f x - g x)).toENNReal + (f x).toENNReal)
          ((measurable_ereal_toENNReal.comp (hf.sub hg).neg).add
            (measurable_ereal_toENNReal.comp hf))]
      refine lintegral_congr_ae ((hae_f_top.and hae_g_top).mono fun x ⟨hfx, hgx⟩ ↦ ?_)
      dsimp only [Function.comp_apply]
      cases hfx' : f x using EReal.rec with
      | top => exact absurd hfx' hfx
      | bot => simp
      | coe a₁ =>
        cases hgx' : g x using EReal.rec with
        | top => exact absurd hgx' hgx
        | bot => simp
        | coe a₂ =>
          simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
          rw [ofReal_eq_ofReal_max (a₁ - a₂), ofReal_eq_ofReal_max (-a₁),
            ofReal_eq_ofReal_max a₂, ofReal_eq_ofReal_max (-(a₁ - a₂)),
            ofReal_eq_ofReal_max a₁, ofReal_eq_ofReal_max (-a₂),
            ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
            ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _))
              (le_max_right _ _),
            ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
            ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _))
              (le_max_right _ _)]
          congr 1; simp only [max_def]; split_ifs <;> linarith
    dsimp only [eExpectation_def]
    rw [ite_eq_right hn12, ite_eq_right hn2]
    dsimp only [eExpectation_def] at hft
    rw [ite_eq_right hn1] at hft
    rw [← hft]
    have hr := congrArg ENNReal.toReal hsum_id
    simp only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hp12, hn1⟩) hp2,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hn12, hp1⟩) hn2,
      ENNReal.toReal_add hp12 hn1, ENNReal.toReal_add hn12 hp1] at hr
    rw [← EReal.coe_ennreal_toReal hp12, ← EReal.coe_ennreal_toReal hn12,
      ← EReal.coe_ennreal_toReal hp1, ← EReal.coe_ennreal_toReal hn1,
      ← EReal.coe_ennreal_toReal hp2, ← EReal.coe_ennreal_toReal hn2]
    norm_cast; linarith

/-- For `μ₀ ∈ (a, b)` and any `Q : ProbabilityMeasure (Set.Icc a b)`, `gro (pointMeanHyp a b μ₀) Q`
equals the supremum of `eExpectation Q (coinBetLog μ₀ β)` over `β ∈ betInterval a b μ₀`. -/
theorem gro_pointMeanHyp_eq_sSup {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (Q : ProbabilityMeasure (Set.Icc a b)) :
    gro (pointMeanHyp a b μ₀) Q =
      sSup { r : EReal | ∃ β ∈ betInterval a b μ₀, r = eExpectation Q (coinBetLog μ₀ β) } := by
  let 𝒞 : Set (Set.Icc a b → ℝ) := { E | ∃ β ∈ betInterval a b μ₀, E = coinBetEVar μ₀ β }
  rw [gro_eq_sSup_of_domination (𝒞 := 𝒞) Q
    (fun _ ⟨β, hβ, hE⟩ ↦ hE ▸ coinBetEVar_isEVariableFor_pointMean hμ₀ hβ)
    (fun E hE ↦ let ⟨β, hβ, hle⟩ := prop_coin_betting_optimal_class hμ₀ hE
      ⟨coinBetEVar μ₀ β, ⟨β, hβ, rfl⟩, hle⟩)]
  congr 1; ext r; simp only [Set.mem_ofPred_eq, 𝒞]
  exact ⟨fun ⟨_, ⟨β, hβ, rfl⟩, hr⟩ ↦ ⟨β, hβ, hr⟩,
    fun ⟨β, hβ, hr⟩ ↦ ⟨coinBetEVar μ₀ β, ⟨β, hβ, rfl⟩, hr⟩⟩

/-- Pointwise-in-`Q` identity for the REGROW objective on `pointMeanHyp a b μ₀`: for `μ₀ ∈ (a, b)`,
`α ∈ betInterval a b μ₀`, and `Q : ProbabilityMeasure (Set.Icc a b)`,
`ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q =
  sInf { s | ∃ β ∈ betInterval a b μ₀, s = eExpectation Q (coinBetLogRatio μ₀ α β) }`. -/
theorem ePower_coinBetEVar_sub_gro_pointMeanHyp {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (Q : ProbabilityMeasure (Set.Icc a b)) :
    ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q =
      sInf { s : EReal | ∃ β ∈ betInterval a b μ₀, s
        = eExpectation Q (coinBetLogRatio μ₀ α β) } := by
  have hab : a < b := hμ₀.1.trans hμ₀.2
  have hgro_top : gro (pointMeanHyp a b μ₀) Q ≠ ⊤ :=
    gro_ne_top_of_bdd (C := Real.log (max (1 + alphaMax a μ₀ * (b - μ₀))
      (1 + alphaMin b μ₀ * (a - μ₀)))) fun E hE ↦ by
      have hpos : 0 < max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀)) := by
        have h1 : 0 < alphaMax a μ₀ * (b - μ₀) := mul_pos (alphaMax_pos hμ₀.1) (sub_pos.mpr hμ₀.2)
        exact lt_max_of_lt_left (by linarith)
      rw [← erealLog_of_pos hpos]
      exact (ePower_mono Q (isEVariableFor_pointMean_le hμ₀ hE)).trans_eq (eExpectation_const Q _)
  have hgro_bot : gro (pointMeanHyp a b μ₀) Q ≠ ⊥ := gro_ne_bot _ Q
  have hpow_top : ePower Q (coinBetEVar μ₀ α) ≠ ⊤ :=
    (ePower_lt_top_of_bddAbove Q ⟨_, fun _ ⟨x, hx⟩ ↦
      hx ▸ coinBetEVar_le_of_mem_betInterval hμ₀ hα x⟩).ne
  have hrel_ioo : ∀ β ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀),
      eExpectation Q (coinBetLogRatio μ₀ α β) =
        ePower Q (coinBetEVar μ₀ α) - ePower Q (coinBetEVar μ₀ β) := by
    intro β hβ
    have hmin_pos : 0 < min (1 + β * (a - μ₀)) (1 + β * (b - μ₀)) :=
      lt_min (coinBetEVar_pos_of_Ioo_alpha hμ₀ hβ ⟨a, left_mem_Icc.mpr hab.le⟩)
        (coinBetEVar_pos_of_Ioo_alpha hμ₀ hβ ⟨b, right_mem_Icc.mpr hab.le⟩)
    have hmax_pos : 0 < max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀)) := by
      have h1 : 0 < alphaMax a μ₀ * (b - μ₀) := mul_pos (alphaMax_pos hμ₀.1) (sub_pos.mpr hμ₀.2)
      exact lt_max_of_lt_left (by linarith)
    let c₁ := Real.log (min (1 + β * (a - μ₀)) (1 + β * (b - μ₀)))
    let c₂ := Real.log (max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀)))
    have hc : ∀ x : Set.Icc a b,
        c₁ ≤ Real.log (coinBetEVar μ₀ β x) ∧ Real.log (coinBetEVar μ₀ β x) ≤ c₂ := fun x ↦ by
      refine ⟨Real.log_le_log hmin_pos ?_, Real.log_le_log (coinBetEVar_pos_of_Ioo_alpha hμ₀ hβ x)
        (coinBetEVar_le_of_mem_betInterval hμ₀ ⟨hβ.1.le, hβ.2.le⟩ x)⟩
      rcases le_total 0 β with hβ0 | hβ0
      · exact (min_le_left _ _).trans (by simp only [coinBetEVar_def]; nlinarith [x.2.1])
      · exact (min_le_right _ _).trans (by simp only [coinBetEVar_def]; nlinarith [x.2.2])
    have hint_log : Integrable (fun x : Set.Icc a b ↦ Real.log (coinBetEVar μ₀ β x))
        (Q : Measure (Set.Icc a b)) :=
      integrable_of_bounded_Icc Q
        (Real.measurable_log.comp (measurable_coinBetEVar μ₀ β)).aestronglyMeasurable
        (C := max |c₁| |c₂|) fun x ↦ abs_le.mpr
          ⟨(neg_le_of_abs_le (le_max_left |c₁| |c₂|)).trans (hc x).1,
            (hc x).2.trans ((le_abs_self c₂).trans (le_max_right |c₁| |c₂|))⟩
    set rβ : ℝ := ∫ x : Set.Icc a b, Real.log (coinBetEVar μ₀ β x) ∂(Q : Measure (Set.Icc a b))
    have hpow_β : ePower Q (coinBetEVar μ₀ β) = (rβ : EReal) := by
      have hcongr : (fun x ↦ erealLog (coinBetEVar μ₀ β x)) =
          fun x ↦ (Real.log (coinBetEVar μ₀ β x) : EReal) := funext fun x ↦
        erealLog_of_pos (coinBetEVar_pos_of_Ioo_alpha hμ₀ hβ x)
      rw [ePower_def, hcongr, eExpectation_coe_of_integrable Q hint_log]
    have hrat_congr : coinBetLogRatio (a := a) (b := b) μ₀ α β =
        fun x : Set.Icc a b ↦
          erealLog (coinBetEVar μ₀ α x) - (Real.log (coinBetEVar μ₀ β x) : EReal) := by
      ext x
      rw [coinBetLogRatio_eq_sub hμ₀ hα hβ x, coinBetLog_def, coinBetLog_def,
        erealLog_of_pos (coinBetEVar_pos_of_Ioo_alpha hμ₀ hβ x)]
    rw [hrat_congr, hpow_β]
    have hstep : ∀ x : Set.Icc a b,
        erealLog (coinBetEVar μ₀ α x) - (Real.log (coinBetEVar μ₀ β x) : EReal) =
          (erealLog (coinBetEVar μ₀ α x) - (rβ : EReal)) -
            ((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal) := fun x ↦ by
      cases erealLog (coinBetEVar μ₀ α x) using EReal.rec with
      | bot => simp
      | top => rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_sub_coe]
      | coe t => norm_cast; ring
    have hsub0 : ∫ x : Set.Icc a b, (Real.log (coinBetEVar μ₀ β x) - rβ)
        ∂(Q : Measure (Set.Icc a b)) = 0 := by
      rw [integral_sub hint_log (integrable_const rβ), integral_const, smul_eq_mul, probReal_univ,
        one_mul, sub_self]
    have hm1 : Measurable fun x : Set.Icc a b ↦ erealLog (coinBetEVar μ₀ α x) - (rβ : EReal) :=
      (measurable_erealLog.comp (measurable_coinBetEVar μ₀ α)).sub measurable_const
    have hbdd2 : ∃ C : ℝ, ∀ x : Set.Icc a b, |Real.log (coinBetEVar μ₀ β x) - rβ| ≤ C :=
      ⟨max |c₁| |c₂| + |rβ|, fun x ↦ (abs_sub _ _).trans (add_le_add_left (abs_le.mpr
        ⟨(neg_le_of_abs_le (le_max_left |c₁| |c₂|)).trans (hc x).1,
          (hc x).2.trans ((le_abs_self c₂).trans (le_max_right |c₁| |c₂|))⟩) _)⟩
    obtain ⟨C₂, hC₂⟩ := hbdd2
    have hneg_ne2 : ∫⁻ x, (-((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal)).toENNReal
        ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
      have hle : ∫⁻ x, (-((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal)).toENNReal
          ∂(Q : Measure (Set.Icc a b)) ≤ ∫⁻ _, ENNReal.ofReal C₂ ∂(Q : Measure (Set.Icc a b)) :=
        lintegral_mono fun x ↦ by
          rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hC₂ x))
      rw [lintegral_const, measure_univ, mul_one] at hle
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hpos_ne2 : ∫⁻ x, (((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal)).toENNReal
        ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
      have hle : ∫⁻ x, (((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal)).toENNReal
          ∂(Q : Measure (Set.Icc a b)) ≤ ∫⁻ _, ENNReal.ofReal C₂ ∂(Q : Measure (Set.Icc a b)) :=
        lintegral_mono fun x ↦ by
          rw [EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC₂ x))
      rw [lintegral_const, measure_univ, mul_one] at hle
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    by_cases hpow_bot : ePower Q (coinBetEVar μ₀ α) = ⊥
    · rw [hpow_bot, EReal.bot_sub _]
      have hneg_inf : ∫⁻ x, (-erealLog (coinBetEVar μ₀ α x)).toENNReal
        ∂(Q : Measure (Set.Icc a b)) = ⊤ := by
        dsimp only [ePower_def, eExpectation_def] at hpow_bot
        split_ifs at hpow_bot with h
        · exact h
        · exfalso
          rw [← EReal.coe_ennreal_toReal h] at hpow_bot
          cases hpos : ∫⁻ x, (erealLog (coinBetEVar μ₀ α x)).toENNReal
            ∂(Q : Measure (Set.Icc a b))
          · rw [hpos, EReal.coe_ennreal_top] at hpow_bot; simp at hpow_bot
          · rw [hpos] at hpow_bot; norm_cast at hpow_bot
      have hneg_ratio_inf : ∫⁻ x, (-(erealLog (coinBetEVar μ₀ α x) - (rβ : EReal) -
          ((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal))).toENNReal
          ∂(Q : Measure (Set.Icc a b)) = ⊤ := by
        have hle_neg : ∫⁻ x, (-erealLog (coinBetEVar μ₀ α x)).toENNReal
          ∂(Q : Measure (Set.Icc a b)) ≤
            ∫⁻ x, (-(erealLog (coinBetEVar μ₀ α x) - (rβ : EReal) -
              ((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal))).toENNReal
              ∂(Q : Measure (Set.Icc a b)) + ENNReal.ofReal |c₁| := by
          rw [← mul_one (ENNReal.ofReal |c₁|), ← measure_univ (μ := (Q : Measure (Set.Icc a b))),
            ← lintegral_const (ENNReal.ofReal |c₁|)]
          have hadd : ∫⁻ x, (-(erealLog (coinBetEVar μ₀ α x) - (rβ : EReal) -
              ((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal))).toENNReal
              ∂(Q : Measure (Set.Icc a b)) + ∫⁻ _, ENNReal.ofReal |c₁|
                ∂(Q : Measure (Set.Icc a b)) =
              ∫⁻ x, ((-(erealLog (coinBetEVar μ₀ α x) - (rβ : EReal) -
                ((Real.log (coinBetEVar μ₀ β x) - rβ : ℝ) : EReal))).toENNReal +
                ENNReal.ofReal |c₁|) ∂(Q : Measure (Set.Icc a b)) :=
            (lintegral_add_right _ measurable_const).symm
          rw [hadd]
          refine lintegral_mono fun x ↦ ?_
          cases erealLog (coinBetEVar μ₀ α x) using EReal.rec with
          | bot => simp
          | top => simp
          | coe t =>
            simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
            have hbound : -t ≤ -(t - rβ - (Real.log (coinBetEVar μ₀ β x) - rβ)) + |c₁| := by
              have hle1 : -|c₁| ≤ Real.log (coinBetEVar μ₀ β x) :=
                (neg_le_of_abs_le le_rfl).trans (hc x).1
              linarith
            exact (ENNReal.ofReal_le_ofReal hbound).trans ENNReal.ofReal_add_le
        rw [hneg_inf, top_le_iff] at hle_neg
        by_contra hne_top
        exact ENNReal.add_ne_top.mpr ⟨hne_top, ENNReal.ofReal_ne_top⟩ hle_neg
      rw [funext hstep, eExpectation_def, ite_eq_left hneg_ratio_inf]
    have hneg_α_ne_top : ∫⁻ x, (-erealLog (coinBetEVar μ₀ α x)).toENNReal
      ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
      intro htop
      apply hpow_bot
      dsimp only [ePower_def, eExpectation_def]
      exact ite_eq_left htop
    have hae_α_ne_bot : ∀ᵐ x ∂(Q : Measure (Set.Icc a b)), erealLog (coinBetEVar μ₀ α x) ≠ ⊥ := by
      have hlt := ae_lt_top (measurable_ereal_toENNReal.comp (measurable_erealLog.comp
        (measurable_coinBetEVar μ₀ α)).neg) hneg_α_ne_top
      refine hlt.mono fun x hx hbot ↦ ?_
      simp only [Function.comp_apply, Pi.neg_apply] at hx
      rw [hbot] at hx
      exact lt_irrefl _ hx
    have hpos_α_ne_top : ∫⁻ x, (erealLog (coinBetEVar μ₀ α x)).toENNReal
      ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
      intro htop
      apply hpow_top
      dsimp only [ePower_def, eExpectation_def]
      rw [ite_eq_right hneg_α_ne_top, htop, EReal.coe_ennreal_top]
      exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_α_ne_top)
    have hae_α_ne_top : ∀ᵐ x ∂(Q : Measure (Set.Icc a b)), erealLog (coinBetEVar μ₀ α x) ≠ ⊤ := by
      have hlt := ae_lt_top (measurable_ereal_toENNReal.comp (measurable_erealLog.comp
        (measurable_coinBetEVar μ₀ α))) hpos_α_ne_top
      refine hlt.mono fun x hx htop ↦ ?_
      dsimp only [Function.comp_apply] at hx
      rw [htop] at hx
      exact lt_irrefl _ hx
    let f₀ : Set.Icc a b → ℝ := fun x ↦ (erealLog (coinBetEVar μ₀ α x)).toReal
    have hf₀_meas : Measurable f₀ :=
      measurable_ereal_toReal.comp (measurable_erealLog.comp (measurable_coinBetEVar μ₀ α))
    have hf₀_int : Integrable f₀ (Q : Measure (Set.Icc a b)) := by
      refine ⟨hf₀_meas.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono
        (g := fun x ↦ (erealLog (coinBetEVar μ₀ α x)).toENNReal +
          (-erealLog (coinBetEVar μ₀ α x)).toENNReal) fun x ↦ ?_) ?_⟩
      · dsimp only [f₀]
        cases hlog : erealLog (coinBetEVar μ₀ α x) using EReal.rec with
        | bot | top => simp
        | coe r =>
          simp only [EReal.toReal_coe, ← EReal.coe_neg, EReal.real_coe_toENNReal,
            Real.eNorm_eq_ofReal_abs]
          rcases le_total r 0 with hr | hr
          · rw [abs_of_nonpos hr, ENNReal.ofReal_of_nonpos hr, zero_add]
          · rw [abs_of_nonneg hr]; exact le_self_add
      · rw [lintegral_add_left' (f := fun x ↦ (erealLog (coinBetEVar μ₀ α x)).toENNReal)
          (measurable_ereal_toENNReal.comp (measurable_erealLog.comp (measurable_coinBetEVar μ₀
            α))).aemeasurable]
        exact ENNReal.add_lt_top.mpr ⟨Ne.lt_top hpos_α_ne_top, Ne.lt_top hneg_α_ne_top⟩
    have hae_f₀ : ∀ᵐ x ∂(Q : Measure (Set.Icc a b)),
        (f₀ x : EReal) = erealLog (coinBetEVar μ₀ α x) :=
      (hae_α_ne_top.and hae_α_ne_bot).mono fun x ⟨ht, hb⟩ ↦ EReal.coe_toReal ht hb
    have hpow_α_eq : ePower Q (coinBetEVar μ₀ α) =
        ((∫ x, f₀ x ∂(Q : Measure (Set.Icc a b)) : ℝ) : EReal) := by
      rw [ePower_def, le_antisymm (eExpectation_mono_ae Q (hae_f₀.mono fun _ h ↦ h.ge))
        (eExpectation_mono_ae Q (hae_f₀.mono fun _ h ↦ h.le)),
        eExpectation_coe_of_integrable Q hf₀_int]
    have hae_ratio : ∀ᵐ x ∂(Q : Measure (Set.Icc a b)),
        ((f₀ x - Real.log (coinBetEVar μ₀ β x) : ℝ) : EReal) =
          erealLog (coinBetEVar μ₀ α x) - (Real.log (coinBetEVar μ₀ β x) : EReal) :=
      hae_f₀.mono fun x hx ↦ by rw [← hx, EReal.coe_sub]
    have hdiff := eExpectation_coe_of_integrable Q (hf₀_int.sub hint_log)
    refine (le_antisymm (eExpectation_mono_ae Q (hae_ratio.mono fun _ h ↦ h.ge))
      (eExpectation_mono_ae Q (hae_ratio.mono fun _ h ↦ h.le))).trans (hdiff.trans ?_)
    dsimp only [Pi.sub_apply]
    rw [integral_sub hf₀_int hint_log, EReal.coe_sub, hpow_α_eq]
  have hlower : ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q ≤
      sInf { s : EReal | ∃ β ∈ betInterval a b μ₀, s
        = eExpectation Q (coinBetLogRatio μ₀ α β) } := by
    refine le_sInf ?_; rintro _ ⟨β, hβ, rfl⟩
    have hmon : ePower Q (coinBetEVar μ₀ α) - ePower Q (coinBetEVar μ₀ β) ≤
        eExpectation Q (coinBetLogRatio μ₀ α β) := by
      rcases (mem_betInterval_iff.mp hβ).1.eq_or_lt with hβ_min | hβ_gt
      · by_cases hα_min : α = alphaMin b μ₀
        · have hcongr : coinBetLogRatio μ₀ α β = fun _ ↦ 0 :=
            funext fun x ↦ by
              rw [hα_min, ← hβ_min]; exact coinBetLogRatio_self hμ₀ (hα_min ▸ hα) x
          rw [hcongr, eExpectation_const]
          cases hpow : ePower Q (coinBetEVar μ₀ α) using EReal.rec with
          | bot => simp [EReal.bot_sub]
          | top => exact absurd hpow hpow_top
          | coe t =>
            have heq : β = α := hβ_min.symm.trans hα_min.symm
            rw [heq, hpow, EReal.sub_self (EReal.coe_ne_top t) (EReal.coe_ne_bot t)]
        · by_cases hQb : (Q : Measure (Set.Icc a b)) {⟨b, right_mem_Icc.mpr hab.le⟩} = 0
          · have hae_pos : ∀ᵐ x ∂(Q : Measure (Set.Icc a b)), 0 < coinBetEVar μ₀ β x := by
              rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hQb
              simp only [Set.mem_ofPred_eq, not_lt] at hx
              simp only [Set.mem_singleton_iff]; ext
              have heq0 : coinBetEVar μ₀ β x = 0 := le_antisymm hx (coinBetEVar_nonneg hμ₀ hβ x)
              rw [← hβ_min, coinBetEVar_def, alphaMin_def] at heq0
              have hne : μ₀ - b ≠ 0 := (sub_neg.mpr hμ₀.2).ne
              field_simp [hne] at heq0; linarith
            have hae_eq : coinBetLogRatio μ₀ α β =ᵐ[(Q : Measure (Set.Icc a b))]
                fun x ↦ coinBetLog μ₀ α x - coinBetLog μ₀ β x :=
              hae_pos.mono fun x hx ↦ erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα x) hx
            cases hpow : ePower Q (coinBetEVar μ₀ α) using EReal.rec with
            | bot => simp [EReal.bot_sub]
            | top => exact absurd hpow hpow_top
            | coe t =>
              have hβ_pos_top : ∫⁻ x, (coinBetLog μ₀ β x).toENNReal
                ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
                let C : ℝ := max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀))
                have hC_pos : 0 < C := by
                  have h1 : 0 < alphaMax a μ₀ * (b - μ₀) :=
                    mul_pos (alphaMax_pos hμ₀.1) (sub_pos.mpr hμ₀.2)
                  exact lt_max_of_lt_left (by linarith)
                have hle : ∫⁻ x, (coinBetLog μ₀ β x).toENNReal ∂(Q : Measure (Set.Icc a b)) ≤
                    ∫⁻ _, ENNReal.ofReal (Real.log C) ∂(Q : Measure (Set.Icc a b)) :=
                  lintegral_mono fun x ↦ by
                    have h1 : coinBetLog μ₀ β x ≤ (Real.log C : EReal) := by
                      rw [coinBetLog_def, ← erealLog_of_pos hC_pos]
                      exact erealLog_mono (coinBetEVar_le_of_mem_betInterval hμ₀ hβ x)
                    exact (EReal.toENNReal_le_toENNReal h1).trans (by simp)
                rw [lintegral_const, measure_univ, mul_one] at hle
                exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
              refine (eExpectation_sub_le_eExpectation_fun_sub Q (measurable_coinBetLog μ₀ α)
                (measurable_coinBetLog μ₀ β) hpow hβ_pos_top).trans ?_
              exact eExpectation_mono_ae Q (hae_eq.mono fun _ h ↦ h.ge)
          · have hb_pos : 0 < (Q : Measure (Set.Icc a b)) {⟨b, right_mem_Icc.mpr hab.le⟩} :=
              pos_iff_ne_zero.mpr hQb
            have hnum_b : 0 < coinBetEVar μ₀ α ⟨b, right_mem_Icc.mpr hab.le⟩ :=
              coinBetEVar_right_pos hμ₀ (lt_of_le_of_ne (mem_betInterval_iff.mp hα).1
                (Ne.symm hα_min))
            have hden_b : coinBetEVar μ₀ β ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 := by
              rw [← hβ_min]; exact coinBetEVar_alphaMin_right hμ₀
            cases hpow : ePower Q (coinBetEVar μ₀ α) using EReal.rec with
            | bot => simp [EReal.bot_sub]
            | top => exact absurd hpow hpow_top
            | coe t =>
              have htop_eq : eExpectation Q (coinBetLogRatio μ₀ α β) = ⊤ := by
                have hn1 : ∫⁻ x, (-erealLog (coinBetEVar μ₀ α x)).toENNReal
                  ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
                  dsimp only [ePower_def, eExpectation_def] at hpow; split_ifs at hpow with h
                  · simp at hpow
                  · exact h
                let C : ℝ := max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀))
                have hC_pos : 0 < C := by
                  have h1 : 0 < alphaMax a μ₀ * (b - μ₀) :=
                    mul_pos (alphaMax_pos hμ₀.1) (sub_pos.mpr hμ₀.2)
                  exact lt_max_of_lt_left (by linarith)
                have hpt_lb : ∀ y : Set.Icc a b,
                    erealLog (coinBetEVar μ₀ α y) - (Real.log C : EReal)
                      ≤ coinBetLogRatio μ₀ α β y := by
                  intro y
                  have hleC : coinBetEVar μ₀ β y ≤ C := coinBetEVar_le_of_mem_betInterval hμ₀ hβ y
                  calc
                    erealLog (coinBetEVar μ₀ α y) - (Real.log C : EReal)
                        = erealLog (coinBetEVar μ₀ α y) - erealLog C := by
                          rw [erealLog_of_pos hC_pos]
                    _ = erealLogRatio (coinBetEVar μ₀ α y) C :=
                      (erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα y) hC_pos).symm
                    _ ≤ erealLogRatio (coinBetEVar μ₀ α y) (coinBetEVar μ₀ β y) :=
                      erealLogRatio_anti_right (coinBetEVar_nonneg hμ₀ hα y)
                        (coinBetEVar_nonneg hμ₀ hβ y) hleC
                have hneg_ne : ∫⁻ y, (-coinBetLogRatio μ₀ α β y).toENNReal
                  ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
                  have hle : ∫⁻ y, (-coinBetLogRatio μ₀ α β y).toENNReal
                    ∂(Q : Measure (Set.Icc a b)) ≤
                      ∫⁻ y, (-erealLog (coinBetEVar μ₀ α y)).toENNReal
                        ∂(Q : Measure (Set.Icc a b)) +
                        ENNReal.ofReal (Real.log C) := by
                    calc
                      ∫⁻ y, (-coinBetLogRatio μ₀ α β y).toENNReal ∂(Q : Measure (Set.Icc a b))
                          ≤ ∫⁻ y, ((-erealLog (coinBetEVar μ₀ α y)).toENNReal +
                              ENNReal.ofReal (Real.log C)) ∂(Q : Measure (Set.Icc a b)) := by
                            refine lintegral_mono fun y ↦ ?_
                            have h1 : -coinBetLogRatio μ₀ α β y ≤
                                -(erealLog (coinBetEVar μ₀ α y) - (Real.log C : EReal)) :=
                              EReal.neg_le_neg_iff.mpr (hpt_lb y)
                            refine (EReal.toENNReal_le_toENNReal h1).trans ?_
                            cases erealLog (coinBetEVar μ₀ α y) using EReal.rec with
                            | bot | top => simp
                            | coe u =>
                              simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
                              exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
                                ENNReal.ofReal_add_le
                      _ = _ := by
                            rw [lintegral_add_right _ measurable_const, lintegral_const,
                              measure_univ, mul_one]
                  exact (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hn1,
                    ENNReal.ofReal_lt_top⟩)).ne
                have hpos_top : ∫⁻ y, (coinBetLogRatio μ₀ α β y).toENNReal
                  ∂(Q : Measure (Set.Icc a b)) = ⊤ := by
                  refine top_unique ?_
                  calc
                    ⊤ = ∫⁻ _, (⊤ : ℝ≥0∞)
                      ∂((Q : Measure (Set.Icc a b)).restrict {⟨b, right_mem_Icc.mpr hab.le⟩}) := by
                      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hb_pos.ne']
                    _ ≤ ∫⁻ y, (coinBetLogRatio μ₀ α β y).toENNReal
                      ∂((Q : Measure (Set.Icc a b)).restrict {⟨b, right_mem_Icc.mpr hab.le⟩}) :=
                      lintegral_mono_ae ((ae_restrict_mem (measurableSet_singleton _)).mono fun y
                        hy ↦ by
                        rw [Set.mem_singleton_iff.mp hy, coinBetLogRatio_def, hden_b,
                          erealLogRatio_of_pos_zero hnum_b]; simp)
                    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
                rw [eExpectation_def, ite_eq_right hneg_ne, hpos_top, EReal.coe_ennreal_top]
                exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_ne)
              rw [htop_eq]; exact le_top
      · rcases (mem_betInterval_iff.mp hβ).2.eq_or_lt with hβ_max | hβ_lt
        · by_cases hα_max : α = alphaMax a μ₀
          · have hcongr : coinBetLogRatio μ₀ α β = fun _ ↦ 0 :=
              funext fun x ↦ by
                rw [hα_max, ← hβ_max]; exact coinBetLogRatio_self hμ₀ hβ x
            rw [hcongr, eExpectation_const]
            cases hpow : ePower Q (coinBetEVar μ₀ α) using EReal.rec with
            | bot => simp [EReal.bot_sub]
            | top => exact absurd hpow hpow_top
            | coe t =>
              have heq : β = α := hβ_max.trans hα_max.symm
              rw [heq, hpow, EReal.sub_self (EReal.coe_ne_top t) (EReal.coe_ne_bot t)]
          · by_cases hQa : (Q : Measure (Set.Icc a b)) {⟨a, left_mem_Icc.mpr hab.le⟩} = 0
            · have hae_pos : ∀ᵐ x ∂(Q : Measure (Set.Icc a b)), 0 < coinBetEVar μ₀ β x := by
                rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hQa
                simp only [Set.mem_ofPred_eq, not_lt] at hx
                simp only [Set.mem_singleton_iff]; ext
                have heq0 : coinBetEVar μ₀ β x = 0 := le_antisymm hx (coinBetEVar_nonneg hμ₀ hβ x)
                rw [hβ_max, coinBetEVar_def, alphaMax_def] at heq0
                have hne : μ₀ - a ≠ 0 := (sub_pos.mpr hμ₀.1).ne'
                field_simp [hne] at heq0; linarith
              have hae_eq : coinBetLogRatio μ₀ α β =ᵐ[(Q : Measure (Set.Icc a b))]
                  fun x ↦ coinBetLog μ₀ α x - coinBetLog μ₀ β x :=
                hae_pos.mono fun x hx ↦ erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα x) hx
              cases hpow : ePower Q (coinBetEVar μ₀ α) using EReal.rec with
              | bot => simp [EReal.bot_sub]
              | top => exact absurd hpow hpow_top
              | coe t =>
                have hβ_pos_top : ∫⁻ x, (coinBetLog μ₀ β x).toENNReal
                  ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
                  let C : ℝ := max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀))
                  have hC_pos : 0 < C := by
                    have h1 : 0 < alphaMax a μ₀ * (b - μ₀) :=
                      mul_pos (alphaMax_pos hμ₀.1) (sub_pos.mpr hμ₀.2)
                    exact lt_max_of_lt_left (by linarith)
                  have hle : ∫⁻ x, (coinBetLog μ₀ β x).toENNReal ∂(Q : Measure (Set.Icc a b)) ≤
                      ∫⁻ _, ENNReal.ofReal (Real.log C) ∂(Q : Measure (Set.Icc a b)) :=
                    lintegral_mono fun x ↦ by
                      have h1 : coinBetLog μ₀ β x ≤ (Real.log C : EReal) := by
                        rw [coinBetLog_def, ← erealLog_of_pos hC_pos]
                        exact erealLog_mono (coinBetEVar_le_of_mem_betInterval hμ₀ hβ x)
                      exact (EReal.toENNReal_le_toENNReal h1).trans (by simp)
                  rw [lintegral_const, measure_univ, mul_one] at hle
                  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
                refine (eExpectation_sub_le_eExpectation_fun_sub Q (measurable_coinBetLog μ₀ α)
                  (measurable_coinBetLog μ₀ β) hpow hβ_pos_top).trans ?_
                exact eExpectation_mono_ae Q (hae_eq.mono fun _ h ↦ h.ge)
            · have ha_pos : 0 < (Q : Measure (Set.Icc a b)) {⟨a, left_mem_Icc.mpr hab.le⟩} :=
                pos_iff_ne_zero.mpr hQa
              have hnum_a : 0 < coinBetEVar μ₀ α ⟨a, left_mem_Icc.mpr hab.le⟩ :=
                coinBetEVar_left_pos hμ₀ (lt_of_le_of_ne (mem_betInterval_iff.mp hα).2 hα_max)
              have hden_a : coinBetEVar μ₀ β ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 := by
                rw [hβ_max]; exact coinBetEVar_alphaMax_left hμ₀
              cases hpow : ePower Q (coinBetEVar μ₀ α) using EReal.rec with
              | bot => simp [EReal.bot_sub]
              | top => exact absurd hpow hpow_top
              | coe t =>
                have htop_eq : eExpectation Q (coinBetLogRatio μ₀ α β) = ⊤ := by
                  have hn1 : ∫⁻ x, (-erealLog (coinBetEVar μ₀ α x)).toENNReal
                    ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
                    dsimp only [ePower_def, eExpectation_def] at hpow; split_ifs at hpow with h
                    · simp at hpow
                    · exact h
                  let C : ℝ := max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀))
                  have hC_pos : 0 < C := by
                    have h1 : 0 < alphaMax a μ₀ * (b - μ₀) :=
                      mul_pos (alphaMax_pos hμ₀.1) (sub_pos.mpr hμ₀.2)
                    exact lt_max_of_lt_left (by linarith)
                  have hpt_lb : ∀ y : Set.Icc a b,
                      erealLog (coinBetEVar μ₀ α y) - (Real.log C : EReal)
                        ≤ coinBetLogRatio μ₀ α β y := by
                    intro y
                    have hleC : coinBetEVar μ₀ β y ≤ C := coinBetEVar_le_of_mem_betInterval hμ₀ hβ y
                    calc
                      erealLog (coinBetEVar μ₀ α y) - (Real.log C : EReal)
                          = erealLog (coinBetEVar μ₀ α y) - erealLog C := by
                            rw [erealLog_of_pos hC_pos]
                      _ = erealLogRatio (coinBetEVar μ₀ α y) C :=
                        (erealLogRatio_eq_sub (coinBetEVar_nonneg hμ₀ hα y) hC_pos).symm
                      _ ≤ erealLogRatio (coinBetEVar μ₀ α y) (coinBetEVar μ₀ β y) :=
                        erealLogRatio_anti_right (coinBetEVar_nonneg hμ₀ hα y)
                          (coinBetEVar_nonneg hμ₀ hβ y) hleC
                  have hneg_ne : ∫⁻ y, (-coinBetLogRatio μ₀ α β y).toENNReal
                    ∂(Q : Measure (Set.Icc a b)) ≠ ⊤ := by
                    have hle : ∫⁻ y, (-coinBetLogRatio μ₀ α β y).toENNReal
                      ∂(Q : Measure (Set.Icc a b)) ≤
                        ∫⁻ y, (-erealLog (coinBetEVar μ₀ α y)).toENNReal
                          ∂(Q : Measure (Set.Icc a b)) +
                          ENNReal.ofReal (Real.log C) := by
                      calc
                        ∫⁻ y, (-coinBetLogRatio μ₀ α β y).toENNReal ∂(Q : Measure (Set.Icc a b))
                            ≤ ∫⁻ y, ((-erealLog (coinBetEVar μ₀ α y)).toENNReal +
                                ENNReal.ofReal (Real.log C)) ∂(Q : Measure (Set.Icc a b)) := by
                              refine lintegral_mono fun y ↦ ?_
                              have h1 : -coinBetLogRatio μ₀ α β y ≤
                                  -(erealLog (coinBetEVar μ₀ α y) - (Real.log C : EReal)) :=
                                EReal.neg_le_neg_iff.mpr (hpt_lb y)
                              refine (EReal.toENNReal_le_toENNReal h1).trans ?_
                              cases erealLog (coinBetEVar μ₀ α y) using EReal.rec with
                              | bot | top => simp
                              | coe u =>
                                simp only [← EReal.coe_sub, ← EReal.coe_neg,
                                  EReal.real_coe_toENNReal]
                                exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
                                  ENNReal.ofReal_add_le
                        _ = _ := by
                              rw [lintegral_add_right _ measurable_const, lintegral_const,
                                measure_univ, mul_one]
                    exact (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hn1,
                      ENNReal.ofReal_lt_top⟩)).ne
                  have hpos_top : ∫⁻ y, (coinBetLogRatio μ₀ α β y).toENNReal
                    ∂(Q : Measure (Set.Icc a b)) = ⊤ := by
                    refine top_unique ?_
                    calc
                      ⊤ = ∫⁻ _, (⊤ : ℝ≥0∞)
                        ∂((Q : Measure (Set.Icc a b)).restrict {⟨a, left_mem_Icc.mpr hab.le⟩}) := by
                        rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul
                          ha_pos.ne']
                      _ ≤ ∫⁻ y, (coinBetLogRatio μ₀ α β y).toENNReal
                        ∂((Q : Measure (Set.Icc a b)).restrict {⟨a, left_mem_Icc.mpr hab.le⟩}) :=
                        lintegral_mono_ae ((ae_restrict_mem (measurableSet_singleton _)).mono fun
                          y hy ↦ by
                          rw [Set.mem_singleton_iff.mp hy, coinBetLogRatio_def, hden_a,
                            erealLogRatio_of_pos_zero hnum_a]; simp)
                      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
                  rw [eExpectation_def, ite_eq_right hneg_ne, hpos_top, EReal.coe_ennreal_top]
                  exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg_ne)
                rw [htop_eq]; exact le_top
        · rw [hrel_ioo β ⟨hβ_gt, hβ_lt⟩]
    exact (EReal.sub_le_sub le_rfl (ePower_le_gro (coinBetEVar_isEVariableFor_pointMean hμ₀
      hβ))).trans hmon
  refine le_antisymm hlower ?_
  cases hpow : ePower Q (coinBetEVar μ₀ α) using EReal.rec with
  | bot =>
    have h0 := sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
      s = eExpectation Q (coinBetLogRatio μ₀ α β) }) ⟨0, zero_mem_betInterval hμ₀, rfl⟩
    have h0_eq : eExpectation Q (coinBetLogRatio μ₀ α 0) = ePower Q (coinBetEVar μ₀ α) := by
      rw [hrel_ioo 0 ⟨alphaMin_neg hμ₀.2, alphaMax_pos hμ₀.1⟩]
      have h1 : coinBetEVar (a := a) (b := b) μ₀ 0 = 1 :=
        funext (coinBetEVar_zero (a := a) (b := b) μ₀)
      rw [h1, ePower_one, sub_zero]
    rw [h0_eq, hpow] at h0
    rw [EReal.bot_sub]
    exact h0
  | top => exact absurd hpow hpow_top
  | coe t =>
    lift gro (pointMeanHyp a b μ₀) Q to ℝ using ⟨hgro_top, hgro_bot⟩ with g hg_eq
    have hlower' : ((t - g : ℝ) : EReal) ≤
        sInf { s : EReal | ∃ β ∈ betInterval a b μ₀, s
          = eExpectation Q (coinBetLogRatio μ₀ α β) } := by
      have hsub_eq : ePower Q (coinBetEVar μ₀ α) - (g : EReal) = ((t - g : ℝ) : EReal) := by
        rw [hpow, EReal.coe_sub]
      exact hsub_eq ▸ hlower
    have h0 := sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
      s = eExpectation Q (coinBetLogRatio μ₀ α β) }) ⟨0, zero_mem_betInterval hμ₀, rfl⟩
    have h0_eq : eExpectation Q (coinBetLogRatio μ₀ α 0) = (t : EReal) := by
      rw [hrel_ioo 0 ⟨alphaMin_neg hμ₀.2, alphaMax_pos hμ₀.1⟩]
      have h1 : coinBetEVar (a := a) (b := b) μ₀ 0 = 1 :=
        funext (coinBetEVar_zero (a := a) (b := b) μ₀)
      rw [h1, ePower_one, sub_zero, hpow]
    rw [h0_eq] at h0
    set S := sInf { s : EReal | ∃ β ∈ betInterval a b μ₀, s
      = eExpectation Q (coinBetLogRatio μ₀ α β) }
    have hS_top : S ≠ ⊤ := (h0.trans_lt (EReal.coe_lt_top t)).ne
    have hS_bot : S ≠ ⊥ := ((EReal.bot_lt_coe (t - g)).trans_le hlower').ne'
    lift S to ℝ using ⟨hS_top, hS_bot⟩ with s₀ hs₀
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hg_le : g ≤ t - s₀ := by
      rw [← EReal.coe_le_coe_iff, hg_eq, gro_pointMeanHyp_eq_sSup hμ₀ Q]
      refine sSup_le ?_; rintro _ ⟨β, hβ, rfl⟩
      change ePower Q (coinBetEVar μ₀ β) ≤ ((t - s₀ : ℝ) : EReal)
      cases hpow_β : ePower Q (coinBetEVar μ₀ β) using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hpow_β (ePower_lt_top_of_bddAbove Q ⟨_, fun _ ⟨x, hx⟩ ↦
          hx ▸ coinBetEVar_le_of_mem_betInterval hμ₀ hβ x⟩).ne
      | coe rβ =>
        rw [EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ : ℝ := min (1 / 2) (1 - Real.exp (-ε))
        have hδ_pos : 0 < δ :=
          lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)))
        have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
        have hlog_ge : -ε ≤ Real.log (1 - δ) := by
          rw [← Real.exp_le_exp, Real.exp_log h1δ_pos]
          linarith [min_le_right (1 / 2) (1 - Real.exp (-ε))]
        let β' : ℝ := (1 - δ) * β
        have hβ'_ioo : β' ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀) := by
          refine ⟨?_, ?_⟩
          · rcases le_total 0 β with hβ0 | hβ0
            · exact (alphaMin_neg hμ₀.2).trans_le (mul_nonneg h1δ_pos.le hβ0)
            · have hmin_neg := alphaMin_neg hμ₀.2
              have hge := (mem_betInterval_iff.mp hβ).1
              nlinarith
          · rcases le_total 0 β with hβ0 | hβ0
            · have hmax_pos := alphaMax_pos hμ₀.1
              have hle := (mem_betInterval_iff.mp hβ).2
              nlinarith
            · exact (mul_nonpos_of_nonneg_of_nonpos h1δ_pos.le hβ0).trans_lt (alphaMax_pos hμ₀.1)
        have hpt_β' : ∀ x : Set.Icc a b, (1 - δ) * coinBetEVar μ₀ β x ≤ coinBetEVar μ₀ β' x :=
          fun x ↦ by simp only [coinBetEVar_def, β']; nlinarith
        have hpow_β'_ge : ((Real.log (1 - δ) + rβ : ℝ) : EReal) ≤ ePower Q (coinBetEVar μ₀ β') := by
          calc
            ((Real.log (1 - δ) + rβ : ℝ) : EReal) = (Real.log (1 - δ) : EReal) + (rβ : EReal) := by
              norm_cast
            _ = ePower Q (coinBetEVar μ₀ β) + (Real.log (1 - δ) : EReal) := by rw [hpow_β, add_comm]
            _ = eExpectation Q (fun x ↦ erealLog (coinBetEVar μ₀ β x) +
                  (Real.log (1 - δ) : EReal)) :=
              (eExpectation_add_coe Q
                (measurable_erealLog.comp (measurable_coinBetEVar μ₀ β)) (Real.log (1 - δ))).symm
            _ = ePower Q (fun x ↦ (1 - δ) * coinBetEVar μ₀ β x) := by
              rw [ePower_def]; congr 1; ext x
              rw [add_comm, erealLog_mul h1δ_pos.le (coinBetEVar_nonneg hμ₀ hβ x),
                erealLog_of_pos h1δ_pos]
            _ ≤ ePower Q (coinBetEVar μ₀ β') := ePower_mono Q hpt_β'
        have hmem_sInf : (s₀ : EReal) ≤
            (t : EReal) - ePower Q (coinBetEVar μ₀ β') := by
          rw [hs₀, ← hpow, ← hrel_ioo β' hβ'_ioo]
          exact sInf_le ⟨β', ⟨hβ'_ioo.1.le, hβ'_ioo.2.le⟩, rfl⟩
        have hle_diff : (s₀ : EReal) ≤ ((t - (Real.log (1 - δ) + rβ) : ℝ) : EReal) := by
          rw [EReal.coe_sub]
          exact hmem_sInf.trans (EReal.sub_le_sub le_rfl hpow_β'_ge)
        rw [EReal.coe_le_coe_iff] at hle_diff
        linarith
    linarith

/-- Worst-case e-power of `coinBetEVar μ₀ α` over `pointMeanHyp a b μ` equals
`erealCEnvelope (coinBetLog μ₀ α) ⟨μ, hμ⟩`. -/
theorem sInf_pointMeanHyp_ePower_coinBetEVar {a b μ₀ α μ : ℝ} (hμ : μ ∈ Set.Icc a b) :
    sInf { s : EReal | ∃ Q ∈ pointMeanHyp a b μ, s = ePower Q (coinBetEVar μ₀ α) } =
      erealCEnvelope (coinBetLog μ₀ α) ⟨μ, hμ⟩ :=
  rfl

/-- Worst-case relative e-power of `coinBetEVar μ₀ α` over `pointMeanHyp a b μ` against
`pointMeanHyp a b μ₀` equals `sInf { s | ∃ β ∈ betInterval a b μ₀,
s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ, hμ⟩ }`. -/
theorem sInf_pointMeanHyp_ePower_sub_gro_coinBetEVar {a b μ₀ α μ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Ioo a b) (hα : α ∈ betInterval a b μ₀) (hμ : μ ∈ Set.Icc a b) :
    sInf { s : EReal | ∃ Q ∈ pointMeanHyp a b μ,
      s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q } =
      sInf { s : EReal | ∃ β ∈ betInterval a b μ₀,
        s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ, hμ⟩ } := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨β, hβ, rfl⟩
    rw [erealCEnvelope_def]
    refine le_sInf ?_; rintro _ ⟨Q, hQ, rfl⟩
    refine (sInf_le (s := { s : EReal | ∃ Q ∈ pointMeanHyp a b μ,
      s = ePower Q (coinBetEVar μ₀ α) - gro (pointMeanHyp a b μ₀) Q })
      ⟨Q, mem_pointMeanHyp_iff.mpr hQ, rfl⟩).trans ?_
    rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα Q]
    exact sInf_le ⟨β, hβ, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [ePower_coinBetEVar_sub_gro_pointMeanHyp hμ₀ hα Q]
    refine le_sInf ?_; rintro _ ⟨β, hβ, rfl⟩
    exact (sInf_le (s := { s : EReal | ∃ β ∈ betInterval a b μ₀,
      s = erealCEnvelope (coinBetLogRatio μ₀ α β) ⟨μ, hμ⟩ }) ⟨β, hβ, rfl⟩).trans
      (erealCEnvelope_le_eExpectation _ _ (mem_pointMeanHyp_iff.mp hQ))

end ObjectiveReductions

end Papers.arxiv_2601_11347

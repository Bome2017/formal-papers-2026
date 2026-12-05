module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11460.ERMGeneralization

import Mathlib.MeasureTheory.Measure.Real

/-!
# Cost-Lipschitz Expectation Bounds and Shifted ERM Generalization

Formalization of the Kantorovich-type cost-Lipschitz expectation bound and the finite-set ERM
generalization bound under Wasserstein distributional shift (Appendix C) from Villuendas,
Besançon, and Malick (`arXiv:2607.11460v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.lipschitz_expectation_bound`,
  `Papers.arxiv_2607_11460.lipschitz_expectation_bound_ennreal`,
  `Papers.arxiv_2607_11460.integrable_and_wdroTransportDist_lt_top_of_hasQuadraticCostBounds`,
  `Papers.arxiv_2607_11460.lipschitz_expectation_bound_of_hasQuadraticCostBounds`:
  Kantorovich-type expectation bounds for Lipschitz functions under general ground costs and
  under `HasQuadraticCostBounds` with Euclidean Lipschitz constants.
* `Papers.arxiv_2607_11460.erm_shift_generalization_bound`,
  `Papers.arxiv_2607_11460.erm_shift_generalization_bound_of_identDistrib`,
  `Papers.arxiv_2607_11460.erm_shift_generalization_bound_of_hasQuadraticCostBounds`:
  finite-set ERM generalization bound under Wasserstein distributional shift.

## Source correspondence

* `wdro.tex:1358-1380` (`lemma:lipschitzineqbound`): `lipschitz_expectation_bound`,
  `lipschitz_expectation_bound_ennreal`,
  `integrable_and_wdroTransportDist_lt_top_of_hasQuadraticCostBounds`,
  `lipschitz_expectation_bound_of_hasQuadraticCostBounds`.
* `wdro.tex:1384-1422` (`thm:erm_shift`): `erm_shift_generalization_bound`,
  `erm_shift_generalization_bound_of_identDistrib`,
  `erm_shift_generalization_bound_of_hasQuadraticCostBounds`.

## Formalization notes

None; the `HasQuadraticCostBounds` theorems match the Euclidean `‖ξ - ζ‖`-Lipschitz statements
(`wdro.tex:1358-1380` and `1384-1422`, with `α ∈ (0, 1)` and `0 ≤ ϱ`), while the abstract
`c`-Lipschitz Kantorovich helpers are retained alongside them.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_11460

/-! ### 1. Lipschitz expectation bound under general ground costs -/

section LipschitzTransportBound

private lemma le_mul_of_forall_pos_add {a L w : ℝ} (hL : 0 ≤ L)
    (h_eps : ∀ ε > 0, a ≤ L * (w + ε)) : a ≤ L * w := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have h := h_eps 1 zero_lt_one
    linarith
  · have h := h_eps (δ / L) (div_pos hδ hL_pos)
    have hmul : L * (w + δ / L) = L * w + δ := by
      field_simp
    linarith [h, hmul]

/-- Kantorovich-type expectation difference bound for a `c`-Lipschitz function `h` between two
probability measures at finite transport cost. -/
theorem lipschitz_expectation_bound {Ξ : Type*} [MeasurableSpace Ξ]
    {c : Ξ → Ξ → ℝ} (hc_meas : Measurable (fun p : Ξ × Ξ ↦ c p.1 p.2))
    (hc_nonneg : ∀ ξ ζ : Ξ, 0 ≤ c ξ ζ)
    {Q₁ Q₂ : Measure Ξ} [IsProbabilityMeasure Q₁]
    {h : Ξ → ℝ} (h₁ : Integrable h Q₁) (h₂ : Integrable h Q₂)
    {Lh : ℝ} (hLh : 0 ≤ Lh) (hLip : ∀ ξ ζ : Ξ, |h ξ - h ζ| ≤ Lh * c ξ ζ)
    (hfin : wdroTransportDist c Q₁ Q₂ ≠ ⊤) :
    |∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂| ≤ Lh * (wdroTransportDist c Q₁ Q₂).toReal := by
  have h_eps : ∀ ε > 0, |∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂| ≤
      Lh * ((wdroTransportDist c Q₁ Q₂).toReal + ε) := by
    intro ε hε
    have hlt : wdroTransportDist c Q₁ Q₂ <
        ENNReal.ofReal ((wdroTransportDist c Q₁ Q₂).toReal + ε) := by
      have h_lt : (wdroTransportDist c Q₁ Q₂).toReal <
          (wdroTransportDist c Q₁ Q₂).toReal + ε := lt_add_of_pos_right _ hε
      calc wdroTransportDist c Q₁ Q₂
          = ENNReal.ofReal (wdroTransportDist c Q₁ Q₂).toReal := (ENNReal.ofReal_toReal hfin).symm
        _ < ENNReal.ofReal ((wdroTransportDist c Q₁ Q₂).toReal + ε) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h_lt
    rw [wdroTransportDist_def, TauCeti.transportCost_lt_iff] at hlt
    obtain ⟨plan, hplan, hplan_cost⟩ := hlt
    have hplan_prob : IsProbabilityMeasure plan := hplan.isProbabilityMeasure
    have hc_fin : ∫⁻ p, ENNReal.ofReal (c p.1 p.2) ∂plan < ⊤ :=
      lt_trans hplan_cost ENNReal.ofReal_lt_top
    have hc_int : Integrable (fun p : Ξ × Ξ ↦ c p.1 p.2) plan := by
      refine ⟨hc_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have h_enorm : (fun p : Ξ × Ξ ↦ ‖c p.1 p.2‖ₑ) = fun p ↦ ENNReal.ofReal (c p.1 p.2) := by
        ext p
        exact Real.eNorm_of_nonneg (hc_nonneg p.1 p.2)
      rwa [h_enorm]
    have hc_le : ∫ p, c p.1 p.2 ∂plan ≤ (wdroTransportDist c Q₁ Q₂).toReal + ε := by
      have h_int_eq : ∫ p, c p.1 p.2 ∂plan =
          (∫⁻ p, ENNReal.ofReal (c p.1 p.2) ∂plan).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ hc_nonneg p.1 p.2)
          hc_meas.aestronglyMeasurable
      have h_cost_le : ∫⁻ p, ENNReal.ofReal (c p.1 p.2) ∂plan ≤
          ENNReal.ofReal ((wdroTransportDist c Q₁ Q₂).toReal + ε) := by
        simpa [wdroTransportDist_def] using hplan_cost.le
      have h_le_ofReal : (∫⁻ p, ENNReal.ofReal (c p.1 p.2) ∂plan).toReal ≤
          (ENNReal.ofReal ((wdroTransportDist c Q₁ Q₂).toReal + ε)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h_cost_le
      rw [ENNReal.toReal_ofReal (by positivity)] at h_le_ofReal
      rw [h_int_eq]
      exact h_le_ofReal
    have hf1_int : Integrable (fun p : Ξ × Ξ ↦ h p.1) plan := hplan.integrable_comp_fst h₁
    have hf2_int : Integrable (fun p : Ξ × Ξ ↦ h p.2) plan := hplan.integrable_comp_snd h₂
    have hdiff_eq : ∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂ = ∫ p : Ξ × Ξ, (h p.1 - h p.2) ∂plan := by
      rw [integral_sub hf1_int hf2_int, hplan.integral_comp_fst h₁.aestronglyMeasurable,
        hplan.integral_comp_snd h₂.aestronglyMeasurable]
    rw [hdiff_eq]
    calc |∫ p : Ξ × Ξ, (h p.1 - h p.2) ∂plan|
        ≤ ∫ p : Ξ × Ξ, |h p.1 - h p.2| ∂plan := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun p : Ξ × Ξ ↦ h p.1 - h p.2))
      _ ≤ ∫ p : Ξ × Ξ, Lh * c p.1 p.2 ∂plan :=
          integral_mono (hf1_int.sub hf2_int).abs (hc_int.const_mul Lh) fun p ↦ hLip p.1 p.2
      _ = Lh * ∫ p : Ξ × Ξ, c p.1 p.2 ∂plan := integral_const_mul Lh _
      _ ≤ Lh * ((wdroTransportDist c Q₁ Q₂).toReal + ε) :=
          mul_le_mul_of_nonneg_left hc_le hLh
  exact le_mul_of_forall_pos_add hLh h_eps

/-- Un-truncated `ℝ≥0∞` version of the Lipschitz expectation bound, valid without assuming
finiteness of `wdroTransportDist c Q₁ Q₂`. -/
theorem lipschitz_expectation_bound_ennreal {Ξ : Type*} [MeasurableSpace Ξ]
    {c : Ξ → Ξ → ℝ} (hc_meas : Measurable (fun p : Ξ × Ξ ↦ c p.1 p.2))
    (hc_nonneg : ∀ ξ ζ : Ξ, 0 ≤ c ξ ζ)
    {Q₁ Q₂ : Measure Ξ} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {h : Ξ → ℝ} (h₁ : Integrable h Q₁) (h₂ : Integrable h Q₂)
    {Lh : ℝ} (hLh : 0 ≤ Lh) (hLip : ∀ ξ ζ : Ξ, |h ξ - h ζ| ≤ Lh * c ξ ζ) :
    ENNReal.ofReal |∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂| ≤
      ENNReal.ofReal Lh * wdroTransportDist c Q₁ Q₂ := by
  by_cases hfin : wdroTransportDist c Q₁ Q₂ = ⊤
  · rw [hfin]
    rcases eq_or_lt_of_le hLh with rfl | hLh_pos
    · have hprod : TauCeti.IsCoupling (Q₁.prod Q₂) Q₁ Q₂ :=
        ⟨Measure.fst_prod, Measure.snd_prod⟩
      have hzero : ∀ ξ ζ : Ξ, h ξ - h ζ = 0 := by
        intro ξ ζ
        have hle := hLip ξ ζ
        rw [zero_mul] at hle
        exact sub_eq_zero.mpr (abs_nonpos_iff.mp hle |> fun hz ↦ by linarith)
      have hint_diff : ∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂ = 0 := by
        rw [← hprod.integral_comp_fst h₁.aestronglyMeasurable,
          ← hprod.integral_comp_snd h₂.aestronglyMeasurable,
          ← integral_sub (hprod.integrable_comp_fst h₁) (hprod.integrable_comp_snd h₂)]
        simp [hzero]
      simp [hint_diff]
    · have hne : ENNReal.ofReal Lh ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hLh_pos
      rw [ENNReal.mul_top hne]
      exact le_top
  · have hbound := lipschitz_expectation_bound hc_meas hc_nonneg h₁ h₂ hLh hLip hfin
    calc ENNReal.ofReal |∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂|
        ≤ ENNReal.ofReal (Lh * (wdroTransportDist c Q₁ Q₂).toReal) :=
          ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal Lh * ENNReal.ofReal (wdroTransportDist c Q₁ Q₂).toReal :=
          ENNReal.ofReal_mul hLh
      _ = ENNReal.ofReal Lh * wdroTransportDist c Q₁ Q₂ := by
          rw [ENNReal.ofReal_toReal hfin]

private lemma continuousOn_of_lipOn {d : ℕ} {Xi : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {Lh : ℝ} (hLh : 0 ≤ Lh)
    (hLip : ∀ ξ ∈ Xi, ∀ ζ ∈ Xi, |h ξ - h ζ| ≤ Lh * ‖ξ - ζ‖) :
    ContinuousOn h Xi := by
  rw [Metric.continuousOn_iff]
  intro ξ hξ ε hε
  refine ⟨ε / (Lh + 1), div_pos hε (by linarith), fun ζ hζ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  have h1 : |h ζ - h ξ| ≤ Lh * ‖ζ - ξ‖ := hLip ζ hζ ξ hξ
  have h2 : Lh * ‖ζ - ξ‖ ≤ (Lh + 1) * ‖ζ - ξ‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h3 : (Lh + 1) * ‖ζ - ξ‖ < (Lh + 1) * (ε / (Lh + 1)) :=
    mul_lt_mul_of_pos_left hdist (by linarith)
  have h4 : (Lh + 1) * (ε / (Lh + 1)) = ε := by
    have hne : Lh + 1 ≠ 0 := by linarith
    field_simp
  linarith

private lemma aesm_of_continuousOn_compl_zero {d : ℕ} {Xi : Set (EuclideanSpace ℝ (Fin d))}
    (hXi_meas : MeasurableSet Xi) {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : Q Xiᶜ = 0)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (h_cont : ContinuousOn h Xi) :
    AEStronglyMeasurable h Q := by
  have h_ae : ∀ᵐ ξ ∂Q, ξ ∈ Xi := by
    rw [ae_iff]
    exact hQ
  rw [← Measure.restrict_eq_self_of_ae_mem h_ae]
  exact h_cont.aestronglyMeasurable hXi_meas

/-- Under `HasQuadraticCostBounds Xi c μ Lc` on a compact set `Xi`, any function `h` that is
Euclidean Lipschitz on `Xi` is integrable with respect to probability measures `Q₁, Q₂` supported
on `Xi`, and `wdroTransportDist c Q₁ Q₂ < ⊤`. -/
theorem integrable_and_wdroTransportDist_lt_top_of_hasQuadraticCostBounds {d : ℕ}
    {Xi : Set (EuclideanSpace ℝ (Fin d))} (hXi : IsCompact Xi)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lc : ℝ}
    (hcost : HasQuadraticCostBounds Xi c μ Lc)
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : Q₁ Xiᶜ = 0) (hQ₂ : Q₂ Xiᶜ = 0)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {Lh : ℝ} (hLh : 0 ≤ Lh)
    (hLip : ∀ ξ ∈ Xi, ∀ ζ ∈ Xi, |h ξ - h ζ| ≤ Lh * ‖ξ - ζ‖) :
    Integrable h Q₁ ∧ Integrable h Q₂ ∧ wdroTransportDist c Q₁ Q₂ < ⊤ := by
  have hQ₁_pos : Q₁ Xi ≠ 0 := by
    intro h0
    have h1 := measure_univ (μ := Q₁)
    rw [← Set.union_compl_self Xi] at h1
    have hle : Q₁ (Xi ∪ Xiᶜ) ≤ Q₁ Xi + Q₁ Xiᶜ := measure_union_le _ _
    rw [h0, hQ₁, add_zero, Set.union_compl_self, measure_univ] at hle
    exact one_ne_zero (le_antisymm hle zero_le_one)
  have hXi_ne : Xi.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hQ₁_pos
  obtain ⟨ξ₀, hξ₀⟩ := hXi_ne
  obtain ⟨R, hR⟩ := hXi.isBounded.exists_norm_le
  have hLc0 : 0 ≤ Lc := hcost.Lc_pos.le
  have hR0 : 0 ≤ R := le_trans (norm_nonneg ξ₀) (hR ξ₀ hξ₀)
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ Xi, |h ξ| ≤ B := by
    refine ⟨|h ξ₀| + Lh * (2 * R), by positivity, fun ξ hξ ↦ ?_⟩
    have hnorm : ‖ξ - ξ₀‖ ≤ 2 * R := by
      have h1 := norm_sub_le ξ ξ₀
      have h2 := hR ξ hξ
      have h3 := hR ξ₀ hξ₀
      linarith
    have h_abs : |h ξ - h ξ₀| ≤ Lh * (2 * R) :=
      (hLip ξ hξ ξ₀ hξ₀).trans (mul_le_mul_of_nonneg_left hnorm hLh)
    have htri : |h ξ| ≤ |h ξ - h ξ₀| + |h ξ₀| := by
      have := abs_add_le (h ξ - h ξ₀) (h ξ₀)
      simpa [sub_add_cancel] using this
    linarith
  obtain ⟨B, -, hB_le⟩ := hB
  have h_cont : ContinuousOn h Xi := continuousOn_of_lipOn hLh hLip
  have hXi_meas : MeasurableSet Xi := hXi.isClosed.measurableSet
  have hm₁ : AEStronglyMeasurable h Q₁ := aesm_of_continuousOn_compl_zero hXi_meas hQ₁ h_cont
  have hm₂ : AEStronglyMeasurable h Q₂ := aesm_of_continuousOn_compl_zero hXi_meas hQ₂ h_cont
  have h_ae1 : ∀ᵐ ξ ∂Q₁, ξ ∈ Xi := by
    rw [ae_iff]
    exact hQ₁
  have h_ae2 : ∀ᵐ ζ ∂Q₂, ζ ∈ Xi := by
    rw [ae_iff]
    exact hQ₂
  have hint1 : Integrable h Q₁ := by
    refine Integrable.of_bound hm₁ B ?_
    filter_upwards [h_ae1] with ξ hξ
    simpa [Real.norm_eq_abs] using hB_le ξ hξ
  have hint2 : Integrable h Q₂ := by
    refine Integrable.of_bound hm₂ B ?_
    filter_upwards [h_ae2] with ζ hζ
    simpa [Real.norm_eq_abs] using hB_le ζ hζ
  have hW_lt : wdroTransportDist c Q₁ Q₂ < ⊤ := by
    let plan := Q₁.prod Q₂
    have hplan : TauCeti.IsCoupling plan Q₁ Q₂ := ⟨Measure.fst_prod, Measure.snd_prod⟩
    have hplan_ae : ∀ᵐ p ∂plan, p.1 ∈ Xi ∧ p.2 ∈ Xi := by
      have hp1 : plan (Xiᶜ ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, hQ₁, zero_mul]
      have hp2 : plan (Set.univ ×ˢ Xiᶜ) = 0 := by
        rw [Measure.prod_prod, hQ₂, mul_zero]
      have hsub : (Xi ×ˢ Xi)ᶜ ⊆ (Xiᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Xiᶜ) := by
        rintro ⟨ξ, ζ⟩ hmem
        simp only [Set.mem_compl_iff, Set.mem_prod, not_and] at hmem
        by_cases h1 : ξ ∈ Xi
        · right; exact ⟨Set.mem_univ _, hmem h1⟩
        · left; exact ⟨h1, Set.mem_univ _⟩
      have hcompl0 : plan (Xi ×ˢ Xi)ᶜ = 0 :=
        measure_mono_null hsub (measure_union_null hp1 hp2)
      have hset_eq : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ¬(p.1 ∈ Xi ∧ p.2 ∈ Xi)} = (Xi ×ˢ Xi)ᶜ := rfl
      rw [ae_iff, hset_eq]
      exact hcompl0
    have hcost_ae :
        ∀ᵐ p ∂plan, ENNReal.ofReal (c p.1 p.2) ≤ ENNReal.ofReal (Lc * (2 * R) ^ 2) := by
      filter_upwards [hplan_ae] with p ⟨hp1, hp2⟩
      have hnorm : ‖p.1 - p.2‖ ≤ 2 * R := by
        have := norm_sub_le p.1 p.2
        linarith [hR p.1 hp1, hR p.2 hp2]
      have hsq : ‖p.1 - p.2‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [norm_nonneg (p.1 - p.2)]
      exact ENNReal.ofReal_le_ofReal
        ((hcost.upper_quad p.1 hp1 p.2 hp2).trans (mul_le_mul_of_nonneg_left hsq hLc0))
    rw [wdroTransportDist_def]
    calc TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) Q₁ Q₂
        ≤ ∫⁻ p, ENNReal.ofReal (c p.1 p.2) ∂plan := TauCeti.transportCost_le_lintegral hplan _
      _ ≤ ∫⁻ _p, ENNReal.ofReal (Lc * (2 * R) ^ 2) ∂plan := lintegral_mono_ae hcost_ae
      _ = ENNReal.ofReal (Lc * (2 * R) ^ 2) * plan Set.univ := lintegral_const _
      _ = ENNReal.ofReal (Lc * (2 * R) ^ 2) := by
          have : IsProbabilityMeasure plan := hplan.isProbabilityMeasure
          rw [measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨hint1, hint2, hW_lt⟩

/-- Expectation difference bound under `HasQuadraticCostBounds Xi c μ Lc` on a compact set `Xi`,
for probability measures `Q₁, Q₂` supported on `Xi` and Euclidean `Lh`-Lipschitz `h` on `Xi`. -/
theorem lipschitz_expectation_bound_of_hasQuadraticCostBounds {d : ℕ}
    {Xi : Set (EuclideanSpace ℝ (Fin d))} (hXi : IsCompact Xi)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lc : ℝ}
    (hcost : HasQuadraticCostBounds Xi c μ Lc)
    (hc_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      c p.1 p.2))
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : Q₁ Xiᶜ = 0) (hQ₂ : Q₂ Xiᶜ = 0)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {Lh : ℝ} (hLh : 0 ≤ Lh)
    (hLip : ∀ ξ ∈ Xi, ∀ ζ ∈ Xi, |h ξ - h ζ| ≤ Lh * ‖ξ - ζ‖) :
    |∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂| ≤
      (Lh / Real.sqrt μ) * Real.sqrt (wdroTransportDist c Q₁ Q₂).toReal := by
  obtain ⟨h₁, h₂, hW_lt⟩ := integrable_and_wdroTransportDist_lt_top_of_hasQuadraticCostBounds
    hXi hcost hQ₁ hQ₂ hLh hLip
  have hfin : wdroTransportDist c Q₁ Q₂ ≠ ⊤ := hW_lt.ne
  let w : ℝ := (wdroTransportDist c Q₁ Q₂).toReal
  have hw_nonneg : 0 ≤ w := ENNReal.toReal_nonneg
  obtain ⟨R, hR⟩ := hXi.isBounded.exists_norm_le
  have h_eps : ∀ ε > 0, |∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂| ≤
      (Lh / Real.sqrt μ) * Real.sqrt (w + ε) := by
    intro ε hε
    have hlt : wdroTransportDist c Q₁ Q₂ < ENNReal.ofReal (w + ε) := by
      have h_lt : w < w + ε := lt_add_of_pos_right w hε
      calc wdroTransportDist c Q₁ Q₂
          = ENNReal.ofReal w := (ENNReal.ofReal_toReal hfin).symm
        _ < ENNReal.ofReal (w + ε) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h_lt
    rw [wdroTransportDist_def, TauCeti.transportCost_lt_iff] at hlt
    obtain ⟨plan, hplan, hplan_cost⟩ := hlt
    have hplan_prob : IsProbabilityMeasure plan := hplan.isProbabilityMeasure
    have hXi_meas : MeasurableSet Xi := hXi.isClosed.measurableSet
    have h_fst_ae : ∀ᵐ p ∂plan, p.1 ∈ Xi := by
      rw [ae_iff]
      have hpre : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ∉ Xi} =
          Prod.fst ⁻¹' Xiᶜ := rfl
      rw [hpre, ← Measure.fst_apply hXi_meas.compl, hplan.fst_eq, hQ₁]
    have h_snd_ae : ∀ᵐ p ∂plan, p.2 ∈ Xi := by
      rw [ae_iff]
      have hpre : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.2 ∉ Xi} =
          Prod.snd ⁻¹' Xiᶜ := rfl
      rw [hpre, ← Measure.snd_apply hXi_meas.compl, hplan.snd_eq, hQ₂]
    have h_ae_prod : ∀ᵐ p ∂plan, p.1 ∈ Xi ∧ p.2 ∈ Xi := h_fst_ae.and h_snd_ae
    have hc_nonneg_ae : 0 ≤ᵐ[plan] fun p ↦ c p.1 p.2 :=
      h_ae_prod.mono fun p ⟨hp1, hp2⟩ ↦ hcost.nonneg_cost p.1 hp1 p.2 hp2
    have hc_int : Integrable (fun p ↦ c p.1 p.2) plan := by
      refine ⟨hc_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have h_enorm : (fun p ↦ ‖c p.1 p.2‖ₑ) =ᵐ[plan] fun p ↦ ENNReal.ofReal (c p.1 p.2) := by
        filter_upwards [hc_nonneg_ae] with p hp
        exact Real.eNorm_of_nonneg hp
      rw [lintegral_congr_ae h_enorm]
      exact lt_trans hplan_cost ENNReal.ofReal_lt_top
    have hc_le : ∫ p, c p.1 p.2 ∂plan ≤ w + ε := by
      have h_int_eq : ∫ p, c p.1 p.2 ∂plan =
          (∫⁻ p, ENNReal.ofReal (c p.1 p.2) ∂plan).toReal :=
        integral_eq_lintegral_of_nonneg_ae hc_nonneg_ae hc_meas.aestronglyMeasurable
      have h_cost_le : ∫⁻ p, ENNReal.ofReal (c p.1 p.2) ∂plan ≤ ENNReal.ofReal (w + ε) := by
        simpa [wdroTransportDist_def, w] using hplan_cost.le
      have h_le_ofReal : (∫⁻ p, ENNReal.ofReal (c p.1 p.2) ∂plan).toReal ≤
          (ENNReal.ofReal (w + ε)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h_cost_le
      rw [ENNReal.toReal_ofReal (by positivity)] at h_le_ofReal
      rw [h_int_eq]
      exact h_le_ofReal
    let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ‖p.1 - p.2‖
    have hg_cont : Continuous g := (continuous_fst.sub continuous_snd).norm
    have hg_int : Integrable g plan := by
      refine Integrable.of_bound hg_cont.aestronglyMeasurable (2 * R) ?_
      filter_upwards [h_ae_prod] with p ⟨hp1, hp2⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le p.1 p.2).trans (by linarith [hR p.1 hp1, hR p.2 hp2])
    have hg2_int : Integrable (fun p ↦ g p ^ 2) plan := by
      refine Integrable.of_bound (hg_cont.pow 2).aestronglyMeasurable ((2 * R) ^ 2) ?_
      filter_upwards [h_ae_prod] with p ⟨hp1, hp2⟩
      have hnorm : g p ≤ 2 * R :=
        (norm_sub_le p.1 p.2).trans (by linarith [hR p.1 hp1, hR p.2 hp2])
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (p.1 - p.2)]
    let m : ℝ := ∫ p, g p ∂plan
    have hsq_nonneg : 0 ≤ ∫ p, (g p - m) ^ 2 ∂plan :=
      integral_nonneg fun p ↦ sq_nonneg _
    have hexpand : (fun p ↦ (g p - m) ^ 2) = fun p ↦ (g p ^ 2 - (2 * m) * g p) + m ^ 2 := by
      ext p
      ring
    have hint_sub : Integrable (fun p ↦ g p ^ 2 - (2 * m) * g p) plan :=
      hg2_int.sub (hg_int.const_mul (2 * m))
    have hint_var : ∫ p, (g p - m) ^ 2 ∂plan = (∫ p, g p ^ 2 ∂plan) - m ^ 2 := by
      rw [hexpand, integral_add hint_sub (integrable_const _),
        integral_sub hg2_int (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
        smul_eq_mul, probReal_univ, one_mul]
      change (∫ p, g p ^ 2 ∂plan) - 2 * m * m + m ^ 2 = (∫ p, g p ^ 2 ∂plan) - m ^ 2
      ring
    have hcs : m ^ 2 ≤ ∫ p, g p ^ 2 ∂plan := by linarith [hsq_nonneg, hint_var]
    have h_low_ae : ∀ᵐ p ∂plan, μ * g p ^ 2 ≤ c p.1 p.2 :=
      h_ae_prod.mono fun p ⟨hp1, hp2⟩ ↦ hcost.lower_quad p.1 hp1 p.2 hp2
    have h_mul_le : μ * ∫ p, g p ^ 2 ∂plan ≤ w + ε := by
      rw [← integral_const_mul]
      exact (integral_mono_ae (hg2_int.const_mul μ) hc_int h_low_ae).trans hc_le
    have h_sq_le : ∫ p, g p ^ 2 ∂plan ≤ (w + ε) / μ :=
      (le_div_iff₀' hcost.mu_pos).mpr h_mul_le
    have hm_le : m ≤ Real.sqrt (w + ε) / Real.sqrt μ := by
      have hm_sq : m ^ 2 ≤ (w + ε) / μ := hcs.trans h_sq_le
      simpa [Real.sqrt_div (by positivity : 0 ≤ w + ε)] using Real.le_sqrt_of_sq_le hm_sq
    have hf1_int : Integrable (fun p ↦ h p.1) plan := hplan.integrable_comp_fst h₁
    have hf2_int : Integrable (fun p ↦ h p.2) plan := hplan.integrable_comp_snd h₂
    have hdiff_eq : ∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂ = ∫ p, (h p.1 - h p.2) ∂plan := by
      rw [integral_sub hf1_int hf2_int, hplan.integral_comp_fst h₁.aestronglyMeasurable,
        hplan.integral_comp_snd h₂.aestronglyMeasurable]
    have hLip_ae : ∀ᵐ p ∂plan, |h p.1 - h p.2| ≤ Lh * g p :=
      h_ae_prod.mono fun p ⟨hp1, hp2⟩ ↦ hLip p.1 hp1 p.2 hp2
    rw [hdiff_eq]
    calc |∫ p, (h p.1 - h p.2) ∂plan|
        ≤ ∫ p, |h p.1 - h p.2| ∂plan := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm
              (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ h p.1 - h p.2))
      _ ≤ ∫ p, Lh * g p ∂plan :=
          integral_mono_ae (hf1_int.sub hf2_int).abs (hg_int.const_mul Lh) hLip_ae
      _ = Lh * m := integral_const_mul Lh _
      _ ≤ Lh * (Real.sqrt (w + ε) / Real.sqrt μ) := mul_le_mul_of_nonneg_left hm_le hLh
      _ = (Lh / Real.sqrt μ) * Real.sqrt (w + ε) := by ring
  have htend :
      Filter.Tendsto (fun ε : ℝ ↦ (Lh / Real.sqrt μ) * Real.sqrt (w + ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Lh / Real.sqrt μ) * Real.sqrt (w + 0))) := by
    have hcont : Continuous (fun ε : ℝ ↦ (Lh / Real.sqrt μ) * Real.sqrt (w + ε)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |∫ ξ, h ξ ∂Q₁ - ∫ ζ, h ζ ∂Q₂| ≤ (Lh / Real.sqrt μ) * Real.sqrt (w + ε) :=
    eventually_mem_nhdsWithin.mono fun ε hε ↦ h_eps ε hε
  simpa only [add_zero] using ge_of_tendsto htend hev

end LipschitzTransportBound

/-! ### 2. ERM robustness to distribution shift -/

section ERMShiftGeneralization

private lemma integrable_loss_of_abs_le {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsFiniteMeasure Q] {g : Ξ → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_bound : ∀ ξ : Ξ, |g ξ| ≤ M) :
    Integrable g Q :=
  Integrable.of_mem_Icc (-M) M hg.aemeasurable (ae_of_all _ fun ξ ↦ abs_le.mp (hg_bound ξ))

private lemma erm_shift_from_risk_bound {Ξ X Ω : Type*} [MeasurableSpace Ξ] [Fintype X]
    [Nonempty X] [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {P_true Q : Measure Ξ}
    {ξHat : Fin N → Ω → Ξ} (h_indep : iIndepFun ξHat P_samp)
    (h_law : ∀ k : Fin N, HasLaw (ξHat k) P_true P_samp)
    {f : X → Ξ → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ : Ξ, |f x ξ| ≤ M)
    {η : ℝ} (hshift : ∀ x : X, |trueRisk P_true f x - trueRisk Q f x| ≤ η)
    {xERM : Ω → X} (hERM : ∀ ω : Ω, ∀ x : X, empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P_samp.real {ω : Ω | trueRisk Q f (xERM ω) - optTrueRisk Q f ≤
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N) + 2 * η} := by
  let t := M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N)
  have hunif := erm_uniform_convergence hN h_indep h_law hf_meas hM hf_bound hδ
  obtain ⟨xQ, hxQ⟩ := exists_optTrueRisk_eq Q f
  have hsub : {ω : Ω | ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t} ⊆
      {ω : Ω | trueRisk Q f (xERM ω) - optTrueRisk Q f ≤ 2 * t + 2 * η} := by
    intro ω hω
    have hs1 := (abs_le.mp (hshift (xERM ω))).1
    have hs2 := (abs_le.mp (hshift xQ)).2
    have hu1 := (abs_le.mp (hω (xERM ω))).1
    have hu2 := (abs_le.mp (hω xQ)).2
    have he := hERM ω xQ
    simp only [Set.mem_ofPred_eq] at *
    linarith [hxQ]
  have h_eq : 2 * t + 2 * η =
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N) + 2 * η := by
    dsimp [t]
    ring
  rw [← h_eq]
  exact hunif.2.trans (measureReal_mono hsub)

/-- ERM generalization bound under Wasserstein distributional shift: if `W_c(P_true, Q) ≤ ϱ` and
`f(x, ·)` is `Lf`-Lipschitz with respect to `c`, then with probability at least `1 - δ`, the shifted
excess risk of `xERM` is at most `2 M √(2 log(2|X|/δ) / N) + 2 Lf ϱ`. -/
theorem erm_shift_generalization_bound {Ξ X Ω : Type*} [MeasurableSpace Ξ] [Fintype X] [Nonempty X]
    [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {P_true Q : Measure Ξ} [IsProbabilityMeasure P_true] [IsProbabilityMeasure Q]
    {ξHat : Fin N → Ω → Ξ} (h_indep : iIndepFun ξHat P_samp)
    (h_law : ∀ k : Fin N, HasLaw (ξHat k) P_true P_samp)
    {f : X → Ξ → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ : Ξ, |f x ξ| ≤ M)
    {c : Ξ → Ξ → ℝ} (hc_meas : Measurable (fun p : Ξ × Ξ ↦ c p.1 p.2))
    (hc_nonneg : ∀ ξ ζ : Ξ, 0 ≤ c ξ ζ)
    {Lf : ℝ} (hLf : 0 ≤ Lf) (hf_lip : ∀ x : X, ∀ ξ ζ : Ξ, |f x ξ - f x ζ| ≤ Lf * c ξ ζ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (hW : wdroTransportDist c P_true Q ≤ ENNReal.ofReal ϱ)
    {xERM : Ω → X} (hERM : ∀ ω : Ω, ∀ x : X, empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P_samp.real {ω : Ω | trueRisk Q f (xERM ω) - optTrueRisk Q f ≤
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N) + 2 * Lf * ϱ} := by
  have hfin : wdroTransportDist c P_true Q ≠ ⊤ :=
    (lt_of_le_of_lt hW ENNReal.ofReal_lt_top).ne
  have hW_toReal : (wdroTransportDist c P_true Q).toReal ≤ ϱ := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
    rwa [ENNReal.toReal_ofReal hϱ] at hle
  have hshift : ∀ x : X, |trueRisk P_true f x - trueRisk Q f x| ≤ Lf * ϱ := by
    intro x
    have hP_int := integrable_loss_of_abs_le (Q := P_true) (hf_meas x) (hf_bound x)
    have hQ_int := integrable_loss_of_abs_le (Q := Q) (hf_meas x) (hf_bound x)
    have hlip_bd := lipschitz_expectation_bound hc_meas hc_nonneg hP_int hQ_int hLf
      (hf_lip x) hfin
    rw [trueRisk_apply, trueRisk_apply]
    exact hlip_bd.trans (mul_le_mul_of_nonneg_left hW_toReal hLf)
  have hres := erm_shift_from_risk_bound hN h_indep h_law hf_meas hM hf_bound hshift hERM hδ
  simpa only [← mul_assoc] using hres

/-- Shifted ERM generalization bound phrased using `P_samp.map (ξHat 0)` and `IdentDistrib`. -/
theorem erm_shift_generalization_bound_of_identDistrib {Ξ X Ω : Type*} [MeasurableSpace Ξ]
    [Fintype X] [Nonempty X] [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {ξHat : Fin N → Ω → Ξ} (h_meas : ∀ k : Fin N, Measurable (ξHat k))
    (h_indep : iIndepFun ξHat P_samp)
    (h_ident : ∀ k : Fin N, IdentDistrib (ξHat k) (ξHat ⟨0, hN⟩) P_samp P_samp)
    {f : X → Ξ → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ : Ξ, |f x ξ| ≤ M)
    {c : Ξ → Ξ → ℝ} (hc_meas : Measurable (fun p : Ξ × Ξ ↦ c p.1 p.2))
    (hc_nonneg : ∀ ξ ζ : Ξ, 0 ≤ c ξ ζ)
    {Lf : ℝ} (hLf : 0 ≤ Lf) (hf_lip : ∀ x : X, ∀ ξ ζ : Ξ, |f x ξ - f x ζ| ≤ Lf * c ξ ζ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (hW : wdroTransportDist c (P_samp.map (ξHat ⟨0, hN⟩)) Q ≤ ENNReal.ofReal ϱ)
    {xERM : Ω → X} (hERM : ∀ ω : Ω, ∀ x : X, empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P_samp.real {ω : Ω | trueRisk Q f (xERM ω) - optTrueRisk Q f ≤
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N) + 2 * Lf * ϱ} := by
  have : IsProbabilityMeasure (P_samp.map (ξHat ⟨0, hN⟩)) :=
    ⟨by rw [Measure.map_apply (h_meas ⟨0, hN⟩) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h_law : ∀ k : Fin N, HasLaw (ξHat k) (P_samp.map (ξHat ⟨0, hN⟩)) P_samp := fun k ↦
    ⟨(h_meas k).aemeasurable, (h_ident k).map_eq⟩
  exact erm_shift_generalization_bound hN h_indep h_law hf_meas hM hf_bound hc_meas hc_nonneg
    hLf hf_lip hϱ hW hERM hδ

/-- Shifted ERM generalization bound on a compact scenario set `Xi ⊂ ℝ^d` under
`HasQuadraticCostBounds Xi c μ Lc`, when `P_true` and `Q` are supported on `Xi` and `f(x, ·)` is
bounded by `M` and Euclidean `Lf`-Lipschitz on `Xi`. -/
theorem erm_shift_generalization_bound_of_hasQuadraticCostBounds {d : ℕ} {X Ω : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {Xi : Set (EuclideanSpace ℝ (Fin d))} (hXi : IsCompact Xi)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {P_true Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P_true] [IsProbabilityMeasure Q]
    (hP_supp : P_true Xiᶜ = 0) (hQ_supp : Q Xiᶜ = 0)
    {ξHat : Fin N → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun ξHat P_samp)
    (h_law : ∀ k : Fin N, HasLaw (ξHat k) P_true P_samp)
    {f : X → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ ∈ Xi, |f x ξ| ≤ M)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lc : ℝ}
    (hcost : HasQuadraticCostBounds Xi c μ Lc)
    (hc_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      c p.1 p.2))
    {Lf : ℝ} (hLf : 0 ≤ Lf)
    (hf_lip : ∀ x : X, ∀ ξ ∈ Xi, ∀ ζ ∈ Xi, |f x ξ - f x ζ| ≤ Lf * ‖ξ - ζ‖)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (hW : wdroTransportDist c P_true Q ≤ ENNReal.ofReal ϱ)
    {xERM : Ω → X} (hERM : ∀ ω : Ω, ∀ x : X, empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤ P_samp.real {ω : Ω | trueRisk Q f (xERM ω) - optTrueRisk Q f ≤
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / α) / N) +
        2 * Lf * Real.sqrt (ϱ / μ)} := by
  classical
  have hXi_meas : MeasurableSet Xi := hXi.isClosed.measurableSet
  let f' : X → EuclideanSpace ℝ (Fin d) → ℝ := fun x ξ ↦ if ξ ∈ Xi then f x ξ else 0
  have hf'_meas : ∀ x : X, Measurable (f' x) := fun x ↦
    (hf_meas x).ite hXi_meas measurable_const
  have hf'_bound : ∀ x : X, ∀ ξ : EuclideanSpace ℝ (Fin d), |f' x ξ| ≤ M := by
    intro x ξ
    dsimp [f']
    split_ifs with hξ
    · exact hf_bound x ξ hξ
    · simpa [abs_zero] using hM
  let t : ℝ := M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / α) / N)
  have hunif := erm_uniform_convergence hN h_indep h_law hf'_meas hM hf'_bound hα
  let E : Set Ω := {ω : Ω | ∀ x : X, |empRisk ξHat f' ω x - trueRisk P_true f' x| ≤ t}
  let S : Set Ω := {ω : Ω | ∀ k : Fin N, ξHat k ω ∈ Xi}
  have hS_compl_null : P_samp Sᶜ = 0 := by
    have hSc_eq : Sᶜ = ⋃ k : Fin N, {ω : Ω | ξHat k ω ∉ Xi} := by
      ext ω
      simp [S]
    rw [hSc_eq]
    refine measure_iUnion_null fun k ↦ ?_
    have hpre : {ω : Ω | ξHat k ω ∉ Xi} = (ξHat k) ⁻¹' Xiᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (h_law k).aemeasurable hXi_meas.compl,
      (h_law k).map_eq, hP_supp]
  have hS_compl_real : P_samp.real Sᶜ = 0 := by
    simp [Measure.real, hS_compl_null]
  have hE_le_inter : P_samp.real E ≤ P_samp.real (E ∩ S) := by
    have hsub_union : E ⊆ (E ∩ S) ∪ Sᶜ := fun ω hω ↦ by
      by_cases hS : ω ∈ S
      · left; exact ⟨hω, hS⟩
      · right; exact hS
    calc P_samp.real E
        ≤ P_samp.real ((E ∩ S) ∪ Sᶜ) := measureReal_mono hsub_union
      _ ≤ P_samp.real (E ∩ S) + P_samp.real Sᶜ := measureReal_union_le _ _
      _ = P_samp.real (E ∩ S) := by rw [hS_compl_real, add_zero]
  have hP_ae : ∀ᵐ ξ ∂P_true, ξ ∈ Xi := by
    rw [ae_iff]
    exact hP_supp
  have htrue_eq : ∀ x : X, trueRisk P_true f' x = trueRisk P_true f x := fun x ↦ by
    rw [trueRisk_apply, trueRisk_apply]
    exact integral_congr_ae (hP_ae.mono fun ξ hξ ↦ ite_eq_left hξ)
  have hW_toReal : (wdroTransportDist c P_true Q).toReal ≤ ϱ := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
    rwa [ENNReal.toReal_ofReal hϱ] at hle
  let η : ℝ := Lf * Real.sqrt (ϱ / μ)
  have hshift : ∀ x : X, |trueRisk P_true f x - trueRisk Q f x| ≤ η := by
    intro x
    have hlip_bd := lipschitz_expectation_bound_of_hasQuadraticCostBounds hXi hcost hc_meas
      hP_supp hQ_supp hLf (hf_lip x)
    rw [trueRisk_apply, trueRisk_apply]
    calc |∫ ξ, f x ξ ∂P_true - ∫ ζ, f x ζ ∂Q|
        ≤ (Lf / Real.sqrt μ) * Real.sqrt (wdroTransportDist c P_true Q).toReal := hlip_bd
      _ ≤ (Lf / Real.sqrt μ) * Real.sqrt ϱ :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW_toReal)
            (div_nonneg hLf (Real.sqrt_nonneg μ))
      _ = η := by
          dsimp [η]
          rw [Real.sqrt_div hϱ]
          ring
  obtain ⟨xQ, hxQ⟩ := exists_optTrueRisk_eq Q f
  have hsub : E ∩ S ⊆ {ω : Ω | trueRisk Q f (xERM ω) - optTrueRisk Q f ≤ 2 * t + 2 * η} := by
    intro ω ⟨hωE, hωS⟩
    have hemp_eq : ∀ x : X, empRisk ξHat f' ω x = empRisk ξHat f ω x := fun x ↦ by
      simp only [empRisk_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact ite_eq_left (hωS k)
    have hω : ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t := fun x ↦ by
      rw [← hemp_eq x, ← htrue_eq x]
      exact hωE x
    have hs1 := (abs_le.mp (hshift (xERM ω))).1
    have hs2 := (abs_le.mp (hshift xQ)).2
    have hu1 := (abs_le.mp (hω (xERM ω))).1
    have hu2 := (abs_le.mp (hω xQ)).2
    have he := hERM ω xQ
    simp only [Set.mem_ofPred_eq] at *
    linarith [hxQ]
  have h_eq : 2 * t + 2 * η =
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / α) / N) +
        2 * Lf * Real.sqrt (ϱ / μ) := by
    dsimp [t, η]
    ring
  rw [← h_eq]
  exact hunif.2.trans (hE_le_inter.trans (measureReal_mono hsub))

end ERMShiftGeneralization

end Papers.arxiv_2607_11460

end

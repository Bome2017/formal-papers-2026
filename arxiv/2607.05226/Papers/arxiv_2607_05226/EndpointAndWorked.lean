module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin
   Gao, "The Exact Worst-Case Tail Probability under Bounded Kurtosis", arXiv:2607.05226,
   https://arxiv.org/abs/2607.05226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05226.MainMap

import PaperLib.Probability.Moments.FourthMomentDeviation
import Papers.arxiv_2607_05226.Attainment

/-!
# The `t = 0` Endpoint, Equality-Constrained Kurtosis Class, and Worked Instances

Formalization of the `t = 0` endpoint proposition (`prop:endpoint`), the equality-constrained
fourth-moment class characterization (`prop:eqclass`), and the three worked numerical instances
(`app:worked`) from *The Exact Worst-Case Tail Probability under Bounded Kurtosis*
(`arXiv:2607.05226`), proved under standard Lean axioms inside `Papers.arxiv_2607_05226`:

1. **`t = 0` endpoint (`prop:endpoint`)**:
   - `endpointWitness`: the explicit three-point extremal probability law on `{-c₀, 0, b₀}` with
     `b₀ = √(2κ / 3)` and `c₀ = b₀(1 + √3) / 2` for `κ ≥ κ^{**} = (3√3 - 3) / 2`, together with
     `endpointWitness_mem_boundedKurtosisEqClass` and `endpointWitness_real_Ici_zero`.
   - `prop_endpoint_ge`: exact attainment `tailSupOne 0 κ = endpointValue κ` for `κ ≥ κ^{**}`.
   - `prop_endpoint_le_small_kappa` and
     `tendsto_tailSupOne_nhdsWithin_zero_of_le_endpointKappaStar`: constancy
     `tailSupOne t κ = plateauValue κ` on `(0, b(κ)]` and right-hand limit
     `V₁(0⁺, κ) = plateauValue κ` for `1 ≤ κ ≤ κ^{**}`.
   - `prop_endpoint`: combined statement including boundary agreement at `κ = κ^{**}`.
2. **Equality-constrained class (`prop:eqclass`)**:
   - `prop_eqclass_sup`: `tailSupOneEq t κ = tailSupOne t κ` for all `0 < t` and `1 ≤ κ`, proved
     via convex mixtures with small-scale Cantelli extremal laws.
   - Attainment characterizations on `boundedKurtosisEqClass κ` in Regimes II, IIIa, IIIb, and on
     the tongue boundary `t = b(κ) ∨ t = c(κ)`, together with non-attainment in the tongue
     interior `b(κ) < t < c(κ)`.
3. **Worked numerical instances (`app:worked`)**:
   - `worked_regimeII_two_three`: Regime II at `(t, κ) = (2, 3)` (`tailSupOne 2 3 = 2 / 11`).
   - `worked_regimeI_two_six`: Regime I at `(t, κ) = (2, 6)` (`tailSupOne 2 6 = 1 / 5`).
   - `worked_regimeIIIa_half_five_fourths`: Regime IIIa at `(t, κ) = (1 / 2, 5 / 4)`
     (`tailSupOne (1 / 2) (5 / 4) = 1 / 2 + √17 / 34`).

## Main declarations

- `Papers.arxiv_2607_05226.endpointWitness`,
  `Papers.arxiv_2607_05226.endpointWitness_mem_boundedKurtosisEqClass`,
  `Papers.arxiv_2607_05226.endpointWitness_real_Ici_zero`,
  `Papers.arxiv_2607_05226.prop_endpoint_ge`,
  `Papers.arxiv_2607_05226.prop_endpoint_le_small_kappa`,
  `Papers.arxiv_2607_05226.tendsto_tailSupOne_nhdsWithin_zero_of_le_endpointKappaStar`,
  `Papers.arxiv_2607_05226.prop_endpoint`.
- `Papers.arxiv_2607_05226.prop_eqclass_sup`,
  `Papers.arxiv_2607_05226.exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeII`,
  `Papers.arxiv_2607_05226.exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeIIIa`,
  `Papers.arxiv_2607_05226.exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeIIIb`,
  `Papers.arxiv_2607_05226.exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_tongue_boundary`,
  `Papers.arxiv_2607_05226.not_exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_tongue_interior`,
  `Papers.arxiv_2607_05226.prop_eqclass`.
- `Papers.arxiv_2607_05226.worked_regimeII_two_three`,
  `Papers.arxiv_2607_05226.worked_regimeI_two_six`,
  `Papers.arxiv_2607_05226.worked_regimeIIIa_half_five_fourths`.

## Source correspondence

- `sections/3_results.tex`: `\label{prop:endpoint}` (lines 220–230).
- `sections/9_appendix.tex`: `\label{app:endpointpf}`
  (lines 332–359).
- `sections/9d_eqclass.tex`: `\label{prop:eqclass}` (lines 7–39).
- `sections/9b_worked.tex`: `\label{app:worked}` (lines 1–101).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_05226

/-! ### The `t = 0` endpoint (`prop:endpoint`) -/

section Endpoint

private lemma endpoint_witness_identities {κ : ℝ} (hκ : endpointKappaStar ≤ κ) :
    let b₀ := Real.sqrt (2 * κ / 3)
    let c₀ := b₀ * (1 + Real.sqrt 3) / 2
    let μ₀ := 1 / (b₀ + c₀)
    let wp := μ₀ / b₀
    let wm := μ₀ / c₀
    let w₀ := 1 - wp - wm
    0 < b₀ ∧ 0 < c₀ ∧ 0 ≤ wm ∧ 0 ≤ w₀ ∧ 0 ≤ wp ∧ wm + w₀ + wp = 1 ∧
      wm * (-c₀) + w₀ * 0 + wp * b₀ = 0 ∧
      wm * (-c₀) ^ 2 + w₀ * 0 ^ 2 + wp * b₀ ^ 2 = 1 ∧
      wm * (-c₀) ^ 4 + w₀ * 0 ^ 4 + wp * b₀ ^ 4 = κ ∧
      w₀ + wp = endpointValue κ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans (one_lt_endpointKappaStar.trans_le hκ)
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set b₀ := Real.sqrt (2 * κ / 3)
  set c₀ := b₀ * (1 + Real.sqrt 3) / 2
  set μ₀ := 1 / (b₀ + c₀)
  set wp := μ₀ / b₀
  set wm := μ₀ / c₀
  set w₀ := 1 - wp - wm
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (by positivity)
  have hb₀_sq : b₀ ^ 2 = 2 * κ / 3 := Real.sq_sqrt (by positivity)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hsum_pos : b₀ + c₀ ≠ 0 := (add_pos hb₀_pos hc₀_pos).ne'
  have hμ₀_pos : 0 < μ₀ := by dsimp only [μ₀]; positivity
  have hwp_pos : 0 < wp := div_pos hμ₀_pos hb₀_pos
  have hwm_pos : 0 < wm := div_pos hμ₀_pos hc₀_pos
  have hbc_eq : b₀ * c₀ = κ * (1 + Real.sqrt 3) / 3 := by
    have h1 : b₀ * c₀ = b₀ ^ 2 * ((1 + Real.sqrt 3) / 2) := by dsimp only [c₀]; ring
    rw [h1, hb₀_sq]; ring
  have hbc_ge : 1 ≤ b₀ * c₀ := by
    have hstar : endpointKappaStar * (1 + Real.sqrt 3) / 3 = 1 := by
      rw [endpointKappaStar_def]; ring_nf; rw [hr3_sq]; ring
    have hmon : endpointKappaStar * (1 + Real.sqrt 3) / 3 ≤ κ * (1 + Real.sqrt 3) / 3 := by
      have hfac : 0 ≤ (1 + Real.sqrt 3) / 3 := by positivity
      linarith [mul_le_mul_of_nonneg_right hκ hfac]
    linarith [hbc_eq]
  have hw_sum : wp + wm = 1 / (b₀ * c₀) := by
    dsimp only [wp, wm, μ₀]
    field_simp [hb₀_pos.ne', hc₀_pos.ne', hsum_pos]
    ring
  have hw₀_nn : 0 ≤ w₀ := by
    have hinv : 1 / (b₀ * c₀) ≤ 1 := (div_le_one (mul_pos hb₀_pos hc₀_pos)).mpr hbc_ge
    dsimp only [w₀]; linarith
  have hm1 : wm * (-c₀) + w₀ * 0 + wp * b₀ = 0 := by
    have hc_cancel : wm * (-c₀) = -μ₀ := by dsimp only [wm]; field_simp [hc₀_pos.ne']
    have hb_cancel : wp * b₀ = μ₀ := by dsimp only [wp]; field_simp [hb₀_pos.ne']
    linarith [show w₀ * 0 = 0 by ring]
  have hm2 : wm * (-c₀) ^ 2 + w₀ * 0 ^ 2 + wp * b₀ ^ 2 = 1 := by
    calc wm * (-c₀) ^ 2 + w₀ * 0 ^ 2 + wp * b₀ ^ 2
          = (μ₀ / c₀) * c₀ ^ 2 + (μ₀ / b₀) * b₀ ^ 2 := by dsimp only [wm, wp]; ring
        _ = μ₀ * (b₀ + c₀) := by field_simp [hb₀_pos.ne', hc₀_pos.ne']; ring
        _ = 1 := by dsimp only [μ₀]; exact one_div_mul_cancel hsum_pos
  have hm4 : wm * (-c₀) ^ 4 + w₀ * 0 ^ 4 + wp * b₀ ^ 4 = κ := by
    have hcube : c₀ ^ 3 + b₀ ^ 3 = (b₀ + c₀) * (b₀ ^ 2 - b₀ * c₀ + c₀ ^ 2) := by ring
    have hquad : b₀ ^ 2 - b₀ * c₀ + c₀ ^ 2 = κ := by
      have h1 : b₀ ^ 2 - b₀ * c₀ + c₀ ^ 2 =
          b₀ ^ 2 * (1 - (1 + Real.sqrt 3) / 2 + ((1 + Real.sqrt 3) / 2) ^ 2) := by
        dsimp only [c₀]; ring
      rw [h1, hb₀_sq]; ring_nf; rw [hr3_sq]; ring
    calc wm * (-c₀) ^ 4 + w₀ * 0 ^ 4 + wp * b₀ ^ 4
          = (μ₀ / c₀) * c₀ ^ 4 + (μ₀ / b₀) * b₀ ^ 4 := by dsimp only [wm, wp]; ring
        _ = μ₀ * (c₀ ^ 3 + b₀ ^ 3) := by field_simp [hb₀_pos.ne', hc₀_pos.ne']
        _ = μ₀ * ((b₀ + c₀) * (b₀ ^ 2 - b₀ * c₀ + c₀ ^ 2)) := by rw [hcube]
        _ = (μ₀ * (b₀ + c₀)) * κ := by rw [hquad]; ring
        _ = κ := by dsimp only [μ₀]; rw [one_div_mul_cancel hsum_pos, one_mul]
  have htail : w₀ + wp = endpointValue κ := by
    have hw_tail : w₀ + wp = 1 - wm := by dsimp only [w₀]; ring
    have hden_id : (b₀ + c₀) * c₀ = κ * (3 + 2 * Real.sqrt 3) / 3 := by
      have h1 : (b₀ + c₀) * c₀ =
          b₀ ^ 2 * ((1 + (1 + Real.sqrt 3) / 2) * ((1 + Real.sqrt 3) / 2)) := by
        dsimp only [c₀]; ring
      rw [h1, hb₀_sq]; ring_nf; rw [hr3_sq]; ring
    have hden_pos : 0 < κ * (3 + 2 * Real.sqrt 3) := by positivity
    have hwm_eq : wm = (2 * Real.sqrt 3 - 3) / κ := by
      calc wm = ((b₀ + c₀) * c₀)⁻¹ := by
            dsimp only [wm, μ₀]; field_simp [hc₀_pos.ne', hsum_pos]
        _ = (κ * (3 + 2 * Real.sqrt 3) / 3)⁻¹ := by rw [hden_id]
        _ = (2 * Real.sqrt 3 - 3) / κ := by
            field_simp [hden_pos.ne', hκ_pos.ne']; ring_nf; rw [hr3_sq]; ring
    rw [hw_tail, hwm_eq, endpointValue_def]
  exact ⟨hb₀_pos, hc₀_pos, hwm_pos.le, hw₀_nn, hwp_pos.le, by ring, hm1, hm2, hm4, htail⟩

/-- Explicit three-point extremal probability measure on `{-c₀, 0, b₀}` attaining the `t = 0`
endpoint bound `endpointValue κ` for `endpointKappaStar ≤ κ`. -/
noncomputable def endpointWitness (κ : ℝ) (hκ : endpointKappaStar ≤ κ) : ProbabilityMeasure ℝ :=
  let b₀ := Real.sqrt (2 * κ / 3)
  let c₀ := b₀ * (1 + Real.sqrt 3) / 2
  let μ₀ := 1 / (b₀ + c₀)
  let wp := μ₀ / b₀
  let wm := μ₀ / c₀
  let w₀ := 1 - wp - wm
  have hw := endpoint_witness_identities hκ
  threePointProb wm w₀ wp (-c₀) 0 b₀ hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1

/-- Definitional unfolding of `endpointWitness` as a Borel measure. -/
lemma endpointWitness_def (κ : ℝ) (hκ : endpointKappaStar ≤ κ) :
    (endpointWitness κ hκ : Measure ℝ) =
      let b₀ := Real.sqrt (2 * κ / 3)
      let c₀ := b₀ * (1 + Real.sqrt 3) / 2
      let μ₀ := 1 / (b₀ + c₀)
      let wp := μ₀ / b₀
      let wm := μ₀ / c₀
      let w₀ := 1 - wp - wm
      ENNReal.ofReal wm • Measure.dirac (-c₀) +
        ENNReal.ofReal w₀ • Measure.dirac 0 +
        ENNReal.ofReal wp • Measure.dirac b₀ := by
  rw [endpointWitness]; rfl

/-- For `endpointKappaStar ≤ κ`, `endpointWitness κ hκ` belongs to `boundedKurtosisEqClass κ`. -/
theorem endpointWitness_mem_boundedKurtosisEqClass (κ : ℝ) (hκ : endpointKappaStar ≤ κ) :
    endpointWitness κ hκ ∈ boundedKurtosisEqClass κ := by
  rcases endpoint_witness_identities hκ with
    ⟨_, _, hwm, hw₀, hwp, hsum, hm1, hm2, hm4, _⟩
  have heq : endpointWitness κ hκ =
      threePointProb _ _ _ _ 0 _ hwm hw₀ hwp hsum :=
    ProbabilityMeasure.toMeasure_injective rfl
  rw [heq]
  exact threePointProb_mem_boundedKurtosisEqClass hwm hw₀ hwp hsum hm1 hm2 hm4

/-- Upper-tail probability of `Set.Ici 0` under `endpointWitness κ hκ` equals `endpointValue κ`. -/
theorem endpointWitness_real_Ici_zero (κ : ℝ) (hκ : endpointKappaStar ≤ κ) :
    (endpointWitness κ hκ : Measure ℝ).real (Set.Ici 0) = endpointValue κ := by
  rcases endpoint_witness_identities hκ with
    ⟨hb₀_pos, _, hwm, hw₀, hwp, hsum, _, _, _, htail⟩
  have heq : endpointWitness κ hκ =
      threePointProb _ _ _ _ 0 _ hwm hw₀ hwp hsum :=
    ProbabilityMeasure.toMeasure_injective rfl
  rw [heq, threePointProb_real_Ici_of_lt_le_le hwm hw₀ hwp hsum (by linarith) le_rfl hb₀_pos.le,
    htail]

/-- **Endpoint exact value (`prop:endpoint`, `κ ≥ κ^{**}`)**: for `endpointKappaStar ≤ κ`,
`tailSupOne 0 κ = endpointValue κ`. -/
theorem prop_endpoint_ge {κ : ℝ} (hκ : endpointKappaStar ≤ κ) :
    tailSupOne 0 κ = endpointValue κ := by
  have hub : tailSupOne 0 κ ≤ endpointValue κ :=
    tailSupOne_zero_le_endpointValue (one_lt_endpointKappaStar.le.trans hκ)
  have hlb : endpointValue κ ≤ tailSupOne 0 κ := by
    rw [← endpointWitness_real_Ici_zero κ hκ]
    exact measureReal_Ici_le_tailSupOne
      (boundedKurtosisEqClass_subset κ (endpointWitness_mem_boundedKurtosisEqClass κ hκ))
  exact le_antisymm hub hlb

/-- **Endpoint plateau constancy (`prop:endpoint`, `1 ≤ κ ≤ κ^{**}`)**: for `1 ≤ κ ≤ κ^{**}` and
every `0 < t ≤ b(κ)`, `tailSupOne t κ = plateauValue κ`. -/
theorem prop_endpoint_le_small_kappa {κ : ℝ} (hκ1 : 1 ≤ κ) (hκ2 : κ ≤ endpointKappaStar)
    {t : ℝ} (ht0 : 0 < t) (htb : t ≤ tongueLeft κ) :
    tailSupOne t κ = plateauValue κ := by
  rcases eq_or_lt_of_le hκ1 with rfl | hκ_gt
  · have hb1 : tongueLeft 1 = 1 := by
      rw [tongueLeft_def, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hp1 : plateauValue 1 = 1 / 2 := by
      rw [plateauValue_def]; norm_num
    rw [hb1] at htb
    rw [tailSupOne_kappa_one ht0, ite_eq_left_iff.mpr fun h ↦ absurd htb h, hp1]
  · have hkp : κ ≤ plateauKappaMax := hκ2.trans endpointKappaStar_lt_plateauKappaMax.le
    have htau : plateauLeft κ ≤ 0 := (plateauLeft_le_zero_iff hκ1).mpr hκ2
    exact tailSupOne_eq_of_regimeIIIa hκ_gt hkp ht0 (max_le (htau.trans ht0.le) ht0.le) htb

/-- **Endpoint right-hand limit (`prop:endpoint`, `1 ≤ κ ≤ κ^{**}`)**: for `1 ≤ κ ≤ κ^{**}`,
`tailSupOne t κ → plateauValue κ` as `t → 0⁺`. -/
theorem tendsto_tailSupOne_nhdsWithin_zero_of_le_endpointKappaStar {κ : ℝ} (hκ1 : 1 ≤ κ)
    (hκ2 : κ ≤ endpointKappaStar) :
    Tendsto (fun t ↦ tailSupOne t κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (plateauValue κ)) := by
  have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), tailSupOne t κ = plateauValue κ := by
    have hmem : Set.Ioo 0 (tongueLeft κ) ∈ nhdsWithin 0 (Set.Ioi 0) := by
      rw [← Set.Ioi_inter_Iio]
      exact inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (tongueLeft_pos hκ1))
    filter_upwards [hmem] with t ht
    exact prop_endpoint_le_small_kappa hκ1 hκ2 ht.1 ht.2.le
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Proposition (`prop:endpoint`, the `t = 0` endpoint)**: characterizes `tailSupOne 0 κ` for
`κ ≥ κ^{**}`, the right-hand limit `V₁(0⁺, κ)` for `1 ≤ κ ≤ κ^{**}`, and their agreement
`1 / √3` at `κ = κ^{**}`. -/
theorem prop_endpoint :
    (∀ {κ : ℝ}, endpointKappaStar ≤ κ → tailSupOne 0 κ = endpointValue κ) ∧
    (∀ {κ : ℝ}, 1 ≤ κ → κ ≤ endpointKappaStar →
      Tendsto (fun t ↦ tailSupOne t κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (plateauValue κ))) ∧
    (endpointValue endpointKappaStar = 1 / Real.sqrt 3 ∧
      plateauValue endpointKappaStar = 1 / Real.sqrt 3) :=
  ⟨fun hκ ↦ prop_endpoint_ge hκ,
   fun hκ1 hκ2 ↦ tendsto_tailSupOne_nhdsWithin_zero_of_le_endpointKappaStar hκ1 hκ2,
   ⟨endpointValue_endpointKappaStar, plateauValue_endpointKappaStar⟩⟩

end Endpoint

/-! ### The equality-constrained fourth-moment class (`prop:eqclass`) -/

section EqClass

private noncomputable def convexMixProb (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ₁ μ₂ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 - ε) • (μ₁ : Measure ℝ) + ENNReal.ofReal ε • (μ₂ : Measure ℝ), ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]⟩⟩

private lemma toMeasure_convexMixProb {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ₁ μ₂ : ProbabilityMeasure ℝ) :
    (convexMixProb ε hε0 hε1 μ₁ μ₂ : Measure ℝ) =
      ENNReal.ofReal (1 - ε) • (μ₁ : Measure ℝ) + ENNReal.ofReal ε • (μ₂ : Measure ℝ) := rfl

private lemma convexMixProb_real_apply {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ₁ μ₂ : ProbabilityMeasure ℝ) (S : Set ℝ) :
    (convexMixProb ε hε0 hε1 μ₁ μ₂ : Measure ℝ).real S =
      (1 - ε) * (μ₁ : Measure ℝ).real S + ε * (μ₂ : Measure ℝ).real S := by
  rw [measureReal_def, toMeasure_convexMixProb]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ENNReal.toReal_ofReal hε0,
    ← measureReal_def]

private lemma memLp_id_convexMixProb_four {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {μ₁ μ₂ : ProbabilityMeasure ℝ} (h₁ : MemLp (id : ℝ → ℝ) 4 (μ₁ : Measure ℝ))
    (h₂ : MemLp (id : ℝ → ℝ) 4 (μ₂ : Measure ℝ)) :
    MemLp (id : ℝ → ℝ) 4 (convexMixProb ε hε0 hε1 μ₁ μ₂ : Measure ℝ) := by
  rw [toMeasure_convexMixProb]
  exact (h₁.smul_measure ENNReal.ofReal_ne_top).add_measure (h₂.smul_measure ENNReal.ofReal_ne_top)

private lemma integral_convexMixProb {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {μ₁ μ₂ : ProbabilityMeasure ℝ} {f : ℝ → ℝ}
    (hf₁ : Integrable f (μ₁ : Measure ℝ)) (hf₂ : Integrable f (μ₂ : Measure ℝ)) :
    ∫ x, f x ∂(convexMixProb ε hε0 hε1 μ₁ μ₂ : Measure ℝ) =
      (1 - ε) * ∫ x, f x ∂(μ₁ : Measure ℝ) + ε * ∫ x, f x ∂(μ₂ : Measure ℝ) := by
  rw [toMeasure_convexMixProb,
    integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
      (hf₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε1), ENNReal.toReal_ofReal hε0,
    smul_eq_mul, smul_eq_mul]

private lemma convexMixProb_mem_boundedKurtosisEqClass {ε κ₁ κ₂ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {μ₁ μ₂ : ProbabilityMeasure ℝ} (h₁ : μ₁ ∈ boundedKurtosisEqClass κ₁)
    (h₂ : μ₂ ∈ boundedKurtosisEqClass κ₂) :
    convexMixProb ε hε0 hε1 μ₁ μ₂ ∈ boundedKurtosisEqClass ((1 - ε) * κ₁ + ε * κ₂) := by
  rw [mem_boundedKurtosisEqClass_iff] at h₁ h₂ ⊢
  refine ⟨memLp_id_convexMixProb_four hε0 hε1 h₁.1 h₂.1, ?_, ?_, ?_⟩
  · rw [integral_convexMixProb (f := fun x : ℝ ↦ x) hε0 hε1 (integrable_of_memLp_four h₁.1)
      (integrable_of_memLp_four h₂.1), h₁.2.1, h₂.2.1]; ring
  · rw [integral_convexMixProb (f := fun x : ℝ ↦ x ^ 2) hε0 hε1
      (integrable_sq_of_memLp_four h₁.1) (integrable_sq_of_memLp_four h₂.1),
      h₁.2.2.1, h₂.2.2.1]; ring
  · rw [integral_convexMixProb (f := fun x : ℝ ↦ x ^ 4) hε0 hε1
      (integrable_pow_four_of_memLp_four h₁.1) (integrable_pow_four_of_memLp_four h₂.1),
      h₁.2.2.2, h₂.2.2.2]

private lemma cantelliExtremalMeasure_real_Ici_of_lt {β t : ℝ} (hβ : 0 < β) (hβt : β < t) :
    (cantelliExtremalMeasure 1 β).real (Set.Ici t) = 0 := by
  have hneg : -1 / β < t := by
    have : -1 / β < 0 := div_neg_of_neg_of_pos (by norm_num) hβ
    linarith
  rw [cantelliExtremalMeasure_def]
  exact bernoulliMeasure_real_apply_of_notMem_of_notMem _ measurableSet_Ici
    (not_le.mpr hβt) (not_le.mpr hneg)

/-- **Equality-constrained supremum (`prop:eqclass`, first claim)**: for every `0 < t` and
`1 ≤ κ`, `tailSupOneEq t κ = tailSupOne t κ`. -/
theorem prop_eqclass_sup {t κ : ℝ} (ht : 0 < t) (hκ : 1 ≤ κ) :
    tailSupOneEq t κ = tailSupOne t κ := by
  apply le_antisymm (tailSupOneEq_le_tailSupOne t κ)
  obtain ⟨μ, hμ, hμ_tail⟩ := exists_mem_boundedKurtosisClass_tailSupOne_eq (t := t) hκ
  set κ' := ∫ x, x ^ 4 ∂(μ : Measure ℝ)
  have hκ'_ge : 1 ≤ κ' := one_le_fourthMoment_of_mem_boundedKurtosisClass hμ
  have hκ'_le : κ' ≤ κ := (mem_boundedKurtosisClass_iff.mp hμ).2.2.2
  rcases eq_or_lt_of_le hκ'_le with hκ'_eq | hκ'_lt
  · have hμ_eq : μ ∈ boundedKurtosisEqClass κ :=
      ⟨(mem_boundedKurtosisClass_iff.mp hμ).1, (mem_boundedKurtosisClass_iff.mp hμ).2.1,
        (mem_boundedKurtosisClass_iff.mp hμ).2.2.1, hκ'_eq⟩
    rw [← hμ_tail]
    exact measureReal_Ici_le_tailSupOneEq hμ_eq
  · by_contra hlt
    push Not at hlt
    set δ := tailSupOne t κ - tailSupOneEq t κ
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hV_pos : 0 < tailSupOne t κ := lt_of_le_of_lt (tailSupOneEq_nonneg t κ) hlt
    have hgap_pos : 0 < (κ - κ') * t ^ 2 / 2 := by positivity
    have hstep_pos : 0 < δ / (2 * tailSupOne t κ) := by positivity
    set ε := min (1 / 2) (min ((κ - κ') * t ^ 2 / 2) (δ / (2 * tailSupOne t κ)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min hgap_pos hstep_pos)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_one : ε ≤ 1 := by linarith
    have hε_gap : ε ≤ (κ - κ') * t ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_step : ε ≤ δ / (2 * tailSupOne t κ) := (min_le_right _ _).trans (min_le_right _ _)
    set K := (κ - (1 - ε) * κ') / ε
    have hK_num : κ - (1 - ε) * κ' = (κ - κ') + ε * κ' := by ring
    have hK_gt : 1 < K := by
      rw [one_lt_div hε_pos, hK_num]
      nlinarith
    set β := tongueLeft K
    have hβ_pos : 0 < β := tongueLeft_pos hK_gt.le
    have hβ_lt : β < t := by
      have hc_pos : 0 < tongueRight K := zero_lt_one.trans (one_lt_tongueRight_of_one_lt hK_gt)
      have hbc : β * tongueRight K = 1 := tongueLeft_mul_tongueRight hK_gt.le
      have hc_sq : K ≤ tongueRight K ^ 2 := tongueRight_sq_ge_kappa hK_gt.le
      have hKt2 : 1 < K * t ^ 2 := by
        have h1 : K * t ^ 2 = ((κ - (1 - ε) * κ') * t ^ 2) / ε := by
          dsimp only [K]; ring
        have hrem : 0 < ε * κ' * t ^ 2 := by positivity
        rw [h1, one_lt_div hε_pos, hK_num]
        linarith [show (κ - κ' + ε * κ') * t ^ 2 = (κ - κ') * t ^ 2 + ε * κ' * t ^ 2 by ring]
      have hβ_sq : β ^ 2 < t ^ 2 := by
        have hβ_eq : β = 1 / tongueRight K := eq_one_div_of_mul_eq_one_left hbc
        rw [hβ_eq, div_pow, one_pow, div_lt_iff₀ (sq_pos_of_pos hc_pos)]
        nlinarith
      nlinarith
    let ρ : ProbabilityMeasure ℝ := (cantelliExtremalMeasure 1 β).toProbabilityMeasure
    have hρ_eq : ρ ∈ boundedKurtosisEqClass K := by
      have h := cantelliExtremalMeasure_mem_boundedKurtosisEqClass hβ_pos
      rwa [cantelliKurtosis_tongueLeft hK_gt.le] at h
    have hμ_eq' : μ ∈ boundedKurtosisEqClass κ' :=
      ⟨(mem_boundedKurtosisClass_iff.mp hμ).1, (mem_boundedKurtosisClass_iff.mp hμ).2.1,
        (mem_boundedKurtosisClass_iff.mp hμ).2.2.1, rfl⟩
    let ν := convexMixProb ε hε_pos.le hε_le_one μ ρ
    have hν_eq : ν ∈ boundedKurtosisEqClass κ := by
      have hmix := convexMixProb_mem_boundedKurtosisEqClass hε_pos.le hε_le_one hμ_eq' hρ_eq
      have hmom : (1 - ε) * κ' + ε * K = κ := by
        dsimp only [K]; rw [mul_div_cancel₀ _ hε_pos.ne']; ring
      rwa [hmom] at hmix
    have hρ_tail : (ρ : Measure ℝ).real (Set.Ici t) = 0 := by
      change (cantelliExtremalMeasure 1 β).real (Set.Ici t) = 0
      exact cantelliExtremalMeasure_real_Ici_of_lt hβ_pos hβ_lt
    have hν_tail : (ν : Measure ℝ).real (Set.Ici t) = (1 - ε) * tailSupOne t κ := by
      rw [convexMixProb_real_apply, hμ_tail, hρ_tail]; ring
    have hν_le : (ν : Measure ℝ).real (Set.Ici t) ≤ tailSupOneEq t κ :=
      measureReal_Ici_le_tailSupOneEq hν_eq
    have hεV : ε * tailSupOne t κ ≤ δ / 2 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * tailSupOne t κ)).mp hε_step
      linarith
    linarith [show (1 - ε) * tailSupOne t κ = tailSupOne t κ - ε * tailSupOne t κ by ring]

/-- **Attainment in `boundedKurtosisEqClass κ` (Regime II)**: in Regime II, `tailSupOneEq t κ` is
attained by `regimeIIWitness`. -/
theorem exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeII {t κ : ℝ} (hκ : 1 ≤ κ)
    (ht : 0 < t) (htc : tongueRight κ ≤ t) (hne : ¬(t = 1 ∧ κ = 1)) :
    ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ := by
  rcases regimeIIWitness_mem_and_tail hκ ht htc hne with ⟨hμ_eq, hμ_tail⟩
  refine ⟨regimeIIWitness t κ hκ ht htc hne, hμ_eq, ?_⟩
  rw [hμ_tail, prop_eqclass_sup ht hκ, tailSupOne_eq_of_regimeII hκ ht htc hne]

/-- **Attainment in `boundedKurtosisEqClass κ` (Regime IIIa)**: in Regime IIIa, `tailSupOneEq t κ`
is attained by `regimeIIIaWitness`. -/
theorem exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeIIIa {t κ : ℝ} (hκ1 : 1 < κ)
    (hκ2 : κ ≤ plateauKappaMax) (ht0 : 0 < t) (htl : max (plateauLeft κ) 0 ≤ t)
    (htu : t ≤ tongueLeft κ) :
    ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ := by
  rcases regimeIIIaWitness_mem_and_tail hκ1.le ht0 htu with ⟨hμ_eq, hμ_tail⟩
  refine ⟨regimeIIIaWitness κ hκ1.le, hμ_eq, ?_⟩
  rw [hμ_tail, prop_eqclass_sup ht0 hκ1.le, tailSupOne_eq_of_regimeIIIa hκ1 hκ2 ht0 htl htu]

/-- **Attainment in `boundedKurtosisEqClass κ` (Regime IIIb)**: at any `(t, κ)` (`1 ≤ κ`)
admitting a solution to System `(S)`, `tailSupOneEq t κ` is attained in
`boundedKurtosisEqClass κ`. -/
theorem exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeIIIb
    {t κ w₀ w₁ w₂ k₂ lam₄ b c : ℝ} (hκ : 1 ≤ κ)
    (hS : SystemSSolution t κ w₀ w₁ w₂ k₂ lam₄ b c) :
    ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ := by
  have ht : 0 < t := hS.2.2.2.1
  rcases prop_IIIb hκ hS with ⟨_, ⟨hw₀, hw₁, hw₂, hsum, hμ_eq, hμ_tail⟩, ⟨hval, _⟩⟩
  refine ⟨threePointProb w₀ w₁ w₂ (-c) t b hw₀ hw₁ hw₂ hsum, hμ_eq, ?_⟩
  rw [hμ_tail, prop_eqclass_sup ht hκ, hval]

/-- **Attainment in `boundedKurtosisEqClass κ` (tongue boundary)**: at `t = tongueLeft κ` or
`t = tongueRight κ` (`1 ≤ κ`), `tailSupOneEq t κ` is attained by `cantelliExtremalMeasure 1 t`. -/
theorem exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_tongue_boundary {t κ : ℝ} (hκ : 1 ≤ κ)
    (ht : 0 < t) (hbnd : t = tongueLeft κ ∨ t = tongueRight κ) :
    ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ := by
  have hkc : cantelliKurtosis t = κ := by
    rcases hbnd with rfl | rfl
    · exact cantelliKurtosis_tongueLeft hκ
    · exact cantelliKurtosis_tongueRight hκ
  have hmem : (cantelliExtremalMeasure 1 t).toProbabilityMeasure ∈ boundedKurtosisEqClass κ := by
    have h := cantelliExtremalMeasure_mem_boundedKurtosisEqClass ht
    rwa [hkc] at h
  have htongue : tongueLeft κ ≤ t ∧ t ≤ tongueRight κ :=
    (tongue_equiv ht hκ).mp hkc.le
  refine ⟨(cantelliExtremalMeasure 1 t).toProbabilityMeasure, hmem, ?_⟩
  rw [Measure.coe_toProbabilityMeasure, prop_eqclass_sup ht hκ,
    tailSupOne_eq_of_regimeI hκ ht htongue.1 htongue.2]
  change (cantelliExtremalMeasure 1 t).real {x : ℝ | t ≤ x} = 1 / (1 + t ^ 2)
  rw [cantelliExtremalMeasure_real_Ici zero_le_one ht]

/-- **Non-attainment in `boundedKurtosisEqClass κ` (tongue interior)**: for `1 ≤ κ` and
`tongueLeft κ < t < tongueRight κ`, no law in `boundedKurtosisEqClass κ` attains
`tailSupOneEq t κ`. -/
theorem not_exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_tongue_interior {t κ : ℝ}
    (hκ : 1 ≤ κ) (ht : 0 < t) (hbt : tongueLeft κ < t) (htc : t < tongueRight κ) :
    ¬ ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ := by
  have hkc_lt : cantelliKurtosis t < κ := by
    have hkc_le : cantelliKurtosis t ≤ κ := (tongue_equiv ht hκ).mpr ⟨hbt.le, htc.le⟩
    refine lt_of_le_of_ne hkc_le fun hkc_eq ↦ ?_
    set b := tongueLeft κ; set c := tongueRight κ
    have hpos : 0 < (t + b) * (t + c) :=
      mul_pos (by linarith [tongueLeft_pos hκ]) (by linarith [one_le_tongueRight hκ])
    have hfac : t ^ 4 - (κ + 1) * t ^ 2 + 1 = ((t - b) * (t - c)) * ((t + b) * (t + c)) := by
      have hbc := tongueLeft_mul_tongueRight hκ; have hsum := tongueLeft_sq_add_tongueRight_sq hκ
      calc t ^ 4 - (κ + 1) * t ^ 2 + 1 = t ^ 4 - (b ^ 2 + c ^ 2) * t ^ 2 + (b * c) ^ 2 := by
            rw [hsum, hbc, one_pow]
        _ = ((t - b) * (t - c)) * ((t + b) * (t + c)) := by ring
    have hneg : ((t - b) * (t - c)) * ((t + b) * (t + c)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hbt) (sub_neg.mpr htc)) hpos
    rw [cantelliKurtosis_def] at hkc_eq
    have h0 : t ^ 4 - (κ + 1) * t ^ 2 + 1 = 0 := by
      have hm := congrArg (fun z ↦ z * t ^ 2) hkc_eq
      field_simp [ht.ne'] at hm
      linarith
    linarith
  rintro ⟨μ, hμ_eq, hμ_tail⟩
  rw [prop_eqclass_sup ht hκ, tailSupOne_eq_of_regimeI hκ ht hbt.le htc.le] at hμ_tail
  rw [mem_boundedKurtosisEqClass_iff] at hμ_eq
  have hrig := eq_cantelliExtremalMeasure_and_fourthMoment_of_measureReal_Ici_eq ht
    hμ_eq.1 hμ_eq.2.1 hμ_eq.2.2.1 hμ_tail
  linarith [hμ_eq.2.2.2, hrig.2]

/-- **Proposition (`prop:eqclass`, equality-constrained fourth-moment class)**: for every `0 < t`
and `1 ≤ κ`, `tailSupOneEq t κ = tailSupOne t κ`, attained on `boundedKurtosisEqClass κ` in
Regimes II, IIIa, IIIb, and on the tongue boundary, and unattained in the tongue interior. -/
theorem prop_eqclass {t κ : ℝ} (ht : 0 < t) (hκ : 1 ≤ κ) :
    tailSupOneEq t κ = tailSupOne t κ ∧
    (tongueRight κ ≤ t ∧ ¬(t = 1 ∧ κ = 1) →
      ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ) ∧
    (1 < κ ∧ κ ≤ plateauKappaMax ∧ max (plateauLeft κ) 0 ≤ t ∧ t ≤ tongueLeft κ →
      ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ) ∧
    (∀ {w₀ w₁ w₂ k₂ lam₄ b c : ℝ}, SystemSSolution t κ w₀ w₁ w₂ k₂ lam₄ b c →
      ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ) ∧
    (t = tongueLeft κ ∨ t = tongueRight κ →
      ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ) ∧
    (tongueLeft κ < t ∧ t < tongueRight κ →
      ¬ ∃ μ ∈ boundedKurtosisEqClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOneEq t κ) :=
  ⟨prop_eqclass_sup ht hκ,
   fun ⟨h1, h2⟩ ↦ exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeII hκ ht h1 h2,
   fun ⟨h1, h2, h3, h4⟩ ↦
     exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeIIIa h1 h2 ht h3 h4,
   fun hS ↦ exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_regimeIIIb hκ hS,
   fun hbnd ↦ exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_tongue_boundary hκ ht hbnd,
   fun ⟨h1, h2⟩ ↦ not_exists_mem_boundedKurtosisEqClass_tailSupOneEq_of_tongue_interior hκ ht h1 h2⟩

end EqClass

/-! ### Worked numerical instances (`app:worked`) -/

section WorkedInstances

/-- **Worked instance (`app:worked-II`)**: Regime II at `(t, κ) = (2, 3)`, giving
`tailSupOne 2 3 = 2 / 11` and exact certificate bound `2 / 11`. -/
theorem worked_regimeII_two_three :
    tailSupOne 2 3 = 2 / 11 ∧
      ∃ (hκ : (1 : ℝ) ≤ 3) (htc : tongueRight 3 ≤ 2) (hne : ¬((2 : ℝ) = 1 ∧ (3 : ℝ) = 1)),
        (regimeIICert 2 3 hκ htc hne).bound = 2 / 11 := by
  have hκ : (1 : ℝ) ≤ 3 := by norm_num
  have htc : tongueRight 3 ≤ 2 := by
    rw [tongueRight_def]
    have h6 : (0 : ℝ) ≤ Real.sqrt 6 := Real.sqrt_nonneg _
    have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have h6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hprod_sq : (Real.sqrt 6 * Real.sqrt 2) ^ 2 < 4 ^ 2 := by
      rw [mul_pow, h6_sq, h2_sq]; norm_num
    have hprod_lt : Real.sqrt 6 * Real.sqrt 2 < 4 := by nlinarith
    have hsum_sq : (Real.sqrt 6 + Real.sqrt 2) ^ 2 < 4 ^ 2 := by
      calc (Real.sqrt 6 + Real.sqrt 2) ^ 2
          = Real.sqrt 6 ^ 2 + Real.sqrt 2 ^ 2 + 2 * (Real.sqrt 6 * Real.sqrt 2) := by ring
        _ = 8 + 2 * (Real.sqrt 6 * Real.sqrt 2) := by rw [h6_sq, h2_sq]; ring
        _ < 4 ^ 2 := by linarith
    have hsum_lt : Real.sqrt 6 + Real.sqrt 2 < 4 := by nlinarith
    linarith
  have hne : ¬((2 : ℝ) = 1 ∧ (3 : ℝ) = 1) := by norm_num
  have hval : regimeTwoValue 2 3 = 2 / 11 := by
    rw [regimeTwoValue_def]; norm_num
  refine ⟨?_, hκ, htc, hne, ?_⟩
  · rw [tailSupOne_eq_of_regimeII hκ (by norm_num) htc hne, hval]
  · rw [regimeIICert_bound, hval]

/-- **Worked instance (`app:worked-I`)**: Regime I at `(t, κ) = (2, 6)`, giving
`tailSupOne 2 6 = 1 / 5` and exact degree-`2` certificate bound `1 / 5`. -/
theorem worked_regimeI_two_six :
    tailSupOne 2 6 = 1 / 5 ∧ (regimeICert 2 6 (by norm_num)).bound = 1 / 5 := by
  have hkc : cantelliKurtosis 2 ≤ 6 := by
    rw [cantelliKurtosis_def]; norm_num
  have htongue : tongueLeft 6 ≤ 2 ∧ 2 ≤ tongueRight 6 :=
    (tongue_equiv (by norm_num) (by norm_num)).mp hkc
  refine ⟨?_, ?_⟩
  · rw [tailSupOne_eq_of_regimeI (by norm_num) (by norm_num) htongue.1 htongue.2]
    norm_num
  · rw [regimeICert_bound]; norm_num

/-- **Worked instance (`app:worked-IIIa`)**: Regime IIIa at `(t, κ) = (1 / 2, 5 / 4)`, giving
`tailSupOne (1 / 2) (5 / 4) = 1 / 2 + √17 / 34` and exact certificate bound `1 / 2 + √17 / 34`. -/
theorem worked_regimeIIIa_half_five_fourths :
    tailSupOne (1 / 2) (5 / 4) = 1 / 2 + Real.sqrt 17 / 34 ∧
      ∃ (hκ1 : (1 : ℝ) < 5 / 4) (htl : max (plateauLeft (5 / 4)) 0 ≤ 1 / 2),
        (regimeIIIaCert (1 / 2) (5 / 4) hκ1 htl).bound = 1 / 2 + Real.sqrt 17 / 34 := by
  have hs17_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hs17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs_eq : Real.sqrt (5 / 4 + 3) = Real.sqrt 17 / 2 := by
    rw [show (5 : ℝ) / 4 + 3 = 17 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hu_eq : Real.sqrt (5 / 4 - 1) = 1 / 2 := by
    rw [show (5 : ℝ) / 4 - 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_eq : tongueLeft (5 / 4) = (Real.sqrt 17 - 1) / 4 := by
    rw [tongueLeft_def, hs_eq, hu_eq]; ring
  have hbt : (1 : ℝ) / 2 ≤ tongueLeft (5 / 4) := by
    rw [hb_eq]
    have h3 : (3 : ℝ) ≤ Real.sqrt 17 := by nlinarith
    linarith
  have htl : max (plateauLeft (5 / 4)) 0 ≤ 1 / 2 := by
    refine max_le ?_ (by norm_num)
    rw [plateauLeft_def, hs_eq, hu_eq, hb_eq]
    have hrad : (1 / 2) * (Real.sqrt 17 / 2 + 1 / 2) ≤ ((Real.sqrt 17 + 1) / 4) ^ 2 := by
      have h1 : ((Real.sqrt 17 + 1) / 4) ^ 2 - (1 / 2) * (Real.sqrt 17 / 2 + 1 / 2) =
          (Real.sqrt 17 ^ 2 - 2 * Real.sqrt 17 - 3) / 16 := by ring
      have h2 : Real.sqrt 17 ≤ 7 := by nlinarith
      rw [← sub_nonneg, h1, hs17_sq]
      linarith
    have hsqrt : Real.sqrt ((1 / 2) * (Real.sqrt 17 / 2 + 1 / 2)) ≤ (Real.sqrt 17 + 1) / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hrad
    linarith
  have hval : plateauValue (5 / 4) = 1 / 2 + Real.sqrt 17 / 34 := by
    rw [plateauValue_def]
    have hrat : ((5 : ℝ) / 4 - 1) / (5 / 4 + 3) = (Real.sqrt 17 / 17) ^ 2 := by
      rw [div_pow, hs17_sq]; norm_num
    rw [hrat, Real.sqrt_sq (by positivity)]
    ring
  have hκ1 : (1 : ℝ) < 5 / 4 := by norm_num
  have hκ2 : (5 : ℝ) / 4 ≤ plateauKappaMax := by rw [plateauKappaMax_def]; norm_num
  refine ⟨?_, hκ1, htl, ?_⟩
  · rw [tailSupOne_eq_of_regimeIIIa hκ1 hκ2 (by norm_num) htl hbt, hval]
  · rw [regimeIIIaCert_bound, hval]

end WorkedInstances

end Papers.arxiv_2607_05226

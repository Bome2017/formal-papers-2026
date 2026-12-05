module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Jin Zhu, Xinwei Shen, Chengchun
   Shi, "Perturbation is All You Need for Extrapolating Language Models", arXiv:2605.04344 (v2),
   https://arxiv.org/abs/2605.04344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04344.Defs
public import Papers.arxiv_2605_04344.CoreTheorems
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Token Replacement Extrapolation, Shift Identifiability, and Quadratic Engression

Formalization of Proposition 2 (`prop: extrap_synonym`), Lemma S3 (`lemma: identify_under_shift`),
and Proposition S3 (`prop: propF1_engression`, after Proposition F.1 of Shen–Meinshausen 2025)
from Cen–Zhu–Shen–Shi (`arXiv:2605.04344v2`, `main_v3_arxiv.tex`)
under standard Lean axioms:

1. **Token-replacement and synonym-replacement extrapolation (`prop: extrap_synonym`)**: On the
   canonical `Hamming` sequence space over a finite vocabulary `𝒱`, constructs both the general
   site-wise synonym-replacement kernel `synonymKernel` and the last-`ℓ`-token replacement Markov
   kernel `tokenReplaceKernel` with shared target law `Q₀`, proves the exact product-coupling TV
   bounds `1 - β ^ (dist x x') ≤ min ((1 - β) * dist x x') 1` (and `≤ min ((1 - β) * ℓ) 1`),
   derives the full-sequence (`ℓ = L`) Dobrushin, approximation-modulus, and robustness bounds
   (`dobrushinCoeff_tokenReplaceKernel_full_le`, `etaT_tokenReplaceKernel_full_le`,
   `prop_extrap_synonym_full`) together with conditional prefix-agreeing bounds
   (`etaT_tokenReplaceKernel_le_of_prefix`, `prop_extrap_synonym_of_prefix`) and the repaired
   shared-target `prop_extrap_synonym`.
2. **Shift identifiability (`lemma: identify_under_shift`)**: Continuous nonnegative integrable
   probability densities on `ℝ` (`∫ f = 1`) are shift-identifiable under $L^1$ distance
   (`lemma_identify_under_shift_of_nonneg`, `lemma_identify_under_shift_of_nonneg_iff`,
   `lemma_identify_under_shift`, and `lemma_identify_under_shift_iff`).
3. **Quadratic engression (`prop: propF1_engression`)**: Constructs `quadPoly`, `engressLaw`, and
   the Markov kernel `engressKernel` for quadratic pre-post-additive noise models over `ℝ`,
   proves positive second moment from unbounded support (`integral_sq_pos_of_unbounded_support`),
   and proves `IsExtrapolable (Set.range (engressKernel μ_η μ_ξ)) 𝒳` via expectation matching,
   variance comparison (`θ₂ = 0`), and characteristic-function factorization + dominated
   convergence (`θ₂ ≠ 0`).

## Main declarations (`Papers.arxiv_2605_04344`)

- `siteReplaceMeasure`, `synonymKernel`, `isMarkovKernel_synonymKernel`,
  `tvMetric_synonymKernel_le_pow`, `tvMetric_synonymKernel_le`, `etaT_synonymKernel_le`,
  `prop_extrap_synonym`.
- `tokenReplaceKernel`, `tokenReplaceKernel_def`, `tokenReplaceKernel_apply`,
  `isMarkovKernel_tokenReplaceKernel`, `tokenReplaceKernel_full_eq_synonymKernel`,
  `tvMetric_tokenReplaceKernel_le_pow`, `tvMetric_tokenReplaceKernel_le`,
  `tvMetric_tokenReplaceKernel_le_len`, `dobrushinCoeff_tokenReplaceKernel_full_le`,
  `etaT_tokenReplaceKernel_le_of_prefix`, `etaT_tokenReplaceKernel_full_le`,
  `prop_extrap_synonym_of_prefix`, `prop_extrap_synonym_full`.
- `lemma_identify_under_shift_of_nonneg`, `lemma_identify_under_shift_of_nonneg_iff`,
  `lemma_identify_under_shift`, `lemma_identify_under_shift_iff`.
- `quadPoly`, `engressLaw`, `engressKernel`, `integral_sq_pos_of_unbounded_support`,
  `prop_propF1_engression`.

## Source correspondence

From `main_v3_arxiv.tex` (`arXiv:2605.04344v2`):
- `prop: extrap_synonym` (lines 911–923, proof 2384–2430): `tokenReplaceKernel`,
  `tvMetric_tokenReplaceKernel_le_pow`, `tvMetric_tokenReplaceKernel_le`,
  `dobrushinCoeff_tokenReplaceKernel_full_le`, `etaT_tokenReplaceKernel_full_le`,
  `prop_extrap_synonym_full`, `etaT_tokenReplaceKernel_le_of_prefix`,
  `prop_extrap_synonym_of_prefix`, `synonymKernel`, `prop_extrap_synonym`.
- `lemma: identify_under_shift` (lines 1611–1618, proof 1939–1946):
  `lemma_identify_under_shift_of_nonneg`, `lemma_identify_under_shift`.
- `prop: propF1_engression` (lines 1874–1884, proof 2435–2480): `quadPoly`, `engressLaw`,
  `engressKernel`, `prop_propF1_engression`.

All definitions and theorems hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_04344

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

section SynonymReplacement

variable {L : ℕ} {𝒱 : Type*}

/-- Single-site synonym-replacement probability law at token `v`: with probability `1 - β` keep
`v`, and with probability `β` draw from `synDraw v`. -/
noncomputable def siteReplaceMeasure [MeasurableSpace 𝒱] (β : ℝ) (synDraw : 𝒱 → Measure 𝒱)
    (v : 𝒱) : Measure 𝒱 :=
  ENNReal.ofReal (1 - β) • Measure.dirac v + ENNReal.ofReal β • synDraw v

/-- Definitional unfolding of `siteReplaceMeasure`. -/
lemma siteReplaceMeasure_def [MeasurableSpace 𝒱] (β : ℝ) (synDraw : 𝒱 → Measure 𝒱)
    (v : 𝒱) :
    siteReplaceMeasure β synDraw v =
      ENNReal.ofReal (1 - β) • Measure.dirac v + ENNReal.ofReal β • synDraw v := by
  rfl

/-- Set evaluation of `siteReplaceMeasure`. -/
@[simp, grind =]
lemma siteReplaceMeasure_apply [MeasurableSpace 𝒱] (β : ℝ) (synDraw : 𝒱 → Measure 𝒱)
    (v : 𝒱) (s : Set 𝒱) :
    siteReplaceMeasure β synDraw v s =
      ENNReal.ofReal (1 - β) * Measure.dirac v s + ENNReal.ofReal β * synDraw v s := by
  rw [siteReplaceMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- `siteReplaceMeasure` is a probability measure whenever `0 ≤ β ≤ 1` and `synDraw v` is a
probability measure. -/
lemma isProbabilityMeasure_siteReplaceMeasure [MeasurableSpace 𝒱] {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (synDraw : 𝒱 → Measure 𝒱) (v : 𝒱) [IsProbabilityMeasure (synDraw v)] :
    IsProbabilityMeasure (siteReplaceMeasure β synDraw v) := by
  refine ⟨?_⟩
  rw [siteReplaceMeasure_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hβ₁) hβ₀]
  norm_num

private lemma measurable_toHamming [Finite 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace (Hamming (fun _ : Fin L ↦ 𝒱))] :
    Measurable (Hamming.toHamming : (Fin L → 𝒱) → Hamming (fun _ : Fin L ↦ 𝒱)) := by
  intro s _
  have hfin : (Hamming.toHamming ⁻¹' s : Set (Fin L → 𝒱)).Finite := Set.toFinite _
  have hunion :
      (Hamming.toHamming ⁻¹' s : Set (Fin L → 𝒱)) =
        ⋃ y ∈ (Hamming.toHamming ⁻¹' s : Set (Fin L → 𝒱)), ({y} : Set (Fin L → 𝒱)) := by
    ext y; simp
  rw [hunion]
  refine MeasurableSet.biUnion hfin.countable fun y _ ↦ ?_
  have hsing : ({y} : Set (Fin L → 𝒱)) = Set.univ.pi fun l ↦ {y l} := by
    ext z; simp [funext_iff]
  rw [hsing]
  exact MeasurableSet.univ_pi fun l ↦ measurableSet_singleton (y l)

/-- Independent site-wise synonym-replacement kernel on `Hamming (fun _ : Fin L ↦ 𝒱)`. -/
noncomputable def synonymKernel [MeasurableSpace 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (β : ℝ) (synDraw : 𝒱 → Measure 𝒱) :
    Kernel (Hamming (fun _ : Fin L ↦ 𝒱)) (Hamming (fun _ : Fin L ↦ 𝒱)) where
  toFun x :=
    (Measure.pi fun l ↦ siteReplaceMeasure β synDraw (Hamming.ofHamming x l)).map
      Hamming.toHamming
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `synonymKernel`. -/
lemma synonymKernel_def [MeasurableSpace 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (β : ℝ) (synDraw : 𝒱 → Measure 𝒱) (x : Hamming (fun _ : Fin L ↦ 𝒱)) :
    synonymKernel β synDraw x =
      (Measure.pi fun l ↦ siteReplaceMeasure β synDraw (Hamming.ofHamming x l)).map
        Hamming.toHamming := by
  rfl

/-- Evaluation of `synonymKernel β synDraw x` on a set `s` as a product measure pushforward. -/
@[simp, grind =]
lemma synonymKernel_apply [Finite 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (β : ℝ) (synDraw : 𝒱 → Measure 𝒱) (x : Hamming (fun _ : Fin L ↦ 𝒱))
    (s : Set (Hamming (fun _ : Fin L ↦ 𝒱))) :
    synonymKernel β synDraw x s =
      Measure.pi (fun l ↦ siteReplaceMeasure β synDraw (Hamming.ofHamming x l))
        (Hamming.toHamming ⁻¹' s) := by
  rw [synonymKernel_def,
    Measure.map_apply measurable_toHamming (MeasurableSet.of_discrete (s := s))]

/-- `synonymKernel β synDraw` is a Markov kernel whenever `0 ≤ β ≤ 1` and each `synDraw v` is a
probability measure. -/
lemma isMarkovKernel_synonymKernel [Finite 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (synDraw : 𝒱 → Measure 𝒱)
    [∀ v, IsProbabilityMeasure (synDraw v)] :
    IsMarkovKernel (synonymKernel (L := L) β synDraw) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have _ : ∀ l : Fin L, IsProbabilityMeasure
      (siteReplaceMeasure β synDraw (Hamming.ofHamming x l)) :=
    fun l ↦ isProbabilityMeasure_siteReplaceMeasure hβ₀ hβ₁ synDraw (Hamming.ofHamming x l)
  rw [synonymKernel_apply, Set.preimage_univ, measure_univ]

private noncomputable def bernMeasure (β : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - β) • Measure.dirac false + ENNReal.ofReal β • Measure.dirac true

private lemma isProbabilityMeasure_bernMeasure {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    IsProbabilityMeasure (bernMeasure β) := by
  refine ⟨?_⟩
  simp only [bernMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hβ₁) hβ₀]
  norm_num

private def siteChoice (u : 𝒱) (p : Bool × 𝒱) : 𝒱 :=
  if p.1 then p.2 else u

private lemma measurable_siteChoice [MeasurableSpace 𝒱] (u : 𝒱) :
    Measurable (siteChoice u) :=
  Measurable.ite ((measurableSet_singleton true).preimage measurable_fst) measurable_snd
    measurable_const

private lemma map_prod_siteChoice [MeasurableSpace 𝒱] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (μ : Measure 𝒱) [IsProbabilityMeasure μ] (u : 𝒱) :
    ((bernMeasure β).prod μ).map (siteChoice u) =
      ENNReal.ofReal (1 - β) • Measure.dirac u + ENNReal.ofReal β • μ := by
  classical
  have _ := isProbabilityMeasure_bernMeasure hβ₀ hβ₁
  ext s hs
  rw [Measure.map_apply (measurable_siteChoice u) hs,
    Measure.prod_apply ((measurable_siteChoice u) hs)]
  have heval : (fun b : Bool ↦ μ (Prod.mk b ⁻¹' (siteChoice u ⁻¹' s))) =
      fun b : Bool ↦ if b then μ s else Measure.dirac u s := by
    ext b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpre : Prod.mk false ⁻¹' (siteChoice u ⁻¹' s) =
          if u ∈ s then Set.univ else ∅ := by
        ext w; by_cases hu : u ∈ s <;> simp [siteChoice, hu]
      rw [hpre, Measure.dirac_apply' _ hs]
      by_cases hu : u ∈ s <;> simp [hu]
    · simp only [↓reduceIte]
      have hpre : Prod.mk true ⁻¹' (siteChoice u ⁻¹' s) = s := by
        ext w; simp [siteChoice]
      rw [hpre]
  rw [heval]
  simp only [bernMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    Bool.false_eq_true, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]

private def siteMap (active : Fin L → Prop) [DecidablePred active] (l : Fin L) (u : 𝒱) :
    Bool × 𝒱 → 𝒱 :=
  if active l then siteChoice u else fun _ ↦ u

private lemma measurable_siteMap [MeasurableSpace 𝒱] (active : Fin L → Prop)
    [DecidablePred active] (l : Fin L) (u : 𝒱) :
    Measurable (siteMap active l u) := by
  by_cases h : active l
  · simp only [siteMap, h, ↓reduceIte]; exact measurable_siteChoice u
  · simp only [siteMap, h, ↓reduceIte]; exact measurable_const

private lemma map_prod_siteMap [MeasurableSpace 𝒱] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (μ : Measure 𝒱) [IsProbabilityMeasure μ] (active : Fin L → Prop) [DecidablePred active]
    (l : Fin L) (u : 𝒱) :
    ((bernMeasure β).prod μ).map (siteMap active l u) =
      if active l then ENNReal.ofReal (1 - β) • Measure.dirac u + ENNReal.ofReal β • μ
      else Measure.dirac u := by
  have _ := isProbabilityMeasure_bernMeasure hβ₀ hβ₁
  by_cases h : active l
  · simp only [siteMap, h, ↓reduceIte]
    exact map_prod_siteChoice hβ₀ hβ₁ μ u
  · simp only [siteMap, h, ↓reduceIte]
    rw [Measure.map_const, measure_univ, one_smul]

private theorem tvMetric_maskedReplace_le_pow [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [DecidableEq 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (active : Fin L → Prop) [DecidablePred active]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (synDraw : 𝒱 → Measure 𝒱)
    [∀ v, IsProbabilityMeasure (synDraw v)] {x x' : Hamming (fun _ : Fin L ↦ 𝒱)}
    (hactive : ∀ l : Fin L, ¬active l → Hamming.ofHamming x l = Hamming.ofHamming x' l)
    (hshared : ∀ l : Fin L, Hamming.ofHamming x l ≠ Hamming.ofHamming x' l →
      synDraw (Hamming.ofHamming x l) = synDraw (Hamming.ofHamming x' l)) :
    tvMetric
      ((Measure.pi fun l : Fin L ↦
        if active l then siteReplaceMeasure β synDraw (Hamming.ofHamming x l)
        else Measure.dirac (Hamming.ofHamming x l)).map Hamming.toHamming)
      ((Measure.pi fun l : Fin L ↦
        if active l then siteReplaceMeasure β synDraw (Hamming.ofHamming x' l)
        else Measure.dirac (Hamming.ofHamming x' l)).map Hamming.toHamming) ≤
      1 - β ^ (dist x x') := by
  have _ := isProbabilityMeasure_bernMeasure hβ₀ hβ₁
  let mkLaw : Hamming (fun _ : Fin L ↦ 𝒱) → Measure (Hamming (fun _ : Fin L ↦ 𝒱)) := fun z ↦
    (Measure.pi fun l : Fin L ↦
      if active l then siteReplaceMeasure β synDraw (Hamming.ofHamming z l)
      else Measure.dirac (Hamming.ofHamming z l)).map Hamming.toHamming
  let ρ : Fin L → Measure (Bool × 𝒱) :=
    fun l ↦ (bernMeasure β).prod (synDraw (Hamming.ofHamming x l))
  have _ : ∀ l, IsProbabilityMeasure (ρ l) := fun l ↦ inferInstance
  let P : Measure (Fin L → Bool × 𝒱) := Measure.pi ρ
  let mkY₀ : Hamming (fun _ : Fin L ↦ 𝒱) → (Fin L → Bool × 𝒱) → (Fin L → 𝒱) :=
    fun z ω l ↦ siteMap active l (Hamming.ofHamming z l) (ω l)
  let mkY : Hamming (fun _ : Fin L ↦ 𝒱) → (Fin L → Bool × 𝒱) → Hamming (fun _ : Fin L ↦ 𝒱) :=
    fun z ω ↦ Hamming.toHamming (mkY₀ z ω)
  have hY₀_meas : ∀ z, Measurable (mkY₀ z) := fun z ↦
    measurable_pi_iff.mpr fun l ↦ (measurable_siteMap active l _).comp (measurable_pi_apply l)
  have hY_meas : ∀ z, Measurable (mkY z) := fun z ↦ measurable_toHamming.comp (hY₀_meas z)
  have hmap_side : ∀ z,
      (∀ l : Fin L, active l →
        synDraw (Hamming.ofHamming x l) = synDraw (Hamming.ofHamming z l)) →
      P.map (mkY z) = mkLaw z := fun z hsyn ↦ by
    have hpi : P.map (mkY₀ z) =
        Measure.pi fun l : Fin L ↦
          if active l then siteReplaceMeasure β synDraw (Hamming.ofHamming z l)
          else Measure.dirac (Hamming.ofHamming z l) := by
      have _ : ∀ l : Fin L, IsProbabilityMeasure
          (if active l then siteReplaceMeasure β synDraw (Hamming.ofHamming z l)
           else Measure.dirac (Hamming.ofHamming z l)) := fun l ↦ by
        split_ifs
        · exact isProbabilityMeasure_siteReplaceMeasure hβ₀ hβ₁ synDraw (Hamming.ofHamming z l)
        · infer_instance
      have hmap_eq : ∀ l : Fin L, (ρ l).map (siteMap active l (Hamming.ofHamming z l)) =
          if active l then siteReplaceMeasure β synDraw (Hamming.ofHamming z l)
          else Measure.dirac (Hamming.ofHamming z l) := fun l ↦ by
        by_cases hact : active l
        · dsimp only [ρ]
          rw [hsyn l hact, map_prod_siteMap hβ₀ hβ₁]
          simp only [hact, ↓reduceIte, siteReplaceMeasure_def]
        · dsimp only [ρ]
          rw [map_prod_siteMap hβ₀ hβ₁]
          simp only [hact, ↓reduceIte]
      have _ : ∀ l, SigmaFinite ((ρ l).map (siteMap active l (Hamming.ofHamming z l))) :=
        fun l ↦ by rw [hmap_eq l]; infer_instance
      rw [Measure.pi_map_pi fun l ↦ (measurable_siteMap active l _).aemeasurable]
      exact congrArg Measure.pi (funext hmap_eq)
    rw [show mkY z = Hamming.toHamming ∘ mkY₀ z by rfl,
      ← Measure.map_map measurable_toHamming (hY₀_meas z), hpi]
  have hmap_Y : P.map (mkY x) = mkLaw x := hmap_side x fun _ _ ↦ rfl
  have hmap_Y' : P.map (mkY x') = mkLaw x' := hmap_side x' fun l _ ↦ by
    by_cases hne : Hamming.ofHamming x l = Hamming.ofHamming x' l
    · rw [hne]
    · exact hshared l hne
  let π : Measure (Hamming (fun _ : Fin L ↦ 𝒱) × Hamming (fun _ : Fin L ↦ 𝒱)) :=
    P.map fun ω ↦ (mkY x ω, mkY x' ω)
  have hπ : TauCeti.IsCoupling π (mkLaw x) (mkLaw x') := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst ((hY_meas x).prodMk (hY_meas x'))]
      exact hmap_Y
    · rw [Measure.snd, Measure.map_map measurable_snd ((hY_meas x).prodMk (hY_meas x'))]
      exact hmap_Y'
  have _ : IsFiniteMeasure (mkLaw x) := by rw [← hmap_Y]; exact Measure.isFiniteMeasure_map _ _
  have htv := tvDist_le_two_mul_measureReal_compl_diagonal hπ
  have htv_m : tvMetric (mkLaw x) (mkLaw x') ≤
      π.real (Set.diagonal (Hamming (fun _ : Fin L ↦ 𝒱)))ᶜ := by
    rw [tvMetric_def, MeasureTheory.normTvDist_apply]; linarith
  let Z : Finset (Fin L) :=
    Finset.univ.filter fun l ↦ Hamming.ofHamming x l ≠ Hamming.ofHamming x' l
  let E : Set (Fin L → Bool × 𝒱) := (Z : Set (Fin L)).pi fun _ ↦ {p : Bool × 𝒱 | p.1 = true}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.pi Z.countable_toSet fun _ _ ↦
      (measurableSet_singleton true).preimage measurable_fst
  have hsub :
      (fun ω ↦ (mkY x ω, mkY x' ω)) ⁻¹' (Set.diagonal (Hamming (fun _ : Fin L ↦ 𝒱)))ᶜ ⊆ Eᶜ := by
    intro ω hω hE_mem
    apply hω
    change mkY x ω = mkY x' ω
    apply Hamming.ofHamming.injective
    ext l
    simp only [mkY, Hamming.ofHamming_toHamming, mkY₀]
    by_cases hl : Hamming.ofHamming x l = Hamming.ofHamming x' l
    · simp [hl]
    · have hact : active l := by by_contra hna; exact hl (hactive l hna)
      have htrue : (ω l).1 = true := hE_mem l (by simp [Z, hl])
      simp [siteMap, hact, siteChoice, htrue]
  have hdiag_meas : MeasurableSet (Set.diagonal (Hamming (fun _ : Fin L ↦ 𝒱))) := by
    have hdiag_eq : Set.diagonal (Hamming (fun _ : Fin L ↦ 𝒱)) =
        ⋃ z : Hamming (fun _ : Fin L ↦ 𝒱), ({z} : Set _) ×ˢ ({z} : Set _) := by
      ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, eq_comm]
    rw [hdiag_eq]
    have _ : Finite (Hamming (fun _ : Fin L ↦ 𝒱)) :=
      show Finite (∀ _ : Fin L, 𝒱) from inferInstance
    exact MeasurableSet.iUnion fun z ↦
      (measurableSet_singleton z).prod (measurableSet_singleton z)
  have hle_map : π (Set.diagonal (Hamming (fun _ : Fin L ↦ 𝒱)))ᶜ ≤ P Eᶜ :=
    (Measure.map_apply ((hY_meas x).prodMk (hY_meas x')) hdiag_meas.compl).le.trans
      (measure_mono hsub)
  have hPE : P E = (ENNReal.ofReal β) ^ Z.card := by
    dsimp only [P, E]
    rw [Measure.pi_pi_finset (μ := ρ) (fun _ ↦ {p : Bool × 𝒱 | p.1 = true}) Z]
    have hfac : ∀ l : Fin L, ρ l {p : Bool × 𝒱 | p.1 = true} = ENNReal.ofReal β := fun l ↦ by
      have hrect : {p : Bool × 𝒱 | p.1 = true} = ({true} : Set Bool) ×ˢ Set.univ := by
        ext ⟨b, v⟩; simp
      rw [hrect, Measure.prod_prod, bernMeasure]; simp
    simp_rw [hfac]; simp
  have hPE_compl : P.real Eᶜ = 1 - β ^ Z.card := by
    rw [measureReal_compl hE_meas, measureReal_def, measure_univ, ENNReal.toReal_one,
      measureReal_def, hPE, ENNReal.toReal_pow, ENNReal.toReal_ofReal hβ₀]
  have hπ_real : π.real (Set.diagonal (Hamming (fun _ : Fin L ↦ 𝒱)))ᶜ ≤ P.real Eᶜ :=
    ENNReal.toReal_mono (measure_ne_top P _) hle_map
  have hZ_eq : (Z.card : ℝ) = dist x x' := by rw [Hamming.dist_eq_hammingDist, hammingDist]
  have hpow : β ^ Z.card = β ^ (dist x x') := by rw [← hZ_eq, Real.rpow_natCast]
  linarith

private lemma one_sub_rpow_dist_le_min [DecidableEq 𝒱] {β : ℝ} (hβ₀ : 0 ≤ β)
    (x x' : Hamming (fun _ : Fin L ↦ 𝒱)) :
    1 - β ^ (dist x x') ≤ min ((1 - β) * dist x x') 1 := by
  let d : ℕ := hammingDist (Hamming.ofHamming x) (Hamming.ofHamming x')
  have hdist : dist x x' = (d : ℝ) := Hamming.dist_eq_hammingDist x x'
  have hrpow : β ^ (dist x x') = β ^ d := by rw [hdist, Real.rpow_natCast]
  rw [hrpow, hdist]
  refine le_min ?_ ?_
  · have h1 : (-2 : ℝ) ≤ -(1 - β) := by linarith
    have hpow' := one_add_mul_le_pow h1 d
    rw [show 1 + -(1 - β) = β by ring] at hpow'
    linarith
  · linarith [pow_nonneg hβ₀ d]

private lemma exists_nearest_in_finite [Finite 𝒱] [DecidableEq 𝒱]
    {𝒳 : Set (Hamming (fun _ : Fin L ↦ 𝒱))} (h𝒳 : 𝒳.Nonempty)
    (x' : Hamming (fun _ : Fin L ↦ 𝒱)) :
    ∃ x₀ ∈ 𝒳, dist x' x₀ ≤ supportDist x' 𝒳 := by
  have _ : Finite (Hamming (fun _ : Fin L ↦ 𝒱)) :=
    show Finite (∀ _ : Fin L, 𝒱) from inferInstance
  let _ : Fintype (Hamming (fun _ : Fin L ↦ 𝒱)) := Fintype.ofFinite _
  classical
  let S : Finset (Hamming (fun _ : Fin L ↦ 𝒱)) := Finset.univ.filter (· ∈ 𝒳)
  have hSne : S.Nonempty := by
    obtain ⟨y, hy⟩ := h𝒳
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  obtain ⟨x₀, hx₀S, hx₀min⟩ := Finset.exists_min_image S (fun y ↦ dist x' y) hSne
  refine ⟨x₀, (Finset.mem_filter.mp hx₀S).2, ?_⟩
  rw [supportDist_def, Metric.le_infDist h𝒳]
  intro y hy
  exact hx₀min y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)

/-- Exact product-coupling TV bound for `synonymKernel` under the shared-target / deletion
condition `∀ l, x l ≠ x' l → synDraw (x l) = synDraw (x' l)`:
`tvMetric (synonymKernel β synDraw x) (synonymKernel β synDraw x') ≤ 1 - β ^ (dist x x')`. -/
theorem tvMetric_synonymKernel_le_pow [Finite 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [DecidableEq 𝒱] [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (synDraw : 𝒱 → Measure 𝒱)
    [∀ v, IsProbabilityMeasure (synDraw v)] {x x' : Hamming (fun _ : Fin L ↦ 𝒱)}
    (hshared : ∀ l : Fin L, Hamming.ofHamming x l ≠ Hamming.ofHamming x' l →
      synDraw (Hamming.ofHamming x l) = synDraw (Hamming.ofHamming x' l)) :
    tvMetric (synonymKernel β synDraw x) (synonymKernel β synDraw x') ≤ 1 - β ^ (dist x x') := by
  have h := tvMetric_maskedReplace_le_pow (fun _ : Fin L ↦ True) hβ₀ hβ₁ synDraw
    (fun _ hna ↦ absurd trivial hna) hshared
  simpa only [↓reduceIte, ← synonymKernel_def] using h

/-- Lipschitz total-variation bound for `synonymKernel` under the shared-target / deletion
condition:
`tvMetric (synonymKernel β synDraw x) (synonymKernel β synDraw x') ≤ (1 - β) * dist x x'`. -/
theorem tvMetric_synonymKernel_le [Finite 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [DecidableEq 𝒱] [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (synDraw : 𝒱 → Measure 𝒱)
    [∀ v, IsProbabilityMeasure (synDraw v)] {x x' : Hamming (fun _ : Fin L ↦ 𝒱)}
    (hshared : ∀ l : Fin L, Hamming.ofHamming x l ≠ Hamming.ofHamming x' l →
      synDraw (Hamming.ofHamming x l) = synDraw (Hamming.ofHamming x' l)) :
    tvMetric (synonymKernel β synDraw x) (synonymKernel β synDraw x') ≤ (1 - β) * dist x x' :=
  (tvMetric_synonymKernel_le_pow hβ₀ hβ₁ synDraw hshared).trans
    ((one_sub_rpow_dist_le_min hβ₀ x x').trans (min_le_left _ _))

/-- Worst-case TV approximation modulus `etaT` for `synonymKernel`:
`etaT (synonymKernel β synDraw) 𝒳 δ ≤ (1 - β) * δ`. -/
theorem etaT_synonymKernel_le [Finite 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [DecidableEq 𝒱] [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (synDraw : 𝒱 → Measure 𝒱)
    [∀ v, IsProbabilityMeasure (synDraw v)] {𝒳 : Set (Hamming (fun _ : Fin L ↦ 𝒱))}
    (h𝒳 : 𝒳.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    (hshared : ∀ x₀ ∈ 𝒳, ∀ x', dist x' x₀ ≤ δ → ∀ l : Fin L,
      Hamming.ofHamming x₀ l ≠ Hamming.ofHamming x' l →
      synDraw (Hamming.ofHamming x₀ l) = synDraw (Hamming.ofHamming x' l)) :
    etaT (synonymKernel (L := L) β synDraw) 𝒳 δ ≤ (1 - β) * δ := by
  have _ : IsMarkovKernel (synonymKernel (L := L) β synDraw) :=
    isMarkovKernel_synonymKernel hβ₀ hβ₁ synDraw
  rw [etaT_def]
  refine Real.iSup_le (fun x' ↦ ?_) (mul_nonneg (sub_nonneg.mpr hβ₁) hδ)
  by_cases hx' : supportDist x' 𝒳 ≤ δ
  · rw [ciSup_pos hx']
    obtain ⟨x₀, hx₀, hdist_eq⟩ := exists_nearest_in_finite h𝒳 x'
    have hdist_le : dist x' x₀ ≤ δ := hdist_eq.trans hx'
    have hbdd : BddBelow (Set.range fun x : 𝒳 ↦
        tvMetric (synonymKernel β synDraw x.1) (synonymKernel β synDraw x')) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact tvMetric_nonneg _ _⟩
    refine (ciInf_le hbdd ⟨x₀, hx₀⟩).trans ?_
    have htv := tvMetric_synonymKernel_le hβ₀ hβ₁ synDraw (hshared x₀ hx₀ x' hdist_le)
    rw [dist_comm x₀ x'] at htv
    exact htv.trans (mul_le_mul_of_nonneg_left hdist_le (sub_nonneg.mpr hβ₁))
  · simp [hx', mul_nonneg (sub_nonneg.mpr hβ₁) hδ]

/-- Extrapolation uncertainty bound for `synonymKernel` under the shared-target / deletion
condition: `extrapUncertainty (perturbedClass P (synonymKernel β synDraw)) 𝒳 δ ≤
2 * (1 - β) * δ`. -/
theorem prop_extrap_synonym [Finite 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [DecidableEq 𝒱] [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {𝓥 Θ : Type*} [MeasurableSpace 𝓥]
    (P : Θ → Kernel (Hamming (fun _ : Fin L ↦ 𝒱)) 𝓥) [∀ θ, IsMarkovKernel (P θ)]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (synDraw : 𝒱 → Measure 𝒱)
    [∀ v, IsProbabilityMeasure (synDraw v)] {𝒳 : Set (Hamming (fun _ : Fin L ↦ 𝒱))}
    (h𝒳 : 𝒳.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    (hshared : ∀ x₀ ∈ 𝒳, ∀ x', dist x' x₀ ≤ δ → ∀ l : Fin L,
      Hamming.ofHamming x₀ l ≠ Hamming.ofHamming x' l →
      synDraw (Hamming.ofHamming x₀ l) = synDraw (Hamming.ofHamming x' l)) :
    extrapUncertainty (perturbedClass P (synonymKernel (L := L) β synDraw)) 𝒳 δ ≤
      2 * (1 - β) * δ := by
  have _ : IsMarkovKernel (synonymKernel (L := L) β synDraw) :=
    isMarkovKernel_synonymKernel hβ₀ hβ₁ synDraw
  have h1 := thm_extrap_perturb_part_i P (synonymKernel (L := L) β synDraw) h𝒳 hδ
  have h2 := etaT_synonymKernel_le hβ₀ hβ₁ synDraw h𝒳 hδ hshared
  linarith

/-- Independent last-`ℓ`-token replacement kernel on `Hamming (fun _ : Fin L ↦ 𝒱)`: positions with
`L - ℓ ≤ l.1` are independently kept with probability `1 - β` or replaced by a draw from `Q₀` with
probability `β`, while prefix positions `l.1 < L - ℓ` remain fixed. -/
noncomputable def tokenReplaceKernel [MeasurableSpace 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) (β : ℝ) (Q₀ : Measure 𝒱) :
    Kernel (Hamming (fun _ : Fin L ↦ 𝒱)) (Hamming (fun _ : Fin L ↦ 𝒱)) where
  toFun x :=
    (Measure.pi fun l : Fin L ↦
      if L - ℓ ≤ l.1 then siteReplaceMeasure β (fun _ ↦ Q₀) (Hamming.ofHamming x l)
      else Measure.dirac (Hamming.ofHamming x l)).map Hamming.toHamming
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `tokenReplaceKernel`. -/
lemma tokenReplaceKernel_def [MeasurableSpace 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) (β : ℝ) (Q₀ : Measure 𝒱) (x : Hamming (fun _ : Fin L ↦ 𝒱)) :
    tokenReplaceKernel (L := L) ℓ β Q₀ x =
      (Measure.pi fun l : Fin L ↦
        if L - ℓ ≤ l.1 then siteReplaceMeasure β (fun _ ↦ Q₀) (Hamming.ofHamming x l)
        else Measure.dirac (Hamming.ofHamming x l)).map Hamming.toHamming := by
  rfl

/-- Evaluation of `tokenReplaceKernel (L := L) ℓ β Q₀ x` on a set `s` as a product measure
pushforward. -/
@[simp, grind =]
lemma tokenReplaceKernel_apply [Finite 𝒱] [MeasurableSpace 𝒱] [MeasurableSingletonClass 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) (β : ℝ) (Q₀ : Measure 𝒱) (x : Hamming (fun _ : Fin L ↦ 𝒱))
    (s : Set (Hamming (fun _ : Fin L ↦ 𝒱))) :
    tokenReplaceKernel (L := L) ℓ β Q₀ x s =
      Measure.pi (fun l : Fin L ↦
        if L - ℓ ≤ l.1 then siteReplaceMeasure β (fun _ ↦ Q₀) (Hamming.ofHamming x l)
        else Measure.dirac (Hamming.ofHamming x l))
        (Hamming.toHamming ⁻¹' s) := by
  rw [tokenReplaceKernel_def,
    Measure.map_apply measurable_toHamming (MeasurableSet.of_discrete (s := s))]

/-- `tokenReplaceKernel (L := L) ℓ β Q₀` is a Markov kernel whenever `0 ≤ β ≤ 1` and `Q₀` is a
probability measure. -/
lemma isMarkovKernel_tokenReplaceKernel [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱)
    [IsProbabilityMeasure Q₀] :
    IsMarkovKernel (tokenReplaceKernel (L := L) ℓ β Q₀) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have _ : ∀ l : Fin L, IsProbabilityMeasure
      (if L - ℓ ≤ l.1 then siteReplaceMeasure β (fun _ ↦ Q₀) (Hamming.ofHamming x l)
       else Measure.dirac (Hamming.ofHamming x l)) := fun l ↦ by
    split_ifs
    · exact isProbabilityMeasure_siteReplaceMeasure hβ₀ hβ₁ (fun _ ↦ Q₀) (Hamming.ofHamming x l)
    · infer_instance
  rw [tokenReplaceKernel_apply, Set.preimage_univ, measure_univ]

/-- Full-sequence (`ℓ = L`) token replacement coincides with `synonymKernel β (fun _ ↦ Q₀)`. -/
lemma tokenReplaceKernel_full_eq_synonymKernel [MeasurableSpace 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (β : ℝ) (Q₀ : Measure 𝒱) :
    tokenReplaceKernel (L := L) L β Q₀ = synonymKernel β (fun _ ↦ Q₀) := by
  apply Kernel.ext
  intro x
  rw [tokenReplaceKernel_def, synonymKernel_def]
  simp

/-- Exact product-coupling TV bound for `tokenReplaceKernel` on pairs agreeing on all
unperturbed coordinates `l.1 < L - ℓ`:
`tvMetric (tokenReplaceKernel ℓ β Q₀ x) (tokenReplaceKernel ℓ β Q₀ x') ≤ 1 - β ^ (dist x x')`. -/
theorem tvMetric_tokenReplaceKernel_le_pow [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [DecidableEq 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀]
    {x x' : Hamming (fun _ : Fin L ↦ 𝒱)}
    (hprefix : ∀ l : Fin L, l.1 < L - ℓ → Hamming.ofHamming x l = Hamming.ofHamming x' l) :
    tvMetric (tokenReplaceKernel (L := L) ℓ β Q₀ x)
      (tokenReplaceKernel (L := L) ℓ β Q₀ x') ≤ 1 - β ^ (dist x x') := by
  rw [tokenReplaceKernel_def, tokenReplaceKernel_def]
  exact tvMetric_maskedReplace_le_pow (fun l : Fin L ↦ L - ℓ ≤ l.1) hβ₀ hβ₁ (fun _ ↦ Q₀)
    (fun l hna ↦ hprefix l (Nat.lt_of_not_ge hna)) (fun _ _ ↦ rfl)

/-- Capped Lipschitz total-variation bound for `tokenReplaceKernel` on prefix-agreeing pairs:
`tvMetric (tokenReplaceKernel ℓ β Q₀ x) (tokenReplaceKernel ℓ β Q₀ x') ≤
min ((1 - β) * dist x x') 1`. -/
theorem tvMetric_tokenReplaceKernel_le [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [DecidableEq 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀]
    {x x' : Hamming (fun _ : Fin L ↦ 𝒱)}
    (hprefix : ∀ l : Fin L, l.1 < L - ℓ → Hamming.ofHamming x l = Hamming.ofHamming x' l) :
    tvMetric (tokenReplaceKernel (L := L) ℓ β Q₀ x)
      (tokenReplaceKernel (L := L) ℓ β Q₀ x') ≤ min ((1 - β) * dist x x') 1 :=
  (tvMetric_tokenReplaceKernel_le_pow ℓ hβ₀ hβ₁ Q₀ hprefix).trans
    (one_sub_rpow_dist_le_min hβ₀ x x')

private lemma dist_le_len_of_prefix_eq [DecidableEq 𝒱] (ℓ : ℕ)
    {x x' : Hamming (fun _ : Fin L ↦ 𝒱)}
    (hprefix : ∀ l : Fin L, l.1 < L - ℓ → Hamming.ofHamming x l = Hamming.ofHamming x' l) :
    dist x x' ≤ (ℓ : ℝ) := by
  rw [Hamming.dist_eq_hammingDist, hammingDist]
  let S : Finset (Fin L) :=
    Finset.univ.filter fun l : Fin L ↦ Hamming.ofHamming x l ≠ Hamming.ofHamming x' l
  have hsub : S.image Fin.val ⊆ Finset.Ico (L - ℓ) L := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨l, hl, rfl⟩
    rw [Finset.mem_Ico]
    exact ⟨by by_contra hlt; exact (Finset.mem_filter.mp hl).2 (hprefix l (Nat.lt_of_not_ge hlt)),
      l.2⟩
  have hcard : S.card ≤ ℓ := by
    calc S.card = (S.image Fin.val).card :=
      (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.Ico (L - ℓ) L).card := Finset.card_le_card hsub
      _ = L - (L - ℓ) := Nat.card_Ico _ _
      _ ≤ ℓ := by omega
  exact_mod_cast hcard

/-- Suffix-length TV bound for `tokenReplaceKernel` on prefix-agreeing pairs:
`tvMetric (tokenReplaceKernel ℓ β Q₀ x) (tokenReplaceKernel ℓ β Q₀ x') ≤
min ((1 - β) * ℓ) 1`. -/
theorem tvMetric_tokenReplaceKernel_le_len [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀]
    {x x' : Hamming (fun _ : Fin L ↦ 𝒱)}
    (hprefix : ∀ l : Fin L, l.1 < L - ℓ → Hamming.ofHamming x l = Hamming.ofHamming x' l) :
    tvMetric (tokenReplaceKernel (L := L) ℓ β Q₀ x)
      (tokenReplaceKernel (L := L) ℓ β Q₀ x') ≤ min ((1 - β) * (ℓ : ℝ)) 1 := by
  classical
  exact (tvMetric_tokenReplaceKernel_le ℓ hβ₀ hβ₁ Q₀ hprefix).trans
    (min_le_min_right 1
      (mul_le_mul_of_nonneg_left (dist_le_len_of_prefix_eq ℓ hprefix) (sub_nonneg.mpr hβ₁)))

/-- Dobrushin coefficient bound for full-sequence (`ℓ = L`) token replacement:
`ProbabilityTheory.dobrushinCoeff (tokenReplaceKernel (L := L) L β Q₀) ≤
min ((1 - β) * L) 1`. -/
theorem dobrushinCoeff_tokenReplaceKernel_full_le [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀] :
    ProbabilityTheory.dobrushinCoeff (tokenReplaceKernel (L := L) L β Q₀) ≤
      min ((1 - β) * (L : ℝ)) 1 := by
  have _ := isMarkovKernel_tokenReplaceKernel (L := L) L hβ₀ hβ₁ Q₀
  refine dobrushinCoeff_le_of_forall
    (le_min (mul_nonneg (sub_nonneg.mpr hβ₁) (Nat.cast_nonneg L)) zero_le_one) fun x x' ↦ ?_
  exact tvMetric_tokenReplaceKernel_le_len L hβ₀ hβ₁ Q₀ fun l hl ↦ by simp at hl

/-- Conditional worst-case TV approximation modulus bound for last-`ℓ`-token replacement when every
point within radius `δ` of `𝒳` admits a radius-`δ` witness in `𝒳` agreeing on all unperturbed
coordinates `l.1 < L - ℓ`. -/
theorem etaT_tokenReplaceKernel_le_of_prefix [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [DecidableEq 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    (ℓ : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀]
    {𝒳 : Set (Hamming (fun _ : Fin L ↦ 𝒱))} {δ : ℝ} (hδ : 0 ≤ δ)
    (hprefix : ∀ x', supportDist x' 𝒳 ≤ δ →
      ∃ x₀ ∈ 𝒳, dist x' x₀ ≤ δ ∧
        ∀ l : Fin L, l.1 < L - ℓ → Hamming.ofHamming x₀ l = Hamming.ofHamming x' l) :
    etaT (tokenReplaceKernel (L := L) ℓ β Q₀) 𝒳 δ ≤ min ((1 - β) * δ) 1 := by
  have hmin_nonneg : 0 ≤ min ((1 - β) * δ) 1 :=
    le_min (mul_nonneg (sub_nonneg.mpr hβ₁) hδ) zero_le_one
  rw [etaT_def]
  refine Real.iSup_le (fun x' ↦ ?_) hmin_nonneg
  by_cases hx' : supportDist x' 𝒳 ≤ δ
  · rw [ciSup_pos hx']
    obtain ⟨x₀, hx₀, hdist_le, hpre⟩ := hprefix x' hx'
    have hbdd : BddBelow (Set.range fun x : 𝒳 ↦
        tvMetric (tokenReplaceKernel (L := L) ℓ β Q₀ x.1)
          (tokenReplaceKernel (L := L) ℓ β Q₀ x')) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact tvMetric_nonneg _ _⟩
    refine (ciInf_le hbdd ⟨x₀, hx₀⟩).trans ?_
    have htv := tvMetric_tokenReplaceKernel_le ℓ hβ₀ hβ₁ Q₀ hpre
    rw [dist_comm x₀ x'] at htv
    exact htv.trans
      (min_le_min_right 1 (mul_le_mul_of_nonneg_left hdist_le (sub_nonneg.mpr hβ₁)))
  · simp [hx', hmin_nonneg]

/-- Worst-case TV approximation modulus bound for full-sequence (`ℓ = L`) token replacement:
`etaT (tokenReplaceKernel (L := L) L β Q₀) 𝒳 δ ≤ min ((1 - β) * δ) 1`. -/
theorem etaT_tokenReplaceKernel_full_le [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [DecidableEq 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀]
    {𝒳 : Set (Hamming (fun _ : Fin L ↦ 𝒱))} (h𝒳 : 𝒳.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    etaT (tokenReplaceKernel (L := L) L β Q₀) 𝒳 δ ≤ min ((1 - β) * δ) 1 := by
  refine etaT_tokenReplaceKernel_le_of_prefix L hβ₀ hβ₁ Q₀ hδ fun x' hx' ↦ ?_
  obtain ⟨x₀, hx₀, hdist_eq⟩ := exists_nearest_in_finite h𝒳 x'
  exact ⟨x₀, hx₀, hdist_eq.trans hx', fun l hl ↦ by simp at hl⟩

/-- Base-independent extrapolation robustness for last-`ℓ`-token replacement under prefix
agreement: `extrapUncertainty (perturbedClass P (tokenReplaceKernel (L := L) ℓ β Q₀)) 𝒳 δ ≤ 2 * C`
with `C = min ((1 - β) * δ) 1`. -/
theorem prop_extrap_synonym_of_prefix [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [DecidableEq 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {𝓥 Θ : Type*} [MeasurableSpace 𝓥]
    (ℓ : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀]
    {𝒳 : Set (Hamming (fun _ : Fin L ↦ 𝒱))} (h𝒳 : 𝒳.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    (hprefix : ∀ x', supportDist x' 𝒳 ≤ δ →
      ∃ x₀ ∈ 𝒳, dist x' x₀ ≤ δ ∧
        ∀ l : Fin L, l.1 < L - ℓ → Hamming.ofHamming x₀ l = Hamming.ofHamming x' l) :
    ∃ C : ℝ, C = min ((1 - β) * δ) 1 ∧
      ∀ (P : Θ → Kernel (Hamming (fun _ : Fin L ↦ 𝒱)) 𝓥) [∀ θ, IsMarkovKernel (P θ)],
        extrapUncertainty (perturbedClass P (tokenReplaceKernel (L := L) ℓ β Q₀)) 𝒳 δ ≤
          2 * C := by
  refine ⟨min ((1 - β) * δ) 1, rfl, fun P _ ↦ ?_⟩
  have _ := isMarkovKernel_tokenReplaceKernel (L := L) ℓ hβ₀ hβ₁ Q₀
  have h1 := thm_extrap_perturb_part_i P (tokenReplaceKernel (L := L) ℓ β Q₀) h𝒳 hδ
  have h2 := etaT_tokenReplaceKernel_le_of_prefix ℓ hβ₀ hβ₁ Q₀ hδ hprefix
  linarith

/-- Base-independent extrapolation robustness for full-sequence (`ℓ = L`) token replacement:
there exists `C = min ((1 - β) * δ) 1` such that for every Markov base model family `P`,
`extrapUncertainty (perturbedClass P (tokenReplaceKernel (L := L) L β Q₀)) 𝒳 δ ≤ 2 * C`. -/
theorem prop_extrap_synonym_full [Finite 𝒱] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] [DecidableEq 𝒱]
    [MeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    [DiscreteMeasurableSpace (@Hamming (Fin L) (fun _ ↦ 𝒱))]
    {𝓥 Θ : Type*} [MeasurableSpace 𝓥]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (Q₀ : Measure 𝒱) [IsProbabilityMeasure Q₀]
    {𝒳 : Set (Hamming (fun _ : Fin L ↦ 𝒱))} (h𝒳 : 𝒳.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C : ℝ, C = min ((1 - β) * δ) 1 ∧
      ∀ (P : Θ → Kernel (Hamming (fun _ : Fin L ↦ 𝒱)) 𝓥) [∀ θ, IsMarkovKernel (P θ)],
        extrapUncertainty (perturbedClass P (tokenReplaceKernel (L := L) L β Q₀)) 𝒳 δ ≤
          2 * C := by
  refine prop_extrap_synonym_of_prefix L hβ₀ hβ₁ Q₀ h𝒳 hδ fun x' hx' ↦ ?_
  obtain ⟨x₀, hx₀, hdist_eq⟩ := exists_nearest_in_finite h𝒳 x'
  exact ⟨x₀, hx₀, hdist_eq.trans hx', fun l hl ↦ by simp at hl⟩

end SynonymReplacement

section IdentifyUnderShift

private lemma eq_zero_of_continuous_of_ae_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hae : g =ᵐ[volume] 0) (x : ℝ) : g x = 0 :=
  congrFun (Continuous.ae_eq_iff_eq volume continuous_const hg |>.mp hae.symm) x |>.symm

/-- Shift identifiability for continuous nonnegative integrable probability densities on `ℝ`: if
`f : ℝ → ℝ` is continuous, nonnegative, integrable, and satisfies `∫ x, f x = 1`, then
`∫ x, |f (x - a) - f (x - b)| = 0` implies `a = b`. -/
theorem lemma_identify_under_shift_of_nonneg {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_mass : ∫ x, f x = 1)
    {a b : ℝ} (h : ∫ x, |f (x - a) - f (x - b)| = 0) : a = b := by
  by_contra hne
  have hdiff_int : Integrable (fun x ↦ |f (x - a) - f (x - b)|) volume :=
    ((hf_int.comp_sub_right a).sub (hf_int.comp_sub_right b)).abs
  have hae : (fun x ↦ |f (x - a) - f (x - b)|) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      hdiff_int).mp h
  have hcont_diff : Continuous (fun x ↦ |f (x - a) - f (x - b)|) :=
    ((hf_cont.comp (continuous_id.sub continuous_const)).sub
      (hf_cont.comp (continuous_id.sub continuous_const))).abs
  have hpt : ∀ x, f (x - a) = f (x - b) := fun x ↦
    sub_eq_zero.mp (abs_eq_zero.mp (eq_zero_of_continuous_of_ae_eq_zero hcont_diff hae x))
  let p : ℝ := |a - b|
  have hp_pos : 0 < p := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hper : ∀ x, f (x + p) = f x := fun x ↦ by
    rcases le_or_gt b a with hba | hab
    · rw [show p = a - b from abs_of_nonneg (sub_nonneg.mpr hba)]
      simpa [add_sub_cancel_right, add_sub_assoc] using (hpt (x + a)).symm
    · rw [show p = b - a by rw [show p = |a - b| by rfl, abs_of_neg (sub_neg.mpr hab)]; ring]
      simpa [add_sub_cancel_right, add_sub_assoc] using hpt (x + b)
  have hper_nat : ∀ (k : ℕ) (x : ℝ), f (x + (k : ℝ) * p) = f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; push_cast
      rw [show x + ((k : ℝ) + 1) * p = (x + (k : ℝ) * p) + p by ring, hper, ih]
  have hper_int : ∀ (k : ℤ) (x : ℝ), f (x + (k : ℝ) * p) = f x := fun k x ↦ by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hper_nat n x
    · have h1 := hper_nat n (x + (-(n : ℤ) : ℝ) * p)
      push_cast at h1 ⊢
      rw [show x + -(n : ℝ) * p + (n : ℝ) * p = x by ring] at h1
      exact h1.symm
  have hex_pos : ∃ y : ℝ, 0 < f y := by
    by_contra hall
    push Not at hall
    have hzero : f = 0 := funext fun y ↦ le_antisymm (hall y) (hf_nonneg y)
    rw [hzero] at hf_mass; simp at hf_mass
  obtain ⟨y, hy_pos⟩ := hex_pos
  let k : ℤ := ⌊y / p⌋
  let x₀ : ℝ := y - (k : ℝ) * p
  have hx₀_nonneg : 0 ≤ x₀ := by linarith [(le_div_iff₀ hp_pos).mp (Int.floor_le (y / p))]
  have hx₀_le : x₀ ≤ p := by linarith [(div_lt_iff₀ hp_pos).mp (Int.lt_floor_add_one (y / p))]
  have hx₀_pos : 0 < f x₀ := by
    rwa [show f x₀ = f y by rw [← show x₀ + (k : ℝ) * p = y by dsimp [x₀]; ring, hper_int k x₀]]
  let I₀ : ℝ := ∫ x in (0 : ℝ)..p, f x
  have hI₀_pos : 0 < I₀ :=
    intervalIntegral.integral_pos hp_pos hf_cont.continuousOn
      (fun x _ ↦ hf_nonneg x) ⟨x₀, ⟨hx₀_nonneg, hx₀_le⟩, hx₀_pos⟩
  have hN_eq : ∀ N : ℕ, ∫ x in (0 : ℝ)..((N : ℝ) * p), f x = (N : ℝ) * I₀ := by
    intro N
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * p) (n := N) (μ := volume) (f := f)
      (fun k _ ↦ hf_cont.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul] at hadj
    rw [← hadj]
    have hterm : ∀ k ∈ Finset.range N,
        ∫ x in ((k : ℝ) * p)..(((k + 1 : ℕ) : ℝ) * p), f x = I₀ := fun k _ ↦ by
      have hshift := intervalIntegral.integral_comp_add_right f ((k : ℝ) * p)
        (a := 0) (b := p)
      simp only [zero_add, add_comm p ((k : ℝ) * p)] at hshift
      have heq : (fun x : ℝ ↦ f (x + (k : ℝ) * p)) = f := funext (hper_nat k)
      rw [heq] at hshift
      push_cast
      rw [add_mul, one_mul]
      exact hshift.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle_one : ∀ N : ℕ, (N : ℝ) * I₀ ≤ 1 := fun N ↦ by
    rw [← hN_eq N, intervalIntegral.integral_of_le (mul_nonneg (Nat.cast_nonneg N) hp_pos.le),
      ← hf_mass]
    exact setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / I₀)
  have hlt : 1 < (N : ℝ) * I₀ := (div_lt_iff₀ hI₀_pos).mp hN
  exact hlt.not_ge (hle_one N)

/-- Equivalence version of `lemma_identify_under_shift_of_nonneg`. -/
theorem lemma_identify_under_shift_of_nonneg_iff {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_mass : ∫ x, f x = 1)
    (a b : ℝ) : (∫ x, |f (x - a) - f (x - b)| = 0) ↔ a = b :=
  ⟨lemma_identify_under_shift_of_nonneg hf_cont hf_nonneg hf_int hf_mass,
    fun h ↦ by subst h; simp⟩

/-- Shift identifiability for continuous strictly positive integrable probability densities on `ℝ`:
if `f : ℝ → ℝ` is continuous, strictly positive, integrable, and satisfies `∫ x, f x = 1`, then
`∫ x, |f (x - a) - f (x - b)| = 0` implies `a = b`. -/
theorem lemma_identify_under_shift {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f volume) (hf_mass : ∫ x, f x = 1)
    {a b : ℝ} (h : ∫ x, |f (x - a) - f (x - b)| = 0) : a = b :=
  lemma_identify_under_shift_of_nonneg hf_cont (fun x ↦ (hf_pos x).le) hf_int hf_mass h

/-- Equivalence version of `lemma_identify_under_shift`. -/
theorem lemma_identify_under_shift_iff {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f volume) (hf_mass : ∫ x, f x = 1)
    (a b : ℝ) : (∫ x, |f (x - a) - f (x - b)| = 0) ↔ a = b :=
  ⟨lemma_identify_under_shift hf_cont hf_pos hf_int hf_mass, fun h ↦ by subst h; simp⟩

end IdentifyUnderShift

section QuadraticEngression

/-- Quadratic regression polynomial $g_\theta(x) = \theta_0 + \theta_1 x + \theta_2 x^2$. -/
def quadPoly (θ : ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  θ.1 + θ.2.1 * x + θ.2.2 * x ^ 2

/-- Definitional unfolding of `quadPoly`. -/
lemma quadPoly_def (θ : ℝ × ℝ × ℝ) :
    quadPoly θ = fun x ↦ θ.1 + θ.2.1 * x + θ.2.2 * x ^ 2 := by
  rfl

/-- Pointwise evaluation of `quadPoly`. -/
@[simp, grind =]
lemma quadPoly_apply (θ : ℝ × ℝ × ℝ) (x : ℝ) :
    quadPoly θ x = θ.1 + θ.2.1 * x + θ.2.2 * x ^ 2 := by
  rfl

/-- Conditional distribution of $g_\theta(x + \eta) + \beta x + \xi$ given input $x : \mathbb{R}$.
-/
noncomputable def engressLaw (μ_η μ_ξ : Measure ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) (x : ℝ) :
    Measure ℝ :=
  (μ_η.prod μ_ξ).map fun z ↦ quadPoly p.1 (x + z.1) + p.2 * x + z.2

/-- Definitional unfolding of `engressLaw`. -/
lemma engressLaw_def (μ_η μ_ξ : Measure ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) (x : ℝ) :
    engressLaw μ_η μ_ξ p x =
      (μ_η.prod μ_ξ).map fun z ↦ quadPoly p.1 (x + z.1) + p.2 * x + z.2 := by
  rfl

private lemma continuous_engressMap (p : (ℝ × ℝ × ℝ) × ℝ) :
    Continuous fun xz : ℝ × (ℝ × ℝ) ↦ quadPoly p.1 (xz.1 + xz.2.1) + p.2 * xz.1 + xz.2.2 := by
  simp only [quadPoly_apply]
  fun_prop

/-- `engressLaw μ_η μ_ξ p x` is a probability measure whenever `μ_η` and `μ_ξ` are probability
measures. -/
instance instIsProbabilityMeasureEngressLaw (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] (p : (ℝ × ℝ × ℝ) × ℝ) (x : ℝ) :
    IsProbabilityMeasure (engressLaw μ_η μ_ξ p x) := by
  refine ⟨?_⟩
  have hmx : Measurable fun z : ℝ × ℝ ↦ quadPoly p.1 (x + z.1) + p.2 * x + z.2 :=
    ((continuous_engressMap p).comp (continuous_const.prodMk continuous_id)).measurable
  rw [engressLaw_def, Measure.map_apply hmx MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma measurable_engressLaw (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] (p : (ℝ × ℝ × ℝ) × ℝ) :
    Measurable (engressLaw μ_η μ_ξ p) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hfun : (fun x : ℝ ↦ engressLaw μ_η μ_ξ p x s) =
      fun x : ℝ ↦ ∫⁻ z : ℝ × ℝ,
        s.indicator (1 : ℝ → ℝ≥0∞) (quadPoly p.1 (x + z.1) + p.2 * x + z.2) ∂(μ_η.prod μ_ξ) := by
    ext x
    have hmx : Measurable fun z : ℝ × ℝ ↦ quadPoly p.1 (x + z.1) + p.2 * x + z.2 :=
      ((continuous_engressMap p).comp (continuous_const.prodMk continuous_id)).measurable
    rw [engressLaw_def, Measure.map_apply hmx hs, ← lintegral_indicator_one (hs.preimage hmx)]
    congr 1
  rw [hfun]
  have hm_joint : Measurable fun xz : ℝ × (ℝ × ℝ) ↦
      s.indicator (1 : ℝ → ℝ≥0∞) (quadPoly p.1 (xz.1 + xz.2.1) + p.2 * xz.1 + xz.2.2) :=
    (measurable_one.indicator hs).comp (continuous_engressMap p).measurable
  exact hm_joint.lintegral_prod_right'

/-- Conditional Markov kernel of the quadratic pre-post-additive noise model
$Y = g_\theta(x + \eta) + \beta x + \xi$. -/
noncomputable def engressKernel (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] (p : (ℝ × ℝ × ℝ) × ℝ) :
    Kernel ℝ ℝ where
  toFun := engressLaw μ_η μ_ξ p
  measurable' := measurable_engressLaw μ_η μ_ξ p

/-- Definitional unfolding of `engressKernel` on underlying functions. -/
lemma engressKernel_def (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] (p : (ℝ × ℝ × ℝ) × ℝ) :
    (engressKernel μ_η μ_ξ p : ℝ → Measure ℝ) = engressLaw μ_η μ_ξ p := by
  rfl

/-- Evaluation of `engressKernel` at `x` equals `engressLaw`. -/
@[simp, grind =]
lemma engressKernel_apply (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] (p : (ℝ × ℝ × ℝ) × ℝ) (x : ℝ) :
    engressKernel μ_η μ_ξ p x = engressLaw μ_η μ_ξ p x := by
  rfl

/-- `engressKernel μ_η μ_ξ p` is a Markov kernel for every parameter pair `p = (θ, β)`. -/
instance instIsMarkovKernelEngressKernel (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ] (p : (ℝ × ℝ × ℝ) × ℝ) :
    IsMarkovKernel (engressKernel μ_η μ_ξ p) := by
  refine ⟨fun x ↦ ?_⟩
  rw [engressKernel_apply]
  infer_instance

/-- An $L^2$ probability measure on `ℝ` with unbounded support has strictly positive second
moment. -/
theorem integral_sq_pos_of_unbounded_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_L2 : MemLp (id : ℝ → ℝ) 2 μ) (hμ_unbdd : ∀ R : ℝ, 0 < μ {z : ℝ | R ≤ |z|}) :
    0 < ∫ z, z ^ 2 ∂μ := by
  have hint_sq : Integrable (fun z : ℝ ↦ z ^ 2) μ :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp hμ_L2
  let A : Set ℝ := {z : ℝ | 1 ≤ |z|}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hA_pos : 0 < μ.real A :=
    ENNReal.toReal_pos (hμ_unbdd 1).ne' (measure_ne_top μ A)
  have hind_int : Integrable (A.indicator fun _ : ℝ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hmono : A.indicator (fun _ : ℝ ↦ (1 : ℝ)) ≤ fun z : ℝ ↦ z ^ 2 := fun z ↦ by
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      have hz1 : 1 ≤ |z| := hz
      nlinarith [sq_abs z]
    · rw [Set.indicator_of_notMem hz]
      exact sq_nonneg z
  have hint_le : ∫ z, A.indicator (fun _ : ℝ ↦ (1 : ℝ)) z ∂μ ≤ ∫ z, z ^ 2 ∂μ :=
    integral_mono hind_int hint_sq hmono
  have hind_eq : ∫ z, A.indicator (fun _ : ℝ ↦ (1 : ℝ)) z ∂μ = μ.real A := by
    rw [integral_indicator hA_meas]
    simp [measureReal_def]
  linarith

private lemma integral_id_eq_zero_of_symm {μ : Measure ℝ}
    (hμ_symm : μ.map (-·) = μ) :
    ∫ z, z ∂μ = 0 := by
  have hmap : ∫ z, z ∂(μ.map (-·)) = ∫ z, (-z) ∂μ :=
    integral_map measurable_neg.aemeasurable continuous_id.aestronglyMeasurable
  rw [hμ_symm, integral_neg] at hmap
  linarith

private lemma engressLaw_expectation (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ]
    (hη_symm : μ_η.map (-·) = μ_η) (hξ_symm : μ_ξ.map (-·) = μ_ξ)
    (hη_L2 : MemLp (id : ℝ → ℝ) 2 μ_η) (hξ_L2 : MemLp (id : ℝ → ℝ) 2 μ_ξ)
    (θ : ℝ × ℝ × ℝ) (β x : ℝ) :
    ∫ y, y ∂engressLaw μ_η μ_ξ (θ, β) x =
      (θ.1 + θ.2.2 * ∫ z, z ^ 2 ∂μ_η) + (θ.2.1 + β) * x + θ.2.2 * x ^ 2 := by
  have hη_sq : Integrable (fun z : ℝ ↦ z ^ 2) μ_η :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp hη_L2
  have hη_id : Integrable (id : ℝ → ℝ) μ_η := hη_L2.integrable (by norm_num)
  have hξ_id : Integrable (id : ℝ → ℝ) μ_ξ := hξ_L2.integrable (by norm_num)
  have hη_zero : ∫ z, z ∂μ_η = 0 := integral_id_eq_zero_of_symm hη_symm
  have hξ_zero : ∫ z, z ∂μ_ξ = 0 := integral_id_eq_zero_of_symm hξ_symm
  let f₁ : ℝ → ℝ := fun η ↦
    (θ.1 + (θ.2.1 + β) * x + θ.2.2 * x ^ 2) + (θ.2.1 + 2 * θ.2.2 * x) * η + θ.2.2 * η ^ 2
  have hf₁_int : Integrable f₁ μ_η :=
    ((integrable_const _).add (hη_id.const_mul _)).add (hη_sq.const_mul _)
  have hmap_eq : (fun z : ℝ × ℝ ↦ quadPoly θ (x + z.1) + β * x + z.2) =
      fun z : ℝ × ℝ ↦ f₁ z.1 + z.2 := by
    ext ⟨η, ξ⟩; dsimp [f₁, quadPoly]; ring
  have hmeas_map : Measurable fun z : ℝ × ℝ ↦ quadPoly θ (x + z.1) + β * x + z.2 :=
    ((continuous_engressMap (θ, β)).comp (continuous_const.prodMk continuous_id)).measurable
  change ∫ y, id y ∂(engressLaw μ_η μ_ξ (θ, β) x) = _
  rw [engressLaw_def, integral_map hmeas_map.aemeasurable continuous_id.aestronglyMeasurable]
  simp_rw [id_eq, hmap_eq]
  rw [integral_add (f := fun z : ℝ × ℝ ↦ f₁ z.1) (g := fun z : ℝ × ℝ ↦ z.2)
      (hf₁_int.comp_fst μ_ξ) (hξ_id.comp_snd μ_η),
    integral_prod (fun z : ℝ × ℝ ↦ f₁ z.1) (hf₁_int.comp_fst μ_ξ),
    integral_prod (fun z : ℝ × ℝ ↦ z.2) (hξ_id.comp_snd μ_η)]
  simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul, hξ_zero, mul_zero, add_zero]
  have hf₁_int_eq : ∫ η, f₁ η ∂μ_η =
      (θ.1 + (θ.2.1 + β) * x + θ.2.2 * x ^ 2) +
        (θ.2.1 + 2 * θ.2.2 * x) * ∫ η, η ∂μ_η + θ.2.2 * ∫ η, η ^ 2 ∂μ_η := by
    dsimp only [f₁]
    rw [integral_add (f := fun η : ℝ ↦ (θ.1 + (θ.2.1 + β) * x + θ.2.2 * x ^ 2) +
          (θ.2.1 + 2 * θ.2.2 * x) * η) (g := fun η : ℝ ↦ θ.2.2 * η ^ 2)
        ((integrable_const _).add (hη_id.const_mul _)) (hη_sq.const_mul _),
      integral_add (f := fun _ : ℝ ↦ θ.1 + (θ.2.1 + β) * x + θ.2.2 * x ^ 2)
        (g := fun η : ℝ ↦ (θ.2.1 + 2 * θ.2.2 * x) * η)
        (integrable_const _) (hη_id.const_mul _),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_const_mul]
  rw [hf₁_int_eq, hη_zero, mul_zero, add_zero]
  ring

private lemma quad_coeff_eq_of_three_points {A₀ A₁ A₂ B₀ B₁ B₂ x₁ x₂ x₃ : ℝ}
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (h1 : A₀ + A₁ * x₁ + A₂ * x₁ ^ 2 = B₀ + B₁ * x₁ + B₂ * x₁ ^ 2)
    (h2 : A₀ + A₁ * x₂ + A₂ * x₂ ^ 2 = B₀ + B₁ * x₂ + B₂ * x₂ ^ 2)
    (h3 : A₀ + A₁ * x₃ + A₂ * x₃ ^ 2 = B₀ + B₁ * x₃ + B₂ * x₃ ^ 2) :
    A₀ = B₀ ∧ A₁ = B₁ ∧ A₂ = B₂ := by
  have d12 : (A₁ - B₁) + (A₂ - B₂) * (x₁ + x₂) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx₁₂.symm)
    linear_combination h2 - h1
  have d13 : (A₁ - B₁) + (A₂ - B₂) * (x₁ + x₃) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx₁₃.symm)
    linear_combination h3 - h1
  have d2 : A₂ - B₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx₂₃)
    linear_combination d12 - d13
  have d1 : A₁ - B₁ = 0 := by linear_combination d12 - (x₁ + x₂) * d2
  have d0 : A₀ - B₀ = 0 := by linear_combination h1 - x₁ * d1 - x₁ ^ 2 * d2
  exact ⟨sub_eq_zero.mp d0, sub_eq_zero.mp d1, sub_eq_zero.mp d2⟩

private lemma engressLaw_centered_second_moment (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ]
    (hη_symm : μ_η.map (-·) = μ_η) (hξ_symm : μ_ξ.map (-·) = μ_ξ)
    (hη_L2 : MemLp (id : ℝ → ℝ) 2 μ_η) (hξ_L2 : MemLp (id : ℝ → ℝ) 2 μ_ξ)
    (θ₀ θ₁ β x : ℝ) :
    ∫ y, (y - (θ₀ + (θ₁ + β) * x)) ^ 2 ∂engressLaw μ_η μ_ξ ((θ₀, θ₁, 0), β) x =
      θ₁ ^ 2 * ∫ z, z ^ 2 ∂μ_η + ∫ z, z ^ 2 ∂μ_ξ := by
  have hη_sq : Integrable (fun z : ℝ ↦ z ^ 2) μ_η :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp hη_L2
  have hξ_sq : Integrable (fun z : ℝ ↦ z ^ 2) μ_ξ :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp hξ_L2
  have hη_id : Integrable (id : ℝ → ℝ) μ_η := hη_L2.integrable (by norm_num)
  have hξ_id : Integrable (id : ℝ → ℝ) μ_ξ := hξ_L2.integrable (by norm_num)
  have hη_zero : ∫ z, z ∂μ_η = 0 := integral_id_eq_zero_of_symm hη_symm
  have hξ_zero : ∫ z, z ∂μ_ξ = 0 := integral_id_eq_zero_of_symm hξ_symm
  have hmeas_map : Measurable fun z : ℝ × ℝ ↦ quadPoly (θ₀, θ₁, 0) (x + z.1) + β * x + z.2 :=
    ((continuous_engressMap ((θ₀, θ₁, 0), β)).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hcont_sub : Continuous fun y : ℝ ↦ (y - (θ₀ + (θ₁ + β) * x)) ^ 2 := by fun_prop
  rw [engressLaw_def, integral_map hmeas_map.aemeasurable hcont_sub.aestronglyMeasurable]
  have hsim : (fun z : ℝ × ℝ ↦
      (quadPoly (θ₀, θ₁, 0) (x + z.1) + β * x + z.2 - (θ₀ + (θ₁ + β) * x)) ^ 2) =
      fun z : ℝ × ℝ ↦ θ₁ ^ 2 * z.1 ^ 2 + 2 * θ₁ * (z.1 * z.2) + z.2 ^ 2 := by
    ext ⟨η, ξ⟩; simp only [quadPoly_apply]; ring
  rw [hsim]
  have hcross_int : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) (μ_η.prod μ_ξ) :=
    hη_id.mul_prod hξ_id
  have h1_int : Integrable (fun z : ℝ × ℝ ↦ θ₁ ^ 2 * z.1 ^ 2) (μ_η.prod μ_ξ) :=
    (hη_sq.const_mul (θ₁ ^ 2)).comp_fst μ_ξ
  have h2_int : Integrable (fun z : ℝ × ℝ ↦ 2 * θ₁ * (z.1 * z.2)) (μ_η.prod μ_ξ) :=
    hcross_int.const_mul (2 * θ₁)
  have h3_int : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (μ_η.prod μ_ξ) :=
    hξ_sq.comp_snd μ_η
  rw [integral_add (f := fun z : ℝ × ℝ ↦ θ₁ ^ 2 * z.1 ^ 2 + 2 * θ₁ * (z.1 * z.2))
      (g := fun z : ℝ × ℝ ↦ z.2 ^ 2) (h1_int.add h2_int) h3_int,
    integral_add (f := fun z : ℝ × ℝ ↦ θ₁ ^ 2 * z.1 ^ 2)
      (g := fun z : ℝ × ℝ ↦ 2 * θ₁ * (z.1 * z.2)) h1_int h2_int,
    integral_const_mul, integral_const_mul,
    integral_prod (fun z : ℝ × ℝ ↦ z.1 ^ 2) (hη_sq.comp_fst μ_ξ),
    integral_prod (fun z : ℝ × ℝ ↦ z.2 ^ 2) h3_int,
    integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)]
  simp [measureReal_def, hη_zero, hξ_zero]

private lemma engressLaw_flip (μ_η μ_ξ : Measure ℝ) [IsProbabilityMeasure μ_ξ]
    (hη_symm : μ_η.map (-·) = μ_η) (θ₀ θ₁ β x : ℝ) :
    engressLaw μ_η μ_ξ ((θ₀, θ₁, 0), β) x =
      engressLaw μ_η μ_ξ ((θ₀, -θ₁, 0), β + 2 * θ₁) x := by
  have hprod_map : (μ_η.prod μ_ξ).map (Prod.map (-· : ℝ → ℝ) id) = μ_η.prod μ_ξ := by
    rw [← Measure.map_prod_map μ_η μ_ξ measurable_neg measurable_id, hη_symm, Measure.map_id]
  have hfun : (fun z : ℝ × ℝ ↦ quadPoly (θ₀, -θ₁, 0) (x + z.1) + (β + 2 * θ₁) * x + z.2) ∘
      Prod.map (-· : ℝ → ℝ) id =
      fun z : ℝ × ℝ ↦ quadPoly (θ₀, θ₁, 0) (x + z.1) + β * x + z.2 := by
    ext ⟨η, ξ⟩; simp only [Function.comp_apply, Prod.map_apply, id_eq, quadPoly_apply]; ring
  have hm_rhs : Measurable fun z : ℝ × ℝ ↦
      quadPoly (θ₀, -θ₁, 0) (x + z.1) + (β + 2 * θ₁) * x + z.2 :=
    ((continuous_engressMap ((θ₀, -θ₁, 0), β + 2 * θ₁)).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hm_flip : Measurable (Prod.map (-· : ℝ → ℝ) id) :=
    measurable_neg.prodMap (measurable_id : Measurable (id : ℝ → ℝ))
  have hmap_comp :
      ((μ_η.prod μ_ξ).map (Prod.map (-· : ℝ → ℝ) id)).map
        (fun z : ℝ × ℝ ↦ quadPoly (θ₀, -θ₁, 0) (x + z.1) + (β + 2 * θ₁) * x + z.2) =
      (μ_η.prod μ_ξ).map
        ((fun z : ℝ × ℝ ↦ quadPoly (θ₀, -θ₁, 0) (x + z.1) + (β + 2 * θ₁) * x + z.2) ∘
          Prod.map (-· : ℝ → ℝ) id) :=
    Measure.map_map hm_rhs hm_flip
  rw [engressLaw_def, engressLaw_def]
  dsimp only
  rw [← hfun, ← hmap_comp, hprod_map]

private lemma charFun_engressLaw (μ_η μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ]
    (θ : ℝ × ℝ × ℝ) (β x t : ℝ) :
    charFun (engressLaw μ_η μ_ξ (θ, β) x) t =
      Complex.exp (((t * (θ.1 + (θ.2.1 + β) * x + θ.2.2 * x ^ 2) : ℝ) : ℂ) * Complex.I) *
        (∫ η, Complex.exp
          (((t * ((θ.2.1 + 2 * θ.2.2 * x) * η + θ.2.2 * η ^ 2) : ℝ) : ℂ) * Complex.I) ∂μ_η) *
        charFun μ_ξ t := by
  have hmeas_map : Measurable fun z : ℝ × ℝ ↦ quadPoly θ (x + z.1) + β * x + z.2 :=
    ((continuous_engressMap (θ, β)).comp (continuous_const.prodMk continuous_id)).measurable
  have hcont_exp : Continuous fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) := by
    fun_prop
  rw [charFun_apply_real, engressLaw_def,
    integral_map hmeas_map.aemeasurable hcont_exp.aestronglyMeasurable]
  let g : ℝ := θ.1 + (θ.2.1 + β) * x + θ.2.2 * x ^ 2
  let a : ℝ := θ.2.1 + 2 * θ.2.2 * x
  let c : ℝ := θ.2.2
  have hexp_split :
      (fun z : ℝ × ℝ ↦
        Complex.exp ((t : ℂ) * ((quadPoly θ (x + z.1) + β * x + z.2 : ℝ) : ℂ) * Complex.I)) =
      fun z : ℝ × ℝ ↦
        Complex.exp (((t * g : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((t * (a * z.1 + c * z.1 ^ 2) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((t : ℂ) * (z.2 : ℂ) * Complex.I)) := by
    ext ⟨η, ξ⟩
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [quadPoly_apply, g, a, c]
    push_cast
    ring
  rw [hexp_split, integral_const_mul,
    integral_prod_mul
      (f := fun η : ℝ ↦ Complex.exp (((t * (a * η + c * η ^ 2) : ℝ) : ℂ) * Complex.I))
      (g := fun ξ : ℝ ↦ Complex.exp ((t : ℂ) * (ξ : ℂ) * Complex.I)),
    charFun_apply_real]
  ring

private lemma symm_exp_cos_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_symm : μ.map (-·) = μ) (a c t : ℝ) :
    2 * ∫ z, Complex.exp (((t * (a * z + c * z ^ 2) : ℝ) : ℂ) * Complex.I) ∂μ =
      ∫ z, Complex.exp (((t * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
        ((2 * Real.cos (a * t * z) : ℝ) : ℂ) ∂μ := by
  have hint : Integrable
      (fun z : ℝ ↦ Complex.exp (((t * (a * z + c * z ^ 2) : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
  have hint_neg : Integrable
      (fun z : ℝ ↦ Complex.exp (((t * (a * (-z) + c * (-z) ^ 2) : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
  have hneg_eq :
      ∫ z, Complex.exp (((t * (a * (-z) + c * (-z) ^ 2) : ℝ) : ℂ) * Complex.I) ∂μ =
      ∫ z, Complex.exp (((t * (a * z + c * z ^ 2) : ℝ) : ℂ) * Complex.I) ∂μ := by
    have hmap := integral_map (μ := μ) measurable_neg.aemeasurable
      (by fun_prop : Continuous fun z : ℝ ↦
        Complex.exp (((t * (a * z + c * z ^ 2) : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
    rw [hμ_symm] at hmap
    exact hmap.symm
  have hsum : (2 : ℂ) * ∫ z, Complex.exp (((t * (a * z + c * z ^ 2) : ℝ) : ℂ) * Complex.I) ∂μ =
      ∫ z, (Complex.exp (((t * (a * z + c * z ^ 2) : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((t * (a * (-z) + c * (-z) ^ 2) : ℝ) : ℂ) * Complex.I)) ∂μ := by
    rw [integral_add hint hint_neg, hneg_eq, two_mul]
  rw [hsum]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have h1 : Complex.exp (((t * (a * z + c * z ^ 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((a * t * z : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 2; push_cast; ring
  have h2 : Complex.exp (((t * (a * (-z) + c * (-z) ^ 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(a * t * z) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, h2, ← mul_add, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  push_cast
  ring

private lemma tendsto_one_sub_cos_mul_div_sq (k : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ (1 - Real.cos (k * t)) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds (k ^ 2 / 2)) := by
  by_cases hk : k = 0
  · subst hk
    simp only [zero_mul, Real.cos_zero, sub_self, zero_div, zero_pow (by norm_num : 2 ≠ 0)]
    exact tendsto_const_nhds
  · have hsin_lim : Filter.Tendsto (fun u : ℝ ↦ Real.sin u / u)
        (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds 1) := by
      simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have hmul_tend : Filter.Tendsto (fun t : ℝ ↦ k / 2 * t)
        (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun t : ℝ ↦ k / 2 * t := continuous_const.mul continuous_id
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero (div_ne_zero hk (by norm_num)) ht
    have hcomp := hsin_lim.comp hmul_tend
    have hsq : Filter.Tendsto (fun t : ℝ ↦ (k ^ 2 / 2) * (Real.sin (k / 2 * t) / (k / 2 * t)) ^ 2)
        (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (nhds ((k ^ 2 / 2) * 1 ^ 2)) :=
      tendsto_const_nhds.mul (hcomp.pow 2)
    rw [one_pow, mul_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hcos : 1 - Real.cos (k * t) = 2 * Real.sin (k / 2 * t) ^ 2 := by
      have h := Real.sin_sq_eq_half_sub (k / 2 * t)
      rw [show 2 * (k / 2 * t) = k * t by ring] at h
      linarith
    rw [hcos]
    field_simp [ht, hk]

private lemma cos_diff_div_sq_bound (a b t z : ℝ) (ht : t ≠ 0) :
    |(Real.cos (a * t * z) - Real.cos (b * t * z)) / t ^ 2| ≤ ((a ^ 2 + b ^ 2) / 2) * z ^ 2 := by
  have hcos_bnd : ∀ u : ℝ, |1 - Real.cos u| ≤ u ^ 2 / 2 := fun u ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one u))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
  have h1 : |Real.cos (a * t * z) - Real.cos (b * t * z)| ≤
      |1 - Real.cos (b * t * z)| + |1 - Real.cos (a * t * z)| := by
    rw [show Real.cos (a * t * z) - Real.cos (b * t * z) =
      (1 - Real.cos (b * t * z)) - (1 - Real.cos (a * t * z)) by ring]
    exact abs_sub _ _
  have h2 : |Real.cos (a * t * z) - Real.cos (b * t * z)| ≤
      ((a ^ 2 + b ^ 2) / 2) * z ^ 2 * t ^ 2 := by
    calc |Real.cos (a * t * z) - Real.cos (b * t * z)|
      _ ≤ |1 - Real.cos (b * t * z)| + |1 - Real.cos (a * t * z)| := h1
      _ ≤ (b * t * z) ^ 2 / 2 + (a * t * z) ^ 2 / 2 :=
          add_le_add (hcos_bnd _) (hcos_bnd _)
      _ = ((a ^ 2 + b ^ 2) / 2) * z ^ 2 * t ^ 2 := by ring
  rw [abs_div, abs_of_pos (sq_pos_of_ne_zero ht)]
  exact (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr h2

private lemma eq_sq_of_charFun_eq_engress (μ_η : Measure ℝ) [IsProbabilityMeasure μ_η]
    (hη_symm : μ_η.map (-·) = μ_η) (hη_L2 : MemLp (id : ℝ → ℝ) 2 μ_η)
    (hη_sq_pos : 0 < ∫ z, z ^ 2 ∂μ_η) (a b c : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (heq : ∀ t : ℝ, |t| < δ₀ →
      ∫ η, Complex.exp (((t * (a * η + c * η ^ 2) : ℝ) : ℂ) * Complex.I) ∂μ_η =
      ∫ η, Complex.exp (((t * (b * η + c * η ^ 2) : ℝ) : ℂ) * Complex.I) ∂μ_η) :
    a ^ 2 = b ^ 2 := by
  have hη_sq_int : Integrable (fun z : ℝ ↦ z ^ 2) μ_η :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp hη_L2
  let tseq : ℕ → ℝ := fun n ↦ (δ₀ / 2) / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < tseq n := fun n ↦ by positivity
  have ht_lt : ∀ n, |tseq n| < δ₀ := fun n ↦ by
    rw [abs_of_pos (ht_pos n)]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : (δ₀ / 2) / ((n : ℝ) + 1) ≤ δ₀ / 2 := div_le_self (by positivity) h1
    linarith
  have ht_tend : Filter.Tendsto tseq Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have ht_within : Filter.Tendsto tseq Filter.atTop (nhdsWithin 0 ({0} : Set ℝ)ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
      (Filter.Eventually.of_forall fun n ↦ (ht_pos n).ne')
  let F : ℕ → ℝ → ℂ := fun n z ↦
    Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
      (((Real.cos (a * tseq n * z) - Real.cos (b * tseq n * z)) / (tseq n) ^ 2 : ℝ) : ℂ)
  have hF_zero : ∀ n : ℕ, ∫ z, F n z ∂μ_η = 0 := fun n ↦ by
    have hsym_eq :
        ∫ z, Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((2 * Real.cos (a * tseq n * z) : ℝ) : ℂ) ∂μ_η =
        ∫ z, Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((2 * Real.cos (b * tseq n * z) : ℝ) : ℂ) ∂μ_η := by
      rw [← symm_exp_cos_integral μ_η hη_symm a c (tseq n),
        ← symm_exp_cos_integral μ_η hη_symm b c (tseq n), heq (tseq n) (ht_lt n)]
    have ha_int : Integrable (fun z ↦
        Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((2 * Real.cos (a * tseq n * z) : ℝ) : ℂ)) μ_η :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun z ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
          linarith [Real.abs_cos_le_one (a * tseq n * z)])
    have hb_int : Integrable (fun z ↦
        Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
          ((2 * Real.cos (b * tseq n * z) : ℝ) : ℂ)) μ_η :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun z ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
          linarith [Real.abs_cos_le_one (b * tseq n * z)])
    have hsub0 :
        ∫ z, (Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
            ((2 * Real.cos (a * tseq n * z) : ℝ) : ℂ) -
          Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
            ((2 * Real.cos (b * tseq n * z) : ℝ) : ℂ)) ∂μ_η = 0 := by
      rw [integral_sub ha_int hb_int, hsym_eq, sub_self]
    have hF_rw : (fun z : ℝ ↦ F n z) = fun z : ℝ ↦ (1 / (2 * (tseq n : ℂ) ^ 2)) *
        (Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
            ((2 * Real.cos (a * tseq n * z) : ℝ) : ℂ) -
          Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I) *
            ((2 * Real.cos (b * tseq n * z) : ℝ) : ℂ)) := by
      ext z
      dsimp only [F]
      push_cast
      have htn : (tseq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos n).ne'
      field_simp [htn]
    rw [hF_rw, integral_const_mul, hsub0, mul_zero]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ_η := fun n ↦
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  let bound : ℝ → ℝ := fun z ↦ ((a ^ 2 + b ^ 2) / 2) * z ^ 2
  have hbound_int : Integrable bound μ_η := hη_sq_int.const_mul _
  have hF_bound : ∀ n : ℕ, ∀ᵐ z ∂μ_η, ‖F n z‖ ≤ bound z := fun n ↦
    Filter.Eventually.of_forall fun z ↦ by
      dsimp only [F, bound]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact cos_diff_div_sq_bound a b (tseq n) z (ht_pos n).ne'
  let F_lim : ℝ → ℂ := fun z ↦ ((((b ^ 2 - a ^ 2) / 2) * z ^ 2 : ℝ) : ℂ)
  have hF_lim : ∀ᵐ z ∂μ_η, Filter.Tendsto (fun n ↦ F n z) Filter.atTop (nhds (F_lim z)) :=
    Filter.Eventually.of_forall fun z ↦ by
      have hexp_lim : Filter.Tendsto
          (fun n ↦ Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I))
          Filter.atTop (nhds 1) := by
        have hc : Continuous fun t : ℝ ↦
            Complex.exp (((t * c * z ^ 2 : ℝ) : ℂ) * Complex.I) := by fun_prop
        have ht0 : Filter.Tendsto
            (fun n ↦ Complex.exp (((tseq n * c * z ^ 2 : ℝ) : ℂ) * Complex.I))
            Filter.atTop (nhds (Complex.exp (((0 * c * z ^ 2 : ℝ) : ℂ) * Complex.I))) :=
          (hc.continuousAt (x := 0)).tendsto.comp ht_tend
        simpa using ht0
      have ha_lim : Filter.Tendsto (fun n ↦ (1 - Real.cos ((a * z) * tseq n)) / (tseq n) ^ 2)
          Filter.atTop (nhds ((a * z) ^ 2 / 2)) :=
        (tendsto_one_sub_cos_mul_div_sq (a * z)).comp ht_within
      have hb_lim : Filter.Tendsto (fun n ↦ (1 - Real.cos ((b * z) * tseq n)) / (tseq n) ^ 2)
          Filter.atTop (nhds ((b * z) ^ 2 / 2)) :=
        (tendsto_one_sub_cos_mul_div_sq (b * z)).comp ht_within
      have hdiff_lim : Filter.Tendsto
          (fun n ↦ (Real.cos (a * tseq n * z) - Real.cos (b * tseq n * z)) / (tseq n) ^ 2)
          Filter.atTop (nhds (((b ^ 2 - a ^ 2) / 2) * z ^ 2)) := by
        have hsub := hb_lim.sub ha_lim
        rw [show (b * z) ^ 2 / 2 - (a * z) ^ 2 / 2 =
          ((b ^ 2 - a ^ 2) / 2) * z ^ 2 by ring] at hsub
        refine hsub.congr fun n ↦ ?_
        rw [mul_right_comm a (tseq n) z, mul_right_comm b (tseq n) z]
        ring
      have hmul := hexp_lim.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hdiff_lim)
      simpa [F, F_lim] using hmul
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  have hlim_eq : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℂ)) Filter.atTop (nhds (∫ z, F_lim z ∂μ_η)) :=
    htend.congr fun n ↦ hF_zero n
  have hint_zero : ∫ z, F_lim z ∂μ_η = 0 := (tendsto_const_nhds_iff.mp hlim_eq).symm
  have hrew : (fun z : ℝ ↦ F_lim z) = fun z : ℝ ↦
      (((b ^ 2 - a ^ 2) / 2 : ℝ) : ℂ) * ((z ^ 2 : ℝ) : ℂ) := by
    ext z
    dsimp only [F_lim]
    rw [← Complex.ofReal_mul]
  rw [hrew, integral_const_mul, _root_.integral_complex_ofReal] at hint_zero
  have hreal_zero : ((((b ^ 2 - a ^ 2) / 2) * ∫ z, z ^ 2 ∂μ_η : ℝ) : ℂ) = 0 := by
    simpa [Complex.ofReal_mul] using hint_zero
  have hmul0 : ((b ^ 2 - a ^ 2) / 2) * ∫ z, z ^ 2 ∂μ_η = 0 := Complex.ofReal_eq_zero.mp hreal_zero
  have hdiff0 : (b ^ 2 - a ^ 2) / 2 = 0 := (mul_eq_zero.mp hmul0).resolve_right hη_sq_pos.ne'
  linarith

/-- Quadratic engression extrapolability: over any `𝒳 : Set ℝ` containing at least three distinct
points and fixed symmetric $L^2$ noise laws `μ_η, μ_ξ` with `μ_η` having unbounded support, the
class of quadratic pre-post-additive noise models `Set.range (engressKernel μ_η μ_ξ)` is
extrapolable over `𝒳`. -/
theorem prop_propF1_engression {𝒳 : Set ℝ}
    (h𝒳 : ∃ x₁ ∈ 𝒳, ∃ x₂ ∈ 𝒳, ∃ x₃ ∈ 𝒳, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃)
    (μ_η μ_ξ : Measure ℝ) [IsProbabilityMeasure μ_η] [IsProbabilityMeasure μ_ξ]
    (hη_symm : μ_η.map (-·) = μ_η) (hξ_symm : μ_ξ.map (-·) = μ_ξ)
    (hη_L2 : MemLp (id : ℝ → ℝ) 2 μ_η) (hξ_L2 : MemLp (id : ℝ → ℝ) 2 μ_ξ)
    (hη_unbdd : ∀ R : ℝ, 0 < μ_η {z : ℝ | R ≤ |z|}) :
    IsExtrapolable (Set.range (engressKernel μ_η μ_ξ)) 𝒳 := by
  have hM : ∀ Q ∈ Set.range (engressKernel μ_η μ_ξ), IsMarkovKernel Q := by
    rintro Q ⟨p, rfl⟩; infer_instance
  rw [isExtrapolable_iff hM 𝒳]
  rintro _ ⟨⟨θ, β⟩, rfl⟩ _ ⟨⟨θ', β'⟩, rfl⟩ hEq x
  have hLaw_𝒳 : ∀ z ∈ 𝒳, engressLaw μ_η μ_ξ (θ, β) z = engressLaw μ_η μ_ξ (θ', β') z := by
    intro z hz
    have h0 := hEq z hz
    rw [engressKernel_apply, engressKernel_apply, tvMetric_eq_zero_iff] at h0
    exact h0
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, hx₁₂, hx₁₃, hx₂₃⟩ := h𝒳
  have hE : ∀ z ∈ 𝒳,
      (θ.1 + θ.2.2 * ∫ w, w ^ 2 ∂μ_η) + (θ.2.1 + β) * z + θ.2.2 * z ^ 2 =
      (θ'.1 + θ'.2.2 * ∫ w, w ^ 2 ∂μ_η) + (θ'.2.1 + β') * z + θ'.2.2 * z ^ 2 := by
    intro z hz
    rw [← engressLaw_expectation μ_η μ_ξ hη_symm hξ_symm hη_L2 hξ_L2 θ β z,
      ← engressLaw_expectation μ_η μ_ξ hη_symm hξ_symm hη_L2 hξ_L2 θ' β' z, hLaw_𝒳 z hz]
  obtain ⟨hc0, hc1, hc2⟩ := quad_coeff_eq_of_three_points hx₁₂ hx₁₃ hx₂₃
    (hE x₁ hx₁) (hE x₂ hx₂) (hE x₃ hx₃)
  have hθ₂ : θ.2.2 = θ'.2.2 := hc2
  have hθ₁β : θ.2.1 + β = θ'.2.1 + β' := hc1
  have hθ₀ : θ.1 = θ'.1 := by rw [hθ₂] at hc0; linarith
  have hη_sq_pos : 0 < ∫ z, z ^ 2 ∂μ_η :=
    integral_sq_pos_of_unbounded_support hη_L2 hη_unbdd
  rw [engressKernel_apply, engressKernel_apply, tvMetric_eq_zero_iff]
  by_cases hquad : θ.2.2 = 0
  · have hquad' : θ'.2.2 = 0 := by rw [← hθ₂, hquad]
    have h1 : θ = (θ.1, θ.2.1, 0) := by ext <;> simp [hquad]
    have h2 : θ' = (θ'.1, θ'.2.1, 0) := by ext <;> simp [hquad']
    have hvar1 := engressLaw_centered_second_moment μ_η μ_ξ hη_symm hξ_symm hη_L2 hξ_L2
      θ.1 θ.2.1 β x₁
    have hvar2 := engressLaw_centered_second_moment μ_η μ_ξ hη_symm hξ_symm hη_L2 hξ_L2
      θ'.1 θ'.2.1 β' x₁
    have hlaw₁ : engressLaw μ_η μ_ξ ((θ.1, θ.2.1, 0), β) x₁ =
        engressLaw μ_η μ_ξ ((θ'.1, θ'.2.1, 0), β') x₁ := by
      rw [← h1, ← h2]
      exact hLaw_𝒳 x₁ hx₁
    have hsq_eq : θ.2.1 ^ 2 = θ'.2.1 ^ 2 := by
      have heq_m : ∫ y, (y - (θ.1 + (θ.2.1 + β) * x₁)) ^ 2 ∂
            engressLaw μ_η μ_ξ ((θ.1, θ.2.1, 0), β) x₁ =
          ∫ y, (y - (θ'.1 + (θ'.2.1 + β') * x₁)) ^ 2 ∂
            engressLaw μ_η μ_ξ ((θ'.1, θ'.2.1, 0), β') x₁ := by
        rw [hlaw₁, hθ₀, hθ₁β]
      rw [hvar1, hvar2] at heq_m
      have hmul : (θ.2.1 ^ 2 - θ'.2.1 ^ 2) * ∫ z, z ^ 2 ∂μ_η = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hη_sq_pos.ne')
    have hθ₁_or : θ.2.1 = θ'.2.1 ∨ θ.2.1 = -θ'.2.1 := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
    rw [h1, h2]
    rcases hθ₁_or with hθ₁ | hθ₁
    · have hβ : β = β' := by linarith
      rw [hθ₀, hθ₁, hβ]
    · have hβ : β = β' + 2 * θ'.2.1 := by linarith
      rw [hθ₀, hθ₁, hβ, ← engressLaw_flip μ_η μ_ξ hη_symm θ'.1 θ'.2.1 β' x]
  · have hcont : Continuous (charFun μ_ξ) := continuous_charFun
    have h0 : charFun μ_ξ 0 = 1 := by simp [charFun_zero]
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), charFun μ_ξ t ≠ 0 := by
      have hopen : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
      exact hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by rw [h0]; norm_num))
    obtain ⟨δ₀, hδ₀, hnz⟩ := Metric.mem_nhds_iff.mp hnhds
    have hsq_at : ∀ z ∈ 𝒳,
        (θ.2.1 + 2 * θ.2.2 * z) ^ 2 = (θ'.2.1 + 2 * θ'.2.2 * z) ^ 2 := by
      intro z hz
      rw [hθ₂]
      refine eq_sq_of_charFun_eq_engress μ_η hη_symm hη_L2 hη_sq_pos
        (θ.2.1 + 2 * θ'.2.2 * z) (θ'.2.1 + 2 * θ'.2.2 * z) θ'.2.2 hδ₀ fun t ht ↦ ?_
      have hcf := congrArg (fun μ ↦ charFun μ t) (hLaw_𝒳 z hz)
      rw [charFun_engressLaw, charFun_engressLaw, hθ₀, hθ₁β, hθ₂] at hcf
      have hexp_nz : Complex.exp
          (((t * (θ'.1 + (θ'.2.1 + β') * z + θ'.2.2 * z ^ 2) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        Complex.exp_ne_zero _
      have hξ_nz : charFun μ_ξ t ≠ 0 := hnz (by simpa [Real.dist_eq] using ht)
      exact mul_left_cancel₀ hexp_nz (mul_right_cancel₀ hξ_nz hcf)
    have hsq₁ := hsq_at x₁ hx₁
    have hsq₂ := hsq_at x₂ hx₂
    have hθ₁ : θ.2.1 = θ'.2.1 := by
      by_contra hne
      have hd₁ : θ.2.1 + θ'.2.1 + 4 * θ.2.2 * x₁ = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
        rw [← hθ₂] at hsq₁
        linear_combination hsq₁
      have hd₂ : θ.2.1 + θ'.2.1 + 4 * θ.2.2 * x₂ = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
        rw [← hθ₂] at hsq₂
        linear_combination hsq₂
      have hmul0 : 4 * θ.2.2 * (x₁ - x₂) = 0 := by linear_combination hd₁ - hd₂
      exact absurd hmul0 (mul_ne_zero (mul_ne_zero (by norm_num) hquad) (sub_ne_zero.mpr hx₁₂))
    have hβ : β = β' := by linarith
    have hθ : θ = θ' := Prod.ext hθ₀ (Prod.ext hθ₁ hθ₂)
    rw [hθ, hβ]

end QuadraticEngression

end Papers.arxiv_2605_04344

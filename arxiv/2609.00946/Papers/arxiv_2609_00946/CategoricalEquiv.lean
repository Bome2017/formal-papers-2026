module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00946.MeanValidity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Categorical Outcomes: Equivalence and Strictness of Conditional and Mean Independence

Formalization of Remark 16 (`\label{remark:equivalence_ci_mean_cat_Y}`, `cit_for_llms.tex`
L728-739):
* Sample-level categorical indicator embedding `catSampleEmbed` sending finite categorical
  outcomes `Y_i : Fin (K + 1)` to their reduced indicator vectors `catIndicatorVec K Y_i` in
  `EuclideanSpace ℝ (Fin K)`.
* Coincidence of the product null classes under `catSampleEmbed K`:
  `mem_embeddedProductNullClass_fin_iff_map_mem_embeddedMeanProductNullClass`
  ($\mathcal{P}_0^{\omega,\otimes} = \mathcal{P}_0^{\omega,\mathrm{mean},\otimes}$).
* Coincidence of mean sufficiency `(ii')` and conditional-independence sufficiency `(ii)` for
  i.i.d. samples with independently estimated parameters:
  `meanSufficientZ_cat_iff_condIndep_YZ` and `sufficientEmbeddingZ_of_meanSufficientZ_cat`.
* Non-product strictness counterexamples showing that for general (non-product) sample
  distributions `Q` or non-i.i.d. `(Y, Z)`, the mean null class and condition `(ii')` are strictly
  larger than their conditional-independence counterparts:
  `exists_cat_mem_embeddedMeanNullClass_not_embeddedNullClass` and
  `exists_meanSufficientZ_cat_not_condIndep_YZ`.

## Main declarations

* `Papers.arxiv_2609_00946.catSampleEmbed`, `measurable_catSampleEmbed`,
  `catSampleEmbed_injective`
* `Papers.arxiv_2609_00946` product equivalence:
  `mem_embeddedProductNullClass_fin_iff_map_mem_embeddedMeanProductNullClass`
* `Papers.arxiv_2609_00946.meanSufficientZ_cat_iff_condIndep_YZ`,
  `Papers.arxiv_2609_00946.sufficientEmbeddingZ_of_meanSufficientZ_cat`
* `Papers.arxiv_2609_00946.exists_cat_mem_embeddedMeanNullClass_not_embeddedNullClass`,
  `Papers.arxiv_2609_00946.exists_meanSufficientZ_cat_not_condIndep_YZ`

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Subsection 3.2,
  Remark 16 (`\label{remark:equivalence_ci_mean_cat_Y}`, L728-739).

## Formalization Notes

None (the product-class and i.i.d. equivalence results use `[NeZero n]`, matching the standing
sample convention `i = 1, ..., n` in `cit_for_llms.tex` L195, L732, L1166, L1215).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_00946

section PrivateHelpers

private noncomputable def unifFour : Measure (Fin 4) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private lemma isProb_unifFour : IsProbabilityMeasure unifFour := ⟨by
  simp only [unifFour, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [one_div, show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num, ENNReal.inv_mul_cancel] <;> simp⟩

private lemma unifFour_sing (k : Fin 4) : unifFour {k} = 1 / 4 := by
  fin_cases k <;>
    · simp only [unifFour, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
      norm_num

private lemma unifFour_apply (A : Set (Fin 4)) :
    unifFour A = (1 / 4 : ℝ≥0∞) * ∑ k : Fin 4, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) k := by
  rw [← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet A),
    lintegral_fintype]
  simp_rw [unifFour_sing, mul_comm _ (1 / 4 : ℝ≥0∞), ← Finset.mul_sum]; rfl

private lemma unifFour_real (A : Set (Fin 4)) :
    unifFour.real A =
      ((1 / 4 : ℝ≥0∞) * (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) 0 +
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) 1 + A.indicator (fun _ ↦ (1 : ℝ≥0∞)) 2 +
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) 3)).toReal := by
  rw [measureReal_def, unifFour_apply, Fin.sum_univ_four]

private lemma unifFour_map_real {α : Type*} [MeasurableSpace α] (Φ : Fin 4 → α) {t : Set α}
    (ht : MeasurableSet t) :
    (unifFour.map Φ).real t =
      ((1 / 4 : ℝ≥0∞) * ((Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) 0 +
        (Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) 1 + (Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) 2 +
        (Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) 3)).toReal := by
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) ht, unifFour_apply,
    Fin.sum_univ_four]

private lemma integral_unifFour {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 4 → E) : ∫ k, f k ∂unifFour = (1 / 4 : ℝ) • ∑ k : Fin 4, f k := by
  have : IsProbabilityMeasure unifFour := isProb_unifFour
  rw [integral_fintype (Integrable.of_finite (μ := unifFour) (f := f))]
  have hr : ∀ k : Fin 4, unifFour.real {k} = 1 / 4 := fun k ↦ by
    rw [measureReal_def, unifFour_sing]; norm_num
  simp_rw [hr, ← Finset.smul_sum]

private lemma comap_subsing_bot {Ω α : Type*} [Subsingleton α] [mα : MeasurableSpace α]
    (f : Ω → α) : mα.comap f = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨u, -, rfl⟩
  by_cases h : (f ⁻¹' u).Nonempty
  · rcases h with ⟨ω₀, hω₀⟩
    have hu : f ⁻¹' u = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
      simpa [Subsingleton.elim (f ω) (f ω₀)] using hω₀
    rw [hu]; exact @MeasurableSet.univ _ ⊥
  · rw [Set.not_nonempty_iff_eq_empty.mp h]; exact @MeasurableSet.empty _ ⊥

private lemma measurable_projX {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] : Measurable fun s : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ fun j ↦ (s j).1 :=
  measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)

private lemma measurable_projY {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] : Measurable fun s : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ fun j ↦ (s j).2.1 :=
  measurable_pi_iff.mpr fun j ↦ (measurable_fst.comp measurable_snd).comp (measurable_pi_apply j)

private lemma measurable_projZ {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] : Measurable fun s : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ fun j ↦ (s j).2.2 :=
  measurable_pi_iff.mpr fun j ↦ (measurable_snd.comp measurable_snd).comp (measurable_pi_apply j)

private lemma comap_prodMk_eq {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) :
    (inferInstance : MeasurableSpace (α × β)).comap (fun ω ↦ (f ω, g ω)) =
      mα.comap f ⊔ mβ.comap g := MeasurableSpace.comap_prodMk f g

private lemma comap_embed_le {n : ℕ} {Ω 𝒜 ℬ ℭ : Type*} [MeasurableSpace 𝒜]
    [mℬ : MeasurableSpace ℬ] [MeasurableSpace ℭ] {ωA : 𝒜 × ℬ → ℭ} (hωA : Measurable ωA)
    (A : Ω → Fin n → 𝒜) (B : Ω → ℬ) :
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → ℭ)).comap fun ω j ↦ ωA (A ω j, B ω)) ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒜)).comap A ⊔ mℬ.comap B := by
  rw [← comap_prodMk_eq A B]
  exact comap_comp_le (measurable_pi_iff.mpr fun j ↦
    hωA.comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd))
    (fun ω ↦ (A ω, B ω))

private lemma not_ci_subsing_Z {n : ℕ} {𝔛 𝒴 𝔗 : Type*} [MeasurableSpace 𝔛] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝔗] [Subsingleton 𝔗] {Q : Measure (Fin n → 𝔛 × 𝒴 × 𝔗)}
    [IsProbabilityMeasure Q] {t₁ t₂ : Set (Fin n → 𝔛 × 𝒴 × 𝔗)}
    (ht₁ : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
      fun s i ↦ (s i).1] t₁)
    (ht₂ : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap
      fun s i ↦ (s i).2.1] t₂)
    (hne : Q.real (t₁ ∩ t₂) ≠ Q.real t₁ * Q.real t₂) :
    ¬ SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap fun s i ↦ (s i).2.2)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun s i ↦ (s i).1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun s i ↦ (s i).2.1) Q := by
  intro hCI
  rw [comap_subsing_bot] at hCI
  have hbot : ∀ {u : Set (Fin n → 𝔛 × 𝒴 × 𝔗)}, MeasurableSet u →
      Q[u.indicator (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ Q.real u := fun hu ↦ by
    rw [condExp_bot]; funext _; exact integral_indicator_one hu
  have h_ae := hCI ht₁ ht₂
  rw [hbot ((measurable_projX.comap_le _ ht₁).inter (measurable_projY.comap_le _ ht₂)),
    hbot (measurable_projX.comap_le _ ht₁), hbot (measurable_projY.comap_le _ ht₂)] at h_ae
  rcases h_ae.exists with ⟨_, hs⟩; exact hne hs

private lemma map_unifFour_mem_meanNull {n K : ℕ} {𝔛 𝔗 : Type*} [MeasurableSpace 𝔛]
    [MeasurableSpace 𝔗] (Ψ : Fin 4 → Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)
    (c : EuclideanSpace ℝ (Fin K))
    (h03 : (fun j ↦ (Ψ 0 j).1, fun j ↦ (Ψ 0 j).2.2) = (fun j ↦ (Ψ 3 j).1, fun j ↦ (Ψ 3 j).2.2))
    (h12 : (fun j ↦ (Ψ 1 j).1, fun j ↦ (Ψ 1 j).2.2) = (fun j ↦ (Ψ 2 j).1, fun j ↦ (Ψ 2 j).2.2))
    (hs03 : ∀ i : Fin n, (Ψ 0 i).2.1 + (Ψ 3 i).2.1 = c + c)
    (hs12 : ∀ i : Fin n, (Ψ 1 i).2.1 + (Ψ 2 i).2.1 = c + c) :
    unifFour.map Ψ ∈ EmbeddedMeanNullClass n K 𝔛 𝔗 := by
  have : IsProbabilityMeasure unifFour := isProb_unifFour
  have hΨ : Measurable Ψ := measurable_of_countable _
  have hQ : IsProbabilityMeasure (unifFour.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr inferInstance
  have hpY : ∀ i : Fin n,
      Measurable fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ (s i).2.1 :=
    fun i ↦ (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)
  have h_int : ∀ i : Fin n, Integrable
      (fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ (s i).2.1) (unifFour.map Ψ) := fun i ↦
    (integrable_map_measure (hpY i).aestronglyMeasurable hΨ.aemeasurable).mpr Integrable.of_finite
  refine mem_condExpMeanSampleNullSet_iff.mpr ⟨hQ, h_int, fun i ↦ ?_⟩
  have hmXZ : ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun s j ↦ (s j).1) ⊔
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap fun s j ↦ (s j).2.2) ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)) :=
    sup_le measurable_projX.comap_le measurable_projZ.comap_le
  have h_set : ∀ ⦃t : Set (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)⦄,
      MeasurableSet[((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun s j ↦ (s j).1) ⊔
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap fun s j ↦ (s j).2.2)] t →
        ∫ s in t, c ∂(unifFour.map Ψ) = ∫ s in t, (s i).2.1 ∂(unifFour.map Ψ) := by
    intro t ht
    let A : Set (Fin 4) := Ψ ⁻¹' t
    have hA : ∀ k l : Fin 4,
        (fun j ↦ (Ψ k j).1, fun j ↦ (Ψ k j).2.2) = (fun j ↦ (Ψ l j).1, fun j ↦ (Ψ l j).2.2) →
        (k ∈ A ↔ l ∈ A) := fun k l hkl ↦ by
      rw [← comap_prodMk_eq (fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ fun j ↦ (s j).1)
        (fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ fun j ↦ (s j).2.2)] at ht
      rcases ht with ⟨u, -, rfl⟩; change (fun j ↦ (Ψ k j).1, fun j ↦ (Ψ k j).2.2) ∈ u ↔
        (fun j ↦ (Ψ l j).1, fun j ↦ (Ψ l j).2.2) ∈ u; rw [hkl]
    have hA03 := hA 0 3 h03; have hA12 := hA 1 2 h12
    rw [setIntegral_map (hmXZ t ht) stronglyMeasurable_const.aestronglyMeasurable hΨ.aemeasurable,
      setIntegral_map (hmXZ t ht) (hpY i).aestronglyMeasurable hΨ.aemeasurable,
      ← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
      ← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
      integral_unifFour, integral_unifFour, Fin.sum_univ_four, Fin.sum_univ_four]
    congr 1; change A.indicator (fun _ ↦ c) 0 + A.indicator (fun _ ↦ c) 1 +
        A.indicator (fun _ ↦ c) 2 + A.indicator (fun _ ↦ c) 3 =
      A.indicator (fun k ↦ (Ψ k i).2.1) 0 + A.indicator (fun k ↦ (Ψ k i).2.1) 1 +
        A.indicator (fun k ↦ (Ψ k i).2.1) 2 + A.indicator (fun k ↦ (Ψ k i).2.1) 3
    by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
      simp only [Set.indicator, ← hA03, ← hA12, h0, h1, ↓reduceIte, add_zero, zero_add]
    · calc c + c + c + c = (c + c) + (c + c) := by abel
        _ = ((Ψ 0 i).2.1 + (Ψ 3 i).2.1) + ((Ψ 1 i).2.1 + (Ψ 2 i).2.1) := by rw [hs03 i, hs12 i]
        _ = (Ψ 0 i).2.1 + (Ψ 1 i).2.1 + (Ψ 2 i).2.1 + (Ψ 3 i).2.1 := by abel
    · exact (hs03 i).symm
    · exact (hs12 i).symm
  have hZ_le : ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
      fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ fun j ↦ (s j).2.2) ≤
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun s j ↦ (s j).1) ⊔
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap fun s j ↦ (s j).2.2) :=
    le_sup_right
  exact (ae_eq_condExp_of_forall_setIntegral_eq (μ := unifFour.map Ψ) hmXZ (h_int i)
    (fun _ _ _ ↦ (integrable_const c).integrableOn) (fun t ht _ ↦ h_set ht)
    stronglyMeasurable_const.aestronglyMeasurable).symm.trans
    (ae_eq_condExp_of_forall_setIntegral_eq (μ := unifFour.map Ψ) measurable_projZ.comap_le
      (h_int i) (fun _ _ _ ↦ (integrable_const c).integrableOn) (fun t ht _ ↦ h_set (hZ_le t ht))
      stronglyMeasurable_const.aestronglyMeasurable)

private noncomputable def catVecRetract (K : ℕ) (v : EuclideanSpace ℝ (Fin K)) : Fin (K + 1) := by
  classical exact if h : ∃ y : Fin (K + 1), catIndicatorVec K y = v then h.choose else 0

private lemma catVecRetract_catIndicatorVec (K : ℕ) (y : Fin (K + 1)) :
    catVecRetract K (catIndicatorVec K y) = y := by
  classical
  have hex : ∃ y' : Fin (K + 1), catIndicatorVec K y' = catIndicatorVec K y := ⟨y, rfl⟩
  dsimp [catVecRetract]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact catIndicatorVec_injective K hex.choose_spec

private lemma measurable_catVecRetract (K : ℕ) : Measurable (catVecRetract K) :=
  measurable_to_countable' fun y ↦ by
    have hpre : catVecRetract K ⁻¹' {y} =
        if y = 0 then {catIndicatorVec K 0} ∪ (Set.range (catIndicatorVec K))ᶜ
        else {catIndicatorVec K y} := by
      ext v; simp only [Set.mem_preimage]
      by_cases hex : ∃ y' : Fin (K + 1), catIndicatorVec K y' = v
      · rcases hex with ⟨y', rfl⟩
        rw [catVecRetract_catIndicatorVec]; by_cases hy : y = 0
        · subst hy; simp only [↓reduceIte, Set.mem_union, Set.mem_singleton_iff,
            Set.mem_compl_iff, Set.mem_range, exists_apply_eq_apply, not_true_eq_false, or_false]
          exact ⟨fun h ↦ congrArg _ h, fun h ↦ catIndicatorVec_injective K h⟩
        · simp only [hy, ↓reduceIte, Set.mem_singleton_iff]
          exact ⟨fun h ↦ congrArg _ h, fun h ↦ catIndicatorVec_injective K h⟩
      · have h0 : catVecRetract K v = 0 := by
          classical dsimp [catVecRetract]; rw [dite_eq_right_of_eq_false (eq_false hex)]
        rw [h0]; by_cases hy : y = 0
        · subst hy; simp [hex]
        · simp only [hy, Ne.symm hy, ↓reduceIte, Set.mem_singleton_iff, false_iff]
          rintro rfl; exact hex ⟨y, rfl⟩
    rw [hpre]; split_ifs
    · exact (measurableSet_singleton _).union
        (Set.Finite.measurableSet (Set.finite_range _)).compl
    · exact measurableSet_singleton _

private noncomputable def catObsRetract (K : ℕ) {𝔛 𝔗 : Type*}
    (u : 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗) : 𝔛 × Fin (K + 1) × 𝔗 :=
  (u.1, catVecRetract K u.2.1, u.2.2)

private lemma measurable_catObsRetract (K : ℕ) {𝔛 𝔗 : Type*} [MeasurableSpace 𝔛]
    [MeasurableSpace 𝔗] : Measurable (catObsRetract K (𝔛 := 𝔛) (𝔗 := 𝔗)) :=
  measurable_fst.prodMk (((measurable_catVecRetract K).comp
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

private noncomputable def indepProdKernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure β) (Φ : α × β → γ) : Kernel α γ :=
  (Kernel.id ×ₖ Kernel.const α μ).map Φ

private lemma indepProdKernel_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure β) [IsProbabilityMeasure μ] {Φ : α × β → γ}
    (hΦ : Measurable Φ) (w : α) :
    indepProdKernel μ Φ w = μ.map (fun s ↦ Φ (w, s)) := by
  rw [indepProdKernel, Kernel.map_apply _ hΦ, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply]
  have h_dirac_prod : (Measure.dirac w).prod μ = μ.map (Prod.mk w) := by
    ext E hE; rw [Measure.prod_apply hE, lintegral_dirac' _ (measurable_measure_prodMk_left hE),
      Measure.map_apply (measurable_prodMk_left : Measurable (Prod.mk w)) hE]
  rw [h_dirac_prod, Measure.map_map hΦ (measurable_prodMk_left : Measurable (Prod.mk w))]; rfl

private lemma hasCondDistrib_indepProdKernel {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → α} {S : Ω → β} {μ : Measure β} [IsProbabilityMeasure μ]
    {Φ : α × β → γ} (hW : Measurable W) (hS : Measurable S) (hΦ : Measurable Φ)
    (h_indep : IndepFun W S P) (hS_eq : P.map S = μ) :
    HasCondDistrib (fun ω ↦ Φ (W ω, S ω)) W (indepProdKernel μ Φ) P := by
  have : IsMarkovKernel (indepProdKernel μ Φ) := Kernel.IsMarkovKernel.map _ hΦ
  refine ⟨(hW.prodMk (hΦ.comp (hW.prodMk hS))).aemeasurable, ?_⟩
  have h_prod : P.map (fun ω ↦ (W ω, S ω)) = (P.map W).prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hS.aemeasurable).mp h_indep, hS_eq]
  have h_lhs : P.map (fun ω ↦ (W ω, Φ (W ω, S ω))) =
      ((P.map W).prod μ).map (fun q : α × β ↦ (q.1, Φ q)) := by
    rw [← h_prod, Measure.map_map (measurable_fst.prodMk hΦ) (hW.prodMk hS)]; rfl
  rw [h_lhs]; ext A hA
  rw [Measure.map_apply (measurable_fst.prodMk hΦ) hA,
    Measure.prod_apply ((measurable_fst.prodMk hΦ) hA), Measure.compProd_apply hA]
  refine lintegral_congr fun w ↦ ?_
  have hΦw : Measurable fun s : β ↦ Φ (w, s) := hΦ.comp measurable_prodMk_left
  rw [indepProdKernel_apply μ hΦ w, Measure.map_apply hΦw (measurable_prodMk_left hA)]
  rfl

private lemma condIndepNullSet_swap_fst_snd {E_A E_B E_C : Type*} [MeasurableSpace E_A]
    [MeasurableSpace E_B] [MeasurableSpace E_C] {M : Measure (E_A × E_B × E_C)} :
    M.map (fun u : E_A × E_B × E_C ↦ (u.2.1, u.1, u.2.2)) ∈ CondIndepNullSet E_B E_A E_C ↔
      M ∈ CondIndepNullSet E_A E_B E_C := by
  let swap : E_A × E_B × E_C → E_B × E_A × E_C := fun u ↦ (u.2.1, u.1, u.2.2)
  have hswap : Measurable swap := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [mem_condIndepNullSet_iff, mem_condIndepNullSet_iff]
  have hprob : IsProbabilityMeasure (M.map swap) ↔ IsProbabilityMeasure M := by
    constructor
    · intro h
      refine ⟨?_⟩
      have h1 : (M.map swap) Set.univ = 1 := measure_univ
      rwa [Measure.map_apply hswap MeasurableSet.univ, Set.preimage_univ] at h1
    · intro h
      exact (Measure.isProbabilityMeasure_map_iff hswap.aemeasurable).mpr h
  refine ⟨fun ⟨hp, hci⟩ ↦ ?_, fun ⟨hp, hci⟩ ↦ ?_⟩
  · have : IsProbabilityMeasure M := hprob.mp hp
    refine ⟨this, ?_⟩
    have h1 := (subsigmaCondIndep_comap_iff_map (P := M) hswap
      (pA := Prod.fst) (pB := fun v : E_B × E_A × E_C ↦ v.2.1)
      (pC := fun v : E_B × E_A × E_C ↦ v.2.2) measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).mpr hci
    exact h1.symm
  · have : IsProbabilityMeasure M := hp
    refine ⟨hprob.mpr hp, ?_⟩
    exact (subsigmaCondIndep_comap_iff_map (P := M) hswap
      (pA := Prod.fst) (pB := fun v : E_B × E_A × E_C ↦ v.2.1)
      (pC := fun v : E_B × E_A × E_C ↦ v.2.2) measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).mp hci.symm

end PrivateHelpers

section CategoricalEquivalenceRemark16

/-- Sample-level categorical indicator embedding mapping `(X_i, Y_i, Z_i)_{i=1}^n` with
$Y_i \in \mathrm{Fin}(K + 1)$ to `(X_i, catIndicatorVec K Y_i, Z_i)_{i=1}^n`
(**Remark 16 (`remark:equivalence_ci_mean_cat_Y`, L728-739)**). -/
@[expose] noncomputable def catSampleEmbed {n : ℕ} (K : ℕ) {𝔛 𝔗 : Type*}
    (s : Fin n → 𝔛 × Fin (K + 1) × 𝔗) : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 :=
  fun i ↦ ((s i).1, catIndicatorVec K (s i).2.1, (s i).2.2)

@[simp] lemma catSampleEmbed_apply {n : ℕ} (K : ℕ) {𝔛 𝔗 : Type*}
    (s : Fin n → 𝔛 × Fin (K + 1) × 𝔗) (i : Fin n) :
    catSampleEmbed K s i = ((s i).1, catIndicatorVec K (s i).2.1, (s i).2.2) := rfl

lemma measurable_catSampleEmbed {n : ℕ} (K : ℕ) {𝔛 𝔗 : Type*} [MeasurableSpace 𝔛]
    [MeasurableSpace 𝔗] : Measurable (catSampleEmbed (n := n) K (𝔛 := 𝔛) (𝔗 := 𝔗)) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_fst.comp (measurable_pi_apply i)).prodMk
    (((measurable_catIndicatorVec K).comp
      ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply i))).prodMk
      ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply i)))

lemma catSampleEmbed_injective {n : ℕ} (K : ℕ) {𝔛 𝔗 : Type*} :
    Function.Injective (catSampleEmbed (n := n) K (𝔛 := 𝔛) (𝔗 := 𝔗)) := fun _ _ h ↦ by
  ext i
  · exact congrArg (fun f ↦ (f i).1) h
  · exact congrArg Fin.val (catIndicatorVec_injective K (congrArg (fun f ↦ (f i).2.1) h))
  · exact congrArg (fun f ↦ (f i).2.2) h

/-- **Remark 16 (`remark:equivalence_ci_mean_cat_Y`, L732-734)**: for `n ≥ 1` (`[NeZero n]`) and a
categorical outcome $Y \in \mathrm{Fin}(K + 1)$ represented by its reduced indicator vector
`catIndicatorVec K Y`, a sample measure $Q$ lies in `EmbeddedProductNullClass` if and only if
`Q.map (catSampleEmbed K)` lies in `EmbeddedMeanProductNullClass`. -/
theorem mem_embeddedProductNullClass_fin_iff_map_mem_embeddedMeanProductNullClass
    {n K : ℕ} [NeZero n] {𝔛 𝔗 : Type*} [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {Q : Measure (Fin n → 𝔛 × Fin (K + 1) × 𝔗)} :
    Q ∈ EmbeddedProductNullClass n 𝔛 (Fin (K + 1)) 𝔗 ↔
      Q.map (catSampleEmbed K) ∈ EmbeddedMeanProductNullClass n K 𝔛 𝔗 := by
  let φ : 𝔛 × Fin (K + 1) × 𝔗 → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 :=
    fun v ↦ (v.1, catIndicatorVec K v.2.1, v.2.2)
  have hφ : Measurable φ := measurable_fst.prodMk (((measurable_catIndicatorVec K).comp
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  constructor
  · rintro ⟨M, hM, rfl⟩
    have : IsProbabilityMeasure M := (mem_condIndepNullSet_iff.mp hM).1
    have h_pi_map : (Measure.pi fun _ : Fin n ↦ M).map (catSampleEmbed K) =
        Measure.pi fun _ : Fin n ↦ M.map φ := Measure.pi_map_pi fun _ ↦ hφ.aemeasurable
    rw [h_pi_map]
    have h_int_map : Integrable (fun u : 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ u.2.1) (M.map φ) :=
      (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
        hφ.aemeasurable).mpr
        (integrable_catIndicatorVec_comp K (measurable_fst.comp measurable_snd))
    have : IsProbabilityMeasure (M.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
    exact ⟨M.map φ, (pi_mem_condExpMeanSampleNullSet_iff h_int_map).mp
      ((pi_mem_sampleCondIndepNullSet_fin_iff_mean (n := n) (K := K) (M := M)).mp
        (pi_mem_sampleCondIndepNullSet_of_mem_condIndepNullSet hM)), rfl⟩
  · rintro ⟨M', hM', hQ_map⟩
    have : IsProbabilityMeasure M' := (mem_condExpMeanNullSet_iff.mp hM').1
    let M : Measure (𝔛 × Fin (K + 1) × 𝔗) := M'.map (catObsRetract K)
    have : IsProbabilityMeasure M :=
      (Measure.isProbabilityMeasure_map_iff (measurable_catObsRetract K).aemeasurable).mpr
        inferInstance
    let ψ_ret : (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗) → Fin n → 𝔛 × Fin (K + 1) × 𝔗 :=
      fun u i ↦ catObsRetract K (u i)
    have hψ_ret : Measurable ψ_ret :=
      measurable_pi_iff.mpr fun i ↦ (measurable_catObsRetract K).comp (measurable_pi_apply i)
    have h_left_inv : ψ_ret ∘ catSampleEmbed K = id := by
      ext s i
      · rfl
      · exact congrArg Fin.val (catVecRetract_catIndicatorVec K (s i).2.1)
      · rfl
    have hQ_eq_pi : Q = Measure.pi fun _ : Fin n ↦ M := by
      rw [← Measure.map_id (μ := Q), ← h_left_inv,
        ← Measure.map_map hψ_ret (measurable_catSampleEmbed K), hQ_map]
      exact Measure.pi_map_pi fun _ ↦ (measurable_catObsRetract K).aemeasurable
    have hM'_eq_map : M' = M.map φ := by
      have h_pi0 : (Measure.pi fun _ : Fin n ↦ M).map (catSampleEmbed K) =
          Measure.pi fun _ : Fin n ↦ M.map φ := Measure.pi_map_pi fun _ ↦ hφ.aemeasurable
      rw [← hQ_eq_pi, hQ_map] at h_pi0
      have : IsProbabilityMeasure (M.map φ) :=
        (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
      rw [← (isIIDSample_eval_pi (n := n) M').map_eq 0, h_pi0,
        (isIIDSample_eval_pi (n := n) (M.map φ)).map_eq 0]
    exact ⟨M, (pi_mem_sampleCondIndepNullSet_iff (n := n)).mp
      ((pi_mem_sampleCondIndepNullSet_fin_iff_mean (n := n) (K := K) (M := M)).mpr
        (pi_mem_condExpMeanSampleNullSet_of_mem_condExpMeanNullSet (hM'_eq_map ▸ hM'))), hQ_eq_pi⟩

private lemma meanSufficientZ_cat_iff_condExp_sample {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔗 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔗]
    {P : Measure Ω} [IsProbabilityMeasure P] {ωZ : 𝒵 × 𝒞 → 𝔗} (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × Fin (K + 1) × 𝒵} (hS : Measurable S)
    {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞} (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_indep : IndepFun (fun ω ↦ (β_hat ω, γ_hat ω)) S P) :
    MeanSufficientZ ωZ (fun ω ↦ catSampleEmbed K (S ω)) β_hat γ_hat P ↔
      ∀ i : Fin n,
        P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
            ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap
                (fun ω j ↦ (S ω j).2.2) ⊔
              (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
                (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω))) ⊔
              (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
          P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
                (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
              (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] := by
  have hmZn : (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap
      (fun ω j ↦ (S ω j).2.2) ≤ mΩ := (measurable_projZ.comp hS).comap_le
  have hmZω : (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
      (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        m𝒞.comap γ_hat :=
    comap_embed_le hωZ (fun ω j ↦ (S ω j).2.2) γ_hat
  have hm_top : (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap
        (fun ω j ↦ (S ω j).2.2) ⊔ (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) ≤ mΩ :=
    sup_le hmZn (sup_le hβ.comap_le hγ.comap_le)
  have hm_sub : (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔ (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) :=
    sup_le (hmZω.trans (sup_le le_sup_left (le_sup_of_le_right le_sup_right))) le_sup_right
  have hm_join :
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω))) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) =
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) :=
    le_antisymm
      (sup_le (sup_le le_sup_left
        (hmZω.trans (sup_le le_sup_left (le_sup_of_le_right le_sup_right)))) le_sup_right)
      (sup_le (le_sup_of_le_left le_sup_left) le_sup_right)
  have h_add_γ : ∀ i : Fin n,
      P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
        P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat] := by
    intro i
    have h_wu1 := condIndep_weak_union_left (mΩ := mΩ) (hβ.prodMk hγ) hS measurable_fst bot_le
      (subsigmaCondIndep_of_indepFun (hβ.prodMk hγ) hS h_indep)
    rw [bot_sup_eq] at h_wu1
    have h_wu2 := condIndep_weak_union_right (mΩ := mΩ) (hβ.prodMk hγ) hS
      measurable_projZ hβ.comap_le h_wu1
    rw [comap_prodMk_eq β_hat γ_hat] at h_wu2
    let Yi : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ catIndicatorVec K (S ω i).2.1
    have hYi : Measurable Yi := (measurable_catIndicatorVec K).comp
      ((measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp hS))
    have h_ci_i : SubsigmaCondIndep
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat)
        (m𝒞.comap γ_hat)
        ((inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin K))).comap Yi) P := by
      rw [sup_comm _ (mℬ.comap β_hat)]
      exact (h_wu2.mono_left le_sup_right).mono_right
        (comap_comp_le ((measurable_catIndicatorVec K).comp
          ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply i))) S)
    have h_int_i : Integrable Yi P := integrable_catIndicatorVec_comp K
      ((measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp hS))
    have h_sm_i : StronglyMeasurable[
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin K))).comap Yi] Yi :=
      stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)
    have h_ce := condExp_eq_of_subsigmaCondIndep h_int_i (sup_le hmZn hβ.comap_le)
      hγ.comap_le hYi.comap_le h_ci_i h_sm_i
    simpa only [sup_assoc, sup_comm (m𝒞.comap γ_hat) _, sup_left_comm] using h_ce
  refine forall_congr' fun i ↦ ?_
  have h_tower := condExp_condExp_of_le (μ := P) hm_sub hm_top
    (f := fun ω ↦ catIndicatorVec K (S ω i).2.1)
  have h_r : P[P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat] |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
      P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] :=
    (condExp_congr_ae (h_add_γ i).symm).trans h_tower
  have h_l : P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat] =ᵐ[P]
      P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
              (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω))) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] := by
    rw [hm_join]; exact (h_add_γ i).symm
  change P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat] =ᵐ[P]
      P[P[fun ω ↦ catIndicatorVec K (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat] |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] ↔ _
  exact ⟨fun h ↦ h_l.symm.trans (h.trans h_r), fun h ↦ h_l.trans (h.trans h_r.symm)⟩

/-- **Remark 16 (`remark:equivalence_ci_mean_cat_Y`, L734-736), `(ii') ↔ (ii)` equivalence**:
for an i.i.d. sample `S` of size `n ≥ 1` (`[NeZero n]`) with finite categorical outcome
`Y : Fin (K + 1)` represented by `catIndicatorVec K Y` (`catSampleEmbed K`), when the embedding
parameters `(β_hat, γ_hat)` are independent of `S`, mean sufficiency `(ii')` (`MeanSufficientZ`)
is equivalent to conditional-independence sufficiency `(ii)` ($Y^n \perp Z^n \mid
(\hat\gamma, \hat\beta, Z^{\omega_Z,n})$). -/
theorem meanSufficientZ_cat_iff_condIndep_YZ {n K : ℕ} [NeZero n]
    {Ω 𝒳 𝒵 ℬ 𝒞 𝔗 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [m𝒵 : MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞]
    [m𝔗 : MeasurableSpace 𝔗] [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔗]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × Fin (K + 1) × 𝒵)}
    [IsProbabilityMeasure ν] {ωZ : 𝒵 × 𝒞 → 𝔗} (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × Fin (K + 1) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_iid : IsIIDSample (fun i ω ↦ S ω i) ν P)
    (h_indep : IndepFun (fun ω ↦ (β_hat ω, γ_hat ω)) S P) :
    MeanSufficientZ ωZ (fun ω ↦ catSampleEmbed K (S ω)) β_hat γ_hat P ↔
      SubsigmaCondIndep
        (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → Fin (K + 1))).comap
          fun ω i ↦ (S ω i).2.1)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P := by
  have hW : Measurable (fun ω ↦ (β_hat ω, γ_hat ω)) := hβ.prodMk hγ
  have hS : Measurable S := measurable_pi_iff.mpr h_iid.measurable
  let PS : Measure (Fin n → 𝒳 × Fin (K + 1) × 𝒵) := Measure.pi fun _ : Fin n ↦ ν
  have hPS_eq : P.map S = PS := by
    rw [show (P.map S) = P.map (fun ω i ↦ S ω i) from rfl,
      h_iid.iIndepFun.map_fun_eq_pi_map (fun i ↦ (h_iid.measurable i).aemeasurable)]
    have h_marg : (fun i ↦ Measure.map (fun ω ↦ S ω i) P) = fun _ ↦ ν := funext h_iid.map_eq
    rw [h_marg]
  let Φ_ci : (ℬ × 𝒞) × (Fin n → 𝒳 × Fin (K + 1) × 𝒵) → Fin n → Fin (K + 1) × 𝒵 × 𝔗 :=
    fun q i ↦ ((q.2 i).2.1, (q.2 i).2.2, ωZ ((q.2 i).2.2, q.1.2))
  have hΦ_ci : Measurable Φ_ci := measurable_pi_iff.mpr fun i ↦
    ((measurable_fst.comp measurable_snd).comp
        ((measurable_pi_apply i).comp measurable_snd)).prodMk
      (((measurable_snd.comp measurable_snd).comp
          ((measurable_pi_apply i).comp measurable_snd)).prodMk
        (hωZ.comp (((measurable_snd.comp measurable_snd).comp
          ((measurable_pi_apply i).comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst))))
  have hκ_ci := hasCondDistrib_indepProdKernel hW hS hΦ_ci h_indep hPS_eq
  have : IsMarkovKernel (indepProdKernel PS Φ_ci) := Kernel.IsMarkovKernel.map _ hΦ_ci
  let Φ_mean : (ℬ × 𝒞) × (Fin n → 𝒳 × Fin (K + 1) × 𝒵) →
      Fin n → 𝒵 × EuclideanSpace ℝ (Fin K) × 𝔗 :=
    fun q i ↦ ((q.2 i).2.2, catIndicatorVec K (q.2 i).2.1, ωZ ((q.2 i).2.2, q.1.2))
  have hΦ_mean : Measurable Φ_mean := measurable_pi_iff.mpr fun i ↦
    ((measurable_snd.comp measurable_snd).comp
        ((measurable_pi_apply i).comp measurable_snd)).prodMk
      (((measurable_catIndicatorVec K).comp ((measurable_fst.comp measurable_snd).comp
          ((measurable_pi_apply i).comp measurable_snd))).prodMk
        (hωZ.comp (((measurable_snd.comp measurable_snd).comp
          ((measurable_pi_apply i).comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst))))
  have hκ_mean := hasCondDistrib_indepProdKernel hW hS hΦ_mean h_indep hPS_eq
  have : IsMarkovKernel (indepProdKernel PS Φ_mean) := Kernel.IsMarkovKernel.map _ hΦ_mean
  have h_ci_disint :
      SubsigmaCondIndep
          (m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
              fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
          ((MeasurableSpace.pi : MeasurableSpace (Fin n → Fin (K + 1))).comap
            fun ω i ↦ (S ω i).2.1)
          ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2) P ↔
        ∀ᵐ θ ∂(P.map fun ω ↦ (β_hat ω, γ_hat ω)),
          indepProdKernel PS Φ_ci θ ∈ SampleCondIndepNullSet n (Fin (K + 1)) 𝒵 𝔗 := by
    have hdis := disintCondIndepNull_sample (hΦ_ci.comp (hW.prodMk hS)) hW hκ_ci
    dsimp only [Φ_ci, Function.comp_apply] at hdis
    rw [comap_prodMk_eq β_hat γ_hat] at hdis
    simpa only [sup_comm, sup_assoc] using hdis
  have h_mean_int : ∀ i : Fin n, Integrable (fun ω ↦ catIndicatorVec K (S ω i).2.1) P :=
    fun i ↦ integrable_catIndicatorVec_comp K
      ((measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp hS))
  have h_mean_disint :
      MeanSufficientZ ωZ (fun ω ↦ catSampleEmbed K (S ω)) β_hat γ_hat P ↔
        ∀ᵐ θ ∂(P.map fun ω ↦ (β_hat ω, γ_hat ω)),
          indepProdKernel PS Φ_mean θ ∈
            CondExpMeanSampleNullSet n 𝒵 (EuclideanSpace ℝ (Fin K)) 𝔗 := by
    rw [meanSufficientZ_cat_iff_condExp_sample hωZ hS hβ hγ h_indep]
    have hdis := disintMeanNull_sample (hΦ_mean.comp (hW.prodMk hS)) hW hκ_mean h_mean_int
    dsimp only [Φ_mean, Function.comp_apply] at hdis
    rw [comap_prodMk_eq β_hat γ_hat] at hdis
    exact hdis
  rw [h_mean_disint, h_ci_disint]
  refine eventually_congr (Eventually.of_forall fun θ ↦ ?_)
  let φ_ci : 𝒳 × Fin (K + 1) × 𝒵 → Fin (K + 1) × 𝒵 × 𝔗 := fun v ↦ (v.2.1, v.2.2, ωZ (v.2.2, θ.2))
  let φ_sw : 𝒳 × Fin (K + 1) × 𝒵 → 𝒵 × Fin (K + 1) × 𝔗 := fun v ↦ (v.2.2, v.2.1, ωZ (v.2.2, θ.2))
  let φ_cat : 𝒵 × Fin (K + 1) × 𝔗 → 𝒵 × EuclideanSpace ℝ (Fin K) × 𝔗 :=
    fun u ↦ (u.1, catIndicatorVec K u.2.1, u.2.2)
  have hφ_ci : Measurable φ_ci := (measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk
      (hωZ.comp ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
  have hφ_sw : Measurable φ_sw := (measurable_snd.comp measurable_snd).prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (hωZ.comp ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
  have hφ_cat : Measurable φ_cat := measurable_fst.prodMk
    (((measurable_catIndicatorVec K).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have : IsProbabilityMeasure (ν.map φ_ci) :=
    (Measure.isProbabilityMeasure_map_iff hφ_ci.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map φ_sw) :=
    (Measure.isProbabilityMeasure_map_iff hφ_sw.aemeasurable).mpr inferInstance
  have hκ_ci_eq : indepProdKernel PS Φ_ci θ = Measure.pi fun _ : Fin n ↦ ν.map φ_ci := by
    rw [indepProdKernel_apply PS hΦ_ci θ]; exact Measure.pi_map_pi fun _ ↦ hφ_ci.aemeasurable
  have hκ_mean_eq : indepProdKernel PS Φ_mean θ =
      Measure.pi fun _ : Fin n ↦ (ν.map φ_sw).map φ_cat := by
    rw [indepProdKernel_apply PS hΦ_mean θ, Measure.map_map hφ_cat hφ_sw]
    exact Measure.pi_map_pi fun _ ↦ (hφ_cat.comp hφ_sw).aemeasurable
  rw [hκ_ci_eq, hκ_mean_eq, ← pi_mem_sampleCondIndepNullSet_fin_iff_mean (n := n) (K := K),
    pi_mem_sampleCondIndepNullSet_iff, pi_mem_sampleCondIndepNullSet_iff]
  have h_sw_map : Measurable fun u : Fin (K + 1) × 𝒵 × 𝔗 ↦ (u.2.1, u.1, u.2.2) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h_sw_eq : ν.map φ_sw =
      (ν.map φ_ci).map (fun u : Fin (K + 1) × 𝒵 × 𝔗 ↦ (u.2.1, u.1, u.2.2)) := by
    rw [Measure.map_map h_sw_map hφ_ci]; rfl
  rw [h_sw_eq, condIndepNullSet_swap_fst_snd]

/-- **Remark 16 (`remark:equivalence_ci_mean_cat_Y`, L734-736), sufficiency transfer**: under the
hypotheses of `meanSufficientZ_cat_iff_condIndep_YZ`, mean sufficiency `(ii')` for categorical `Y`
implies `SufficientEmbeddingZ` via condition `(ii)`. -/
theorem sufficientEmbeddingZ_of_meanSufficientZ_cat {n K : ℕ} [NeZero n]
    {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔗]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × Fin (K + 1) × 𝒵)}
    [IsProbabilityMeasure ν] (ωX : 𝒳 × ℬ → 𝔛) {ωZ : 𝒵 × 𝒞 → 𝔗} (hωZ : Measurable ωZ)
    {S : Ω → Fin n → 𝒳 × Fin (K + 1) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_iid : IsIIDSample (fun i ω ↦ S ω i) ν P)
    (h_indep : IndepFun (fun ω ↦ (β_hat ω, γ_hat ω)) S P)
    (h_mean : MeanSufficientZ ωZ (fun ω ↦ catSampleEmbed K (S ω)) β_hat γ_hat P) :
    SufficientEmbeddingZ ωX ωZ S β_hat γ_hat P :=
  Or.inr ((meanSufficientZ_cat_iff_condIndep_YZ hωZ hβ hγ h_iid h_indep).mp h_mean)

/-- **Non-product strictness of Remark 16 (L735-736)**: for `n = 2` and `K = 1` (binary
categorical $Y \in \mathrm{Fin}\;2$), there exists a joint sample distribution $Q$ with
$Y_0, Y_1 \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(\mathrm{Fin}\;2)$, $Z_0 = Z_1 = ()$,
$X_0 = \mathbf{1}\{Y_0 = Y_1\}$, and $X_1 = \mathrm{false}$ such that
`Q.map (catSampleEmbed 1) ∈ EmbeddedMeanNullClass 2 1 Bool Unit` (each $Y_i$ is marginally
$\mathrm{Bern}(1/2)$ independent of $X^2$), yet `Q ∉ EmbeddedNullClass 2 Bool (Fin 2) Unit`. -/
theorem exists_cat_mem_embeddedMeanNullClass_not_embeddedNullClass :
    ∃ Q : Measure (Fin 2 → Bool × Fin 2 × Unit),
      Q.map (catSampleEmbed 1) ∈ EmbeddedMeanNullClass 2 1 Bool Unit ∧
        Q ∉ EmbeddedNullClass 2 Bool (Fin 2) Unit := by
  let enc : Fin 4 → Fin 2 × Fin 2 := fun k ↦
    match k with | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  let Ψ : Fin 4 → Fin 2 → Bool × Fin 2 × Unit := fun k i ↦
    match i with
    | 0 => (decide ((enc k).1 = (enc k).2), (enc k).1, ())
    | 1 => (false, (enc k).2, ())
  have : IsProbabilityMeasure unifFour := isProb_unifFour
  let cHalf : EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 / 2 : ℝ)
  have h_half : catIndicatorVec 1 0 + catIndicatorVec 1 1 = cHalf + cHalf := by
    ext j; fin_cases j; simp [cHalf]; norm_num
  have h_half' : catIndicatorVec 1 1 + catIndicatorVec 1 0 = cHalf + cHalf := by
    rw [add_comm]; exact h_half
  refine ⟨unifFour.map Ψ, ?_, ?_⟩
  · rw [Measure.map_map (measurable_catSampleEmbed 1) (measurable_of_countable _)]
    exact map_unifFour_mem_meanNull (catSampleEmbed 1 ∘ Ψ) cHalf
      (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl)
      (fun i ↦ by fin_cases i <;> exact h_half)
      (fun i ↦ by fin_cases i <;> first | exact h_half | exact h_half')
  · rw [mem_sampleCondIndepNullSet_iff]; rintro ⟨-, hCI⟩
    have : IsProbabilityMeasure (unifFour.map Ψ) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
        inferInstance
    let t₁ : Set (Fin 2 → Bool × Fin 2 × Unit) := {s | (s 0).1 = true}
    let t₂ : Set (Fin 2 → Bool × Fin 2 × Unit) := {s | (s 0).2.1 = 0 ∧ (s 1).2.1 = 0}
    refine not_ci_subsing_Z (t₁ := t₁) (t₂ := t₂)
      ⟨_, (measurable_pi_apply 0) (measurableSet_singleton true), rfl⟩
      ⟨_, ((measurable_pi_apply 0) (measurableSet_singleton 0)).inter
        ((measurable_pi_apply 1) (measurableSet_singleton 0)), rfl⟩ ?_ hCI
    have ht₁ : MeasurableSet t₁ :=
      (measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton true)
    have ht₂ : MeasurableSet t₂ :=
      (((measurable_fst.comp measurable_snd).comp (measurable_pi_apply 0))
        (measurableSet_singleton 0)).inter
      (((measurable_fst.comp measurable_snd).comp (measurable_pi_apply 1))
        (measurableSet_singleton 0))
    rw [unifFour_map_real Ψ (ht₁.inter ht₂), unifFour_map_real Ψ ht₁, unifFour_map_real Ψ ht₂]
    simp [t₁, t₂, Ψ, enc]; norm_num

/-- **Non-i.i.d. strictness of Remark 16 (L734-736) for `(ii')` vs `(ii)`**: for `n = 2` and
`K = 1`, even when `(β_hat, γ_hat)` is independent of `S`, if the sample rows `(X_i, Y_i, Z_i)`
are not i.i.d. (here $Y_0, Y_1 \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}(\mathrm{Fin}\;2)$,
$Z_0 = \mathbf{1}\{Y_0 = Y_1\}$, $Z_1 = \mathrm{false}$, trivial $\omega_Z$), condition `(ii')`
(`MeanSufficientZ`) holds while condition `(ii)` ($Y^2 \perp Z^2 \mid (\hat\gamma, \hat\beta,
Z^{\omega_Z,2})$) fails. -/
theorem exists_meanSufficientZ_cat_not_condIndep_YZ :
    ∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (S : Fin 4 → Fin 2 → Unit × Fin 2 × Bool)
      (β_hat : Fin 4 → Unit) (γ_hat : Fin 4 → Unit) (ωZ : Bool × Unit → Unit),
      Measurable ωZ ∧ Measurable S ∧ Measurable β_hat ∧ Measurable γ_hat ∧
      IndepFun (fun ω ↦ (β_hat ω, γ_hat ω)) S P ∧
      MeanSufficientZ ωZ (fun ω ↦ catSampleEmbed 1 (S ω)) β_hat γ_hat P ∧
      ¬ SubsigmaCondIndep
          ((inferInstance : MeasurableSpace Unit).comap γ_hat ⊔
            (inferInstance : MeasurableSpace Unit).comap β_hat ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Unit)).comap
              fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω))
          ((MeasurableSpace.pi : MeasurableSpace (Fin 2 → Fin 2)).comap fun ω i ↦ (S ω i).2.1)
          ((MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)).comap fun ω i ↦ (S ω i).2.2)
          P := by
  let enc : Fin 4 → Fin 2 × Fin 2 := fun k ↦
    match k with | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  let S : Fin 4 → Fin 2 → Unit × Fin 2 × Bool := fun k i ↦
    match i with
    | 0 => ((), (enc k).1, decide ((enc k).1 = (enc k).2))
    | 1 => ((), (enc k).2, false)
  let β_hat : Fin 4 → Unit := fun _ ↦ ()
  let γ_hat : Fin 4 → Unit := fun _ ↦ ()
  let ωZ : Bool × Unit → Unit := fun _ ↦ ()
  have : IsProbabilityMeasure unifFour := isProb_unifFour
  have hS : Measurable S := measurable_of_countable _
  have h_indep : IndepFun (fun ω ↦ (β_hat ω, γ_hat ω)) S unifFour := by
    rw [IndepFun_iff_Indep, comap_subsing_bot]
    exact indep_bot_left _
  let cHalf : EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 / 2 : ℝ)
  have h_half : catIndicatorVec 1 0 + catIndicatorVec 1 1 = cHalf + cHalf := by
    ext j; fin_cases j; simp [cHalf]; norm_num
  have h_half' : catIndicatorVec 1 1 + catIndicatorVec 1 0 = cHalf + cHalf := by
    rw [add_comm]; exact h_half
  have h_mean : MeanSufficientZ ωZ (fun ω ↦ catSampleEmbed 1 (S ω)) β_hat γ_hat unifFour := by
    intro i
    have hmZβ : (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)).comap
          (fun ω j ↦ (S ω j).2.2) ⊔
        (inferInstance : MeasurableSpace Unit).comap β_hat ≤
        (inferInstance : MeasurableSpace (Fin 4)) :=
      sup_le (measurable_of_countable _).comap_le (measurable_of_countable _).comap_le
    have hmZωθ : (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Unit)).comap
          (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
        ((inferInstance : MeasurableSpace Unit).comap β_hat ⊔
          (inferInstance : MeasurableSpace Unit).comap γ_hat) ≤
        (inferInstance : MeasurableSpace (Fin 4)) :=
      sup_le (measurable_of_countable _).comap_le
        (sup_le (measurable_of_countable _).comap_le (measurable_of_countable _).comap_le)
    have h_mi_const : unifFour[fun ω ↦ catIndicatorVec 1 (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          (inferInstance : MeasurableSpace Unit).comap β_hat] =ᵐ[unifFour] fun _ ↦ cHalf := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hmZβ Integrable.of_finite
        (fun _ _ _ ↦ (integrable_const cHalf).integrableOn) (fun t ht _ ↦ ?_)
        stronglyMeasurable_const.aestronglyMeasurable).symm
      have htZ : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)).comap
          fun ω j ↦ (S ω j).2.2] t := by
        rwa [comap_subsing_bot β_hat, sup_bot_eq] at ht
      rcases htZ with ⟨u, -, rfl⟩
      have ht03 : (0 : Fin 4) ∈ ((fun ω j ↦ (S ω j).2.2) ⁻¹' u) ↔
          (3 : Fin 4) ∈ ((fun ω j ↦ (S ω j).2.2) ⁻¹' u) := by
        have h03 : (fun j : Fin 2 ↦ (S 0 j).2.2) = (fun j : Fin 2 ↦ (S 3 j).2.2) := by
          ext j; fin_cases j <;> rfl
        change (fun j ↦ (S 0 j).2.2) ∈ u ↔ (fun j ↦ (S 3 j).2.2) ∈ u; rw [h03]
      have ht12 : (1 : Fin 4) ∈ ((fun ω j ↦ (S ω j).2.2) ⁻¹' u) ↔
          (2 : Fin 4) ∈ ((fun ω j ↦ (S ω j).2.2) ⁻¹' u) := by
        have h12 : (fun j : Fin 2 ↦ (S 1 j).2.2) = (fun j : Fin 2 ↦ (S 2 j).2.2) := by
          ext j; fin_cases j <;> rfl
        change (fun j ↦ (S 1 j).2.2) ∈ u ↔ (fun j ↦ (S 2 j).2.2) ∈ u; rw [h12]
      let A : Set (Fin 4) := (fun ω j ↦ (S ω j).2.2) ⁻¹' u
      have hA03 : (3 : Fin 4) ∈ A ↔ (0 : Fin 4) ∈ A := ht03.symm
      have hA12 : (2 : Fin 4) ∈ A ↔ (1 : Fin 4) ∈ A := ht12.symm
      rw [← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
        ← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
        integral_unifFour, integral_unifFour, Fin.sum_univ_four, Fin.sum_univ_four]
      congr 1; change A.indicator (fun _ ↦ cHalf) 0 + A.indicator (fun _ ↦ cHalf) 1 +
          A.indicator (fun _ ↦ cHalf) 2 + A.indicator (fun _ ↦ cHalf) 3 =
        A.indicator (fun k ↦ catIndicatorVec 1 (S k i).2.1) 0 +
          A.indicator (fun k ↦ catIndicatorVec 1 (S k i).2.1) 1 +
          A.indicator (fun k ↦ catIndicatorVec 1 (S k i).2.1) 2 +
          A.indicator (fun k ↦ catIndicatorVec 1 (S k i).2.1) 3
      have h03_sum : catIndicatorVec 1 (S 0 i).2.1 + catIndicatorVec 1 (S 3 i).2.1 =
          cHalf + cHalf := by fin_cases i <;> exact h_half
      have h12_sum : catIndicatorVec 1 (S 1 i).2.1 + catIndicatorVec 1 (S 2 i).2.1 =
          cHalf + cHalf := by fin_cases i <;> first | exact h_half | exact h_half'
      by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
        simp only [Set.indicator, hA03, hA12, h0, h1, ↓reduceIte, add_zero, zero_add]
      · calc cHalf + cHalf + cHalf + cHalf = (cHalf + cHalf) + (cHalf + cHalf) := by abel
          _ = (catIndicatorVec 1 (S 0 i).2.1 + catIndicatorVec 1 (S 3 i).2.1) +
                (catIndicatorVec 1 (S 1 i).2.1 + catIndicatorVec 1 (S 2 i).2.1) := by
            rw [h03_sum, h12_sum]
          _ = catIndicatorVec 1 (S 0 i).2.1 + catIndicatorVec 1 (S 1 i).2.1 +
                catIndicatorVec 1 (S 2 i).2.1 + catIndicatorVec 1 (S 3 i).2.1 := by abel
      · exact h03_sum.symm
      · exact h12_sum.symm
    have h_ce_const : unifFour[unifFour[fun ω ↦ catIndicatorVec 1 (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            (inferInstance : MeasurableSpace Unit).comap β_hat] |
        (MeasurableSpace.pi : MeasurableSpace (Fin 2 → Unit)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          ((inferInstance : MeasurableSpace Unit).comap β_hat ⊔
            (inferInstance : MeasurableSpace Unit).comap γ_hat)] =ᵐ[unifFour]
        fun _ ↦ cHalf :=
      (condExp_congr_ae h_mi_const).trans (EventuallyEq.of_eq (condExp_const hmZωθ cHalf))
    exact h_mi_const.trans h_ce_const.symm
  refine ⟨unifFour, inferInstance, S, β_hat, γ_hat, ωZ, measurable_const, hS,
    measurable_const, measurable_const, h_indep, h_mean, fun hCI ↦ ?_⟩
  rw [comap_subsing_bot γ_hat,
    comap_subsing_bot (fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)), bot_sup_eq, sup_bot_eq] at hCI
  let t₁ : Set (Fin 4) := {k | (S k 0).2.1 = 0 ∧ (S k 1).2.1 = 0}
  let t₂ : Set (Fin 4) := {k | (S k 0).2.2 = true}
  have ht₁ : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Fin 2 → Fin 2)).comap
      fun ω i ↦ (S ω i).2.1] t₁ :=
    ⟨{f : Fin 2 → Fin 2 | f 0 = 0 ∧ f 1 = 0},
      ((measurable_pi_apply 0) (measurableSet_singleton 0)).inter
        ((measurable_pi_apply 1) (measurableSet_singleton 0)), rfl⟩
  have ht₂ : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Fin 2 → Bool)).comap
      fun ω i ↦ (S ω i).2.2] t₂ :=
    ⟨_, (measurable_pi_apply 0) (measurableSet_singleton true), rfl⟩
  have hbot : ∀ {u : Set (Fin 4)},
      unifFour[u.indicator (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ unifFour.real u := fun {u} ↦ by
    rw [condExp_bot]; funext _
    exact integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet u)
  have h_ae := hCI ht₁ ht₂
  rw [hbot, hbot, hbot] at h_ae
  rcases h_ae.exists with ⟨_, hs⟩
  rw [unifFour_real (t₁ ∩ t₂), unifFour_real t₁, unifFour_real t₂] at hs
  simp [t₁, t₂, S, enc] at hs; norm_num at hs

end CategoricalEquivalenceRemark16

end Papers.arxiv_2609_00946

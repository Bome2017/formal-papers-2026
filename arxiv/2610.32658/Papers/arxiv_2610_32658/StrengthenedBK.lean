module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32658.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Strengthened van den Berg–Kesten Inequality and Gap Decomposition

This module establishes the strengthened van den Berg–Kesten (BK) inequality on finite Boolean
cubes and the resulting positive decomposition of the BK gap `bkGap` into the product-space gap
`productGap` and the testimony-vs-occurrence excess (under standard Lean axioms):

1. **Coordinate-splitting induction for disjoint testimony**: `strongHybridConfig` and
   `strongSplitEvent` interpolate between `disjointOccur A B ×ˢ Set.univ` at `S = ∅` and
   `disjointTestimony A B` at `S = Set.univ` while maintaining disjointness `Disjoint K L`.
2. **Strengthened BK inequality**: `bernoulliProdMeasure_real_disjointOccur_le_disjointTestimony`
   and `bernoulliHomMeasure_real_disjointOccur_le_disjointTestimony` prove
   $\mu_p(A \circ B) \le (\mu_p \otimes \mu_p)(A \boxtimes B)$ for increasing events.
3. **Positive BK gap decomposition**: `bkGap_eq_productGap_add`,
   `disjointTestimony_diff_disjointOccur_nonneg`, and `productGap_le_bkGap` establish
   $\Delta_{\mathrm{BK}}(A, B) = D(A, B) + ((\mu_p \otimes \mu_p)(A \boxtimes B) -
   \mu_p(A \circ B))$ and $D(A, B) \le \Delta_{\mathrm{BK}}(A, B)$.

## Main declarations

- `Papers.«arxiv-2610.32658».bernoulliProdMeasure_real_disjointOccur_le_disjointTestimony`
- `Papers.«arxiv-2610.32658».bernoulliHomMeasure_real_disjointOccur_le_disjointTestimony`
- `Papers.«arxiv-2610.32658».productGap_le_bkGap`
- `Papers.«arxiv-2610.32658».bkGap_eq_productGap_add`
- `Papers.«arxiv-2610.32658».disjointTestimony_diff_disjointOccur_nonneg`

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`), Section 1
  (`abkt.tex:173-206`):
  - Strengthened BK inequality (`abkt.tex:173-179`):
    `bernoulliProdMeasure_real_disjointOccur_le_disjointTestimony`,
    `bernoulliHomMeasure_real_disjointOccur_le_disjointTestimony`.
  - Positive decomposition (`abkt.tex:184-196`): `bkGap_eq_productGap_add`,
    `disjointTestimony_diff_disjointOccur_nonneg`, `productGap_le_bkGap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Hybrid interpolation and coordinate-splitting induction -/

section SplittingInduction

private noncomputable def strongHybridConfig {ι : Type*} (S : Set ι) (ω ω' : ι → Bool) (j : ι) :
    Bool := by
  classical
  exact if j ∈ S then ω' j else ω j

private lemma strongHybridConfig_def {ι : Type*} (S : Set ι) (ω ω' : ι → Bool) (j : ι) :
    strongHybridConfig S ω ω' j =
      @ite Bool (j ∈ S) (Classical.propDecidable _) (ω' j) (ω j) := rfl

private lemma strongHybridConfig_of_mem {ι : Type*} {S : Set ι} (ω ω' : ι → Bool) {j : ι}
    (hj : j ∈ S) : strongHybridConfig S ω ω' j = ω' j := by
  rw [strongHybridConfig_def]
  exact ite_eq_left hj

private lemma strongHybridConfig_of_notMem {ι : Type*} {S : Set ι} (ω ω' : ι → Bool) {j : ι}
    (hj : j ∉ S) : strongHybridConfig S ω ω' j = ω j := by
  rw [strongHybridConfig_def]
  exact ite_eq_right hj

private lemma strongHybridConfig_empty {ι : Type*} (ω ω' : ι → Bool) :
    strongHybridConfig ∅ ω ω' = ω := by
  ext j
  exact strongHybridConfig_of_notMem ω ω' (Set.notMem_empty j)

private lemma strongHybridConfig_univ {ι : Type*} (ω ω' : ι → Bool) :
    strongHybridConfig Set.univ ω ω' = ω' := by
  ext j
  exact strongHybridConfig_of_mem ω ω' (Set.mem_univ j)

private def strongSplitEvent {ι : Type*} (A B : Set (ι → Bool)) (S : Set ι) :
    Set ((ι → Bool) × (ι → Bool)) :=
  {z | ∃ K L : Set ι, K ⊆ openCoords z.1 ∧ L ⊆ openCoords (strongHybridConfig S z.1 z.2) ∧
    Disjoint K L ∧ indicatorConfig K ∈ A ∧ indicatorConfig L ∈ B}

private lemma mem_strongSplitEvent {ι : Type*} {A B : Set (ι → Bool)} {S : Set ι}
    {z : (ι → Bool) × (ι → Bool)} :
    z ∈ strongSplitEvent A B S ↔
      ∃ K L : Set ι, K ⊆ openCoords z.1 ∧ L ⊆ openCoords (strongHybridConfig S z.1 z.2) ∧
        Disjoint K L ∧ indicatorConfig K ∈ A ∧ indicatorConfig L ∈ B := Iff.rfl

private lemma strongSplitEvent_empty {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    strongSplitEvent A B ∅ = disjointOccur A B ×ˢ Set.univ := by
  ext ⟨ω, ω'⟩
  simp only [mem_strongSplitEvent, strongHybridConfig_empty, Set.mem_prod, Set.mem_univ,
    and_true, mem_disjointOccur_iff_of_isUpperSet hA hB]

private lemma strongSplitEvent_univ {ι : Type*} {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    strongSplitEvent A B Set.univ = disjointTestimony A B := by
  ext ⟨ω, ω'⟩
  simp only [mem_strongSplitEvent, strongHybridConfig_univ,
    mem_disjointTestimony_iff_of_isUpperSet hA hB]

private lemma strongBk_pointwise_step {ι : Type*} {A B : Set (ι → Bool)} {S : Set ι} {i₀ : ι}
    (hi₀ : i₀ ∉ S) (p₀ : unitInterval) (ω₀ ω'₀ : ι → Bool) :
    let U : Bool → Bool → ℝ := fun x y ↦
      (strongSplitEvent A B S).indicator 1 (setCoord ω₀ i₀ x, setCoord ω'₀ i₀ y)
    let V : Bool → Bool → ℝ := fun x y ↦
      (strongSplitEvent A B (insert i₀ S)).indicator 1 (setCoord ω₀ i₀ x, setCoord ω'₀ i₀ y)
    (1 - (p₀ : ℝ)) ^ 2 * U false false +
        (p₀ : ℝ) * (1 - (p₀ : ℝ)) * (U false true + U true false) +
        (p₀ : ℝ) ^ 2 * U true true ≤
      (1 - (p₀ : ℝ)) ^ 2 * V false false +
        (p₀ : ℝ) * (1 - (p₀ : ℝ)) * (V false true + V true false) +
        (p₀ : ℝ) ^ 2 * V true true := by
  classical
  intro U V
  have hhyb_S : ∀ (x y : Bool) (j : ι),
      strongHybridConfig S (setCoord ω₀ i₀ x) (setCoord ω'₀ i₀ y) j =
        if j = i₀ then x else strongHybridConfig S ω₀ ω'₀ j := fun x y j ↦ by
    by_cases hji : j = i₀
    · subst hji
      rw [strongHybridConfig_of_notMem _ _ hi₀, setCoord_same, ite_eq_left rfl]
    · by_cases hjS : j ∈ S
      · rw [strongHybridConfig_of_mem _ _ hjS, strongHybridConfig_of_mem _ _ hjS,
          setCoord_of_ne _ _ hji, ite_eq_right hji]
      · rw [strongHybridConfig_of_notMem _ _ hjS, strongHybridConfig_of_notMem _ _ hjS,
          setCoord_of_ne _ _ hji, ite_eq_right hji]
  have hhyb_S' : ∀ (x y : Bool) (j : ι),
      strongHybridConfig (insert i₀ S) (setCoord ω₀ i₀ x) (setCoord ω'₀ i₀ y) j =
        if j = i₀ then y else strongHybridConfig S ω₀ ω'₀ j := fun x y j ↦ by
    by_cases hji : j = i₀
    · subst hji
      rw [strongHybridConfig_of_mem _ _ (Set.mem_insert _ _), setCoord_same, ite_eq_left rfl]
    · have hjmem : j ∈ insert i₀ S ↔ j ∈ S := by simp [hji]
      by_cases hjS : j ∈ S
      · rw [strongHybridConfig_of_mem _ _ (hjmem.mpr hjS), strongHybridConfig_of_mem _ _ hjS,
          setCoord_of_ne _ _ hji, ite_eq_right hji]
      · rw [strongHybridConfig_of_notMem _ _ (mt hjmem.mp hjS),
          strongHybridConfig_of_notMem _ _ hjS, setCoord_of_ne _ _ hji, ite_eq_right hji]
  have h00_iff : (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ false) ∈ strongSplitEvent A B S ↔
      (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ false) ∈ strongSplitEvent A B (insert i₀ S) := by
    have hhyb00 :
        strongHybridConfig (insert i₀ S) (setCoord ω₀ i₀ false) (setCoord ω'₀ i₀ false) =
          strongHybridConfig S (setCoord ω₀ i₀ false) (setCoord ω'₀ i₀ false) := by
      ext j
      rw [hhyb_S', hhyb_S]
    rw [mem_strongSplitEvent, mem_strongSplitEvent]
    dsimp only
    rw [hhyb00]
  have h11_eq : (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ true) ∈ strongSplitEvent A B S ↔
      (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ true) ∈ strongSplitEvent A B (insert i₀ S) := by
    have hhyb11 : strongHybridConfig (insert i₀ S) (setCoord ω₀ i₀ true) (setCoord ω'₀ i₀ true) =
        strongHybridConfig S (setCoord ω₀ i₀ true) (setCoord ω'₀ i₀ true) := by
      ext j
      rw [hhyb_S', hhyb_S]
    rw [mem_strongSplitEvent, mem_strongSplitEvent]
    dsimp only
    rw [hhyb11]
  have h01_eq_00 : (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ true) ∈ strongSplitEvent A B S ↔
      (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ false) ∈ strongSplitEvent A B S := by
    have hhyb01 : strongHybridConfig S (setCoord ω₀ i₀ false) (setCoord ω'₀ i₀ true) =
        strongHybridConfig S (setCoord ω₀ i₀ false) (setCoord ω'₀ i₀ false) := by
      ext j
      rw [hhyb_S, hhyb_S]
    rw [mem_strongSplitEvent, mem_strongSplitEvent]
    dsimp only
    rw [hhyb01]
  have hV_mono_x : ∀ y : Bool,
      (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ y) ∈ strongSplitEvent A B (insert i₀ S) →
      (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ y) ∈ strongSplitEvent A B (insert i₀ S) := by
    intro y hy
    obtain ⟨K, L, hK, hL, hKL, hKA, hLB⟩ := mem_strongSplitEvent.mp hy
    have hhyb_x : strongHybridConfig (insert i₀ S) (setCoord ω₀ i₀ true) (setCoord ω'₀ i₀ y) =
        strongHybridConfig (insert i₀ S) (setCoord ω₀ i₀ false) (setCoord ω'₀ i₀ y) := by
      ext j
      rw [hhyb_S', hhyb_S']
    rw [mem_strongSplitEvent]
    refine ⟨K, L, hK.trans (openCoords_mono (setCoord_mono_right ω₀ i₀ (Bool.false_le true))),
      ?_, hKL, hKA, hLB⟩
    dsimp only at hL ⊢
    rwa [hhyb_x]
  have hV_mono_y : ∀ x : Bool,
      (setCoord ω₀ i₀ x, setCoord ω'₀ i₀ false) ∈ strongSplitEvent A B (insert i₀ S) →
      (setCoord ω₀ i₀ x, setCoord ω'₀ i₀ true) ∈ strongSplitEvent A B (insert i₀ S) := by
    intro x hx
    obtain ⟨K, L, hK, hL, hKL, hKA, hLB⟩ := mem_strongSplitEvent.mp hx
    have hhyb_le : strongHybridConfig (insert i₀ S) (setCoord ω₀ i₀ x) (setCoord ω'₀ i₀ false) ≤
        strongHybridConfig (insert i₀ S) (setCoord ω₀ i₀ x) (setCoord ω'₀ i₀ true) := by
      intro j
      rw [hhyb_S', hhyb_S']
      by_cases hji : j = i₀
      · simp [hji]
      · simp [hji]
    rw [mem_strongSplitEvent]
    exact ⟨K, L, hK, hL.trans (openCoords_mono hhyb_le), hKL, hKA, hLB⟩
  have h10_split : (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ false) ∈ strongSplitEvent A B S →
      (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ false) ∈ strongSplitEvent A B (insert i₀ S) ∨
        (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ true) ∈ strongSplitEvent A B (insert i₀ S) := by
    intro h10
    obtain ⟨K, L, hK, hL, hKL, hKA, hLB⟩ := mem_strongSplitEvent.mp h10
    by_cases hiL : i₀ ∈ L
    · have hiK : i₀ ∉ K := fun hiK ↦ Set.disjoint_left.mp hKL hiK hiL
      have hhyb_swap :
          strongHybridConfig (insert i₀ S) (setCoord ω₀ i₀ false) (setCoord ω'₀ i₀ true) =
            strongHybridConfig S (setCoord ω₀ i₀ true) (setCoord ω'₀ i₀ false) := by
        ext j
        rw [hhyb_S', hhyb_S]
      right
      rw [mem_strongSplitEvent]
      refine ⟨K, L, fun j hj ↦ ?_, ?_, hKL, hKA, hLB⟩
      · have hne : j ≠ i₀ := fun h ↦ hiK (h ▸ hj)
        have hj' := mem_openCoords.mp (hK hj)
        dsimp only at hj' ⊢
        rw [setCoord_of_ne _ _ hne] at hj'
        rwa [mem_openCoords, setCoord_of_ne _ _ hne]
      · dsimp only at hL ⊢
        rwa [hhyb_swap]
    · left
      rw [mem_strongSplitEvent]
      refine ⟨K, L, hK, fun j hj ↦ ?_, hKL, hKA, hLB⟩
      have hne : j ≠ i₀ := fun h ↦ hiL (h ▸ hj)
      have hj' := mem_openCoords.mp (hL hj)
      dsimp only at hj' ⊢
      rw [hhyb_S] at hj'
      rw [mem_openCoords, hhyb_S']
      simp only [hne, ↓reduceIte] at hj' ⊢
      exact hj'
  have hU00 : U false false = V false false := by
    by_cases h : (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ false) ∈ strongSplitEvent A B S <;>
      [simp [U, V, h, h00_iff.mp h]; simp [U, V, h, mt h00_iff.mpr h]]
  have hU11 : U true true = V true true := by
    by_cases h : (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ true) ∈ strongSplitEvent A B S <;>
      [simp [U, V, h, h11_eq.mp h]; simp [U, V, h, mt h11_eq.mpr h]]
  have hcross : U false true + U true false ≤ V false true + V true false := by
    by_cases h01 : (setCoord ω₀ i₀ false, setCoord ω'₀ i₀ true) ∈ strongSplitEvent A B S
    · have hv00 := h00_iff.mp (h01_eq_00.mp h01)
      have hle : U true false ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
      simp only [U, V, Set.indicator_of_mem h01, Set.indicator_of_mem (hV_mono_y false hv00),
        Set.indicator_of_mem (hV_mono_x false hv00), Pi.one_apply]
      linarith
    · by_cases h10 : (setCoord ω₀ i₀ true, setCoord ω'₀ i₀ false) ∈ strongSplitEvent A B S
      · rcases h10_split h10 with hv10 | hv01
        · have hv01_nn : 0 ≤ V false true := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          simp only [U, V, Set.indicator_of_notMem h01, Set.indicator_of_mem h10,
            Set.indicator_of_mem hv10, Pi.one_apply]
          linarith
        · have hv10_nn : 0 ≤ V true false := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          simp only [U, V, Set.indicator_of_notMem h01, Set.indicator_of_mem h10,
            Set.indicator_of_mem hv01, Pi.one_apply]
          linarith
      · have hv01_nn : 0 ≤ V false true := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hv10_nn : 0 ≤ V true false := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        simp only [U, Set.indicator_of_notMem h01, Set.indicator_of_notMem h10]
        linarith
  have hp0 : 0 ≤ (p₀ : ℝ) := p₀.2.1
  have hp1 : 0 ≤ 1 - (p₀ : ℝ) := sub_nonneg.mpr p₀.2.2
  nlinarith [mul_nonneg hp0 hp1]

private lemma integral_bernoulliProdMeasure_split_coord {ι : Type*} [Finite ι]
    (p : ι → unitInterval) (i₀ : ι) (f : (ι → Bool) → ℝ) :
    ∫ ω, f ω ∂bernoulliProdMeasure p =
      ∫ η : ({i₀}ᶜ : Set ι) → Bool,
        ((p i₀ : ℝ) *
            f (setCoord ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)) i₀ true) +
          (1 - (p i₀ : ℝ)) *
            f (setCoord ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)) i₀ false))
        ∂bernoulliProdMeasure (fun j : ({i₀}ᶜ : Set ι) ↦ p j) := by
  have hmap_symm : ((bernoulliProdMeasure (fun j : ({i₀} : Set ι) ↦ p j)).prod
      (bernoulliProdMeasure (fun j : ({i₀}ᶜ : Set ι) ↦ p j))).map
      (splitSetMeasurableEquiv {i₀}).symm = bernoulliProdMeasure p :=
    (measurePreserving_splitSetMeasurableEquiv p {i₀}).symm.map_eq
  rw [← hmap_symm,
    integral_map (splitSetMeasurableEquiv {i₀}).symm.measurable.aemeasurable
      Integrable.of_finite.aestronglyMeasurable,
    integral_prod_symm _ Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  classical
  let _ : Fintype ({i₀} : Set ι) := Fintype.ofFinite _
  let _ : Fintype (({i₀} : Set ι) → Bool) := Fintype.ofFinite _
  let gT : ({i₀} : Set ι) → Bool := fun _ ↦ true
  let gF : ({i₀} : Set ι) → Bool := fun _ ↦ false
  have huniv : (Finset.univ : Finset (({i₀} : Set ι) → Bool)) = {gT, gF} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hb : g ⟨i₀, Set.mem_singleton i₀⟩
    · right
      ext x
      rw [Subsingleton.elim x ⟨i₀, Set.mem_singleton i₀⟩, hb]
    · left
      ext x
      rw [Subsingleton.elim x ⟨i₀, Set.mem_singleton i₀⟩, hb]
  have hne : gT ≠ gF := fun h ↦ Bool.false_ne_true (congrFun h ⟨i₀, Set.mem_singleton i₀⟩).symm
  have h1 : (Finset.univ : Finset ({i₀} : Set ι)) = {⟨i₀, Set.mem_singleton i₀⟩} := by
    ext x
    simp [Subsingleton.elim x ⟨i₀, Set.mem_singleton i₀⟩]
  have hcfg : ∀ b : Bool, (splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ b, η) =
      setCoord ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)) i₀ b := fun b ↦ by
    ext j
    by_cases hji : j = i₀
    · subst hji
      simp
    · rw [setCoord_of_ne _ _ hji,
        splitSetMeasurableEquiv_symm_apply_of_notMem _ _ (by simp [hji]),
        splitSetMeasurableEquiv_symm_apply_of_notMem _ _ (by simp [hji])]
  rw [integral_bernoulliProdMeasure_fintype, tsum_fintype, huniv, Finset.sum_pair hne, h1]
  simp only [Finset.prod_singleton, gT, gF, Bool.false_eq_true, ↓reduceIte]
  change (p i₀ : ℝ) * f ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ true, η)) +
      (1 - (p i₀ : ℝ)) * f ((splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)) = _
  rw [hcfg true, hcfg false]
  simp only [setCoord_idem]

private lemma strongBk_measure_insert_step {ι : Type*} [Finite ι] (p : ι → unitInterval)
    (A B : Set (ι → Bool)) {S : Set ι} {i₀ : ι} (hi₀ : i₀ ∉ S) :
    ((bernoulliProdMeasure p).prod (bernoulliProdMeasure p)).real (strongSplitEvent A B S) ≤
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure p)).real
        (strongSplitEvent A B (insert i₀ S)) := by
  let μ := bernoulliProdMeasure p
  let μRest := bernoulliProdMeasure (fun j : ({i₀}ᶜ : Set ι) ↦ p j)
  let baseCfg : (({i₀}ᶜ : Set ι) → Bool) → (ι → Bool) :=
    fun η ↦ (splitSetMeasurableEquiv {i₀}).symm (fun _ ↦ false, η)
  have hexpand : ∀ E : Set ((ι → Bool) × (ι → Bool)),
      (μ.prod μ).real E =
        ∫ z : (({i₀}ᶜ : Set ι) → Bool) × (({i₀}ᶜ : Set ι) → Bool),
          ((1 - (p i₀ : ℝ)) ^ 2 *
              E.indicator 1 (setCoord (baseCfg z.1) i₀ false, setCoord (baseCfg z.2) i₀ false) +
            (p i₀ : ℝ) * (1 - (p i₀ : ℝ)) *
              (E.indicator 1 (setCoord (baseCfg z.1) i₀ false, setCoord (baseCfg z.2) i₀ true) +
                E.indicator 1 (setCoord (baseCfg z.1) i₀ true, setCoord (baseCfg z.2) i₀ false)) +
            (p i₀ : ℝ) ^ 2 *
              E.indicator 1 (setCoord (baseCfg z.1) i₀ true, setCoord (baseCfg z.2) i₀ true))
          ∂μRest.prod μRest := by
    intro E
    rw [← integral_indicator_one (Set.Countable.measurableSet (Set.to_countable E)),
      integral_prod _ Integrable.of_finite]
    have hstep1 : ∀ ω : ι → Bool,
        ∫ ω', E.indicator (1 : ((ι → Bool) × (ι → Bool)) → ℝ) (ω, ω') ∂μ =
          ∫ η', ((p i₀ : ℝ) * E.indicator 1 (ω, setCoord (baseCfg η') i₀ true) +
            (1 - (p i₀ : ℝ)) * E.indicator 1 (ω, setCoord (baseCfg η') i₀ false)) ∂μRest :=
      fun ω ↦ integral_bernoulliProdMeasure_split_coord p i₀ (fun ω' ↦ E.indicator 1 (ω, ω'))
    simp_rw [hstep1]
    rw [integral_bernoulliProdMeasure_split_coord p i₀]
    refine (integral_congr_ae (ae_of_all _ fun η ↦ ?_)).trans
      (integral_prod _ Integrable.of_finite).symm
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add Integrable.of_finite Integrable.of_finite]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hexpand (strongSplitEvent A B S), hexpand (strongSplitEvent A B (insert i₀ S))]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun z ↦
    strongBk_pointwise_step hi₀ (p i₀) (baseCfg z.1) (baseCfg z.2)

end SplittingInduction

/-! ### Strengthened BK inequality and BK gap decomposition -/

section StrengthenedBKTheorems

/-- **Strengthened van den Berg–Kesten inequality** (inhomogeneous `ℝ`-valued form): over a finite
index set $\iota$, for any parameter profile $p : \iota \to [0, 1]$ and any two increasing events
$A, B \subseteq (\iota \to \mathrm{Bool})$,
$\mathbb{P}_p(A \circ B) \le (\mathbb{P}_p \otimes \mathbb{P}_p)(A \boxtimes B)$. -/
theorem bernoulliProdMeasure_real_disjointOccur_le_disjointTestimony {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (bernoulliProdMeasure p).real (disjointOccur A B) ≤
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure p)).real (disjointTestimony A B) := by
  cases nonempty_fintype ι
  classical
  let μ := bernoulliProdMeasure p
  have hfinset : ∀ T : Finset ι,
      (μ.prod μ).real (strongSplitEvent A B ∅) ≤
        (μ.prod μ).real (strongSplitEvent A B (T : Set ι)) := by
    intro T
    induction T using Finset.induction with
    | empty => rw [Finset.coe_empty]
    | insert i₀ s hi₀ ih =>
      rw [Finset.coe_insert]
      exact ih.trans (strongBk_measure_insert_step p A B (by simpa using hi₀))
  have hall := hfinset Finset.univ
  rw [Finset.coe_univ, strongSplitEvent_empty hA hB, strongSplitEvent_univ hA hB,
    measureReal_prod_prod, probReal_univ, mul_one] at hall
  exact hall

/-- **Strengthened van den Berg–Kesten inequality** (homogeneous `ℝ`-valued form): over a finite
index set $\iota$, for any $p \in [0, 1]$ and any two increasing events $A, B \subseteq
(\iota \to \mathrm{Bool})$,
$\mu_p(A \circ B) \le (\mu_p \otimes \mu_p)(A \boxtimes B)$. -/
theorem bernoulliHomMeasure_real_disjointOccur_le_disjointTestimony {ι : Type*} [Finite ι]
    (p : unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (bernoulliHomMeasure ι p).real (disjointOccur A B) ≤
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real
        (disjointTestimony A B) := by
  rw [bernoulliHomMeasure_def]
  exact bernoulliProdMeasure_real_disjointOccur_le_disjointTestimony (fun _ ↦ p) hA hB

/-- Nonnegativity of the testimony-vs-occurrence excess
$(\mu_p \otimes \mu_p)(A \boxtimes B) - \mu_p(A \circ B)$ for increasing events over a finite
index set. -/
theorem disjointTestimony_diff_disjointOccur_nonneg {ι : Type*} [Finite ι]
    (p : unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    0 ≤ ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real (disjointTestimony A B) -
      (bernoulliHomMeasure ι p).real (disjointOccur A B) :=
  sub_nonneg.mpr (bernoulliHomMeasure_real_disjointOccur_le_disjointTestimony p hA hB)

/-- Exact decomposition of the BK gap into the product-space gap and the testimony-vs-occurrence
excess:
$\Delta_{\mathrm{BK}}(A, B) = D(A, B) + ((\mu_p \otimes \mu_p)(A \boxtimes B) -
\mu_p(A \circ B))$. -/
theorem bkGap_eq_productGap_add {ι : Type*} (p : unitInterval) (A B : Set (ι → Bool)) :
    bkGap p A B =
      productGap p A B +
        (((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)).real (disjointTestimony A B) -
          (bernoulliHomMeasure ι p).real (disjointOccur A B)) := by
  rw [bkGap_def, productGap_def]
  ring

/-- The product-space gap bounds the BK gap from below for increasing events over a finite index
set: $D(A, B) \le \Delta_{\mathrm{BK}}(A, B)$. -/
theorem productGap_le_bkGap {ι : Type*} [Finite ι] (p : unitInterval) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    productGap p A B ≤ bkGap p A B := by
  rw [productGap_def, bkGap_def]
  exact sub_le_sub_left (bernoulliHomMeasure_real_disjointOccur_le_disjointTestimony p hA hB) _

end StrengthenedBKTheorems

end Papers.arxiv_2610_32658

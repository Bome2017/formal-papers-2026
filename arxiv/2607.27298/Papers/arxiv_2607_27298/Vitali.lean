module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Deng, Kenneth W. Shum, "From Lecture
   Notes to Lean: Formalizing a Textbook on Probability Theory", arXiv:2607.27298,
   https://arxiv.org/abs/2607.27298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Vitali Non-Measurable Set

Formalizes the classical Vitali set `vitaliSet ⊆ [0, 1)` constructed as a system of
representatives for the Vitali equivalence relation `TauCeti.vitaliRel` (`x ~ y ↔ y - x ∈ ℚ`),
and proves that it is neither Lebesgue measurable (`¬ NullMeasurableSet vitaliSet volume`) nor
Borel measurable (`¬ MeasurableSet vitaliSet`), corresponding to Section 2 of
`main.tex` (`main.tex:191-192`, `arXiv:2607.27298`).

## Main definitions

* `Papers.arxiv_2607_27298.vitaliRep`: a chosen representative in `[0, 1)` for each
  `TauCeti.vitaliRel` equivalence class.
* `Papers.arxiv_2607_27298.vitaliSet`: the Vitali set `Set.range vitaliRep ⊆ [0, 1)`.

## Main results

* `Papers.arxiv_2607_27298.vitaliSet_subset_Ico`: `vitaliSet ⊆ Set.Ico 0 1`.
* `Papers.arxiv_2607_27298.vitaliSet_translate_disjoint`: distinct rational translates of
  `vitaliSet` are pairwise disjoint.
* `Papers.arxiv_2607_27298.Ico_subset_iUnion_vitaliSet_translate`: `[0, 1)` is covered by
  translates of `vitaliSet` by rationals in `[-1, 1]`.
* `Papers.arxiv_2607_27298.not_nullMeasurableSet_vitaliSet`: `vitaliSet` is not Lebesgue
  measurable.
* `Papers.arxiv_2607_27298.not_measurableSet_vitaliSet`: `vitaliSet` is not Borel measurable.
-/

public section

namespace TauCeti

/-- The Vitali equivalence relation on `ℝ`: `x ~ y ↔ y - x ∈ ℚ`. -/
def vitaliRel : Setoid ℝ where
  r x y := ∃ q : ℚ, y - x = (q : ℝ)
  iseqv :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩
      trans := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩ }

/-- Characterization of `TauCeti.vitaliRel`. -/
theorem vitaliRel_iff {x y : ℝ} : vitaliRel x y ↔ ∃ q : ℚ, y - x = (q : ℝ) :=
  Iff.rfl

end TauCeti

open MeasureTheory Set

namespace Papers.arxiv_2607_27298

private theorem exists_mem_Ico_mk_eq (c : Quotient TauCeti.vitaliRel) :
    ∃ y ∈ Ico (0 : ℝ) 1, Quotient.mk TauCeti.vitaliRel y = c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  refine ⟨Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, Quotient.sound ?_⟩
  change TauCeti.vitaliRel (Int.fract x) x
  rw [TauCeti.vitaliRel_iff]
  refine ⟨(⌊x⌋ : ℚ), ?_⟩
  rw [Rat.cast_intCast, Int.fract]
  ring

/-- A chosen representative in `[0, 1)` for each equivalence class of `TauCeti.vitaliRel`. -/
noncomputable def vitaliRep (c : Quotient TauCeti.vitaliRel) : ℝ :=
  Classical.choose (exists_mem_Ico_mk_eq c)

/-- Every chosen Vitali representative lies in `[0, 1)`. -/
theorem vitaliRep_mem_Ico (c : Quotient TauCeti.vitaliRel) :
    vitaliRep c ∈ Ico (0 : ℝ) 1 :=
  (Classical.choose_spec (exists_mem_Ico_mk_eq c)).1

/-- The quotient class of `vitaliRep c` is `c`. -/
theorem mk_vitaliRep (c : Quotient TauCeti.vitaliRel) :
    Quotient.mk TauCeti.vitaliRel (vitaliRep c) = c :=
  (Classical.choose_spec (exists_mem_Ico_mk_eq c)).2

/-- The classical Vitali set in `[0, 1)`, obtained by choosing one representative from each
equivalence class of `TauCeti.vitaliRel` (`main.tex:191-192`). -/
noncomputable def vitaliSet : Set ℝ :=
  range vitaliRep

/-- The Vitali set is a subset of `[0, 1)`. -/
theorem vitaliSet_subset_Ico : vitaliSet ⊆ Ico (0 : ℝ) 1 := by
  rintro _ ⟨c, rfl⟩
  exact vitaliRep_mem_Ico c

/-- The Vitali set is nonempty. -/
theorem vitaliSet_nonempty : vitaliSet.Nonempty :=
  ⟨vitaliRep (Quotient.mk TauCeti.vitaliRel 0), ⟨_, rfl⟩⟩

/-- Distinct rational translates of `vitaliSet` are pairwise disjoint. -/
theorem vitaliSet_translate_disjoint {q₁ q₂ : ℚ} (hq : q₁ ≠ q₂) :
    Disjoint ((fun x : ℝ ↦ x + (q₁ : ℝ)) '' vitaliSet)
      ((fun x : ℝ ↦ x + (q₂ : ℝ)) '' vitaliSet) := by
  rw [Set.disjoint_left]
  rintro y ⟨_, ⟨c₁, rfl⟩, rfl⟩ ⟨_, ⟨c₂, rfl⟩, h₂⟩
  have hrel : TauCeti.vitaliRel (vitaliRep c₁) (vitaliRep c₂) := by
    rw [TauCeti.vitaliRel_iff]
    refine ⟨q₁ - q₂, ?_⟩
    push_cast
    linarith
  have hc : c₁ = c₂ := by
    rw [← mk_vitaliRep c₁, ← mk_vitaliRep c₂]
    exact Quotient.sound hrel
  subst hc
  have hcast : (q₁ : ℝ) = (q₂ : ℝ) := by linarith
  exact hq (Rat.cast_injective hcast)

/-- The interval `[0, 1)` is covered by translates of `vitaliSet` by rationals in `[-1, 1]`. -/
theorem Ico_subset_iUnion_vitaliSet_translate :
    Ico (0 : ℝ) 1 ⊆
      ⋃ q : {q : ℚ // (-1 : ℚ) ≤ q ∧ q ≤ 1}, (fun x : ℝ ↦ x + (q.1 : ℝ)) '' vitaliSet := by
  intro x hx
  set c := Quotient.mk TauCeti.vitaliRel x
  set v := vitaliRep c
  have hv : v ∈ Ico (0 : ℝ) 1 := vitaliRep_mem_Ico c
  have hrel : TauCeti.vitaliRel v x := Quotient.exact (mk_vitaliRep c)
  obtain ⟨q, hq⟩ := TauCeti.vitaliRel_iff.mp hrel
  have hq_lo : (-1 : ℚ) ≤ q := by
    exact_mod_cast (by linarith [hx.1, hv.2] : (-1 : ℝ) ≤ (q : ℝ))
  have hq_hi : q ≤ (1 : ℚ) := by
    exact_mod_cast (by linarith [hx.2, hv.1] : (q : ℝ) ≤ (1 : ℝ))
  refine mem_iUnion.mpr ⟨⟨q, hq_lo, hq_hi⟩, v, ⟨c, rfl⟩, ?_⟩
  linarith

/-- Translates of `vitaliSet` by rationals in `[-1, 1]` stay inside `[-1, 2)`. -/
theorem iUnion_vitaliSet_translate_subset_Ico :
    (⋃ q : {q : ℚ // (-1 : ℚ) ≤ q ∧ q ≤ 1}, (fun x : ℝ ↦ x + (q.1 : ℝ)) '' vitaliSet) ⊆
      Ico (-1 : ℝ) 2 := by
  intro y hy
  obtain ⟨q, x, hx, rfl⟩ := mem_iUnion.mp hy
  have hxI : x ∈ Ico (0 : ℝ) 1 := vitaliSet_subset_Ico hx
  have hq1 : (-1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
  have hq2 : (q.1 : ℝ) ≤ (1 : ℝ) := by exact_mod_cast q.2.2
  exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩

private theorem image_add_eq_preimage_sub (s : Set ℝ) (c : ℝ) :
    (fun x : ℝ ↦ x + c) '' s = (fun x : ℝ ↦ x - c) ⁻¹' s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [add_sub_cancel_right] using hx
  · intro hy
    exact ⟨y - c, hy, sub_add_cancel y c⟩

private instance instInfiniteRatIcc : Infinite {q : ℚ // (-1 : ℚ) ≤ q ∧ q ≤ 1} := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨(1 : ℚ) / (n + 1 : ℚ), ?_, ?_⟩ : {q : ℚ // (-1 : ℚ) ≤ q ∧ q ≤ 1})) ?_
  · have hpos : (0 : ℚ) ≤ (1 : ℚ) / (n + 1 : ℚ) := by positivity
    linarith
  · rw [div_le_one (by positivity : (0 : ℚ) < (n : ℚ) + 1)]
    linarith
  · intro m n hmn
    have hval : (1 : ℚ) / (m + 1 : ℚ) = (1 : ℚ) / (n + 1 : ℚ) := congrArg Subtype.val hmn
    have hm : (m : ℚ) + 1 ≠ 0 := by positivity
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    have heq : (m : ℚ) + 1 = (n : ℚ) + 1 := by
      field_simp at hval
      linarith
    exact_mod_cast (by linarith : (m : ℚ) = (n : ℚ))

/-- The Vitali set is not Lebesgue measurable (not null-measurable with respect to Lebesgue
measure `volume`) (`main.tex:191-192`). -/
theorem not_nullMeasurableSet_vitaliSet : ¬ NullMeasurableSet vitaliSet volume := by
  intro hmeas
  let Q := {q : ℚ // (-1 : ℚ) ≤ q ∧ q ≤ 1}
  let T : Q → Set ℝ := fun q ↦ (fun x : ℝ ↦ x + (q.1 : ℝ)) '' vitaliSet
  have hT_meas : ∀ q : Q, NullMeasurableSet (T q) volume := fun q ↦ by
    dsimp only [T]
    rw [image_add_eq_preimage_sub]
    exact hmeas.preimage (measurePreserving_sub_right volume (q.1 : ℝ)).quasiMeasurePreserving
  have hT_vol : ∀ q : Q, volume (T q) = volume vitaliSet := fun q ↦ by
    dsimp only [T]
    rw [image_add_eq_preimage_sub]
    exact (measurePreserving_sub_right volume (q.1 : ℝ)).measure_preimage_emb
      (MeasurableEquiv.subRight (q.1 : ℝ)).measurableEmbedding vitaliSet
  have hT_disj : Pairwise fun q₁ q₂ : Q ↦ AEDisjoint volume (T q₁) (T q₂) := fun q₁ q₂ hne ↦ by
    have hq : q₁.1 ≠ q₂.1 := fun h ↦ hne (Subtype.ext h)
    exact (vitaliSet_translate_disjoint hq).aedisjoint
  have hsum : volume (⋃ q : Q, T q) = ∑' _ : Q, volume vitaliSet := by
    rw [measure_iUnion₀ hT_disj hT_meas]
    exact tsum_congr hT_vol
  have hlow : (1 : ENNReal) ≤ ∑' _ : Q, volume vitaliSet := by
    calc (1 : ENNReal)
        = volume (Ico (0 : ℝ) 1) := by simp [Real.volume_Ico]
      _ ≤ volume (⋃ q : Q, T q) := measure_mono Ico_subset_iUnion_vitaliSet_translate
      _ = ∑' _ : Q, volume vitaliSet := hsum
  have hhigh : (∑' _ : Q, volume vitaliSet) ≤ 3 := by
    calc ∑' _ : Q, volume vitaliSet
        = volume (⋃ q : Q, T q) := hsum.symm
      _ ≤ volume (Ico (-1 : ℝ) 2) := measure_mono iUnion_vitaliSet_translate_subset_Ico
      _ = 3 := by
        rw [Real.volume_Ico]
        norm_num
  by_cases hv : volume vitaliSet = 0
  · simp [hv] at hlow
  · have htop : (∑' _ : Q, volume vitaliSet) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hv
    rw [htop] at hhigh
    exact absurd hhigh (by simp)

/-- The Vitali set is not Borel measurable (`main.tex:191-192`). -/
theorem not_measurableSet_vitaliSet : ¬ MeasurableSet vitaliSet :=
  fun h ↦ not_nullMeasurableSet_vitaliSet h.nullMeasurableSet

end Papers.arxiv_2607_27298



/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Garami, "A note on the list chromatic
   number of two matroids", arXiv:2610.07318v1, https://arxiv.org/abs/2610.07318v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import PaperLib.Combinatorics.MatroidColoring.GraphicReduction
public import Papers.arxiv_2610_07318.K4Counterexample
public import Papers.arxiv_2610_07318.StronglyBaseOrderable

/-!
# Section 3 Bounds, Tightness Witness, and Concluding Open Questions (`arXiv:2610.07318`)

Formalizes Section 3 (`\label{sec:open}`) of Bence Garami, *A Note on the List Chromatic Number of
Two Matroids* (`arXiv:2610.07318`, `list_coloring.tex`):

1. The graphic--partition intersection list-coloring inequality chain
   `χ_ℓ(M₁, M₂) ≤ max (2 * χ(M₁) - 1) (χ(M₂)) ≤ 2 * χ(M₁, M₂) - 1` and its tightness at
   `χ(M₁, M₂) = 2` achieved by the `K₄`-based pair
   `(counterexampleGraphic, counterexamplePartition)`.
2. The additive gap question (`\label{qu:gap}`): whether there exists a universal constant `C`
   (and specifically `C = 1`) such that `χ_ℓ(M₁, M₂) ≤ χ(M₁, M₂) + C` for all finite loopless
   matroid pairs on a shared ground set, together with unconditional separation of `C = 0` (`C ≥ 1`)
   and verification for `χ(M₁, M₂) = 2` graphic--partition pairs.
3. The strongly base-orderable equality question (`\label{qu:sbo}`): whether
   `χ_ℓ(M₁, M₂) = χ(M₁, M₂)` holds for all finite strongly base-orderable matroid pairs on a shared
   ground set, together with universe invariance and the unconditional proofs in the `χ ≤ 2` and
   unit-capacity partition regimes.

## Main declarations

In namespace `Papers.arxiv_2610_07318`:
- `Papers.arxiv_2610_07318.graphic_partition_commonListChromaticNumber_bounds`
- `Papers.arxiv_2610_07318.graphic_partition_bound_tight_at_two`
- `Papers.arxiv_2610_07318.AdditiveCommonListGapAt`
- `Papers.arxiv_2610_07318.AdditiveCommonListGapQuestion`
- `Papers.arxiv_2610_07318.PlusOneCommonListGapQuestion`
- `Papers.arxiv_2610_07318.plusOneCommonListGapQuestion_imp`
- `Papers.arxiv_2610_07318.one_le_of_additiveCommonListGapAt`
- `Papers.arxiv_2610_07318.additiveCommonListGapAt_zero_false`
- `Papers.arxiv_2610_07318.additiveCommonListGapAt_forall_type`
- `Papers.arxiv_2610_07318.graphic_partition_additiveGap_at_two`
- `Papers.arxiv_2610_07318.StronglyBaseOrderableListColoringQuestion`
- `Papers.arxiv_2610_07318.stronglyBaseOrderableListColoringQuestion_forall_type`
- `Papers.arxiv_2610_07318.stronglyBaseOrderableListColoringQuestion_at_le_two`
- `Papers.arxiv_2610_07318.stronglyBaseOrderableListColoringQuestion_of_unitPartition`

## Source correspondence

In `list_coloring.tex` (`\label{sec:open}`):
- Lines 259–263 (graphic--partition bound & tightness at `χ(M₁, M₂) = 2`):
  `graphic_partition_commonListChromaticNumber_bounds`, `graphic_partition_bound_tight_at_two`.
- `\label{qu:gap}`: `AdditiveCommonListGapAt`, `AdditiveCommonListGapQuestion`,
  `PlusOneCommonListGapQuestion`, `plusOneCommonListGapQuestion_imp`,
  `one_le_of_additiveCommonListGapAt`, `additiveCommonListGapAt_zero_false`,
  `additiveCommonListGapAt_forall_type`, `graphic_partition_additiveGap_at_two`.
- `\label{qu:sbo}`: `StronglyBaseOrderableListColoringQuestion`,
  `stronglyBaseOrderableListColoringQuestion_forall_type`,
  `stronglyBaseOrderableListColoringQuestion_at_le_two`,
  `stronglyBaseOrderableListColoringQuestion_of_unitPartition`.
-/

@[expose] public section

open Set Function
open scoped Matroid

namespace Papers.arxiv_2610_07318

section FinitePairTransport

private lemma restrictSubtype_self_indep {α : Type*} (M : Matroid α) (I : Set M.E) :
    (M.restrictSubtype M.E).Indep I ↔ M.Indep ((↑) '' I) :=
  Matroid.restrictSubtype_indep_iff

private lemma restrictSubtype_other_ground {α : Type*} {M N : Matroid α} (hE : M.E = N.E) :
    (N.restrictSubtype M.E).E = Set.univ := by
  rw [Matroid.restrictSubtype_ground, hE]

private lemma restrictSubtype_other_indep {α : Type*} {M N : Matroid α}
    (I : Set M.E) : (N.restrictSubtype M.E).Indep I ↔ N.Indep ((↑) '' I) :=
  Matroid.restrictSubtype_indep_iff

private lemma mapEquiv_pair_commonColorable_iff {α β : Type*} {M₁ M₂ : Matroid α}
    (hE : M₁.E = M₂.E) (e : M₁.E ≃ β) (k : ℕ) :
    ((M₁.restrictSubtype M₁.E).mapEquiv e).CommonColorable
        ((M₂.restrictSubtype M₁.E).mapEquiv e) k ↔
      M₁.CommonColorable M₂ k := by
  classical
  let N₁ := (M₁.restrictSubtype M₁.E).mapEquiv e
  let N₂ := (M₂.restrictSubtype M₁.E).mapEquiv e
  have hNE : N₁.E = N₂.E := by
    simp [N₁, N₂, Matroid.mapEquiv_ground_eq, Matroid.restrictSubtype_ground]
  have hN₁E : N₁.E = Set.univ := by simp [N₁, Matroid.mapEquiv_ground_eq]
  rw [Matroid.commonColorable_iff, Matroid.commonColorable_iff]
  refine ⟨fun ⟨_, Js, hJs, hunion⟩ ↦ ⟨hE, fun i ↦ (↑) '' (e.symm '' Js i), fun i ↦ ?_, ?_⟩,
    fun ⟨_, Is, hIs, hunion⟩ ↦
      ⟨hNE, fun i ↦ e '' ((Subtype.val : M₁.E → α) ⁻¹' Is i), fun i ↦ ?_, ?_⟩⟩
  · have h1 := (hJs i).1
    have h2 := (hJs i).2
    rw [Matroid.mapEquiv_indep_iff, restrictSubtype_self_indep] at h1
    rw [Matroid.mapEquiv_indep_iff, restrictSubtype_other_indep] at h2
    exact ⟨h1, h2⟩
  · ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨_, _, ⟨b, _, rfl⟩, rfl⟩
      exact (e.symm b).2
    · intro hx
      have hxN₁ : e ⟨x, hx⟩ ∈ N₁.E := by rw [hN₁E]; exact mem_univ _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hunion.symm ▸ hxN₁)
      exact ⟨i, ⟨x, hx⟩, ⟨e ⟨x, hx⟩, hi, e.symm_apply_apply _⟩, rfl⟩
  · have h1sub : Is i ⊆ M₁.E := (hIs i).1.subset_ground
    have himg : ((↑) '' ((Subtype.val : M₁.E → α) ⁻¹' Is i) : Set α) = Is i := by
      rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right h1sub]
    rw [Matroid.mapEquiv_indep_iff, Matroid.mapEquiv_indep_iff,
      restrictSubtype_self_indep, restrictSubtype_other_indep]
    simpa [Equiv.symm_image_image, himg] using hIs i
  · ext b
    rw [hN₁E]
    simp only [mem_univ, mem_iUnion, mem_image, mem_preimage, iff_true]
    have hxM₁ : (e.symm b).1 ∈ ⋃ i, Is i := hunion.symm ▸ (e.symm b).2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxM₁
    exact ⟨i, e.symm b, hi, e.apply_symm_apply b⟩

private lemma mapEquiv_pair_isCommonChoosable_iff {α β : Type*} {M₁ M₂ : Matroid α}
    (hE : M₁.E = M₂.E) (e : M₁.E ≃ β) (k : ℕ) :
    ((M₁.restrictSubtype M₁.E).mapEquiv e).IsCommonChoosable
        ((M₂.restrictSubtype M₁.E).mapEquiv e) k ↔
      M₁.IsCommonChoosable M₂ k := by
  classical
  let N₁ := (M₁.restrictSubtype M₁.E).mapEquiv e
  let N₂ := (M₂.restrictSubtype M₁.E).mapEquiv e
  have hNE : N₁.E = N₂.E := by
    simp [N₁, N₂, Matroid.mapEquiv_ground_eq, Matroid.restrictSubtype_ground]
  have hN₁E : N₁.E = Set.univ := by simp [N₁, Matroid.mapEquiv_ground_eq]
  rw [Matroid.isCommonChoosable_iff, Matroid.isCommonChoosable_iff]
  refine ⟨fun ⟨_, hN⟩ ↦ ⟨hE, fun L hL ↦ ⟨hE, ?_⟩⟩,
    fun ⟨_, hM⟩ ↦ ⟨hNE, fun L' hL' ↦ ⟨hNE, ?_⟩⟩⟩
  · let L' : β → Finset ℕ := fun b ↦ L (e.symm b).1
    obtain ⟨_, c', hc'L, hc'₁, hc'₂⟩ :=
      Matroid.isCommonListColorable_iff.mp (hN L' fun b _ ↦ hL _ (e.symm b).2)
    let c : α → ℕ := fun x ↦ if hx : x ∈ M₁.E then c' (e ⟨x, hx⟩) else 0
    refine ⟨c, fun x hx ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
    · simpa [c, L', hx] using hc'L (e ⟨x, hx⟩) (by rw [hN₁E]; exact mem_univ _)
    · have hc'₁g := hc'₁ g
      rw [Matroid.mapEquiv_indep_iff, restrictSubtype_self_indep] at hc'₁g
      refine hc'₁g.subset ?_
      rintro x ⟨hx, hcx⟩
      simp only [c, hx, ↓reduceDIte] at hcx
      exact ⟨⟨x, hx⟩, ⟨e ⟨x, hx⟩, ⟨by rw [hN₁E]; exact mem_univ _, hcx⟩, by simp⟩, rfl⟩
    · have hc'₂g := hc'₂ g
      rw [Matroid.mapEquiv_indep_iff, restrictSubtype_other_indep] at hc'₂g
      refine hc'₂g.subset ?_
      rintro x ⟨hx₂, hcx⟩
      have hx₁ : x ∈ M₁.E := hE ▸ hx₂
      simp only [c, hx₁, ↓reduceDIte] at hcx
      exact ⟨⟨x, hx₁⟩, ⟨e ⟨x, hx₁⟩, ⟨by rw [← hNE, hN₁E]; exact mem_univ _, hcx⟩, by simp⟩, rfl⟩
  · let L : α → Finset ℕ := fun x ↦ if hx : x ∈ M₁.E then L' (e ⟨x, hx⟩) else ∅
    obtain ⟨_, c, hcL, hc₁, hc₂⟩ :=
      Matroid.isCommonListColorable_iff.mp (hM L fun x hx ↦ by
        simpa [L, hx] using hL' (e ⟨x, hx⟩) (by rw [hN₁E]; exact mem_univ _))
    let c' : β → ℕ := fun b ↦ c (e.symm b).1
    refine ⟨c', fun b _ ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
    · have hb := hcL (e.symm b).1 (e.symm b).2
      simpa [L, c', (e.symm b).2] using hb
    · rw [Matroid.mapEquiv_indep_iff, restrictSubtype_self_indep]
      refine (hc₁ g).subset ?_
      rintro _ ⟨_, ⟨b, ⟨_, hcb⟩, rfl⟩, rfl⟩
      exact ⟨(e.symm b).2, hcb⟩
    · rw [Matroid.mapEquiv_indep_iff, restrictSubtype_other_indep]
      refine (hc₂ g).subset ?_
      rintro _ ⟨_, ⟨b, ⟨_, hcb⟩, rfl⟩, rfl⟩
      exact ⟨hE ▸ (e.symm b).2, hcb⟩

private lemma mapEquiv_pair_invariants {α β : Type*} {M₁ M₂ : Matroid α}
    (hE : M₁.E = M₂.E) (e : M₁.E ≃ β) :
    ((M₁.restrictSubtype M₁.E).mapEquiv e).E = ((M₂.restrictSubtype M₁.E).mapEquiv e).E ∧
    ((M₁.restrictSubtype M₁.E).mapEquiv e).commonChromaticNumber
      ((M₂.restrictSubtype M₁.E).mapEquiv e) = M₁.commonChromaticNumber M₂ ∧
    ((M₁.restrictSubtype M₁.E).mapEquiv e).commonListChromaticNumber
      ((M₂.restrictSubtype M₁.E).mapEquiv e) = M₁.commonListChromaticNumber M₂ := by
  refine ⟨by simp [Matroid.mapEquiv_ground_eq, Matroid.restrictSubtype_ground], ?_, ?_⟩
  · simp only [Matroid.commonChromaticNumber_def, Set.mem_ofPred_eq,
      mapEquiv_pair_commonColorable_iff hE e]
  · simp only [Matroid.commonListChromaticNumber_def, Set.mem_ofPred_eq,
      mapEquiv_pair_isCommonChoosable_iff hE e]

private lemma restrictSubtype_other_iso {α : Type*} {M N : Matroid α} (hE : M.E = N.E) :
    (N.restrictSubtype M.E).IsIso N := by
  have hNE : (N.restrictSubtype M.E).E = Set.univ := restrictSubtype_other_ground hE
  let f : (N.restrictSubtype M.E).E ≃ N.E :=
    { toFun := fun x ↦ ⟨x.1.1, hE ▸ x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1, by rw [hE]; exact y.2⟩, by rw [hNE]; exact mem_univ _⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  rw [restrictSubtype_other_indep]
  have himg : ((↑) '' (f '' I) : Set α) = (↑) '' (Subtype.val '' I) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hyI, rfl⟩, rfl⟩
      exact ⟨y.1, ⟨y, hyI, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hyI, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hyI, rfl⟩, rfl⟩
  rw [himg]

private lemma mapEquiv_iso_self {α β : Type*} {M : Matroid α} (e : M.E ≃ β) :
    ((M.restrictSubtype M.E).mapEquiv e).IsIso M := by
  let N := (M.restrictSubtype M.E).mapEquiv e
  have h1 : N.IsIso (M.restrictSubtype M.E) :=
    ⟨(Matroid.Iso.ofEquiv (M := M.restrictSubtype M.E) (f := e) rfl).symm⟩
  exact h1.trans (restrictSubtype_other_iso rfl)

private lemma mapEquiv_other_iso_self {α β : Type*} {M₁ M₂ : Matroid α} (hE : M₁.E = M₂.E)
    (e : M₁.E ≃ β) :
    ((M₂.restrictSubtype M₁.E).mapEquiv e).IsIso M₂ := by
  let N := (M₂.restrictSubtype M₁.E).mapEquiv e
  have h1 : N.IsIso (M₂.restrictSubtype M₁.E) :=
    ⟨(Matroid.Iso.ofEquiv (M := M₂.restrictSubtype M₁.E) (f := e) rfl).symm⟩
  exact h1.trans (restrictSubtype_other_iso hE)

private lemma isIso_loopless {α β : Type*} {M : Matroid α} {N : Matroid β} [N.Finite]
    (h : M.IsIso N) [N.Loopless] : M.Loopless :=
  ((h.colorable_iff N.E.ncard).mpr (Matroid.Loopless.colorable_ncard N)).loopless

end FinitePairTransport

/-! ### 1. Graphic--Partition Intersection Bound and Tightness at Common Chromatic Number Two -/

section GraphicPartitionTightness

/-- For a finite loopless graphic matroid `M₁` and a loopless partition matroid `M₂` on the same
ground set, `χ_ℓ(M₁, M₂) ≤ max (2 * χ(M₁) - 1) χ(M₂) ≤ 2 * χ(M₁, M₂) - 1` (in both `ℕ` and `ℕ∞`),
and all four extended invariants are finite. -/
theorem graphic_partition_commonListChromaticNumber_bounds {α : Type*} {M₁ M₂ : Matroid α}
    [M₁.Finite] (hG₁ : M₁.IsGraphic) (hP₂ : M₂.IsPartitionMatroid) (hE : M₁.E = M₂.E)
    [M₁.Loopless] [M₂.Loopless] :
    (M₁.commonListChromaticNumber M₂).toNat ≤
        max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat ∧
      max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat ≤
        2 * (M₁.commonChromaticNumber M₂).toNat - 1 ∧
      M₁.commonListChromaticNumber M₂ ≤
        ((max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat : ℕ) : ℕ∞) ∧
      ((max (2 * M₁.chromaticNumber.toNat - 1) M₂.chromaticNumber.toNat : ℕ) : ℕ∞) ≤
        ((2 * (M₁.commonChromaticNumber M₂).toNat - 1 : ℕ) : ℕ∞) := by
  obtain ⟨h1, h2⟩ := hG₁.commonListChromaticNumber_toNat_le_chain hP₂ hE
  have h3 := hG₁.commonListChromaticNumber_le_of_isPartitionMatroid hP₂ hE
  exact ⟨h1, h2, h3, Nat.cast_le.mpr h2⟩

/-- Tightness of the graphic--partition bound at `χ(M₁, M₂) = 2`: the pair
`(counterexampleGraphic, counterexamplePartition)` achieves `χ_ℓ(M₁, M₂) = 3 = max (2 χ(M₁) - 1)
χ(M₂) = 2 χ(M₁, M₂) - 1`. -/
theorem graphic_partition_bound_tight_at_two :
    counterexampleGraphic.IsGraphic ∧ counterexamplePartition.IsPartitionMatroid ∧
      counterexampleGraphic.E = counterexamplePartition.E ∧
      counterexampleGraphic.commonChromaticNumber counterexamplePartition = 2 ∧
      counterexampleGraphic.commonListChromaticNumber counterexamplePartition = 3 ∧
      max (2 * counterexampleGraphic.chromaticNumber.toNat - 1)
          counterexamplePartition.chromaticNumber.toNat = 3 ∧
      2 * (counterexampleGraphic.commonChromaticNumber counterexamplePartition).toNat - 1 = 3 := by
  refine ⟨counterexampleGraphic_isGraphic, counterexamplePartition_isPartitionMatroid,
    counterexamplePartition_ground.symm, counterexample_commonChromaticNumber_eq_two,
    counterexample_commonListChromaticNumber_eq_three, ?_, ?_⟩
  · rw [counterexampleGraphic_chromaticNumber_eq_two,
      counterexamplePartition_chromaticNumber_eq_two]
    decide
  · rw [counterexample_commonChromaticNumber_eq_two]
    decide

end GraphicPartitionTightness

/-! ### 2. Additive Gap Question -/

section AdditiveGapQuestion

/-- Open property asserting that for every finite pair of loopless matroids `(M₁, M₂)` on a
common ground set, `χ_ℓ(M₁, M₂) ≤ χ(M₁, M₂) + C`. -/
def AdditiveCommonListGapAt (C : ℕ) : Prop :=
  ∀ {α : Type} {M₁ M₂ : Matroid α}, [M₁.Finite] → [M₁.Loopless] → [M₂.Loopless] →
    M₁.E = M₂.E → M₁.commonListChromaticNumber M₂ ≤ M₁.commonChromaticNumber M₂ + C

lemma additiveCommonListGapAt_def (C : ℕ) :
    AdditiveCommonListGapAt C ↔
      ∀ {α : Type} {M₁ M₂ : Matroid α}, [M₁.Finite] → [M₁.Loopless] → [M₂.Loopless] →
        M₁.E = M₂.E → M₁.commonListChromaticNumber M₂ ≤ M₁.commonChromaticNumber M₂ + C :=
  Iff.rfl

/-- Open additive-gap question: does there exist an absolute additive constant `C : ℕ`
bounding `χ_ℓ(M₁, M₂) - χ(M₁, M₂)` over all finite loopless pairs `(M₁, M₂)`? -/
def AdditiveCommonListGapQuestion : Prop := ∃ C : ℕ, AdditiveCommonListGapAt C

lemma additiveCommonListGapQuestion_def :
    AdditiveCommonListGapQuestion ↔ ∃ C : ℕ, AdditiveCommonListGapAt C := Iff.rfl

/-- Sharp additive-gap question: does `χ_ℓ(M₁, M₂) ≤ χ(M₁, M₂) + 1` always hold
for finite loopless pairs `(M₁, M₂)` on a common ground set? -/
def PlusOneCommonListGapQuestion : Prop := AdditiveCommonListGapAt 1

lemma plusOneCommonListGapQuestion_def :
    PlusOneCommonListGapQuestion ↔ AdditiveCommonListGapAt 1 := Iff.rfl

/-- An affirmative answer to the `+ 1` gap question implies an affirmative answer to the bounded
additive gap question. -/
theorem plusOneCommonListGapQuestion_imp :
    PlusOneCommonListGapQuestion → AdditiveCommonListGapQuestion :=
  fun h ↦ ⟨1, h⟩

/-- Any universal additive constant `C` in `AdditiveCommonListGapAt C` must satisfy `1 ≤ C`,
witnessed by `(counterexampleGraphic, counterexamplePartition)`. -/
theorem one_le_of_additiveCommonListGapAt {C : ℕ} (h : AdditiveCommonListGapAt C) : 1 ≤ C := by
  have hfin : counterexampleGraphic.Finite := counterexampleGraphic_finite
  have hL₁ : counterexampleGraphic.Loopless :=
    counterexample_commonColorable_two.loopless_left
  have hL₂ : counterexamplePartition.Loopless :=
    counterexample_commonColorable_two.loopless_right
  have hbound := h counterexamplePartition_ground.symm
  rw [counterexample_commonListChromaticNumber_eq_three,
    counterexample_commonChromaticNumber_eq_two] at hbound
  norm_cast at hbound
  omega

/-- No additive gap of `0` holds in general (`¬ AdditiveCommonListGapAt 0`). -/
theorem additiveCommonListGapAt_zero_false : ¬ AdditiveCommonListGapAt 0 := fun h ↦ by
  have := one_le_of_additiveCommonListGapAt h
  omega

/-- Universe polymorphism for `AdditiveCommonListGapAt C`: if `AdditiveCommonListGapAt C` holds in
`Type`, then it holds in every universe `Type u`. -/
theorem additiveCommonListGapAt_forall_type {C : ℕ} (h : AdditiveCommonListGapAt C)
    {α : Type*} {M₁ M₂ : Matroid α} [M₁.Finite] [M₁.Loopless] [M₂.Loopless]
    (hE : M₁.E = M₂.E) :
    M₁.commonListChromaticNumber M₂ ≤ M₁.commonChromaticNumber M₂ + C := by
  classical
  let _ : Fintype M₁.E := M₁.ground_finite.fintype
  let e : M₁.E ≃ Fin (Fintype.card M₁.E) := Fintype.equivFin M₁.E
  let N₁ := (M₁.restrictSubtype M₁.E).mapEquiv e
  let N₂ := (M₂.restrictSubtype M₁.E).mapEquiv e
  have hiso₁ : N₁.IsIso M₁ := mapEquiv_iso_self e
  have hiso₂ : N₂.IsIso M₂ := mapEquiv_other_iso_self hE e
  have hN₁fin : N₁.Finite := ⟨by simp [N₁]⟩
  have hM₂fin : M₂.Finite := ⟨hE ▸ M₁.ground_finite⟩
  have hN₁ll : N₁.Loopless := isIso_loopless hiso₁
  have hN₂ll : N₂.Loopless := isIso_loopless hiso₂
  obtain ⟨hNE, hchi, hlist⟩ := mapEquiv_pair_invariants hE e
  have hbound := h hNE
  rwa [hchi, hlist] at hbound

/-- Every finite loopless graphic--partition pair `(M₁, M₂)` with `χ(M₁, M₂) = 2` satisfies the
`+ 1` additive list-coloring bound `χ_ℓ(M₁, M₂) ≤ χ(M₁, M₂) + 1`. -/
theorem graphic_partition_additiveGap_at_two {α : Type*} {M₁ M₂ : Matroid α} [M₁.Finite]
    (hG₁ : M₁.IsGraphic) (hP₂ : M₂.IsPartitionMatroid) (hE : M₁.E = M₂.E)
    [M₁.Loopless] [M₂.Loopless] (hchi : M₁.commonChromaticNumber M₂ = 2) :
    M₁.commonListChromaticNumber M₂ ≤ M₁.commonChromaticNumber M₂ + 1 := by
  obtain ⟨_, _, h3, h4⟩ := graphic_partition_commonListChromaticNumber_bounds hG₁ hP₂ hE
  have h2eq : (M₁.commonChromaticNumber M₂).toNat = 2 := by rw [hchi]; rfl
  rw [h2eq] at h4
  have hle3 : M₁.commonListChromaticNumber M₂ ≤ (2 : ℕ∞) + 1 := h3.trans h4
  simpa [hchi] using hle3

end AdditiveGapQuestion

/-! ### 3. Strongly Base-Orderable List-Coloring Question -/

section SBOQuestion

/-- Strongly base-orderable list-coloring equality question: does `χ_ℓ(M₁, M₂) = χ(M₁, M₂)` hold
for every pair of finite strongly base-orderable matroids on the same ground set? -/
def StronglyBaseOrderableListColoringQuestion : Prop :=
  ∀ {α : Type} {M₁ M₂ : Matroid α}, [M₁.Finite] →
    M₁.IsStronglyBaseOrderable → M₂.IsStronglyBaseOrderable → M₁.E = M₂.E →
      M₁.commonListChromaticNumber M₂ = M₁.commonChromaticNumber M₂

lemma stronglyBaseOrderableListColoringQuestion_def :
    StronglyBaseOrderableListColoringQuestion ↔
      ∀ {α : Type} {M₁ M₂ : Matroid α}, [M₁.Finite] →
        M₁.IsStronglyBaseOrderable → M₂.IsStronglyBaseOrderable → M₁.E = M₂.E →
          M₁.commonListChromaticNumber M₂ = M₁.commonChromaticNumber M₂ :=
  Iff.rfl

/-- Universe polymorphism for `StronglyBaseOrderableListColoringQuestion`: if the equality holds
over `Type`, then it holds in every universe `Type u`. -/
theorem stronglyBaseOrderableListColoringQuestion_forall_type
    (h : StronglyBaseOrderableListColoringQuestion) {α : Type*} {M₁ M₂ : Matroid α} [M₁.Finite]
    (hSBO₁ : M₁.IsStronglyBaseOrderable) (hSBO₂ : M₂.IsStronglyBaseOrderable)
    (hE : M₁.E = M₂.E) :
    M₁.commonListChromaticNumber M₂ = M₁.commonChromaticNumber M₂ := by
  classical
  let _ : Fintype M₁.E := M₁.ground_finite.fintype
  let e : M₁.E ≃ Fin (Fintype.card M₁.E) := Fintype.equivFin M₁.E
  let N₁ := (M₁.restrictSubtype M₁.E).mapEquiv e
  let N₂ := (M₂.restrictSubtype M₁.E).mapEquiv e
  have hiso₁ : N₁.IsIso M₁ := mapEquiv_iso_self e
  have hiso₂ : N₂.IsIso M₂ := mapEquiv_other_iso_self hE e
  have hN₁fin : N₁.Finite := ⟨by simp [N₁]⟩
  have hNSBO₁ : N₁.IsStronglyBaseOrderable := hiso₁.isStronglyBaseOrderable_iff.mpr hSBO₁
  have hNSBO₂ : N₂.IsStronglyBaseOrderable := hiso₂.isStronglyBaseOrderable_iff.mpr hSBO₂
  obtain ⟨hNE, hchi, hlist⟩ := mapEquiv_pair_invariants hE e
  have heq := h hNSBO₁ hNSBO₂ hNE
  rwa [hchi, hlist] at heq

private lemma commonListChromaticNumber_eq_of_commonChromaticNumber_eq_zero {α : Type*}
    {M₁ M₂ : Matroid α} (hE : M₁.E = M₂.E) (hχ : M₁.commonChromaticNumber M₂ = 0) :
    M₁.commonListChromaticNumber M₂ = 0 := by
  have hcc0 : M₁.CommonColorable M₂ 0 :=
    (M₁.commonChromaticNumber_le_iff_commonColorable M₂ (k := 0)).mp hχ.le
  have hEempty : M₁.E = ∅ := (Matroid.colorable_zero_iff M₁).mp hcc0.colorable_left
  have hch0 : M₁.IsCommonChoosable M₂ 0 :=
    ⟨hE, fun _ _ ↦ ⟨hE, fun _ ↦ 0, fun _ he ↦ by simp [hEempty] at he,
      fun _ ↦ by rw [hEempty]; simp, fun _ ↦ by rw [← hE, hEempty]; simp⟩⟩
  exact le_antisymm hch0.commonListChromaticNumber_le bot_le

private lemma commonListChromaticNumber_eq_of_commonChromaticNumber_eq_one {α : Type*}
    {M₁ M₂ : Matroid α} (hE : M₁.E = M₂.E) (hχ : M₁.commonChromaticNumber M₂ = 1) :
    M₁.commonListChromaticNumber M₂ = 1 := by
  have hcc1 : M₁.CommonColorable M₂ 1 :=
    (M₁.commonChromaticNumber_le_iff_commonColorable M₂ (k := 1)).mp hχ.le
  have hI₁ : M₁.Indep M₁.E := (Matroid.colorable_one_iff M₁).mp hcc1.colorable_left
  have hI₂ : M₂.Indep M₂.E := (Matroid.colorable_one_iff M₂).mp hcc1.colorable_right
  have hch1 : M₁.IsCommonChoosable M₂ 1 := by
    classical
    refine ⟨hE, fun L hL ↦ ⟨hE, ?_⟩⟩
    have hex (e : α) : ∃ x : ℕ, e ∈ M₁.E → x ∈ L e := by
      by_cases he : e ∈ M₁.E
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hL e he]; exact Nat.one_pos)
        exact ⟨x, fun _ ↦ hx⟩
      · exact ⟨0, fun h ↦ (he h).elim⟩
    exact ⟨fun e ↦ (hex e).choose, fun e he ↦ (hex e).choose_spec he,
      fun _ ↦ hI₁.subset fun _ h ↦ h.1, fun _ ↦ hI₂.subset fun _ h ↦ h.1⟩
  exact le_antisymm hch1.commonListChromaticNumber_le
    (hχ ▸ M₁.commonChromaticNumber_le_commonListChromaticNumber M₂)

/-- Every pair of finite strongly base-orderable matroids on the same ground set with individual
chromatic numbers at most `2` satisfies `χ_ℓ(M₁, M₂) = χ(M₁, M₂)` (all cases: `⊤`, `0`, `1`, `2`).
-/
theorem stronglyBaseOrderableListColoringQuestion_at_le_two {α : Type*} {M₁ M₂ : Matroid α}
    [M₁.Finite] (hSBO₁ : M₁.IsStronglyBaseOrderable) (hSBO₂ : M₂.IsStronglyBaseOrderable)
    (hE : M₁.E = M₂.E) (hχ₁ : M₁.chromaticNumber ≤ 2) (hχ₂ : M₂.chromaticNumber ≤ 2) :
    M₁.commonListChromaticNumber M₂ = M₁.commonChromaticNumber M₂ := by
  have hle2 : M₁.commonChromaticNumber M₂ ≤ 2 :=
    (stronglyBaseOrderable_commonChromaticNumber_le_two_iff hSBO₁ hSBO₂ hE).mpr ⟨hχ₁, hχ₂⟩
  have hne : M₁.commonChromaticNumber M₂ ≠ ⊤ :=
    (lt_of_le_of_lt hle2 (by decide : (2 : ℕ∞) < ⊤)).ne
  have hnat : (M₁.commonChromaticNumber M₂).toNat ≤ 2 := by
    rwa [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne]
  interval_cases hval : (M₁.commonChromaticNumber M₂).toNat
  · have h0 : M₁.commonChromaticNumber M₂ = 0 := by
      rw [← ENat.natCast_toNat hne, hval]; rfl
    rw [h0]; exact commonListChromaticNumber_eq_of_commonChromaticNumber_eq_zero hE h0
  · have h1 : M₁.commonChromaticNumber M₂ = 1 := by
      rw [← ENat.natCast_toNat hne, hval]; rfl
    rw [h1]; exact commonListChromaticNumber_eq_of_commonChromaticNumber_eq_one hE h1
  · have h2 : M₁.commonChromaticNumber M₂ = 2 := by
      rw [← ENat.natCast_toNat hne, hval]; rfl
    rw [h2]; exact stronglyBaseOrderable_commonListChromaticNumber_eq_two hSBO₁ hSBO₂ hE h2

/-- Every pair of finite unit-capacity partition matroids (a subclass of strongly base-orderable
matroids) satisfies `χ_ℓ(M₁, M₂) = χ(M₁, M₂)` unconditionally by Galvin's theorem. -/
theorem stronglyBaseOrderableListColoringQuestion_of_unitPartition {α : Type*}
    {M₁ M₂ : Matroid α} [M₁.Finite] (hU₁ : M₁.IsUnitPartitionMatroid)
    (hU₂ : M₂.IsUnitPartitionMatroid) :
    M₁.commonListChromaticNumber M₂ = M₁.commonChromaticNumber M₂ :=
  hU₁.commonListChromaticNumber_eq_commonChromaticNumber hU₂

end SBOQuestion

end Papers.arxiv_2610_07318

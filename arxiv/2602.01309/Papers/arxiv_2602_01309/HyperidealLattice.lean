module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Spectral hyperspaces of
   Krasner hyperrings", arXiv:2602.01309, https://arxiv.org/abs/2602.01309. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Hyperideal
public import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Hyperideal Sums, Maximal Hyperideals, and Algebraicity of the Hyperideal Lattice

This module formalizes the algebraic and order-theoretic preliminaries of Amartya Goswami,
*Spectral hyperspaces of Krasner hyperrings* (`arXiv:2602.01309v1`,
`sskhr.tex`, lines 61–108):

1. **Hyperideals and finite-subset hypersums** (`sskhr.tex:61-97`, ): over a
   commutative Krasner hyperring (`CommKrasnerHyperring R`), left multiplicative absorption
   characterizes hyperideals (`ofAddSubhypergroup`). For any indexed family `{I_λ}_{λ ∈ Λ}` of
   hyperideals and any finite subset `F : Finset Λ`, `finsetHadd F a` represents the finite-subset
   hypersum `∑_{λ ∈ F} a_λ`. When `Λ` is nonempty, `sumCarrier I` (consisting of all
   `x ∈ ∑_{λ ∈ F} a_λ` over nonempty finite subsets `F ⊆ Λ` and choices `a_λ ∈ I_λ`) forms a
   hyperideal `sumHyperideal I` coinciding with the lattice supremum `⨆ i, I i`.
2. **Proper and maximal hyperideals** (`sskhr.tex:98-105`, ): `IsProper I` (`I ≠ ⊤`),
   the set `ProperHyperideal R` (`ℐ⁺_R`) of proper hyperideals, the paper's characterization
   `isMaximal_iff_eq_or_eq_top` of maximal hyperideals, and `exists_le_isMaximal_of_isProper`
   showing that every proper hyperideal is contained in a maximal hyperideal.
3. **Covers, compact elements, and algebraicity of `ℐ_R`** (`sskhr.tex:106-108`): indexed lattice
   covers (`IsLatticeCover`), the cover characterization of compact elements
   (`isCompactElement_iff_forall_isLatticeCover`), compactness of singly and finitely generated
   hyperideals (`isCompactElement_span_singleton`, `isCompactElement_span_finite`), presentation of
   every hyperideal as a supremum of singly generated compact hyperideals
   (`eq_sSup_span_singleton`), and algebraicity of the complete lattice of hyperideals
   (`isCompactlyGenerated_hyperideal`).

## Main declarations

- `Papers.arxiv_2602_01309.ofAddSubhypergroup`
- `Papers.arxiv_2602_01309.finsetHadd`
- `Papers.arxiv_2602_01309.sumCarrier`
- `Papers.arxiv_2602_01309.sumHyperideal`
- `Papers.arxiv_2602_01309.sumHyperideal_eq_iSup`
- `Papers.arxiv_2602_01309.mem_iSup_iff_exists_finsetHadd`
- `Papers.arxiv_2602_01309.mem_iSup_iff_exists_finset_mem_biSup`
- `Papers.arxiv_2602_01309.IsProper`
- `Papers.arxiv_2602_01309.ProperHyperideal`
- `Papers.arxiv_2602_01309.isMaximal_iff_eq_or_eq_top`
- `Papers.arxiv_2602_01309.exists_le_isMaximal_of_isProper`
- `Papers.arxiv_2602_01309.IsLatticeCover`
- `Papers.arxiv_2602_01309.isCompactElement_iff_forall_isLatticeCover`
- `Papers.arxiv_2602_01309.isCompactElement_span_singleton`
- `Papers.arxiv_2602_01309.isCompactElement_span_finite`
- `Papers.arxiv_2602_01309.eq_sSup_span_singleton`
- `Papers.arxiv_2602_01309.isCompactlyGenerated_hyperideal`

## Source correspondence

- Source file: `sskhr.tex` (`arXiv:2602.01309v1`)
- `sskhr.tex:61-86` (Krasner hyperrings and hyperideals): `ofAddSubhypergroup`
-  (`sskhr.tex:89-92`): `finsetHadd`, `sumCarrier`, `sumHyperideal`,
  `sumHyperideal_eq_iSup`, `mem_iSup_iff_exists_finsetHadd`,
  `mem_iSup_iff_exists_finset_mem_biSup`
- `sskhr.tex:98-99` (Proper and maximal hyperideals): `IsProper`, `ProperHyperideal`,
  `isMaximal_iff_eq_or_eq_top`
-  (`sskhr.tex:100-102`): `exists_le_isMaximal_of_isProper`
- `sskhr.tex:106-108` (Covers, compact elements, and algebraicity of `ℐ_R`): `IsLatticeCover`,
  `isCompactElement_iff_forall_isLatticeCover`, `isCompactElement_span_singleton`,
  `isCompactElement_span_finite`, `eq_sSup_span_singleton`, `isCompactlyGenerated_hyperideal`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01309

open Set

/-! ### Section 1: Hyperideals, Finite-Subset Hypersums, and Sum of Hyperideals -/

section HyperidealSums

/-- Over a commutative Krasner hyperring `R`, any canonical subhypergroup `I : AddSubhypergroup R`
closed under left multiplication `r * a ∈ I` for all `r : R` and `a ∈ I` is a two-sided hyperideal
of `R`. -/
def ofAddSubhypergroup {R : Type*} [CommKrasnerHyperring R] (I : AddSubhypergroup R)
    (hmul : ∀ (r : R) ⦃a : R⦄, a ∈ I → r * a ∈ I) : Hyperideal R where
  toAddSubhypergroup := I
  mul_left_mem' r _ ha := hmul r ha
  mul_right_mem' {a} r ha := mul_comm a r ▸ hmul r ha

@[simp]
theorem mem_ofAddSubhypergroup {R : Type*} [CommKrasnerHyperring R] {I : AddSubhypergroup R}
    {hmul : ∀ (r : R) ⦃a : R⦄, a ∈ I → r * a ∈ I} {x : R} :
    x ∈ ofAddSubhypergroup I hmul ↔ x ∈ I :=
  Iff.rfl

@[simp]
theorem toAddSubhypergroup_ofAddSubhypergroup {R : Type*} [CommKrasnerHyperring R]
    (I : AddSubhypergroup R) (hmul : ∀ (r : R) ⦃a : R⦄, a ∈ I → r * a ∈ I) :
    (ofAddSubhypergroup I hmul).toAddSubhypergroup = I :=
  rfl

local instance instCommutativeHaddSet {R : Type*} [AddCanonicalHypergroup R] :
    Std.Commutative (haddSet (H := R)) :=
  ⟨AddCanonicalHypergroup.haddSet_comm⟩

local instance instAssociativeHaddSet {R : Type*} [AddCanonicalHypergroup R] :
    Std.Associative (haddSet (H := R)) :=
  ⟨AddMartyHypergroup.haddSet_assoc⟩

/-- The finite-subset hypersum `∑_{λ ∈ F} a_λ` of an indexed family `a : Λ → R` over a finite
subset `F : Finset Λ` in an additive canonical hypergroup `R`, defined by folding setwise
hyperaddition `haddSet` over `F` starting from `{0}`. -/
def finsetHadd {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*} (F : Finset Λ) (a : Λ → R) :
    Set R :=
  F.fold haddSet ({0} : Set R) (fun i ↦ {a i})

theorem finsetHadd_def {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*} (F : Finset Λ)
    (a : Λ → R) :
    finsetHadd F a = F.fold haddSet ({0} : Set R) (fun i ↦ {a i}) :=
  rfl

@[simp]
theorem finsetHadd_empty {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*} (a : Λ → R) :
    finsetHadd (∅ : Finset Λ) a = {0} :=
  rfl

@[simp]
theorem finsetHadd_insert {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*} [DecidableEq Λ]
    {i : Λ} {F : Finset Λ} (hi : i ∉ F) (a : Λ → R) :
    finsetHadd (insert i F) a = haddSet {a i} (finsetHadd F a) :=
  Finset.fold_insert hi

@[simp]
theorem finsetHadd_singleton {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*} (i : Λ)
    (a : Λ → R) :
    finsetHadd ({i} : Finset Λ) a = {a i} := by
  classical
  change finsetHadd (insert i ∅) a = {a i}
  rw [finsetHadd_insert (Finset.notMem_empty i), finsetHadd_empty,
    haddSet_singleton_right, Polygroup.haddRight_zero]

theorem finsetHadd_congr {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*} {F : Finset Λ}
    {a b : Λ → R} (h : ∀ i ∈ F, a i = b i) :
    finsetHadd F a = finsetHadd F b :=
  Finset.fold_congr fun i hi ↦ by rw [h i hi]

theorem zero_mem_finsetHadd_of_forall_zero {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*}
    {F : Finset Λ} {a : Λ → R} (h : ∀ i ∈ F, a i = 0) :
    (0 : R) ∈ finsetHadd F a := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [finsetHadd_insert hi, h i (Finset.mem_insert_self i F), haddSet_singleton_left,
      Polygroup.haddLeft_zero]
    exact ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)

theorem finsetHadd_subset_addSubhypergroup {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*}
    (N : AddSubhypergroup R) {F : Finset Λ} {a : Λ → R} (ha : ∀ i ∈ F, a i ∈ N) :
    finsetHadd F a ⊆ (N : Set R) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [finsetHadd_empty, singleton_subset_iff]
    exact N.zero_mem
  | @insert i F hi ih =>
    rw [finsetHadd_insert hi]
    exact N.haddSet_subset (singleton_subset_iff.mpr (ha i (Finset.mem_insert_self i F)))
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))

theorem image_neg_finsetHadd {R : Type*} [AddCanonicalHypergroup R] {Λ : Type*}
    (F : Finset Λ) (a : Λ → R) :
    (- ·) '' finsetHadd F a = finsetHadd F (fun i ↦ -a i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [finsetHadd_insert hi, finsetHadd_insert hi, AddCanonicalHypergroup.image_neg_haddSet,
      image_singleton, ih]

theorem image_mul_left_finsetHadd {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*}
    (r : R) (F : Finset Λ) (a : Λ → R) :
    (r * ·) '' finsetHadd F a = finsetHadd F (fun i ↦ r * a i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [finsetHadd_insert hi, finsetHadd_insert hi,
      NonUnitalKrasnerHyperring.image_mul_left_haddSet, image_singleton, ih]

theorem image_mul_right_finsetHadd {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*}
    (F : Finset Λ) (a : Λ → R) (r : R) :
    (· * r) '' finsetHadd F a = finsetHadd F (fun i ↦ a i * r) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [finsetHadd_insert hi, finsetHadd_insert hi,
      NonUnitalKrasnerHyperring.image_mul_right_haddSet, image_singleton, ih]

private lemma haddSet_finsetHadd_mem {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*}
    [DecidableEq Λ] (I : Λ → Hyperideal R) (F₁ F₂ : Finset Λ) {a b : Λ → R}
    (ha : ∀ i, a i ∈ I i) (hb : ∀ i, b i ∈ I i) :
    ∀ ⦃z : R⦄, z ∈ haddSet (finsetHadd F₁ a) (finsetHadd F₂ b) →
      ∃ c : Λ → R, (∀ i, c i ∈ I i) ∧ z ∈ finsetHadd (F₁ ∪ F₂) c := by
  induction F₁ using Finset.induction_on generalizing F₂ with
  | empty =>
    intro z hz
    rw [finsetHadd_empty, haddSet_singleton_left, Polygroup.haddLeft_zero] at hz
    exact ⟨b, hb, by simpa using hz⟩
  | @insert i F₁ hi ih =>
    intro z hz
    rw [finsetHadd_insert hi] at hz
    by_cases hi₂ : i ∈ F₂
    · have hF₂ : F₂ = insert i (F₂.erase i) := (Finset.insert_erase hi₂).symm
      rw [hF₂, finsetHadd_insert (Finset.notMem_erase i F₂),
        AddCanonicalHypergroup.haddSet_haddSet_comm, haddSet_singleton_singleton] at hz
      rcases mem_haddSet_iff.mp hz with ⟨u, hu, w, hw, hzuw⟩
      obtain ⟨c', hc'I, hwc'⟩ := ih (F₂.erase i) hw
      let c : Λ → R := Function.update c' i u
      have hcI : ∀ j, c j ∈ I j := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [c] using (I j).hadd_subset (ha j) (hb j) hu
        · simpa [c, hj] using hc'I j
      have hnotMem : i ∉ F₁ ∪ F₂.erase i :=
        Finset.notMem_union.mpr ⟨hi, Finset.notMem_erase i F₂⟩
      have hunion : insert i F₁ ∪ F₂ = insert i (F₁ ∪ F₂.erase i) := by
        ext j
        by_cases hj : j = i <;> simp [hj, hi₂]
      refine ⟨c, hcI, ?_⟩
      rw [hunion, finsetHadd_insert hnotMem]
      have hcongr : finsetHadd (F₁ ∪ F₂.erase i) c = finsetHadd (F₁ ∪ F₂.erase i) c' :=
        finsetHadd_congr fun j hj ↦
          Function.update_of_ne (fun hji : j = i ↦ hnotMem (hji ▸ hj)) u c'
      rw [hcongr]
      exact mem_haddSet_iff.mpr ⟨u, by simp [c], w, hwc', hzuw⟩
    · rw [AddMartyHypergroup.haddSet_assoc] at hz
      rcases mem_haddSet_iff.mp hz with ⟨u, hu, w, hw, hzuw⟩
      rw [mem_singleton_iff] at hu
      subst hu
      obtain ⟨c', hc'I, hwc'⟩ := ih F₂ hw
      let c : Λ → R := Function.update c' i (a i)
      have hcI : ∀ j, c j ∈ I j := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [c] using ha j
        · simpa [c, hj] using hc'I j
      have hnotMem : i ∉ F₁ ∪ F₂ := Finset.notMem_union.mpr ⟨hi, hi₂⟩
      refine ⟨c, hcI, ?_⟩
      rw [Finset.insert_union, finsetHadd_insert hnotMem]
      have hcongr : finsetHadd (F₁ ∪ F₂) c = finsetHadd (F₁ ∪ F₂) c' :=
        finsetHadd_congr fun j hj ↦
          Function.update_of_ne (fun hji : j = i ↦ hnotMem (hji ▸ hj)) (a i) c'
      rw [hcongr]
      exact mem_haddSet_iff.mpr ⟨a i, by simp [c], w, hwc', hzuw⟩

/-- Underlying set `∑_{λ ∈ Λ} I_λ = {x | x ∈ ∑_{λ ∈ F} a_λ, a_λ ∈ I_λ}` of the sum of an indexed
family `{I_λ}_{λ ∈ Λ}` of hyperideals of `R`, where each sum is taken over a nonempty finite subset
`F` of the index set `Λ`. -/
def sumCarrier {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*}
    (I : Λ → Hyperideal R) : Set R :=
  {x : R | ∃ (F : Finset Λ) (a : Λ → R), F.Nonempty ∧ (∀ i, a i ∈ I i) ∧ x ∈ finsetHadd F a}

theorem sumCarrier_def {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*}
    (I : Λ → Hyperideal R) :
    sumCarrier I =
      {x : R | ∃ (F : Finset Λ) (a : Λ → R),
        F.Nonempty ∧ (∀ i, a i ∈ I i) ∧ x ∈ finsetHadd F a} :=
  rfl

@[simp]
theorem mem_sumCarrier_iff {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*}
    {I : Λ → Hyperideal R} {x : R} :
    x ∈ sumCarrier I ↔
      ∃ (F : Finset Λ) (a : Λ → R), F.Nonempty ∧ (∀ i, a i ∈ I i) ∧ x ∈ finsetHadd F a :=
  Iff.rfl

/-- **Sum of a Nonempty Family of Hyperideals** (, `sskhr.tex:89-92`): if
`{I_λ}_{λ ∈ Λ}` is a nonempty family of hyperideals of a hyperring `R`, then
`∑_{λ ∈ Λ} I_λ = {x | x ∈ ∑_{λ ∈ F} a_λ, a_λ ∈ I_λ}` (where each sum is taken over a nonempty
finite subset `F` of `Λ`) is a hyperideal of `R`. -/
def sumHyperideal {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*} [Nonempty Λ]
    (I : Λ → Hyperideal R) : Hyperideal R where
  carrier := sumCarrier I
  zero_mem' := by
    obtain ⟨i₀⟩ := ‹Nonempty Λ›
    exact ⟨{i₀}, fun _ ↦ 0, Finset.singleton_nonempty i₀, fun i ↦ (I i).zero_mem, by simp⟩
  hadd_subset' := by
    classical
    rintro a b ⟨F₁, f₁, hne₁, hf₁, ha⟩ ⟨F₂, f₂, _, hf₂, hb⟩ z hz
    obtain ⟨c, hcI, hzc⟩ := haddSet_finsetHadd_mem I F₁ F₂ hf₁ hf₂
      (mem_haddSet_iff.mpr ⟨a, ha, b, hb, hz⟩)
    exact ⟨F₁ ∪ F₂, c, hne₁.mono Finset.subset_union_left, hcI, hzc⟩
  neg_mem' := by
    rintro a ⟨F, f, hne, hf, ha⟩
    refine ⟨F, fun i ↦ -f i, hne, fun i ↦ (I i).neg_mem (hf i), ?_⟩
    rw [← image_neg_finsetHadd]
    exact ⟨a, ha, rfl⟩
  mul_left_mem' := by
    rintro r a ⟨F, f, hne, hf, ha⟩
    refine ⟨F, fun i ↦ r * f i, hne, fun i ↦ (I i).mul_left_mem r (hf i), ?_⟩
    rw [← image_mul_left_finsetHadd]
    exact ⟨a, ha, rfl⟩
  mul_right_mem' := by
    rintro a r ⟨F, f, hne, hf, ha⟩
    refine ⟨F, fun i ↦ f i * r, hne, fun i ↦ (I i).mul_right_mem r (hf i), ?_⟩
    rw [← image_mul_right_finsetHadd]
    exact ⟨a, ha, rfl⟩

@[simp]
theorem coe_sumHyperideal {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*} [Nonempty Λ]
    (I : Λ → Hyperideal R) :
    (sumHyperideal I : Set R) = sumCarrier I :=
  rfl

@[simp]
theorem mem_sumHyperideal_iff {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*} [Nonempty Λ]
    {I : Λ → Hyperideal R} {x : R} :
    x ∈ sumHyperideal I ↔
      ∃ (F : Finset Λ) (a : Λ → R), F.Nonempty ∧ (∀ i, a i ∈ I i) ∧ x ∈ finsetHadd F a :=
  Iff.rfl

/-- For any nonempty index type `Λ` and family `I : Λ → Hyperideal R`, the finite-subset hypersum
hyperideal `sumHyperideal I` equals the complete-lattice supremum `⨆ i, I i`. -/
theorem sumHyperideal_eq_iSup {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*} [Nonempty Λ]
    (I : Λ → Hyperideal R) :
    sumHyperideal I = ⨆ i, I i := by
  classical
  refine le_antisymm ?_ (iSup_le fun i x hx ↦ ?_)
  · rintro x ⟨F, a, _, ha, hxF⟩
    exact finsetHadd_subset_addSubhypergroup (⨆ j, I j).toAddSubhypergroup
      (fun j _ ↦ le_iSup I j (ha j)) hxF
  · refine ⟨{i}, Function.update (fun _ ↦ 0) i x, Finset.singleton_nonempty i, fun j ↦ ?_, by simp⟩
    by_cases hj : j = i
    · subst hj; simpa using hx
    · simp [hj]

/-- Membership in the lattice supremum `⨆ i, I i` of any indexed family of hyperideals is
characterized by finite-subset hypersums `finsetHadd F a` with `a i ∈ I i` for all `i ∈ F`. -/
theorem mem_iSup_iff_exists_finsetHadd {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*}
    {I : Λ → Hyperideal R} {x : R} :
    x ∈ ⨆ i, I i ↔
      ∃ (F : Finset Λ) (a : Λ → R), (∀ i ∈ F, a i ∈ I i) ∧ x ∈ finsetHadd F a := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨F, a, ha, hx⟩ ↦ ?_⟩
  · by_cases hΛ : Nonempty Λ
    · rw [← sumHyperideal_eq_iSup] at hx
      rcases hx with ⟨F, a, _, ha, hxF⟩
      exact ⟨F, a, fun i _ ↦ ha i, hxF⟩
    · have hEmpty : IsEmpty Λ := not_nonempty_iff.mp hΛ
      rw [iSup_of_empty, Hyperideal.mem_bot] at hx
      exact ⟨∅, fun i ↦ hEmpty.elim i, fun i hi ↦ (Finset.notMem_empty i hi).elim, by simp [hx]⟩
  · exact finsetHadd_subset_addSubhypergroup (⨆ j, I j).toAddSubhypergroup
      (fun j hj ↦ le_iSup I j (ha j hj)) hx

/-- Every element of `⨆ i, I i` already belongs to the finite partial supremum `⨆ i ∈ F, I i` over
some finite subset `F : Finset Λ`. -/
theorem mem_iSup_iff_exists_finset_mem_biSup {R : Type*} [NonUnitalKrasnerHyperring R] {Λ : Type*}
    {I : Λ → Hyperideal R} {x : R} :
    x ∈ ⨆ i, I i ↔ ∃ F : Finset Λ, x ∈ ⨆ i ∈ F, I i := by
  rw [mem_iSup_iff_exists_finsetHadd]
  refine ⟨fun ⟨F, a, ha, hx⟩ ↦ ⟨F, ?_⟩, fun ⟨F, hx⟩ ↦ ?_⟩
  · exact finsetHadd_subset_addSubhypergroup (⨆ i ∈ F, I i).toAddSubhypergroup
      (fun i hi ↦ le_biSup I hi (ha i hi)) hx
  · exact (iSup₂_le fun i _ ↦ le_iSup I i) hx |> mem_iSup_iff_exists_finsetHadd.mp

end HyperidealSums

/-! ### Section 2: Proper Hyperideals `ℐ⁺_R` and Maximal Hyperideals -/

section ProperAndMaximal

/-- A hyperideal `I` of a hyperring `R` is proper (`I ≠ R`, i.e., `I ≠ ⊤`; `sskhr.tex:98`). -/
def IsProper {R : Type*} [NonUnitalKrasnerHyperring R] (I : Hyperideal R) : Prop :=
  I ≠ ⊤

theorem isProper_def {R : Type*} [NonUnitalKrasnerHyperring R] (I : Hyperideal R) :
    IsProper I = (I ≠ ⊤) :=
  rfl

@[simp]
theorem isProper_iff {R : Type*} [NonUnitalKrasnerHyperring R] {I : Hyperideal R} :
    IsProper I ↔ I ≠ ⊤ :=
  Iff.rfl

/-- Over a unital Krasner hyperring `R`, a hyperideal `I` is proper if and only if `1 ∉ I`. -/
theorem isProper_iff_one_notMem {R : Type*} [KrasnerHyperring R] {I : Hyperideal R} :
    IsProper I ↔ (1 : R) ∉ I :=
  not_iff_not.mpr Hyperideal.eq_top_iff_one_mem

/-- The set `ℐ⁺_R` of all proper hyperideals of `R` (`sskhr.tex:98`). -/
def ProperHyperideal (R : Type*) [NonUnitalKrasnerHyperring R] : Set (Hyperideal R) :=
  {I : Hyperideal R | IsProper I}

theorem properHyperideal_def (R : Type*) [NonUnitalKrasnerHyperring R] :
    ProperHyperideal R = {I : Hyperideal R | IsProper I} :=
  rfl

@[simp]
theorem mem_properHyperideal_iff {R : Type*} [NonUnitalKrasnerHyperring R] {I : Hyperideal R} :
    I ∈ ProperHyperideal R ↔ I ≠ ⊤ :=
  Iff.rfl

/-- Paper characterization of maximal hyperideals (`sskhr.tex:98`): a hyperideal `M` of `R` is
maximal if and only if `M` is proper and the only hyperideals of `R` containing `M` are `M` itself
and `⊤`. -/
theorem isMaximal_iff_eq_or_eq_top {R : Type*} [NonUnitalKrasnerHyperring R] {M : Hyperideal R} :
    M.IsMaximal ↔ IsProper M ∧ ∀ J : Hyperideal R, M ≤ J → J = M ∨ J = ⊤ := by
  rw [Hyperideal.isMaximal_iff, isProper_iff]
  refine and_congr_right fun _ ↦ ⟨fun h J hMJ ↦ ?_, fun h J hMJ ↦ ?_⟩
  · rcases eq_or_lt_of_le hMJ with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (h J hlt)
  · exact (h J hMJ.le).resolve_left hMJ.ne'

/-- Every maximal hyperideal of `R` belongs to `ProperHyperideal R` (`ℐ⁺_R`). -/
theorem isMaximal_mem_properHyperideal {R : Type*} [NonUnitalKrasnerHyperring R]
    {M : Hyperideal R} (hM : M.IsMaximal) :
    M ∈ ProperHyperideal R :=
  hM.1

/-- **Krull's Maximal Hyperideal Lemma** (, `sskhr.tex:100-102`): every proper
hyperideal `I` of a Krasner hyperring `R` is contained in a maximal hyperideal of `R`. -/
theorem exists_le_isMaximal_of_isProper {R : Type*} [KrasnerHyperring R] {I : Hyperideal R}
    (hI : IsProper I) :
    ∃ M : Hyperideal R, M.IsMaximal ∧ I ≤ M :=
  Hyperideal.exists_le_isMaximal hI

end ProperAndMaximal

/-! ### Section 3: Lattice Covers, Compact Elements, and Algebraicity of `ℐ_R` -/

section AlgebraicHyperidealLattice

universe u

/-- A family `y : Λ → L` in a complete lattice `L` is a cover of `x : L` if `x ≤ ⨆ i, y i`
(`sskhr.tex:106`). -/
def IsLatticeCover {L : Type*} [CompleteLattice L] {Λ : Type*} (x : L) (y : Λ → L) : Prop :=
  x ≤ ⨆ i, y i

theorem isLatticeCover_def {L : Type*} [CompleteLattice L] {Λ : Type*} (x : L) (y : Λ → L) :
    IsLatticeCover x y = (x ≤ ⨆ i, y i) :=
  rfl

@[simp]
theorem isLatticeCover_iff {L : Type*} [CompleteLattice L] {Λ : Type*} {x : L} {y : Λ → L} :
    IsLatticeCover x y ↔ x ≤ ⨆ i, y i :=
  Iff.rfl

/-- An element `x` of a complete lattice `L` is compact (`IsCompactElement x`) if and only if every
indexed cover `y : Λ → L` of `x` admits a finite subcover `F : Finset Λ` such that
`x ≤ ⨆ i ∈ F, y i` (`sskhr.tex:106`). -/
theorem isCompactElement_iff_forall_isLatticeCover {L : Type u} [CompleteLattice L] {x : L} :
    IsCompactElement x ↔
      ∀ {Λ : Type u} (y : Λ → L), IsLatticeCover x y → ∃ F : Finset Λ, x ≤ ⨆ i ∈ F, y i := by
  rw [isCompactElement_iff_exists_le_iSup_of_le_iSup]
  refine ⟨fun hx Λ y hcov ↦ ?_, fun hx Λ y hcov ↦ ?_⟩
  · obtain ⟨F, hF⟩ := hx Λ y hcov
    exact ⟨F, by simpa only [Finset.sup_eq_iSup] using hF⟩
  · obtain ⟨F, hF⟩ := hx y hcov
    exact ⟨F, by simpa only [Finset.sup_eq_iSup] using hF⟩

/-- Every principal hyperideal `Hyperideal.span {a}` generated by a single element `a : R` is a
compact element of the complete lattice `Hyperideal R` (`sskhr.tex:107`). -/
theorem isCompactElement_span_singleton {R : Type*} [NonUnitalKrasnerHyperring R] (a : R) :
    IsCompactElement (Hyperideal.span ({a} : Set R)) := by
  rw [isCompactElement_iff_forall_isLatticeCover]
  intro Λ y hcov
  have ha : a ∈ ⨆ i, y i := (Hyperideal.span_le.mp hcov) (mem_singleton a)
  obtain ⟨F, haF⟩ := mem_iSup_iff_exists_finset_mem_biSup.mp ha
  exact ⟨F, Hyperideal.span_le.mpr (singleton_subset_iff.mpr haF)⟩

/-- Every finitely generated hyperideal `Hyperideal.span S` (for a finite subset `S ⊆ R`) is a
compact element of the complete lattice `Hyperideal R` (`sskhr.tex:107`). -/
theorem isCompactElement_span_finite {R : Type*} [NonUnitalKrasnerHyperring R] {S : Set R}
    (hS : S.Finite) :
    IsCompactElement (Hyperideal.span S) := by
  have hEq : Hyperideal.span S = ⨆ a ∈ S, Hyperideal.span ({a} : Set R) := by
    refine le_antisymm (Hyperideal.span_le.mpr fun a ha ↦ ?_)
      (iSup₂_le fun a ha ↦ Hyperideal.span_le.mpr (singleton_subset_iff.mpr
        (Hyperideal.subset_span ha)))
    exact (le_biSup (fun x ↦ Hyperideal.span ({x} : Set R)) ha)
      (Hyperideal.subset_span (mem_singleton a))
  rw [hEq]
  exact IsCompactElement.biSup hS fun a _ ↦ isCompactElement_span_singleton a

/-- Every hyperideal `I : Hyperideal R` is the supremum of the singly generated (and hence compact)
hyperideals `Hyperideal.span {a}` for `a ∈ I` (`sskhr.tex:107`). -/
theorem eq_sSup_span_singleton {R : Type*} [NonUnitalKrasnerHyperring R] (I : Hyperideal R) :
    I = sSup ((fun a : R ↦ Hyperideal.span ({a} : Set R)) '' (I : Set R)) := by
  refine le_antisymm (fun a ha ↦ ?_) (sSup_le ?_)
  · have hle : Hyperideal.span ({a} : Set R) ≤
        sSup ((fun x : R ↦ Hyperideal.span ({x} : Set R)) '' (I : Set R)) :=
      le_sSup (mem_image_of_mem _ ha)
    exact hle (Hyperideal.subset_span (mem_singleton a))
  · rintro _ ⟨a, ha, rfl⟩
    exact Hyperideal.span_le.mpr (singleton_subset_iff.mpr ha)

/-- The complete lattice `Hyperideal R` (`ℐ_R`) is algebraic
(`IsCompactlyGenerated (Hyperideal R)`), since every hyperideal is a supremum of finitely generated
compact hyperideals (`sskhr.tex:107`). -/
theorem isCompactlyGenerated_hyperideal (R : Type*) [NonUnitalKrasnerHyperring R] :
    IsCompactlyGenerated (Hyperideal R) := by
  refine ⟨fun I ↦ ⟨(fun a : R ↦ Hyperideal.span ({a} : Set R)) '' (I : Set R), ?_,
    isLUB_iff_sSup_eq.mpr (eq_sSup_span_singleton I).symm⟩⟩
  rintro _ ⟨a, _, rfl⟩
  exact isCompactElement_span_singleton a

/-- Scoped `IsCompactlyGenerated (Hyperideal R)` instance for the complete lattice `ℐ_R`. -/
scoped instance instIsCompactlyGeneratedHyperideal {R : Type*} [NonUnitalKrasnerHyperring R] :
    IsCompactlyGenerated (Hyperideal R) :=
  isCompactlyGenerated_hyperideal R

end AlgebraicHyperidealLattice

end Papers.arxiv_2602_01309
end

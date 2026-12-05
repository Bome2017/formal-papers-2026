module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.NumericalSemigroups
public import Papers.arxiv_2601_10227.Defs
import Mathlib.Tactic.Linarith

/-!
# Symmetric and Pseudo-Symmetric Semigroups and Partition–Numerical Set Bridge

This module formalizes symmetric and pseudo-symmetric numerical semigroups and their genus
characterizations (Definition 11 and Lemma 5), together with the bidirectional bridge
`partitionNumericalSet` / `numericalSemigroupPartition` between integer partitions into distinct
parts and numerical sets from Sections 2.2 and 3 of Lorenzo Campioni, *Unrefinable Partitions into
Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.isSymmetricNumerical_iff_odd_and_gaps`,
  `Papers.arxiv_2601_10227.IsPseudoSymmetricNumerical`,
  `Papers.arxiv_2601_10227.isSymmetricNumerical_iff_genus_eq`,
  `Papers.arxiv_2601_10227.isPseudoSymmetricNumerical_iff_genus_eq`: symmetric and
  pseudo-symmetric numerical semigroups and their genus-Frobenius formulas.
- `Papers.arxiv_2601_10227.partitionNumericalSet`,
  `Papers.arxiv_2601_10227.isNumericalSet_partitionNumericalSet`,
  `Papers.arxiv_2601_10227.numericalSemigroupPartition`: correspondence between distinct
  partitions and numerical sets, preserving gaps, genus, Frobenius number, and multiplicity.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:524-540` (, Definition 11, and Lemma 5):
  `isSymmetricNumerical_iff_odd_and_gaps`, `IsPseudoSymmetricNumerical`,
  `isSymmetricNumerical_iff_genus_eq`, `isPseudoSymmetricNumerical_iff_genus_eq`.
- `main.tex:545-554, 570`: `partitionNumericalSet`, `numericalSemigroupPartition`, and dictionary
  identities.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_10227

section SymmetricAndPseudoSymmetricSemigroups

/-- Equivalence between the odd-Frobenius gap-reflection condition (`F(S)` is odd and
`x ∈ Sᶜ → F(S) - x ∈ S`) and `AddSubmonoid.IsSymmetricNumerical`. -/
theorem isSymmetricNumerical_iff_odd_and_gaps {S : AddSubmonoid ℕ} :
    S.IsSymmetricNumerical ↔
      S.IsNumericalSemigroup ∧ Odd S.numericalFrobenius ∧
        ∀ x ∈ S.numericalGaps, (S.numericalFrobenius - (x : ℤ)).toNat ∈ S := by
  by_cases hS : S.IsNumericalSemigroup
  · by_cases htop : S = ⊤
    · subst htop
      refine ⟨fun _ ↦ ⟨AddSubmonoid.isNumericalSemigroup_top, ?_, by simp⟩,
        fun _ ↦ AddSubmonoid.isSymmetricNumerical_top⟩
      rw [AddSubmonoid.numericalFrobenius_top]
      exact ⟨-1, by omega⟩
    · have hc_pos : 0 < S.numericalConductor := AddSubmonoid.numericalConductor_pos hS htop
      have hF_add : S.numericalFrobenius + 1 = S.numericalConductor :=
        AddSubmonoid.numericalFrobenius_add_one S
      constructor
      · intro hsym
        have hc_eq : S.numericalConductor = 2 * S.numericalGenus :=
          (AddSubmonoid.isSymmetricNumerical_iff S).mp hsym |>.2
        have hodd : Odd S.numericalFrobenius :=
          ⟨(S.numericalGenus : ℤ) - 1, by omega⟩
        refine ⟨hS, hodd, fun x hx ↦ ?_⟩
        have hx_lt : x < S.numericalConductor :=
          AddSubmonoid.numericalGaps_subset_Iio_numericalConductor hS hx
        have hiff := (AddSubmonoid.isSymmetricNumerical_iff_forall_mem_iff_notMem hS).mp hsym
        have hsub_lt : S.numericalConductor - 1 - x < S.numericalConductor := by omega
        have hrev : S.numericalConductor - 1 - (S.numericalConductor - 1 - x) = x := by omega
        have hmem : S.numericalConductor - 1 - x ∈ S := by
          rw [hiff _ hsub_lt, hrev]
          exact (AddSubmonoid.mem_numericalGaps S).mp hx
        have htoNat : (S.numericalFrobenius - (x : ℤ)).toNat = S.numericalConductor - 1 - x := by
          omega
        rwa [htoNat]
      · rintro ⟨_, _, hgaps⟩
        rw [AddSubmonoid.isSymmetricNumerical_iff_forall_mem_iff_notMem hS]
        intro n hn
        constructor
        · intro hnS hsubS
          have hsum : n + (S.numericalConductor - 1 - n) = S.numericalConductor - 1 := by omega
          exact AddSubmonoid.numericalConductor_sub_one_notMem hS htop
            (hsum ▸ S.add_mem hnS hsubS)
        · intro hsubNot
          by_contra hnNot
          have hmem := hgaps n ((AddSubmonoid.mem_numericalGaps S).mpr hnNot)
          have htoNat : (S.numericalFrobenius - (n : ℤ)).toNat = S.numericalConductor - 1 - n := by
            omega
          rw [htoNat] at hmem
          exact hsubNot hmem
  · refine ⟨fun hsym ↦ (hS ((AddSubmonoid.isSymmetricNumerical_iff S).mp hsym).1).elim,
      fun ⟨h, _, _⟩ ↦ (hS h).elim⟩

/-- A numerical semigroup `S` is *pseudo-symmetric* if `F(S)` is even and every gap `x ∈ Sᶜ`
satisfies `2 * x = F(S)` or `F(S) - x ∈ S`. -/
def IsPseudoSymmetricNumerical (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ Even S.numericalFrobenius ∧
    ∀ x ∈ S.numericalGaps,
      2 * (x : ℤ) = S.numericalFrobenius ∨ (S.numericalFrobenius - (x : ℤ)).toNat ∈ S

@[simp]
theorem isPseudoSymmetricNumerical_iff {S : AddSubmonoid ℕ} :
    IsPseudoSymmetricNumerical S ↔
      S.IsNumericalSemigroup ∧ Even S.numericalFrobenius ∧
        ∀ x ∈ S.numericalGaps,
          2 * (x : ℤ) = S.numericalFrobenius ∨ (S.numericalFrobenius - (x : ℤ)).toNat ∈ S := by
  rfl

/-- Conductor characterization of pseudo-symmetric numerical semigroups: `S` is pseudo-symmetric if
and only if `S` is a numerical semigroup with `c(S) + 1 = 2 * G(S)`. -/
theorem isPseudoSymmetricNumerical_iff_conductor {S : AddSubmonoid ℕ} :
    IsPseudoSymmetricNumerical S ↔
      S.IsNumericalSemigroup ∧ S.numericalConductor + 1 = 2 * S.numericalGenus := by
  by_cases hS : S.IsNumericalSemigroup
  · by_cases htop : S = ⊤
    · subst htop
      rw [isPseudoSymmetricNumerical_iff]
      simp only [AddSubmonoid.isNumericalSemigroup_top, AddSubmonoid.numericalFrobenius_top,
        AddSubmonoid.numericalConductor_top, AddSubmonoid.numericalGenus_top, true_and]
      refine ⟨fun ⟨⟨k, hk⟩, _⟩ ↦ by omega, fun h ↦ by omega⟩
    · have hc_pos : 0 < S.numericalConductor := AddSubmonoid.numericalConductor_pos hS htop
      have hF_add : S.numericalFrobenius + 1 = S.numericalConductor :=
        AddSubmonoid.numericalFrobenius_add_one S
      let f : ℕ → ℕ := fun a ↦ S.numericalConductor - 1 - a
      let A : Set ℕ := (S : Set ℕ) ∩ Set.Iio S.numericalConductor
      have hmaps : Set.MapsTo f A S.numericalGaps :=
        AddSubmonoid.mapsTo_sub_numericalConductor_sub_one hS htop
      have hinj : Set.InjOn f A :=
        AddSubmonoid.injOn_sub_numericalConductor_sub_one hS htop
      have hfinG : S.numericalGaps.Finite := hS.finite_numericalGaps
      have hcard_img : (f '' A).ncard = A.ncard := hinj.ncard_image
      let D : Set ℕ := S.numericalGaps \ (f '' A)
      have hG_split : S.numericalGenus = D.ncard + A.ncard := by
        have hunion := Set.ncard_sdiff_add_ncard_of_subset hmaps.image_subset hfinG
        rw [hcard_img, ← AddSubmonoid.numericalGenus_def] at hunion
        exact hunion.symm
      have hpart : S.numericalConductor = S.numericalGenus + A.ncard :=
        AddSubmonoid.numericalConductor_eq_numericalGenus_add_ncard hS
      have hF_notMem : S.numericalConductor - 1 ∉ S :=
        AddSubmonoid.numericalConductor_sub_one_notMem hS htop
      have hmem_D_iff : ∀ x : ℕ,
          x ∈ D ↔ x ≤ S.numericalConductor - 1 ∧ x ∉ S ∧ S.numericalConductor - 1 - x ∉ S := by
        intro x
        simp only [D, Set.mem_sdiff, AddSubmonoid.mem_numericalGaps, Set.mem_image, A,
          Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Iio, f]
        constructor
        · rintro ⟨hxNot, hno⟩
          have hx_lt : x < S.numericalConductor :=
            AddSubmonoid.numericalGaps_subset_Iio_numericalConductor hS
              ((AddSubmonoid.mem_numericalGaps S).mpr hxNot)
          refine ⟨by omega, hxNot,
            fun hsubS ↦ hno ⟨S.numericalConductor - 1 - x, ⟨hsubS, by omega⟩, by omega⟩⟩
        · rintro ⟨hx_le, hxNot, hsubNot⟩
          refine ⟨hxNot, ?_⟩
          rintro ⟨a, ⟨haS, haLt⟩, rfl⟩
          have hrev : S.numericalConductor - 1 - (S.numericalConductor - 1 - a) = a := by omega
          rw [hrev] at hsubNot
          exact hsubNot haS
      rw [isPseudoSymmetricNumerical_iff]
      constructor
      · rintro ⟨_, ⟨m, hm⟩, hgaps⟩
        have hm_nonneg : 0 ≤ m := by omega
        lift m to ℕ using hm_nonneg
        have hF_even : S.numericalConductor - 1 = 2 * m := by omega
        have hk_not : m ∉ S := by
          intro hkS
          exact hF_notMem (hF_even ▸ (show m + m = 2 * m by omega) ▸ S.add_mem hkS hkS)
        have hD_eq : D = {m} := by
          ext x
          rw [hmem_D_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx_le, hxNot, hsubNot⟩
            rcases hgaps x ((AddSubmonoid.mem_numericalGaps S).mpr hxNot) with hdouble | hsubS
            · omega
            · have htoNat : (S.numericalFrobenius - (x : ℤ)).toNat =
                  S.numericalConductor - 1 - x := by omega
              rw [htoNat] at hsubS
              exact (hsubNot hsubS).elim
          · intro hxEq
            rw [hxEq]
            exact ⟨by omega, hk_not,
              by simpa [hF_even, show 2 * m - m = m by omega] using hk_not⟩
        have hD_card : D.ncard = 1 := by rw [hD_eq, Set.ncard_singleton]
        rw [hD_card] at hG_split
        exact ⟨hS, by omega⟩
      · rintro ⟨_, hc_eq⟩
        have hD_card : D.ncard = 1 := by omega
        obtain ⟨k, hD_eq⟩ := Set.ncard_eq_one.mp hD_card
        have hk_in : k ∈ D := hD_eq ▸ Set.mem_singleton k
        rcases (hmem_D_iff k).mp hk_in with ⟨hk_le, hk_not, hFk_not⟩
        have hFk_in : S.numericalConductor - 1 - k ∈ D :=
          (hmem_D_iff (S.numericalConductor - 1 - k)).mpr
            ⟨by omega, hFk_not,
              by simpa [show S.numericalConductor - 1 - (S.numericalConductor - 1 - k) = k
                by omega] using hk_not⟩
        have hFk_eq : S.numericalConductor - 1 - k = k :=
          Set.mem_singleton_iff.mp (hD_eq ▸ hFk_in)
        have hF_even : Even S.numericalFrobenius := ⟨(k : ℤ), by omega⟩
        refine ⟨hS, hF_even, fun x hx ↦ ?_⟩
        have hx_lt : x < S.numericalConductor :=
          AddSubmonoid.numericalGaps_subset_Iio_numericalConductor hS hx
        by_cases hsubS : S.numericalConductor - 1 - x ∈ S
        · right
          have htoNat : (S.numericalFrobenius - (x : ℤ)).toNat =
              S.numericalConductor - 1 - x := by omega
          rwa [htoNat]
        · left
          have hx_in_D : x ∈ D :=
            (hmem_D_iff x).mpr ⟨by omega, (AddSubmonoid.mem_numericalGaps S).mp hx, hsubS⟩
          have hx_eq : x = k := Set.mem_singleton_iff.mp (hD_eq ▸ hx_in_D)
          omega
  · refine ⟨fun h ↦ (hS h.1).elim, fun h ↦ (hS h.1).elim⟩

/-- A numerical semigroup `S` is symmetric if and only if `G(S) = (F(S) + 1) / 2`. -/
theorem isSymmetricNumerical_iff_genus_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.IsSymmetricNumerical ↔
      (S.numericalGenus : ℚ) = ((S.numericalFrobenius : ℚ) + 1) / 2 := by
  rw [AddSubmonoid.isSymmetricNumerical_iff, and_iff_right hS]
  have hF : (S.numericalFrobenius : ℚ) + 1 = (S.numericalConductor : ℚ) := by
    exact_mod_cast AddSubmonoid.numericalFrobenius_add_one S
  rw [hF]
  constructor
  · intro hc
    have hc' : (S.numericalConductor : ℚ) = 2 * (S.numericalGenus : ℚ) := by exact_mod_cast hc
    linarith
  · intro hq
    have hc' : (S.numericalConductor : ℚ) = ((2 * S.numericalGenus : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hc'

/-- A numerical semigroup `S` is pseudo-symmetric if and only if `G(S) = (F(S) + 2) / 2`. -/
theorem isPseudoSymmetricNumerical_iff_genus_eq {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    IsPseudoSymmetricNumerical S ↔
      (S.numericalGenus : ℚ) = ((S.numericalFrobenius : ℚ) + 2) / 2 := by
  rw [isPseudoSymmetricNumerical_iff_conductor, and_iff_right hS]
  have hF : (S.numericalFrobenius : ℚ) + 2 = (S.numericalConductor : ℚ) + 1 := by
    have h1 : (S.numericalFrobenius : ℚ) + 1 = (S.numericalConductor : ℚ) := by
      exact_mod_cast AddSubmonoid.numericalFrobenius_add_one S
    linarith
  rw [hF]
  constructor
  · intro hc
    have hc' : (S.numericalConductor : ℚ) + 1 = 2 * (S.numericalGenus : ℚ) := by
      exact_mod_cast hc
    linarith
  · intro hq
    have hc' : ((S.numericalConductor + 1 : ℕ) : ℚ) = ((2 * S.numericalGenus : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hc'

/-- Concrete non-vacuity check: `exampleSemigroup390 = ⟨3, 8⟩` is symmetric (`G = 7`, `F = 13`). -/
theorem isSymmetricNumerical_exampleSemigroup390 : exampleSemigroup390.IsSymmetricNumerical := by
  rw [isSymmetricNumerical_iff_genus_eq isNumericalSemigroup_exampleSemigroup390,
    numericalGenus_exampleSemigroup390, numericalFrobenius_exampleSemigroup390]
  norm_num

/-- Concrete non-vacuity check: `⟨3, 4, 5⟩` is pseudo-symmetric (`G = 2`, `F = 2`). -/
theorem isPseudoSymmetricNumerical_closure_three_four_five :
    IsPseudoSymmetricNumerical (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)) := by
  rw [isPseudoSymmetricNumerical_iff_conductor]
  exact ⟨AddSubmonoid.isNumericalSemigroup_closure_three_four_five,
    by rw [AddSubmonoid.numericalConductor_closure_three_four_five,
      AddSubmonoid.numericalGenus_closure_three_four_five]⟩

end SymmetricAndPseudoSymmetricSemigroups

section PartitionNumericalSetCorrespondence

/-- Numerical set `S_λ = ℕ \ λ` associated with a partition `p : N.Partition`. -/
def partitionNumericalSet {N : ℕ} (p : N.Partition) : Set ℕ :=
  {x : ℕ | x ∉ p.parts}

theorem partitionNumericalSet_def {N : ℕ} (p : N.Partition) :
    partitionNumericalSet p = {x : ℕ | x ∉ p.parts} := by
  rfl

@[simp]
theorem mem_partitionNumericalSet_iff {N : ℕ} {p : N.Partition} {x : ℕ} :
    x ∈ partitionNumericalSet p ↔ x ∉ p.parts := by
  rfl

theorem zero_mem_partitionNumericalSet {N : ℕ} (p : N.Partition) :
    0 ∈ partitionNumericalSet p := by
  rw [mem_partitionNumericalSet_iff]
  intro h0
  exact Nat.lt_irrefl 0 (p.parts_pos h0)

/-- The set `partitionNumericalSet p` is always a numerical set. -/
theorem isNumericalSet_partitionNumericalSet {N : ℕ} (p : N.Partition) :
    IsNumericalSet (partitionNumericalSet p) := by
  refine isNumericalSet_iff.mpr ⟨zero_mem_partitionNumericalSet p, ?_⟩
  have hsub : (partitionNumericalSet p)ᶜ ⊆ (p.parts.toFinset : Set ℕ) := by
    intro x hx
    simp only [Set.mem_compl_iff, mem_partitionNumericalSet_iff, not_not, Finset.mem_coe,
      Multiset.mem_toFinset] at hx ⊢
    exact hx
  exact p.parts.toFinset.finite_toSet.subset hsub

/-- Decomposition `S_λ = {0} ∪ M_λ ∪ {λ_t + 1, →}`. -/
theorem partitionNumericalSet_eq_union {N : ℕ} (p : N.Partition) :
    partitionNumericalSet p =
      insert 0 ((missingParts p : Set ℕ) ∪ Set.Ici (p.largestPart + 1)) := by
  ext x
  simp only [mem_partitionNumericalSet_iff, Set.mem_insert_iff, Set.mem_union, Finset.mem_coe,
    mem_missingParts_iff, Set.mem_Ici]
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ h0 ↦ absurd (p.parts_pos h0) (Nat.lt_irrefl 0)⟩
  · constructor
    · intro hxnot
      rcases le_or_gt x p.largestPart with hle | hgt
      · exact Or.inr (Or.inl ⟨⟨hxpos, hle⟩, hxnot⟩)
      · exact Or.inr (Or.inr hgt)
    · rintro (rfl | ⟨⟨_, _⟩, hxnot⟩ | hgt)
      · omega
      · exact hxnot
      · intro hxmem
        have hle := Nat.Partition.le_largestPart_of_mem hxmem
        omega

@[simp]
theorem numericalSetGapsFinset_partitionNumericalSet {N : ℕ} (p : N.Partition) :
    numericalSetGapsFinset (isNumericalSet_partitionNumericalSet p) = p.parts.toFinset := by
  ext x
  rw [mem_numericalSetGapsFinset_iff, mem_partitionNumericalSet_iff, not_not,
    Multiset.mem_toFinset]

/-- For a partition `p` into distinct parts, `G(S_λ) = len(λ)`. -/
theorem numericalSetGenus_partitionNumericalSet {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    numericalSetGenus (partitionNumericalSet p) = p.parts.card := by
  rw [← card_numericalSetGapsFinset (isNumericalSet_partitionNumericalSet p),
    numericalSetGapsFinset_partitionNumericalSet, ← Nat.Partition.numDistinctParts_def,
    Nat.Partition.numDistinctParts_eq_card_parts_of_mem_distincts hp]

/-- For `N > 0`, the Frobenius number of `S_λ` equals `λ_t`. -/
theorem numericalSetFrobenius_partitionNumericalSet {N : ℕ} (hN : 0 < N) (p : N.Partition) :
    numericalSetFrobenius (partitionNumericalSet p) = (p.largestPart : ℤ) := by
  have hNS := isNumericalSet_partitionNumericalSet p
  rw [numericalSetFrobenius_eq_natCast_iff hNS p.largestPart]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [mem_partitionNumericalSet_iff, not_not]
    exact Nat.Partition.largestPart_mem_parts hN p
  · rw [mem_partitionNumericalSet_iff]
    intro hkmem
    have hle := Nat.Partition.le_largestPart_of_mem hkmem
    omega

/-- Whenever `M_λ` is nonempty, `M(S_λ) = mex(λ)`. -/
theorem numericalSetMultiplicity_partitionNumericalSet_of_nonempty {N : ℕ} {p : N.Partition}
    (hm : (missingParts p).Nonempty) :
    numericalSetMultiplicity (partitionNumericalSet p) = distinctMex p := by
  have hNS := isNumericalSet_partitionNumericalSet p
  have hmem : distinctMex p ∈ partitionNumericalSet p := by
    rw [mem_partitionNumericalSet_iff]
    exact (mem_missingParts_iff.mp (distinctMex_mem_missingParts hm)).2
  have hpos : 0 < distinctMex p := distinctMex_pos_iff.mpr hm
  apply le_antisymm (numericalSetMultiplicity_le hmem hpos)
  by_contra! hlt
  have hm_lt : numericalSetMultiplicity (partitionNumericalSet p) ∈ p.parts :=
    mem_parts_of_pos_of_lt_distinctMex (numericalSetMultiplicity_pos hNS) hlt
  exact (mem_partitionNumericalSet_iff.mp (numericalSetMultiplicity_mem hNS)) hm_lt

/-- When `M_λ = ∅`, `S_λ = {0} ∪ {λ_t + 1, →}` and `M(S_λ) = λ_t + 1`. -/
theorem numericalSetMultiplicity_partitionNumericalSet_of_empty {N : ℕ} {p : N.Partition}
    (hm : missingParts p = ∅) :
    numericalSetMultiplicity (partitionNumericalSet p) = p.largestPart + 1 := by
  have hNS := isNumericalSet_partitionNumericalSet p
  have hmem : p.largestPart + 1 ∈ partitionNumericalSet p := by
    rw [partitionNumericalSet_eq_union, hm]
    simp
  apply le_antisymm (numericalSetMultiplicity_le hmem (Nat.succ_pos _))
  have hm_mem := numericalSetMultiplicity_mem hNS
  have hm_pos := numericalSetMultiplicity_pos hNS
  have hm_mem' : numericalSetMultiplicity (partitionNumericalSet p) = 0 ∨
      p.largestPart + 1 ≤ numericalSetMultiplicity (partitionNumericalSet p) := by
    have h := (Set.ext_iff.mp (partitionNumericalSet_eq_union p)
      (numericalSetMultiplicity (partitionNumericalSet p))).mp hm_mem
    simpa [hm] using h
  rcases hm_mem' with h0 | hle <;> omega

/-- Partition into distinct parts formed by the gaps `Sᶜ` of a numerical set `S`. -/
noncomputable def partitionOfNumericalSet {S : Set ℕ} (hS : IsNumericalSet S) :
    Σ N : ℕ, N.Partition :=
  ⟨∑ g ∈ numericalSetGapsFinset hS, g,
    distinctPartitionOfFinset (numericalSetGapsFinset hS)
      (fun _ hg ↦ pos_of_mem_numericalSetGapsFinset hS hg)⟩

theorem partitionOfNumericalSet_mem_distincts {S : Set ℕ} (hS : IsNumericalSet S) :
    (partitionOfNumericalSet hS).2 ∈ Nat.Partition.distincts (partitionOfNumericalSet hS).1 :=
  distinctPartitionOfFinset_mem_distincts _ _

@[simp]
theorem parts_partitionOfNumericalSet {S : Set ℕ} (hS : IsNumericalSet S) :
    (partitionOfNumericalSet hS).2.parts = (numericalSetGapsFinset hS).val := by
  dsimp only [partitionOfNumericalSet]
  exact parts_distinctPartitionOfFinset _ _

@[simp]
theorem partitionNumericalSet_partitionOfNumericalSet {S : Set ℕ} (hS : IsNumericalSet S) :
    partitionNumericalSet (partitionOfNumericalSet hS).2 = S := by
  ext x
  rw [mem_partitionNumericalSet_iff, parts_partitionOfNumericalSet, Finset.mem_val,
    mem_numericalSetGapsFinset_iff, not_not]

private lemma sigma_partition_eq {M N : ℕ} {p : M.Partition} {q : N.Partition}
    (hMN : M = N) (hparts : p.parts = q.parts) :
    (⟨M, p⟩ : Σ k : ℕ, k.Partition) = ⟨N, q⟩ := by
  subst hMN
  congr 1
  exact Nat.Partition.ext hparts

/-- Recovering `(N, p)` from `S_λ` when `p` has distinct parts. -/
theorem partitionOfNumericalSet_partitionNumericalSet {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    partitionOfNumericalSet (isNumericalSet_partitionNumericalSet p) = ⟨N, p⟩ := by
  have hN : (∑ g ∈ numericalSetGapsFinset (isNumericalSet_partitionNumericalSet p), g) = N := by
    rw [numericalSetGapsFinset_partitionNumericalSet]
    exact sum_toFinset_parts_of_mem_distincts hp
  have hnodup : p.parts.Nodup := by
    simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp
  have hparts_eq : (partitionOfNumericalSet (isNumericalSet_partitionNumericalSet p)).2.parts =
      p.parts := by
    rw [parts_partitionOfNumericalSet, numericalSetGapsFinset_partitionNumericalSet,
      Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  exact sigma_partition_eq hN hparts_eq

/-- Partition into distinct parts formed by the gap set `Sᶜ` of a numerical semigroup `S`. -/
noncomputable def numericalSemigroupPartition (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) : Σ N : ℕ, N.Partition :=
  partitionOfNumericalSet ((isNumericalSet_coe_iff S).mpr hS)

theorem numericalSemigroupPartition_def (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    numericalSemigroupPartition S hS =
      partitionOfNumericalSet ((isNumericalSet_coe_iff S).mpr hS) := by
  rfl

@[simp]
theorem numericalSemigroupPartition_mem_distincts (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    (numericalSemigroupPartition S hS).2 ∈
      Nat.Partition.distincts (numericalSemigroupPartition S hS).1 :=
  partitionOfNumericalSet_mem_distincts _

@[simp]
theorem partitionNumericalSet_numericalSemigroupPartition (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) :
    partitionNumericalSet (numericalSemigroupPartition S hS).2 = (S : Set ℕ) :=
  partitionNumericalSet_partitionOfNumericalSet _

theorem numericalGaps_eq_parts (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    S.numericalGaps = {x | x ∈ (numericalSemigroupPartition S hS).2.parts} := by
  ext x
  rw [AddSubmonoid.mem_numericalGaps, Set.mem_ofPred_eq, ← SetLike.mem_coe,
    ← partitionNumericalSet_numericalSemigroupPartition S hS,
    mem_partitionNumericalSet_iff, not_not]

theorem numericalGenus_eq_card_parts (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    S.numericalGenus = (numericalSemigroupPartition S hS).2.parts.card := by
  rw [← numericalSetGenus_coe S, ← numericalSetGenus_partitionNumericalSet
    (numericalSemigroupPartition_mem_distincts S hS),
    partitionNumericalSet_numericalSemigroupPartition]

theorem numericalFrobenius_eq_largestPart {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hproper : S ≠ ⊤) :
    S.numericalFrobenius = ((numericalSemigroupPartition S hS).2.largestPart : ℤ) := by
  have hpos : 0 < (numericalSemigroupPartition S hS).1 := by
    by_contra! h0
    have hsum0 : (numericalSemigroupPartition S hS).1 = 0 := by omega
    have hparts0 : (numericalSemigroupPartition S hS).2.parts = 0 := by
      have hs0 : (numericalSemigroupPartition S hS).2.parts.sum = 0 :=
        (numericalSemigroupPartition S hS).2.parts_sum.trans hsum0
      exact Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
        have hxpos := (numericalSemigroupPartition S hS).2.parts_pos hx
        have hle := Multiset.le_sum_of_mem hx
        omega
    apply hproper
    ext n
    simp only [AddSubmonoid.mem_top, iff_true]
    change n ∈ (S : Set ℕ)
    rw [← partitionNumericalSet_numericalSemigroupPartition S hS,
      mem_partitionNumericalSet_iff, hparts0]
    simp
  rw [← numericalSetFrobenius_coe hS,
    ← partitionNumericalSet_numericalSemigroupPartition S hS,
    numericalSetFrobenius_partitionNumericalSet hpos]

theorem numericalMultiplicity_eq_distinctMex {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hm : (missingParts (numericalSemigroupPartition S hS).2).Nonempty) :
    S.numericalMultiplicity = distinctMex (numericalSemigroupPartition S hS).2 := by
  rw [← numericalSetMultiplicity_coe hS,
    ← partitionNumericalSet_numericalSemigroupPartition S hS,
    numericalSetMultiplicity_partitionNumericalSet_of_nonempty hm]

theorem numericalSemigroupPartition_injective {S₁ S₂ : AddSubmonoid ℕ}
    (h₁ : S₁.IsNumericalSemigroup) (h₂ : S₂.IsNumericalSemigroup)
    (heq : numericalSemigroupPartition S₁ h₁ = numericalSemigroupPartition S₂ h₂) :
    S₁ = S₂ := by
  ext n
  change n ∈ (S₁ : Set ℕ) ↔ n ∈ (S₂ : Set ℕ)
  rw [← partitionNumericalSet_numericalSemigroupPartition S₁ h₁,
    ← partitionNumericalSet_numericalSemigroupPartition S₂ h₂]
  have hset : partitionNumericalSet (numericalSemigroupPartition S₁ h₁).2 =
      partitionNumericalSet (numericalSemigroupPartition S₂ h₂).2 :=
    congrArg (fun z : Σ N : ℕ, N.Partition ↦ partitionNumericalSet z.2) heq
  rw [hset]

/-- A partition `p` determines a numerical semigroup `S` with
`(S : Set ℕ) = partitionNumericalSet p` if and only if `partitionNumericalSet p` is closed
under addition. -/
theorem exists_addSubmonoid_partitionNumericalSet_iff {N : ℕ} (p : N.Partition) :
    (∃ S : AddSubmonoid ℕ, (S : Set ℕ) = partitionNumericalSet p ∧ S.IsNumericalSemigroup) ↔
      ∀ a ∈ partitionNumericalSet p, ∀ b ∈ partitionNumericalSet p,
        a + b ∈ partitionNumericalSet p :=
  exists_addSubmonoid_isNumericalSemigroup_iff (isNumericalSet_partitionNumericalSet p)

end PartitionNumericalSetCorrespondence

end Papers.arxiv_2601_10227

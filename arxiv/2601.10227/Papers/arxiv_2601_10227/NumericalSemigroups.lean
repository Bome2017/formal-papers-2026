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

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

/-!
# Numerical Sets, Minimal Generators, and Apéry Sets

This module formalizes numerical sets and their invariants, minimal generating sets and embedding
dimension (via `AddSubmonoid.embeddingDimension`), Lemma 4 (`gcd(A) = 1`), Apéry sets, and worked
Examples 4 and 5 (including errata for `msg(S)` and `Ap(S, 5)`) from Section 2.2 of Lorenzo
Campioni, *Unrefinable Partitions into Distinct Parts and Numerical Semigroups*
(`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.IsNumericalSet`, `Papers.arxiv_2601_10227.numericalSetGaps`,
  `Papers.arxiv_2601_10227.numericalSetGapsFinset`, `Papers.arxiv_2601_10227.numericalSetGenus`,
  `Papers.arxiv_2601_10227.numericalSetFrobenius`,
  `Papers.arxiv_2601_10227.numericalSetMultiplicity`: numerical sets and their gap, genus,
  Frobenius, and multiplicity invariants, together with compatibility lemmas on `AddSubmonoid ℕ`.
- `Papers.arxiv_2601_10227.IsMinimalGeneratingSet`,
  `Papers.arxiv_2601_10227.existsUnique_isMinimalGeneratingSet`,
  `Papers.arxiv_2601_10227.isNumericalSemigroup_closure_iff_setGcd`: unique minimal generating
  set and `gcd(A) = 1` characterization.
- `Papers.arxiv_2601_10227.exampleSemigroup390`,
  `Papers.arxiv_2601_10227.embeddingDimension_exampleSemigroup390`,
  `Papers.arxiv_2601_10227.aperySet_eq_insert_zero_sInf`,
  `Papers.arxiv_2601_10227.aperySet_exampleSemigroup390_three`,
  `Papers.arxiv_2601_10227.residueMinima_exampleSemigroup390_five`: Apéry sets and Examples 4–5.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:359-363` (Definition 7): `IsNumericalSet`, `isNumericalSet_coe_iff`,
  `exists_addSubmonoid_isNumericalSemigroup_iff`, `numericalSetGaps`, `numericalSetGapsFinset`,
  `numericalSetGenus`, `numericalSetFrobenius`, `numericalSetMultiplicity`.
- `main.tex:367-385` (Definition 8): `IsMinimalGeneratingSet`,
  `isMinimalGeneratingSet_iff_eq_minimalGenerators`, `existsUnique_isMinimalGeneratingSet`,
  `AddSubmonoid.embeddingDimension` (from `PaperLib`), `mem_closure_iff_exists_linear_comb`.
- `main.tex:390-396` (Example 4 and Lemma 4): `exampleSemigroup390`,
  `minimalGenerators_exampleSemigroup390`, `embeddingDimension_exampleSemigroup390`,
  `isNumericalSemigroup_closure_iff_setGcd`.
- `main.tex:402-412` (Definition 9 and Example 5): `aperySet_eq_insert_zero_sInf`,
  `aperySet_exampleSemigroup390_three`, `five_notMem_exampleSemigroup390`,
  `residueMinima_exampleSemigroup390_five`.

## Formalization Notes

- In `main.tex:390-392` (Example 4), `msg(S) = {3, 8, 16}` and `e(S) = 3` are stated for
  `S = ⟨3, 8⟩`, whereas `16 = 8 + 8` is redundant (`msg(S) = {3, 8}`, `e(S) = 2`).
- In `main.tex:406-412` (Example 5), `5 ∉ S`, and `{min {s ∈ S | s ≡ i (mod 5)}}` is
  `{0, 6, 12, 3, 9}` rather than `{0, 6, 12, 8, 9}`.
-/

public section

namespace Papers.arxiv_2601_10227

section NumericalSetsAndInvariants

/-- A subset `S ⊆ ℕ` is a *numerical set* if `0 ∈ S` and its complement `Sᶜ = ℕ \ S` is finite. -/
def IsNumericalSet (S : Set ℕ) : Prop :=
  0 ∈ S ∧ Sᶜ.Finite

@[simp]
theorem isNumericalSet_iff {S : Set ℕ} : IsNumericalSet S ↔ 0 ∈ S ∧ Sᶜ.Finite := by rfl

theorem IsNumericalSet.zero_mem {S : Set ℕ} (hS : IsNumericalSet S) : 0 ∈ S := And.left hS

theorem IsNumericalSet.finite_compl {S : Set ℕ} (hS : IsNumericalSet S) : Sᶜ.Finite := And.right hS

theorem isNumericalSet_univ : IsNumericalSet (Set.univ : Set ℕ) := ⟨trivial, by simp⟩

/-- An additive submonoid `S ≤ ℕ` is a numerical semigroup if and only if its underlying set is a
numerical set. -/
theorem isNumericalSet_coe_iff (S : AddSubmonoid ℕ) :
    IsNumericalSet (S : Set ℕ) ↔ S.IsNumericalSemigroup := by
  rw [isNumericalSet_iff, AddSubmonoid.isNumericalSemigroup_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨S.zero_mem, h⟩⟩

/-- A numerical set `S` underlies a numerical semigroup if and only if `S` is closed under
addition. -/
theorem exists_addSubmonoid_isNumericalSemigroup_iff {S : Set ℕ} (hS : IsNumericalSet S) :
    (∃ S' : AddSubmonoid ℕ, (S' : Set ℕ) = S ∧ S'.IsNumericalSemigroup) ↔
      ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
  constructor
  · rintro ⟨S', rfl, _⟩ a ha b hb
    exact S'.add_mem ha hb
  · intro hadd
    refine ⟨{ carrier := S, zero_mem' := hS.zero_mem, add_mem' := fun ha hb ↦ hadd _ ha _ hb },
      rfl, ?_⟩
    rw [AddSubmonoid.isNumericalSemigroup_def]
    exact hS.finite_compl

/-- The set of *gaps* `Sᶜ = ℕ \ S` of a subset `S ⊆ ℕ`. -/
def numericalSetGaps (S : Set ℕ) : Set ℕ := Sᶜ

theorem numericalSetGaps_def (S : Set ℕ) : numericalSetGaps S = Sᶜ := by rfl

@[simp]
theorem mem_numericalSetGaps_iff {S : Set ℕ} {n : ℕ} : n ∈ numericalSetGaps S ↔ n ∉ S := by rfl

@[simp]
theorem numericalSetGaps_coe (S : AddSubmonoid ℕ) :
    numericalSetGaps (S : Set ℕ) = S.numericalGaps := by
  ext n; simp

/-- The finite set of gaps `Sᶜ` of a numerical set `S`. -/
noncomputable def numericalSetGapsFinset {S : Set ℕ} (hS : IsNumericalSet S) : Finset ℕ :=
  hS.finite_compl.toFinset

theorem numericalSetGapsFinset_def {S : Set ℕ} (hS : IsNumericalSet S) :
    numericalSetGapsFinset hS = hS.finite_compl.toFinset := by rfl

@[simp]
theorem mem_numericalSetGapsFinset_iff {S : Set ℕ} (hS : IsNumericalSet S) {n : ℕ} :
    n ∈ numericalSetGapsFinset hS ↔ n ∉ S := by
  rw [numericalSetGapsFinset_def, Set.Finite.mem_toFinset, Set.mem_compl_iff]

@[simp]
theorem coe_numericalSetGapsFinset {S : Set ℕ} (hS : IsNumericalSet S) :
    (numericalSetGapsFinset hS : Set ℕ) = Sᶜ := by
  rw [numericalSetGapsFinset_def, Set.Finite.coe_toFinset]

theorem zero_notMem_numericalSetGapsFinset {S : Set ℕ} (hS : IsNumericalSet S) :
    0 ∉ numericalSetGapsFinset hS := by
  rw [mem_numericalSetGapsFinset_iff]; exact not_not.mpr hS.zero_mem

theorem pos_of_mem_numericalSetGapsFinset {S : Set ℕ} (hS : IsNumericalSet S) {g : ℕ}
    (hg : g ∈ numericalSetGapsFinset hS) : 0 < g := by
  rcases eq_or_ne g 0 with rfl | hg0
  · exact (zero_notMem_numericalSetGapsFinset hS hg).elim
  · exact Nat.pos_of_ne_zero hg0

/-- The *genus* `G(S) = #Sᶜ` of a numerical set `S`. -/
noncomputable def numericalSetGenus (S : Set ℕ) : ℕ := Sᶜ.ncard

theorem numericalSetGenus_def (S : Set ℕ) : numericalSetGenus S = Sᶜ.ncard := by rfl

@[simp]
theorem numericalSetGenus_univ : numericalSetGenus (Set.univ : Set ℕ) = 0 := by
  rw [numericalSetGenus_def]; simp

@[simp]
theorem card_numericalSetGapsFinset {S : Set ℕ} (hS : IsNumericalSet S) :
    (numericalSetGapsFinset hS).card = numericalSetGenus S := by
  rw [numericalSetGapsFinset_def, numericalSetGenus_def,
    Set.ncard_eq_toFinset_card Sᶜ hS.finite_compl]

@[simp]
theorem numericalSetGenus_coe (S : AddSubmonoid ℕ) :
    numericalSetGenus (S : Set ℕ) = S.numericalGenus := by
  rw [numericalSetGenus_def, AddSubmonoid.numericalGenus_def, ← numericalSetGaps_def,
    numericalSetGaps_coe]

theorem numericalSetGenus_eq_zero_iff {S : Set ℕ} (hS : IsNumericalSet S) :
    numericalSetGenus S = 0 ↔ S = Set.univ := by
  rw [← card_numericalSetGapsFinset hS, Finset.card_eq_zero, Finset.ext_iff]
  simp [Set.ext_iff]

/-- The *Frobenius number* `F(S) ∈ ℤ` of `S ⊆ ℕ`, equal to `max Sᶜ` when `Sᶜ` is nonempty and
finite and `-1` otherwise (in particular for `S = ℕ`). -/
noncomputable def numericalSetFrobenius (S : Set ℕ) : ℤ := by
  classical
  exact if h : Sᶜ.Nonempty ∧ Sᶜ.Finite then
    ((h.2.toFinset.max' (h.2.toFinset_nonempty.mpr h.1) : ℕ) : ℤ)
  else
    -1

@[simp]
theorem numericalSetFrobenius_univ : numericalSetFrobenius (Set.univ : Set ℕ) = -1 := by
  unfold numericalSetFrobenius
  simp

theorem numericalSetFrobenius_eq_max' {S : Set ℕ} (hS : IsNumericalSet S)
    (hne : (numericalSetGapsFinset hS).Nonempty) :
    numericalSetFrobenius S = ((numericalSetGapsFinset hS).max' hne : ℤ) := by
  have hcne : Sᶜ.Nonempty := by
    rcases hne with ⟨g, hg⟩
    exact ⟨g, (mem_numericalSetGapsFinset_iff hS).mp hg⟩
  have hc : Sᶜ.Nonempty ∧ Sᶜ.Finite := ⟨hcne, hS.finite_compl⟩
  unfold numericalSetFrobenius
  split_ifs
  rfl

theorem one_le_numericalSetFrobenius {S : Set ℕ} (hS : IsNumericalSet S)
    (hproper : S ≠ Set.univ) : 1 ≤ numericalSetFrobenius S := by
  have hne : (numericalSetGapsFinset hS).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hproper
    ext n
    simpa [hemp] using (mem_numericalSetGapsFinset_iff hS (n := n)).not
  rw [numericalSetFrobenius_eq_max' hS hne]
  have hpos := pos_of_mem_numericalSetGapsFinset hS ((numericalSetGapsFinset hS).max'_mem hne)
  omega

theorem numericalSetFrobenius_eq_neg_one_iff {S : Set ℕ} (hS : IsNumericalSet S) :
    numericalSetFrobenius S = -1 ↔ S = Set.univ := by
  constructor
  · intro hF
    by_contra hproper
    have h1 := one_le_numericalSetFrobenius hS hproper
    omega
  · rintro rfl
    exact numericalSetFrobenius_univ

theorem numericalSetFrobenius_toNat_notMem {S : Set ℕ} (hS : IsNumericalSet S)
    (hproper : S ≠ Set.univ) : (numericalSetFrobenius S).toNat ∉ S := by
  have hne : (numericalSetGapsFinset hS).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hproper
    ext n
    simpa [hemp] using (mem_numericalSetGapsFinset_iff hS (n := n)).not
  rw [numericalSetFrobenius_eq_max' hS hne, Int.toNat_natCast, ← mem_numericalSetGapsFinset_iff hS]
  exact (numericalSetGapsFinset hS).max'_mem hne

theorem mem_of_numericalSetFrobenius_lt {S : Set ℕ} (hS : IsNumericalSet S) {n : ℕ}
    (hn : numericalSetFrobenius S < n) : n ∈ S := by
  by_cases hproper : S = Set.univ
  · simp [hproper]
  · by_contra hnS
    have hmem : n ∈ numericalSetGapsFinset hS := (mem_numericalSetGapsFinset_iff hS).mpr hnS
    have hne : (numericalSetGapsFinset hS).Nonempty := ⟨n, hmem⟩
    rw [numericalSetFrobenius_eq_max' hS hne] at hn
    have hle : n ≤ (numericalSetGapsFinset hS).max' hne :=
      (numericalSetGapsFinset hS).le_max' n hmem
    omega

theorem numericalSetFrobenius_eq_natCast_iff {S : Set ℕ} (hS : IsNumericalSet S) (n : ℕ) :
    numericalSetFrobenius S = n ↔ n ∉ S ∧ ∀ k > n, k ∈ S := by
  constructor
  · intro hF
    have hproper : S ≠ Set.univ := by
      rintro rfl
      rw [numericalSetFrobenius_univ] at hF
      omega
    refine ⟨?_, fun k hk ↦ mem_of_numericalSetFrobenius_lt hS (by omega)⟩
    have hn : (numericalSetFrobenius S).toNat = n := by omega
    rw [← hn]
    exact numericalSetFrobenius_toNat_notMem hS hproper
  · rintro ⟨hnS, htail⟩
    have hmem : n ∈ numericalSetGapsFinset hS := (mem_numericalSetGapsFinset_iff hS).mpr hnS
    have hne : (numericalSetGapsFinset hS).Nonempty := ⟨n, hmem⟩
    rw [numericalSetFrobenius_eq_max' hS hne]
    have hmax_le : (numericalSetGapsFinset hS).max' hne ≤ n := by
      apply Finset.max'_le
      intro g hg
      by_contra! hgt
      exact ((mem_numericalSetGapsFinset_iff hS).mp hg) (htail g hgt)
    have hle_max : n ≤ (numericalSetGapsFinset hS).max' hne :=
      (numericalSetGapsFinset hS).le_max' n hmem
    omega

/-- For any numerical semigroup `S`, `numericalSetFrobenius (S : Set ℕ)` agrees with
`S.numericalFrobenius`. -/
theorem numericalSetFrobenius_coe {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    numericalSetFrobenius (S : Set ℕ) = S.numericalFrobenius := by
  have hNS : IsNumericalSet (S : Set ℕ) := (isNumericalSet_coe_iff S).mpr hS
  by_cases htop : S = ⊤
  · subst htop
    simp
  · have hnonneg : 0 ≤ S.numericalFrobenius := AddSubmonoid.numericalFrobenius_nonneg hS htop
    set n : ℕ := S.numericalFrobenius.toNat
    have hn : S.numericalFrobenius = (n : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
    rw [hn, numericalSetFrobenius_eq_natCast_iff hNS n]
    exact (AddSubmonoid.numericalFrobenius_eq_natCast_iff S n).mp hn

/-- The *multiplicity* `M(S) = min(S \ {0})` of a numerical set `S`. -/
noncomputable def numericalSetMultiplicity (S : Set ℕ) : ℕ :=
  sInf (S \ {0})

theorem numericalSetMultiplicity_def (S : Set ℕ) :
    numericalSetMultiplicity S = sInf (S \ {0}) := by
  rfl

private lemma exists_pos_mem_of_isNumericalSet {S : Set ℕ} (hS : IsNumericalSet S) :
    (S \ {0}).Nonempty := by
  let k : ℕ := (numericalSetFrobenius S).toNat + 1
  have hk_gt : numericalSetFrobenius S < k := by omega
  exact ⟨k, mem_of_numericalSetFrobenius_lt hS hk_gt, by simp [k]⟩

theorem numericalSetMultiplicity_mem {S : Set ℕ} (hS : IsNumericalSet S) :
    numericalSetMultiplicity S ∈ S :=
  (Nat.sInf_mem (exists_pos_mem_of_isNumericalSet hS)).1

theorem numericalSetMultiplicity_pos {S : Set ℕ} (hS : IsNumericalSet S) :
    0 < numericalSetMultiplicity S := by
  have hne0 := (Nat.sInf_mem (exists_pos_mem_of_isNumericalSet hS)).2
  rw [Set.mem_singleton_iff] at hne0
  exact Nat.pos_of_ne_zero hne0

theorem numericalSetMultiplicity_le {S : Set ℕ} {n : ℕ} (hn : n ∈ S) (hpos : 0 < n) :
    numericalSetMultiplicity S ≤ n :=
  Nat.sInf_le ⟨hn, by simp [hpos.ne']⟩

/-- For any numerical semigroup `S`, `numericalSetMultiplicity (S : Set ℕ)` agrees with
`S.numericalMultiplicity`. -/
theorem numericalSetMultiplicity_coe {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    numericalSetMultiplicity (S : Set ℕ) = S.numericalMultiplicity := by
  have hNS : IsNumericalSet (S : Set ℕ) := (isNumericalSet_coe_iff S).mpr hS
  exact le_antisymm
    (numericalSetMultiplicity_le (AddSubmonoid.numericalMultiplicity_mem hS)
      (AddSubmonoid.numericalMultiplicity_pos hS))
    (AddSubmonoid.numericalMultiplicity_le (numericalSetMultiplicity_mem hNS)
      (numericalSetMultiplicity_pos hNS))

end NumericalSetsAndInvariants

section MinimalGeneratorsAndExamples

/-- A subset `A ⊆ ℕ` is a *minimal system of generators* of `S : AddSubmonoid ℕ` if `closure A = S`
and no proper subset `B ⊂ A` generates `S`. -/
def IsMinimalGeneratingSet (S : AddSubmonoid ℕ) (A : Set ℕ) : Prop :=
  AddSubmonoid.closure A = S ∧ ∀ B, B ⊂ A → AddSubmonoid.closure B ≠ S

@[simp]
theorem isMinimalGeneratingSet_iff {S : AddSubmonoid ℕ} {A : Set ℕ} :
    IsMinimalGeneratingSet S A ↔
      AddSubmonoid.closure A = S ∧ ∀ B, B ⊂ A → AddSubmonoid.closure B ≠ S := by
  rfl

/-- The atom set `S.minimalGenerators` is a minimal system of generators of `S`. -/
theorem isMinimalGeneratingSet_minimalGenerators (S : AddSubmonoid ℕ) :
    IsMinimalGeneratingSet S S.minimalGenerators := by
  refine ⟨S.closure_minimalGenerators, fun B hB hclos ↦ ?_⟩
  exact hB.2 (S.minimalGenerators_subset_of_closure_eq hclos)

/-- A subset `A ⊆ ℕ` is a minimal system of generators of `S` if and only if
`A = S.minimalGenerators`. -/
theorem isMinimalGeneratingSet_iff_eq_minimalGenerators {S : AddSubmonoid ℕ} {A : Set ℕ} :
    IsMinimalGeneratingSet S A ↔ A = S.minimalGenerators := by
  refine ⟨fun ⟨hclos, hmin⟩ ↦ ?_, fun hEq ↦ hEq ▸ isMinimalGeneratingSet_minimalGenerators S⟩
  have hsub : S.minimalGenerators ⊆ A := S.minimalGenerators_subset_of_closure_eq hclos
  by_contra hne
  exact hmin S.minimalGenerators (ssubset_of_subset_of_ne hsub (Ne.symm hne))
    S.closure_minimalGenerators

/-- Every additive submonoid `S ≤ ℕ` admits `S.minimalGenerators` as its unique minimal system of
generators. -/
theorem existsUnique_isMinimalGeneratingSet (S : AddSubmonoid ℕ) :
    ∃! A : Set ℕ, IsMinimalGeneratingSet S A :=
  ⟨S.minimalGenerators, isMinimalGeneratingSet_minimalGenerators S,
    fun _ hA ↦ isMinimalGeneratingSet_iff_eq_minimalGenerators.mp hA⟩

/-- For a nonempty subset `A ⊆ ℕ`, `AddSubmonoid.closure A` consists precisely of finite
non-negative integer linear combinations `∑ k, i_k * a_k` of elements of `A`. -/
theorem mem_closure_iff_exists_linear_comb {A : Set ℕ} (hA : A.Nonempty) (m : ℕ) :
    m ∈ AddSubmonoid.closure A ↔
      ∃ (n : ℕ) (a c : Fin (n + 1) → ℕ), (∀ k, a k ∈ A) ∧ m = ∑ k, c k * a k := by
  constructor
  · refine AddSubmonoid.closure_induction
      (fun x hx ↦ ⟨0, fun _ ↦ x, fun _ ↦ 1, fun _ ↦ hx, by simp⟩) ?_ ?_
    · rcases hA with ⟨a₀, ha₀⟩
      exact ⟨0, fun _ ↦ a₀, fun _ ↦ 0, fun _ ↦ ha₀, by simp⟩
    · rintro x y _ _ ⟨n₁, a₁, c₁, ha₁, rfl⟩ ⟨n₂, a₂, c₂, ha₂, rfl⟩
      refine ⟨(n₁ + 1) + n₂, Fin.append (m := n₁ + 1) (n := n₂ + 1) a₁ a₂,
        Fin.append (m := n₁ + 1) (n := n₂ + 1) c₁ c₂, ?_, ?_⟩
      · intro k
        refine Fin.addCases (m := n₁ + 1) (n := n₂ + 1) (fun i ↦ ?_) (fun j ↦ ?_) k
        · simpa using ha₁ i
        · simpa using ha₂ j
      · have hmul : (fun k : Fin ((n₁ + 1) + (n₂ + 1)) ↦
            Fin.append (m := n₁ + 1) (n := n₂ + 1) c₁ c₂ k *
              Fin.append (m := n₁ + 1) (n := n₂ + 1) a₁ a₂ k) =
            Fin.append (m := n₁ + 1) (n := n₂ + 1)
              (fun i ↦ c₁ i * a₁ i) (fun j ↦ c₂ j * a₂ j) := by
          funext k
          exact Fin.addCases (m := n₁ + 1) (n := n₂ + 1) (fun i ↦ by simp) (fun j ↦ by simp) k
        change (∑ k, c₁ k * a₁ k) + ∑ k, c₂ k * a₂ k =
          ∑ k : Fin ((n₁ + 1) + (n₂ + 1)),
            Fin.append (m := n₁ + 1) (n := n₂ + 1) c₁ c₂ k *
              Fin.append (m := n₁ + 1) (n := n₂ + 1) a₁ a₂ k
        rw [hmul]
        conv_rhs => rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
  · rintro ⟨n, a, c, ha, rfl⟩
    exact sum_mem fun k _ ↦ nsmul_mem (AddSubmonoid.subset_closure (ha k)) (c k)

/-- The submonoid generated by `A ⊆ ℕ` is a numerical semigroup if and only if `gcd(A) = 1`. -/
theorem isNumericalSemigroup_closure_iff_setGcd (A : Set ℕ) :
    (AddSubmonoid.closure A).IsNumericalSemigroup ↔ Nat.setGcd A = 1 :=
  AddSubmonoid.isNumericalSemigroup_closure_iff A

/-- The concrete numerical semigroup `S = ⟨3, 8⟩ = {0, 3, 6, 8, 9, 11, 12} ∪ [14, ∞)`. -/
def exampleSemigroup390 : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({3, 8} : Set ℕ)

theorem exampleSemigroup390_def :
    exampleSemigroup390 = AddSubmonoid.closure ({3, 8} : Set ℕ) := by
  rfl

theorem isNumericalSemigroup_exampleSemigroup390 : exampleSemigroup390.IsNumericalSemigroup := by
  rw [exampleSemigroup390_def, AddSubmonoid.isNumericalSemigroup_closure_pair_iff]
  decide

theorem isNumericalSet_exampleSemigroup390 : IsNumericalSet (exampleSemigroup390 : Set ℕ) :=
  (isNumericalSet_coe_iff exampleSemigroup390).mpr isNumericalSemigroup_exampleSemigroup390

theorem mem_exampleSemigroup390_iff (n : ℕ) :
    n ∈ exampleSemigroup390 ↔ n ∈ ({0, 3, 6, 8, 9, 11, 12} : Set ℕ) ∨ 14 ≤ n := by
  have h3 : 3 ∈ exampleSemigroup390 := AddSubmonoid.subset_closure (by simp)
  have h8 : 8 ∈ exampleSemigroup390 := AddSubmonoid.subset_closure (by simp)
  have h6 : 6 ∈ exampleSemigroup390 := exampleSemigroup390.add_mem h3 h3
  have h9 : 9 ∈ exampleSemigroup390 := exampleSemigroup390.add_mem h6 h3
  have h11 : 11 ∈ exampleSemigroup390 := exampleSemigroup390.add_mem h3 h8
  have h12 : 12 ∈ exampleSemigroup390 := exampleSemigroup390.add_mem h6 h6
  have h14 : 14 ∈ exampleSemigroup390 := exampleSemigroup390.add_mem h6 h8
  have h15 : 15 ∈ exampleSemigroup390 := exampleSemigroup390.add_mem h9 h6
  have h16 : 16 ∈ exampleSemigroup390 := exampleSemigroup390.add_mem h8 h8
  constructor
  · refine AddSubmonoid.closure_induction ?_ (Or.inl (by simp)) ?_
    · rintro x (rfl | rfl) <;> simp
    · rintro a b _ _ ha hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
      omega
  · rintro (hsmall | hge)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsmall
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact exampleSemigroup390.zero_mem
      · exact h3
      · exact h6
      · exact h8
      · exact h9
      · exact h11
      · exact h12
    · induction n using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm17 : m < 17
        · interval_cases m
          · exact h14
          · exact h15
          · exact h16
        · have hsub : m - 3 ∈ exampleSemigroup390 := ih (m - 3) (by omega) (by omega)
          simpa [Nat.sub_add_cancel (by omega : 3 ≤ m)] using
            exampleSemigroup390.add_mem hsub h3

theorem coe_exampleSemigroup390 :
    (exampleSemigroup390 : Set ℕ) = ({0, 3, 6, 8, 9, 11, 12} : Set ℕ) ∪ Set.Ici 14 := by
  ext n
  simpa [Set.mem_union, Set.mem_Ici] using mem_exampleSemigroup390_iff n

theorem numericalGaps_exampleSemigroup390 :
    exampleSemigroup390.numericalGaps = {1, 2, 4, 5, 7, 10, 13} := by
  ext n
  simp only [AddSubmonoid.mem_numericalGaps, mem_exampleSemigroup390_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

theorem numericalGenus_exampleSemigroup390 : exampleSemigroup390.numericalGenus = 7 := by
  rw [exampleSemigroup390_def,
    AddSubmonoid.numericalGenus_closure_pair (by decide) (by decide) (by decide)]

theorem numericalFrobenius_exampleSemigroup390 : exampleSemigroup390.numericalFrobenius = 13 := by
  rw [show (13 : ℤ) = ((13 : ℕ) : ℤ) by rfl, AddSubmonoid.numericalFrobenius_eq_natCast_iff]
  refine ⟨?_, fun k hk ↦ (mem_exampleSemigroup390_iff k).mpr (Or.inr (by omega))⟩
  rw [mem_exampleSemigroup390_iff]
  simp

theorem numericalMultiplicity_exampleSemigroup390 :
    exampleSemigroup390.numericalMultiplicity = 3 := by
  apply le_antisymm
  · exact AddSubmonoid.numericalMultiplicity_le
      ((mem_exampleSemigroup390_iff 3).mpr (Or.inl (by simp))) (by decide)
  · have hmem := (mem_exampleSemigroup390_iff _).mp
      (AddSubmonoid.numericalMultiplicity_mem isNumericalSemigroup_exampleSemigroup390)
    have hpos := AddSubmonoid.numericalMultiplicity_pos isNumericalSemigroup_exampleSemigroup390
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega

theorem sixteen_notMem_minimalGenerators_exampleSemigroup390 :
    16 ∉ exampleSemigroup390.minimalGenerators := by
  rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
  rintro ⟨_, _, hnd⟩
  have h8 : 8 ∈ exampleSemigroup390 := (mem_exampleSemigroup390_iff 8).mpr (Or.inl (by simp))
  exact hnd 8 h8 8 h8 (by decide) (by decide) rfl

theorem minimalGenerators_exampleSemigroup390 :
    exampleSemigroup390.minimalGenerators = {3, 8} := by
  apply Set.Subset.antisymm
    (exampleSemigroup390.minimalGenerators_subset_of_closure_eq exampleSemigroup390_def.symm)
  rintro n (rfl | rfl)
  · rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
    refine ⟨(mem_exampleSemigroup390_iff 3).mpr (Or.inl (by simp)), by decide,
      fun a ha b hb hapos hbpos hab ↦ ?_⟩
    rw [mem_exampleSemigroup390_iff] at ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    omega
  · rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
    refine ⟨(mem_exampleSemigroup390_iff 8).mpr (Or.inl (by simp)), by decide,
      fun a ha b hb hapos hbpos hab ↦ ?_⟩
    rw [mem_exampleSemigroup390_iff] at ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    omega

theorem embeddingDimension_exampleSemigroup390 :
    exampleSemigroup390.embeddingDimension = 2 := by
  rw [AddSubmonoid.embeddingDimension_def, minimalGenerators_exampleSemigroup390,
    Set.ncard_pair (by decide : (3 : ℕ) ≠ 8)]

/-- Residue-minimum characterization of the Apéry set `Ap(S, n) = {0, w(1), ..., w(n - 1)}` for
`n ∈ S` with `0 < n`, where `w(i) = min {s ∈ S | s ≡ i (mod n)}`. -/
theorem aperySet_eq_insert_zero_sInf {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {n : ℕ}
    (hn : n ∈ S) (hn_pos : 0 < n) :
    S.aperySet n =
      insert 0 ((fun i ↦ sInf {s ∈ S | s ≡ i [MOD n]}) '' Set.Ico 1 n) := by
  ext w
  constructor
  · intro hw
    let r : Fin n := hS.aperySetEquivFin hn hn_pos ⟨w, hw⟩
    have hw_eq : w = sInf {s ∈ S | s ≡ r.1 [MOD n]} := by
      have hsymm := congr_arg Subtype.val ((hS.aperySetEquivFin hn hn_pos).symm_apply_apply ⟨w, hw⟩)
      rw [AddSubmonoid.IsNumericalSemigroup.aperySetEquivFin_symm_apply] at hsymm
      exact hsymm.symm
    rcases eq_or_ne r.1 0 with hr0 | hr0
    · left
      have h0 := hS.aperySetEquivFin_symm_zero hn hn_pos
      rw [AddSubmonoid.IsNumericalSemigroup.aperySetEquivFin_symm_apply] at h0
      dsimp only at h0
      rw [hw_eq, hr0, h0]
    · right
      exact ⟨r.1, ⟨Nat.pos_of_ne_zero hr0, r.2⟩, hw_eq.symm⟩
  · rintro (rfl | ⟨i, ⟨_, hi_lt⟩, rfl⟩)
    · exact S.zero_mem_aperySet hn_pos
    · exact ((hS.aperySetEquivFin hn hn_pos).symm ⟨i, hi_lt⟩).2

theorem aperySet_exampleSemigroup390_three :
    exampleSemigroup390.aperySet 3 = {0, 16, 8} := by
  rw [exampleSemigroup390_def, AddSubmonoid.aperySet_closure_pair (by decide : (3 : ℕ).Coprime 8)]
  ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩

theorem five_notMem_exampleSemigroup390 : 5 ∉ exampleSemigroup390 := by
  rw [mem_exampleSemigroup390_iff]
  simp

/-- Although `5 ∉ exampleSemigroup390`, the set of least elements of `exampleSemigroup390` across
the five residue classes modulo `5` is `{0, 6, 12, 3, 9}` (with `3` in residue class `3 mod 5`). -/
theorem residueMinima_exampleSemigroup390_five :
    ((fun i ↦ sInf {s ∈ exampleSemigroup390 | s ≡ i [MOD 5]}) '' Set.Iio 5) =
      {0, 6, 12, 3, 9} := by
  have hmin : ∀ i w, i < 5 → w ∈ exampleSemigroup390 → w ≡ i [MOD 5] →
      (∀ s ∈ ({0, 3, 6, 8, 9, 11, 12} : Set ℕ), s % 5 = i → w ≤ s) → w ≤ 14 →
        sInf {s ∈ exampleSemigroup390 | s ≡ i [MOD 5]} = w := by
    intro i w hi hw hwmod hsmall hw14
    refine IsLeast.csInf_eq ⟨⟨hw, hwmod⟩, fun s ⟨hs, hmod⟩ ↦ ?_⟩
    rcases (mem_exampleSemigroup390_iff s).mp hs with hs0 | hge
    · exact hsmall s hs0 (by rw [Nat.ModEq, Nat.mod_eq_of_lt hi] at hmod; omega)
    · omega
  have hw0 := hmin 0 0 (by decide) exampleSemigroup390.zero_mem rfl (by simp) (by decide)
  have hw1 := hmin 1 6 (by decide) ((mem_exampleSemigroup390_iff 6).mpr (Or.inl (by simp))) rfl
    (by rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl) h <;> omega) (by decide)
  have hw2 := hmin 2 12 (by decide) ((mem_exampleSemigroup390_iff 12).mpr (Or.inl (by simp))) rfl
    (by rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl) h <;> omega) (by decide)
  have hw3 := hmin 3 3 (by decide) ((mem_exampleSemigroup390_iff 3).mpr (Or.inl (by simp))) rfl
    (by rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl) h <;> omega) (by decide)
  have hw4 := hmin 4 9 (by decide) ((mem_exampleSemigroup390_iff 9).mpr (Or.inl (by simp))) rfl
    (by rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl) h <;> omega) (by decide)
  ext w
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> simp [hw0, hw1, hw2, hw3, hw4]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, hw0⟩
    · exact ⟨1, by decide, hw1⟩
    · exact ⟨2, by decide, hw2⟩
    · exact ⟨3, by decide, hw3⟩
    · exact ⟨4, by decide, hw4⟩

end MinimalGeneratorsAndExamples

end Papers.arxiv_2601_10227

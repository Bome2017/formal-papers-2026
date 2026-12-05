module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Monoid Compression Models

This module formalizes the mathematical definitions from Sections 2, 3, and 5 of
*Compression is all you need: Modeling Mathematics* (`arXiv:2603.20396v1`):

- **Free abelian monoid `A_n`**: modeled on `Fin n →₀ ℕ` with primitive generators
  `abelianGen i = Finsupp.single i 1`, primitive length `abelianLength w = ∑ i, w i`,
  balls `abelianBall n r`, spheres `abelianSphere n r`, augmented generating sets
  `abelianAugSet n M = abelianGenSet n ∪ M`, augmented balls `abelianAugBall n M s`,
  minimum representation length `abelianAugLength n M w`, and expansion function
  `abelianExpansion n M s : ℕ∞`.
- **Free monoid `F_n`**: modeled on `FreeMonoid (Fin n)` with primitive generators
  `freeGen i = FreeMonoid.of i`, word length `freeLength w = w.toList.length`,
  balls `freeBall n r`, spheres `freeSphere n r`, augmented generating sets
  `freeAugSet n M = freeGenSet n ∪ M`, augmented balls `freeAugBall n M s`,
  minimum representation length `freeAugLength n M w`, and expansion function
  `freeExpansion n M s : ℕ∞`.
- **Corpus compression & PageRank operators (Sections 3.5 & 5)**: wrapped length
  `|u|_{G' \ {u}}`, recursive monoid depth `abelianDepth`/`freeDepth`, reductive compression
  `T₀`, deductive compression `I₀`, and the biased PageRank transition operator `P(v, u)`.

## Main declarations

- `Papers.arxiv_2603_20396.abelianGen`, `abelianGenSet`, `abelianLength`,
  `abelianBall`, `abelianSphere`, `abelianAugSet`, `abelianAugBall`,
  `abelianAugLength`, `abelianExpansion`.
- `Papers.arxiv_2603_20396.freeGen`, `freeGenSet`, `freeLength`,
  `freeBall`, `freeSphere`, `freeAugSet`, `freeAugBall`,
  `freeAugLength`, `freeExpansion`.
- `Papers.arxiv_2603_20396.abelianWrappedLength`, `freeWrappedLength`,
  `abelianDepth`, `abelianDepth_def`, `freeDepth`, `freeDepth_def`,
  `reductiveCompression`, `deductiveCompression`, `pageRankTransition`.

## Source correspondence

- Section 2 (`\label{monoid_models_section}`, `arxiv_version.tex:332-349`):
  `abelianGen`, `abelianLength`, `abelianBall`, `abelianAugSet`, `abelianAugBall`,
  `abelianAugLength`, `abelianExpansion`, and their `free*` counterparts.
- Section 3.5 (`\label{sec:regime-discrimination}`, `arxiv_version.tex:1003-1016`):
  `abelianWrappedLength`, `freeWrappedLength`, `abelianDepth`, `freeDepth`.
- Section 5 (`\label{section_application_outlook}`, `arxiv_version.tex:1267-1315`):
  `reductiveCompression`, `deductiveCompression`, `pageRankTransition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20396

/-! ### 1. Free Abelian Monoid `A_n` (`Fin n →₀ ℕ`) -/

section AbelianMonoid

/-- The `i`-th primitive generator `a_i` of the free abelian monoid `A_n = Fin n →₀ ℕ`. -/
noncomputable def abelianGen {n : ℕ} (i : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single i 1

/-- Definitional unfolding of `abelianGen`. -/
theorem abelianGen_def {n : ℕ} (i : Fin n) :
    abelianGen i = Finsupp.single i 1 := rfl

/-- Evaluation of `abelianGen i` at coordinate `j`. -/
@[simp, grind =]
theorem abelianGen_apply {n : ℕ} (i j : Fin n) :
    abelianGen i j = if i = j then 1 else 0 :=
  Finsupp.single_apply

/-- Injectivity of `abelianGen`. -/
theorem abelianGen_injective (n : ℕ) : Function.Injective (@abelianGen n) := by
  intro i j h
  have hij : abelianGen i i = abelianGen j i := congrFun (congrArg DFunLike.coe h) i
  by_cases hji : j = i
  · exact hji.symm
  · simp [abelianGen_apply, hji] at hij

/-- The primitive generating set `G = {a_1, ..., a_n}` of `A_n`. -/
noncomputable def abelianGenSet (n : ℕ) : Set (Fin n →₀ ℕ) :=
  Set.range (@abelianGen n)

/-- Definitional unfolding of `abelianGenSet`. -/
theorem abelianGenSet_def (n : ℕ) :
    abelianGenSet n = Set.range (@abelianGen n) := rfl

/-- Membership in `abelianGenSet n`. -/
@[simp, grind =]
theorem mem_abelianGenSet_iff {n : ℕ} {w : Fin n →₀ ℕ} :
    w ∈ abelianGenSet n ↔ ∃ i : Fin n, abelianGen i = w :=
  Iff.rfl

/-- Primitive `G`-length `|w|_G = ∑ i, w i` of an element `w ∈ A_n`. -/
def abelianLength {n : ℕ} (w : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, w i

/-- Definitional unfolding of `abelianLength`. -/
theorem abelianLength_def {n : ℕ} (w : Fin n →₀ ℕ) :
    abelianLength w = ∑ i : Fin n, w i := rfl

@[simp, grind =]
theorem abelianLength_zero (n : ℕ) : abelianLength (0 : Fin n →₀ ℕ) = 0 := by
  simp [abelianLength]

@[simp, grind =]
theorem abelianLength_add {n : ℕ} (u v : Fin n →₀ ℕ) :
    abelianLength (u + v) = abelianLength u + abelianLength v := by
  simp [abelianLength, Finset.sum_add_distrib]

@[simp, grind =]
theorem abelianLength_smul {n : ℕ} (c : ℕ) (w : Fin n →₀ ℕ) :
    abelianLength (c • w) = c * abelianLength w := by
  simp [abelianLength, Finset.mul_sum]

@[simp, grind =]
theorem abelianLength_single {n : ℕ} (i : Fin n) (c : ℕ) :
    abelianLength (Finsupp.single i c) = c := by
  simp [abelianLength]

@[simp, grind =]
theorem abelianLength_abelianGen {n : ℕ} (i : Fin n) :
    abelianLength (abelianGen i) = 1 := by
  simp [abelianGen]

@[simp, grind =]
theorem abelianLength_list_sum {n : ℕ} (l : List (Fin n →₀ ℕ)) :
    abelianLength l.sum = (l.map abelianLength).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem abelianLength_eq_zero_iff {n : ℕ} {w : Fin n →₀ ℕ} :
    abelianLength w = 0 ↔ w = 0 := by
  simp only [abelianLength, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    DFunLike.ext_iff, Finsupp.coe_zero, Pi.zero_apply]

theorem coord_le_abelianLength {n : ℕ} (w : Fin n →₀ ℕ) (i : Fin n) :
    w i ≤ abelianLength w :=
  Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Every element `w ∈ A_n` decomposes as `∑ i, w i • abelianGen i`. -/
theorem eq_sum_smul_abelianGen {n : ℕ} (w : Fin n →₀ ℕ) :
    w = ∑ i : Fin n, w i • abelianGen i := by
  ext j
  simp [abelianGen, Finsupp.single_apply]

/-- Every element `w ∈ A_n` is the sum of a list of `abelianLength w` primitive generators. -/
theorem exists_list_abelianGen {n : ℕ} (w : Fin n →₀ ℕ) :
    ∃ l : List (Fin n →₀ ℕ),
      (∀ y ∈ l, y ∈ abelianGenSet n) ∧ l.sum = w ∧ l.length = abelianLength w := by
  refine ⟨(Finset.univ.toList).flatMap (fun i ↦ List.replicate (w i) (abelianGen i)), ?_, ?_, ?_⟩
  · intro y hy
    simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_replicate] at hy
    obtain ⟨i, _, rfl⟩ := hy
    exact ⟨i, rfl⟩
  · have hsum : ∀ s : Finset (Fin n),
        (s.toList.flatMap (fun i ↦ List.replicate (w i) (abelianGen i))).sum =
          ∑ i ∈ s, w i • abelianGen i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hperm := Finset.toList_insert ha
        rw [(hperm.flatMap fun _ _ ↦ List.Perm.refl _).sum_eq, List.flatMap_cons,
          List.sum_append, ih, Finset.sum_insert ha, List.sum_replicate]
    rw [hsum, ← eq_sum_smul_abelianGen]
  · have hlen : ∀ s : Finset (Fin n),
        (s.toList.flatMap (fun i ↦ List.replicate (w i) (abelianGen i))).length =
          ∑ i ∈ s, w i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hperm := Finset.toList_insert ha
        rw [(hperm.flatMap fun _ _ ↦ List.Perm.refl _).length_eq, List.flatMap_cons,
          List.length_append, ih, Finset.sum_insert ha, List.length_replicate]
    exact hlen Finset.univ

/-- The `G`-ball `B_G(r) = {w ∈ A_n : |w|_G ≤ r}` of radius `r`. -/
def abelianBall (n r : ℕ) : Set (Fin n →₀ ℕ) :=
  {w | abelianLength w ≤ r}

/-- Definitional unfolding of `abelianBall`. -/
theorem abelianBall_def (n r : ℕ) :
    abelianBall n r = {w | abelianLength w ≤ r} := rfl

@[simp, grind =]
theorem mem_abelianBall_iff {n r : ℕ} {w : Fin n →₀ ℕ} :
    w ∈ abelianBall n r ↔ abelianLength w ≤ r :=
  Iff.rfl

theorem abelianBall_mono {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    abelianBall n r₁ ⊆ abelianBall n r₂ :=
  fun _ hw ↦ le_trans hw hr

theorem zero_mem_abelianBall (n r : ℕ) : (0 : Fin n →₀ ℕ) ∈ abelianBall n r := by
  simp

/-- The `G`-sphere `S_r = {w ∈ A_n : |w|_G = r}` of radius `r`. -/
def abelianSphere (n r : ℕ) : Set (Fin n →₀ ℕ) :=
  {w | abelianLength w = r}

/-- Definitional unfolding of `abelianSphere`. -/
theorem abelianSphere_def (n r : ℕ) :
    abelianSphere n r = {w | abelianLength w = r} := rfl

@[simp, grind =]
theorem mem_abelianSphere_iff {n r : ℕ} {w : Fin n →₀ ℕ} :
    w ∈ abelianSphere n r ↔ abelianLength w = r :=
  Iff.rfl

theorem abelianSphere_subset_abelianBall (n r : ℕ) :
    abelianSphere n r ⊆ abelianBall n r :=
  fun _ hw ↦ le_of_eq hw

/-- The augmented generating set `G' = G ∪ M` in `A_n`. -/
noncomputable def abelianAugSet (n : ℕ) (M : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) :=
  abelianGenSet n ∪ M

/-- Definitional unfolding of `abelianAugSet`. -/
theorem abelianAugSet_def (n : ℕ) (M : Set (Fin n →₀ ℕ)) :
    abelianAugSet n M = abelianGenSet n ∪ M := rfl

@[simp, grind =]
theorem mem_abelianAugSet_iff {n : ℕ} {M : Set (Fin n →₀ ℕ)} {y : Fin n →₀ ℕ} :
    y ∈ abelianAugSet n M ↔ y ∈ abelianGenSet n ∨ y ∈ M :=
  Iff.rfl

theorem abelianGenSet_subset_abelianAugSet (n : ℕ) (M : Set (Fin n →₀ ℕ)) :
    abelianGenSet n ⊆ abelianAugSet n M :=
  Set.subset_union_left

/-- The `G'`-ball `B_{G'}(s)` of elements representable as a sum of at most `s` elements
of `G' = G ∪ M`. -/
def abelianAugBall (n : ℕ) (M : Set (Fin n →₀ ℕ)) (s : ℕ) : Set (Fin n →₀ ℕ) :=
  {w | ∃ l : List (Fin n →₀ ℕ),
    (∀ y ∈ l, y ∈ abelianAugSet n M) ∧ l.sum = w ∧ l.length ≤ s}

/-- Definitional unfolding of `abelianAugBall`. -/
theorem abelianAugBall_def (n : ℕ) (M : Set (Fin n →₀ ℕ)) (s : ℕ) :
    abelianAugBall n M s =
      {w | ∃ l : List (Fin n →₀ ℕ),
        (∀ y ∈ l, y ∈ abelianAugSet n M) ∧ l.sum = w ∧ l.length ≤ s} :=
  rfl

@[simp, grind =]
theorem mem_abelianAugBall_iff {n : ℕ} {M : Set (Fin n →₀ ℕ)} {s : ℕ} {w : Fin n →₀ ℕ} :
    w ∈ abelianAugBall n M s ↔
      ∃ l : List (Fin n →₀ ℕ),
        (∀ y ∈ l, y ∈ abelianAugSet n M) ∧ l.sum = w ∧ l.length ≤ s :=
  Iff.rfl

theorem abelianAugBall_mono {n : ℕ} {M : Set (Fin n →₀ ℕ)} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    abelianAugBall n M s₁ ⊆ abelianAugBall n M s₂ := by
  rintro w ⟨l, hl, hsum, hlen⟩
  exact ⟨l, hl, hsum, le_trans hlen hs⟩

theorem abelianBall_subset_abelianAugBall (n : ℕ) (M : Set (Fin n →₀ ℕ)) (s : ℕ) :
    abelianBall n s ⊆ abelianAugBall n M s := by
  intro w hw
  obtain ⟨l, hl, hsum, hlen⟩ := exists_list_abelianGen w
  exact ⟨l, fun y hy ↦ Or.inl (hl y hy), hsum, hlen.le.trans hw⟩

/-- Minimum `G'`-length `|w|_{G'}` needed to represent `w ∈ A_n` using `G' = G ∪ M`. -/
noncomputable def abelianAugLength (n : ℕ) (M : Set (Fin n →₀ ℕ)) (w : Fin n →₀ ℕ) : ℕ :=
  sInf {k : ℕ | ∃ l : List (Fin n →₀ ℕ),
    (∀ y ∈ l, y ∈ abelianAugSet n M) ∧ l.sum = w ∧ l.length = k}

/-- Definitional unfolding of `abelianAugLength`. -/
theorem abelianAugLength_def (n : ℕ) (M : Set (Fin n →₀ ℕ)) (w : Fin n →₀ ℕ) :
    abelianAugLength n M w =
      sInf {k : ℕ | ∃ l : List (Fin n →₀ ℕ),
        (∀ y ∈ l, y ∈ abelianAugSet n M) ∧ l.sum = w ∧ l.length = k} :=
  rfl

theorem abelianAugLength_spec (n : ℕ) (M : Set (Fin n →₀ ℕ)) (w : Fin n →₀ ℕ) :
    ∃ l : List (Fin n →₀ ℕ),
      (∀ y ∈ l, y ∈ abelianAugSet n M) ∧ l.sum = w ∧ l.length = abelianAugLength n M w := by
  obtain ⟨l₀, hl₀, hsum₀, hlen₀⟩ := exists_list_abelianGen w
  have hne : {k : ℕ | ∃ l : List (Fin n →₀ ℕ),
      (∀ y ∈ l, y ∈ abelianAugSet n M) ∧ l.sum = w ∧ l.length = k}.Nonempty :=
    ⟨abelianLength w, l₀, fun y hy ↦ Or.inl (hl₀ y hy), hsum₀, hlen₀⟩
  exact Nat.sInf_mem hne

theorem abelianAugLength_le_of_rep {n : ℕ} {M : Set (Fin n →₀ ℕ)} {w : Fin n →₀ ℕ}
    {l : List (Fin n →₀ ℕ)} (hl : ∀ y ∈ l, y ∈ abelianAugSet n M) (hsum : l.sum = w) :
    abelianAugLength n M w ≤ l.length :=
  Nat.sInf_le ⟨l, hl, hsum, rfl⟩

theorem mem_abelianAugBall_iff_abelianAugLength_le {n : ℕ} {M : Set (Fin n →₀ ℕ)} {s : ℕ}
    {w : Fin n →₀ ℕ} :
    w ∈ abelianAugBall n M s ↔ abelianAugLength n M w ≤ s := by
  constructor
  · rintro ⟨l, hl, hsum, hlen⟩
    exact (abelianAugLength_le_of_rep hl hsum).trans hlen
  · intro hle
    obtain ⟨l, hl, hsum, hlen⟩ := abelianAugLength_spec n M w
    exact ⟨l, hl, hsum, hlen ▸ hle⟩

theorem abelianAugLength_le_abelianLength (n : ℕ) (M : Set (Fin n →₀ ℕ)) (w : Fin n →₀ ℕ) :
    abelianAugLength n M w ≤ abelianLength w := by
  obtain ⟨l, hl, hsum, hlen⟩ := exists_list_abelianGen w
  exact hlen ▸ abelianAugLength_le_of_rep (fun y hy ↦ Or.inl (hl y hy)) hsum

@[simp, grind =]
theorem abelianAugLength_zero (n : ℕ) (M : Set (Fin n →₀ ℕ)) :
    abelianAugLength n M 0 = 0 := by
  have h := abelianAugLength_le_abelianLength n M 0
  simpa using h

theorem abelianAugLength_add_le (n : ℕ) (M : Set (Fin n →₀ ℕ)) (u v : Fin n →₀ ℕ) :
    abelianAugLength n M (u + v) ≤ abelianAugLength n M u + abelianAugLength n M v := by
  obtain ⟨lu, hlu, hsumu, hlenu⟩ := abelianAugLength_spec n M u
  obtain ⟨lv, hlv, hsumv, hlenv⟩ := abelianAugLength_spec n M v
  have hrep := abelianAugLength_le_of_rep (l := lu ++ lv) (M := M) (w := u + v)
    (fun y hy ↦ (List.mem_append.mp hy).elim (hlu y) (hlv y))
    (by simp [hsumu, hsumv])
  simpa [hlenu, hlenv] using hrep

/-- The expansion function `f_{G'}(s) = sup {r ∈ ℕ : B_G(r) ⊆ B_{G'}(s)} ∈ ℕ∞` for `A_n`. -/
noncomputable def abelianExpansion (n : ℕ) (M : Set (Fin n →₀ ℕ)) (s : ℕ) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : abelianBall n r ⊆ abelianAugBall n M s), (r : ℕ∞)

/-- Definitional unfolding of `abelianExpansion`. -/
theorem abelianExpansion_def (n : ℕ) (M : Set (Fin n →₀ ℕ)) (s : ℕ) :
    abelianExpansion n M s =
      ⨆ (r : ℕ) (_ : abelianBall n r ⊆ abelianAugBall n M s), (r : ℕ∞) :=
  rfl

theorem natCast_le_abelianExpansion_of_subset {n s r : ℕ} {M : Set (Fin n →₀ ℕ)}
    (hr : abelianBall n r ⊆ abelianAugBall n M s) :
    (r : ℕ∞) ≤ abelianExpansion n M s :=
  le_iSup₂ (f := fun r (_ : abelianBall n r ⊆ abelianAugBall n M s) ↦ (r : ℕ∞)) r hr

theorem abelianExpansion_le_of_not_subset {n s R : ℕ} {M : Set (Fin n →₀ ℕ)}
    (hR : ¬ abelianBall n R ⊆ abelianAugBall n M s) :
    abelianExpansion n M s ≤ R := by
  refine iSup₂_le fun r hr ↦ ?_
  have hrlt : r < R := by
    by_contra hge
    exact hR ((abelianBall_mono (Nat.not_lt.mp hge)).trans hr)
  exact Nat.cast_le.mpr hrlt.le

theorem abelianExpansion_lt_of_not_subset {n s R : ℕ} {M : Set (Fin n →₀ ℕ)}
    (hR : ¬ abelianBall n R ⊆ abelianAugBall n M s) :
    abelianExpansion n M s < R := by
  refine lt_of_le_of_ne (abelianExpansion_le_of_not_subset hR) ?_
  intro heq
  obtain ⟨r, hr, hreq⟩ :
      ∃ r, ∃ (_ : abelianBall n r ⊆ abelianAugBall n M s), (r : ℕ∞) = (R : ℕ∞) := by
    by_contra hnone
    push Not at hnone
    have hle : abelianExpansion n M s ≤ (R - 1 : ℕ) := by
      refine iSup₂_le fun r hr ↦ ?_
      have hne : r ≠ R := fun h ↦ hnone r hr (by simp [h])
      have hleR : r ≤ R := by
        by_contra hgt
        have hlt : R < r := Nat.lt_of_not_ge hgt
        exact hR ((abelianBall_mono hlt.le).trans hr)
      exact Nat.cast_le.mpr (by omega)
    rw [heq] at hle
    have hR0 : R = 0 := by
      have := Nat.cast_le.mp hle
      omega
    subst hR0
    exact hR ((abelianBall_mono (Nat.zero_le s)).trans
      (abelianBall_subset_abelianAugBall n M s))
  rw [Nat.cast_inj] at hreq
  exact hR (hreq ▸ hr)

theorem abelianExpansion_eq_top_iff {n s : ℕ} {M : Set (Fin n →₀ ℕ)} :
    abelianExpansion n M s = ⊤ ↔ ∀ r : ℕ, abelianBall n r ⊆ abelianAugBall n M s := by
  constructor
  · intro htop r
    by_contra hnot
    have hlt := abelianExpansion_lt_of_not_subset hnot
    rw [htop] at hlt
    exact not_top_lt hlt
  · intro hall
    rw [eq_top_iff]
    refine le_of_forall_lt fun x hx ↦ ?_
    lift x to ℕ using hx.ne
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self x))
      (natCast_le_abelianExpansion_of_subset (hall (x + 1)))

theorem natCast_le_abelianExpansion {n s : ℕ} (M : Set (Fin n →₀ ℕ)) :
    (s : ℕ∞) ≤ abelianExpansion n M s :=
  natCast_le_abelianExpansion_of_subset (abelianBall_subset_abelianAugBall n M s)

end AbelianMonoid

/-! ### 2. Free Non-Abelian Monoid `F_n` (`FreeMonoid (Fin n)`) -/

section FreeMonoidSection

/-- The `i`-th primitive generator `a_i` of the free monoid `F_n = FreeMonoid (Fin n)`. -/
def freeGen {n : ℕ} (i : Fin n) : FreeMonoid (Fin n) :=
  FreeMonoid.of i

/-- Definitional unfolding of `freeGen`. -/
theorem freeGen_def {n : ℕ} (i : Fin n) :
    freeGen i = FreeMonoid.of i := rfl

theorem freeGen_injective (n : ℕ) : Function.Injective (@freeGen n) :=
  FreeMonoid.of_injective

/-- The primitive generating set `G = {a_1, ..., a_n}` of `F_n`. -/
def freeGenSet (n : ℕ) : Set (FreeMonoid (Fin n)) :=
  Set.range (@freeGen n)

/-- Definitional unfolding of `freeGenSet`. -/
theorem freeGenSet_def (n : ℕ) :
    freeGenSet n = Set.range (@freeGen n) := rfl

@[simp, grind =]
theorem mem_freeGenSet_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    w ∈ freeGenSet n ↔ ∃ i : Fin n, freeGen i = w :=
  Iff.rfl

/-- Primitive word length `|w|_G` in `F_n = FreeMonoid (Fin n)`. -/
def freeLength {n : ℕ} (w : FreeMonoid (Fin n)) : ℕ :=
  w.toList.length

/-- Definitional unfolding of `freeLength`. -/
theorem freeLength_def {n : ℕ} (w : FreeMonoid (Fin n)) :
    freeLength w = w.toList.length := rfl

@[simp, grind =]
theorem freeLength_one (n : ℕ) : freeLength (1 : FreeMonoid (Fin n)) = 0 := rfl

@[simp, grind =]
theorem freeLength_mul {n : ℕ} (u v : FreeMonoid (Fin n)) :
    freeLength (u * v) = freeLength u + freeLength v := by
  simp [freeLength]

@[simp, grind =]
theorem freeLength_freeGen {n : ℕ} (i : Fin n) :
    freeLength (freeGen i) = 1 := rfl

@[simp, grind =]
theorem freeLength_ofList {n : ℕ} (l : List (Fin n)) :
    freeLength (FreeMonoid.ofList l) = l.length := rfl

@[simp, grind =]
theorem freeLength_list_prod {n : ℕ} (l : List (FreeMonoid (Fin n))) :
    freeLength l.prod = (l.map freeLength).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem freeLength_eq_zero_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    freeLength w = 0 ↔ w = 1 := by
  simp [freeLength, FreeMonoid.ext_iff]

/-- Every element `w ∈ F_n` is the product of `w.toList.map freeGen`. -/
theorem prod_map_freeGen {n : ℕ} (w : FreeMonoid (Fin n)) :
    (w.toList.map freeGen).prod = w := by
  ext1
  induction w.toList with
  | nil => rfl
  | cons x xs ih => simp [freeGen, ih]

/-- The `G`-ball `B_G(r) = {w ∈ F_n : |w|_G ≤ r}` of radius `r`. -/
def freeBall (n r : ℕ) : Set (FreeMonoid (Fin n)) :=
  {w | freeLength w ≤ r}

/-- Definitional unfolding of `freeBall`. -/
theorem freeBall_def (n r : ℕ) :
    freeBall n r = {w | freeLength w ≤ r} := rfl

@[simp, grind =]
theorem mem_freeBall_iff {n r : ℕ} {w : FreeMonoid (Fin n)} :
    w ∈ freeBall n r ↔ freeLength w ≤ r :=
  Iff.rfl

theorem freeBall_mono {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    freeBall n r₁ ⊆ freeBall n r₂ :=
  fun _ hw ↦ le_trans hw hr

theorem one_mem_freeBall (n r : ℕ) : (1 : FreeMonoid (Fin n)) ∈ freeBall n r := by
  simp

/-- The `G`-sphere `S_r = {w ∈ F_n : |w|_G = r}` of radius `r`. -/
def freeSphere (n r : ℕ) : Set (FreeMonoid (Fin n)) :=
  {w | freeLength w = r}

/-- Definitional unfolding of `freeSphere`. -/
theorem freeSphere_def (n r : ℕ) :
    freeSphere n r = {w | freeLength w = r} := rfl

@[simp, grind =]
theorem mem_freeSphere_iff {n r : ℕ} {w : FreeMonoid (Fin n)} :
    w ∈ freeSphere n r ↔ freeLength w = r :=
  Iff.rfl

theorem freeSphere_subset_freeBall (n r : ℕ) :
    freeSphere n r ⊆ freeBall n r :=
  fun _ hw ↦ le_of_eq hw

/-- The augmented generating set `G' = G ∪ M` in `F_n`. -/
def freeAugSet (n : ℕ) (M : Set (FreeMonoid (Fin n))) : Set (FreeMonoid (Fin n)) :=
  freeGenSet n ∪ M

/-- Definitional unfolding of `freeAugSet`. -/
theorem freeAugSet_def (n : ℕ) (M : Set (FreeMonoid (Fin n))) :
    freeAugSet n M = freeGenSet n ∪ M := rfl

@[simp, grind =]
theorem mem_freeAugSet_iff {n : ℕ} {M : Set (FreeMonoid (Fin n))} {y : FreeMonoid (Fin n)} :
    y ∈ freeAugSet n M ↔ y ∈ freeGenSet n ∨ y ∈ M :=
  Iff.rfl

/-- The `G'`-ball `B_{G'}(s)` of elements representable as a product of at most `s` elements
of `G' = G ∪ M`. -/
def freeAugBall (n : ℕ) (M : Set (FreeMonoid (Fin n))) (s : ℕ) : Set (FreeMonoid (Fin n)) :=
  {w | ∃ l : List (FreeMonoid (Fin n)),
    (∀ y ∈ l, y ∈ freeAugSet n M) ∧ l.prod = w ∧ l.length ≤ s}

/-- Definitional unfolding of `freeAugBall`. -/
theorem freeAugBall_def (n : ℕ) (M : Set (FreeMonoid (Fin n))) (s : ℕ) :
    freeAugBall n M s =
      {w | ∃ l : List (FreeMonoid (Fin n)),
        (∀ y ∈ l, y ∈ freeAugSet n M) ∧ l.prod = w ∧ l.length ≤ s} :=
  rfl

@[simp, grind =]
theorem mem_freeAugBall_iff {n : ℕ} {M : Set (FreeMonoid (Fin n))} {s : ℕ}
    {w : FreeMonoid (Fin n)} :
    w ∈ freeAugBall n M s ↔
      ∃ l : List (FreeMonoid (Fin n)),
        (∀ y ∈ l, y ∈ freeAugSet n M) ∧ l.prod = w ∧ l.length ≤ s :=
  Iff.rfl

theorem freeAugBall_mono {n : ℕ} {M : Set (FreeMonoid (Fin n))} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    freeAugBall n M s₁ ⊆ freeAugBall n M s₂ := by
  rintro w ⟨l, hl, hprod, hlen⟩
  exact ⟨l, hl, hprod, le_trans hlen hs⟩

theorem freeBall_subset_freeAugBall (n : ℕ) (M : Set (FreeMonoid (Fin n))) (s : ℕ) :
    freeBall n s ⊆ freeAugBall n M s := by
  intro w hw
  refine ⟨w.toList.map freeGen, ?_, prod_map_freeGen w, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl ⟨i, rfl⟩
  · simpa [freeLength] using hw

/-- Minimum `G'`-length `|w|_{G'}` needed to represent `w ∈ F_n` using `G' = G ∪ M`. -/
noncomputable def freeAugLength (n : ℕ) (M : Set (FreeMonoid (Fin n)))
    (w : FreeMonoid (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ l : List (FreeMonoid (Fin n)),
    (∀ y ∈ l, y ∈ freeAugSet n M) ∧ l.prod = w ∧ l.length = k}

/-- Definitional unfolding of `freeAugLength`. -/
theorem freeAugLength_def (n : ℕ) (M : Set (FreeMonoid (Fin n))) (w : FreeMonoid (Fin n)) :
    freeAugLength n M w =
      sInf {k : ℕ | ∃ l : List (FreeMonoid (Fin n)),
        (∀ y ∈ l, y ∈ freeAugSet n M) ∧ l.prod = w ∧ l.length = k} :=
  rfl

theorem freeAugLength_spec (n : ℕ) (M : Set (FreeMonoid (Fin n))) (w : FreeMonoid (Fin n)) :
    ∃ l : List (FreeMonoid (Fin n)),
      (∀ y ∈ l, y ∈ freeAugSet n M) ∧ l.prod = w ∧ l.length = freeAugLength n M w := by
  have hne : {k : ℕ | ∃ l : List (FreeMonoid (Fin n)),
      (∀ y ∈ l, y ∈ freeAugSet n M) ∧ l.prod = w ∧ l.length = k}.Nonempty := by
    refine ⟨freeLength w, w.toList.map freeGen, ?_, prod_map_freeGen w, ?_⟩
    · intro y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact Or.inl ⟨i, rfl⟩
    · simp [freeLength]
  exact Nat.sInf_mem hne

theorem freeAugLength_le_of_rep {n : ℕ} {M : Set (FreeMonoid (Fin n))} {w : FreeMonoid (Fin n)}
    {l : List (FreeMonoid (Fin n))} (hl : ∀ y ∈ l, y ∈ freeAugSet n M) (hprod : l.prod = w) :
    freeAugLength n M w ≤ l.length :=
  Nat.sInf_le ⟨l, hl, hprod, rfl⟩

theorem mem_freeAugBall_iff_freeAugLength_le {n : ℕ} {M : Set (FreeMonoid (Fin n))} {s : ℕ}
    {w : FreeMonoid (Fin n)} :
    w ∈ freeAugBall n M s ↔ freeAugLength n M w ≤ s := by
  constructor
  · rintro ⟨l, hl, hprod, hlen⟩
    exact (freeAugLength_le_of_rep hl hprod).trans hlen
  · intro hle
    obtain ⟨l, hl, hprod, hlen⟩ := freeAugLength_spec n M w
    exact ⟨l, hl, hprod, hlen ▸ hle⟩

theorem freeAugLength_le_freeLength (n : ℕ) (M : Set (FreeMonoid (Fin n)))
    (w : FreeMonoid (Fin n)) :
    freeAugLength n M w ≤ freeLength w := by
  have h := freeAugLength_le_of_rep (M := M) (w := w) (l := w.toList.map freeGen)
    (fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact Or.inl ⟨i, rfl⟩)
    (prod_map_freeGen w)
  simpa [freeLength] using h

@[simp, grind =]
theorem freeAugLength_one (n : ℕ) (M : Set (FreeMonoid (Fin n))) :
    freeAugLength n M 1 = 0 := by
  have h := freeAugLength_le_freeLength n M 1
  simpa using h

theorem freeAugLength_mul_le (n : ℕ) (M : Set (FreeMonoid (Fin n)))
    (u v : FreeMonoid (Fin n)) :
    freeAugLength n M (u * v) ≤ freeAugLength n M u + freeAugLength n M v := by
  obtain ⟨lu, hlu, hprodu, hlenu⟩ := freeAugLength_spec n M u
  obtain ⟨lv, hlv, hprodv, hlenv⟩ := freeAugLength_spec n M v
  have hrep := freeAugLength_le_of_rep (l := lu ++ lv) (M := M) (w := u * v)
    (fun y hy ↦ (List.mem_append.mp hy).elim (hlu y) (hlv y))
    (by simp [hprodu, hprodv])
  simpa [hlenu, hlenv] using hrep

/-- The expansion function `f_{G'}(s) = sup {r ∈ ℕ : B_G(r) ⊆ B_{G'}(s)} ∈ ℕ∞` for `F_n`. -/
noncomputable def freeExpansion (n : ℕ) (M : Set (FreeMonoid (Fin n))) (s : ℕ) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : freeBall n r ⊆ freeAugBall n M s), (r : ℕ∞)

/-- Definitional unfolding of `freeExpansion`. -/
theorem freeExpansion_def (n : ℕ) (M : Set (FreeMonoid (Fin n))) (s : ℕ) :
    freeExpansion n M s =
      ⨆ (r : ℕ) (_ : freeBall n r ⊆ freeAugBall n M s), (r : ℕ∞) :=
  rfl

theorem natCast_le_freeExpansion_of_subset {n s r : ℕ} {M : Set (FreeMonoid (Fin n))}
    (hr : freeBall n r ⊆ freeAugBall n M s) :
    (r : ℕ∞) ≤ freeExpansion n M s :=
  le_iSup₂ (f := fun r (_ : freeBall n r ⊆ freeAugBall n M s) ↦ (r : ℕ∞)) r hr

theorem freeExpansion_le_of_not_subset {n s R : ℕ} {M : Set (FreeMonoid (Fin n))}
    (hR : ¬ freeBall n R ⊆ freeAugBall n M s) :
    freeExpansion n M s ≤ R := by
  refine iSup₂_le fun r hr ↦ ?_
  have hrlt : r < R := by
    by_contra hge
    exact hR ((freeBall_mono (Nat.not_lt.mp hge)).trans hr)
  exact Nat.cast_le.mpr hrlt.le

theorem freeExpansion_lt_of_not_subset {n s R : ℕ} {M : Set (FreeMonoid (Fin n))}
    (hR : ¬ freeBall n R ⊆ freeAugBall n M s) :
    freeExpansion n M s < R := by
  refine lt_of_le_of_ne (freeExpansion_le_of_not_subset hR) ?_
  intro heq
  obtain ⟨r, hr, hreq⟩ :
      ∃ r, ∃ (_ : freeBall n r ⊆ freeAugBall n M s), (r : ℕ∞) = (R : ℕ∞) := by
    by_contra hnone
    push Not at hnone
    have hle : freeExpansion n M s ≤ (R - 1 : ℕ) := by
      refine iSup₂_le fun r hr ↦ ?_
      have hne : r ≠ R := fun h ↦ hnone r hr (by simp [h])
      have hleR : r ≤ R := by
        by_contra hgt
        have hlt : R < r := Nat.lt_of_not_ge hgt
        exact hR ((freeBall_mono hlt.le).trans hr)
      exact Nat.cast_le.mpr (by omega)
    rw [heq] at hle
    have hR0 : R = 0 := by
      have := Nat.cast_le.mp hle
      omega
    subst hR0
    exact hR ((freeBall_mono (Nat.zero_le s)).trans (freeBall_subset_freeAugBall n M s))
  rw [Nat.cast_inj] at hreq
  exact hR (hreq ▸ hr)

theorem natCast_le_freeExpansion {n s : ℕ} (M : Set (FreeMonoid (Fin n))) :
    (s : ℕ∞) ≤ freeExpansion n M s :=
  natCast_le_freeExpansion_of_subset (freeBall_subset_freeAugBall n M s)

end FreeMonoidSection

/-! ### 3. Wrapped Length, Depth, and Corpus Compression Metrics (Sections 3.5 & 5) -/

section CompressionMetrics

/-- Wrapped length `|u|_{G' \ {u}}` in `A_n`: minimum number of generators from
`G ∪ (M \ {u})` needed to represent `u`. -/
noncomputable def abelianWrappedLength (n : ℕ) (M : Set (Fin n →₀ ℕ)) (u : Fin n →₀ ℕ) : ℕ :=
  abelianAugLength n (M \ {u}) u

/-- Definitional unfolding of `abelianWrappedLength`. -/
theorem abelianWrappedLength_def (n : ℕ) (M : Set (Fin n →₀ ℕ)) (u : Fin n →₀ ℕ) :
    abelianWrappedLength n M u = abelianAugLength n (M \ {u}) u :=
  rfl

/-- Wrapped length `|u|_{G' \ {u}}` in `F_n`: minimum number of generators from
`G ∪ (M \ {u})` needed to represent `u`. -/
noncomputable def freeWrappedLength (n : ℕ) (M : Set (FreeMonoid (Fin n)))
    (u : FreeMonoid (Fin n)) : ℕ :=
  freeAugLength n (M \ {u}) u

/-- Definitional unfolding of `freeWrappedLength`. -/
theorem freeWrappedLength_def (n : ℕ) (M : Set (FreeMonoid (Fin n))) (u : FreeMonoid (Fin n)) :
    freeWrappedLength n M u = freeAugLength n (M \ {u}) u :=
  rfl

/-- Recursive monoid depth on `A_n` defined by well-founded recursion on `abelianLength u`:
primitives `u ∈ G` (and `0`) have depth `0`, while any other element has depth
`1 + max {depth v : v ∈ M \ {u} appears in an optimal representation of u in G' \ {u}}`. -/
noncomputable def abelianDepth (n : ℕ) (M : Set (Fin n →₀ ℕ)) : (Fin n →₀ ℕ) → ℕ
  | u => by
    classical
    exact if u ∈ abelianGenSet n ∨ abelianLength u = 0 then
      0
    else
      let l := Classical.choose (abelianAugLength_spec n (M \ {u}) u)
      1 + l.foldr (fun v acc ↦
        if hv : v ∈ M \ {u} ∧ abelianLength v < abelianLength u then
          max (abelianDepth n M v) acc
        else acc) 0
termination_by u => abelianLength u
decreasing_by
  exact hv.2

/-- Definitional unfolding of `abelianDepth`. -/
theorem abelianDepth_def (n : ℕ) (M : Set (Fin n →₀ ℕ)) (u : Fin n →₀ ℕ) :
    abelianDepth n M u =
      by
        classical
        exact if u ∈ abelianGenSet n ∨ abelianLength u = 0 then
          0
        else
          let l := Classical.choose (abelianAugLength_spec n (M \ {u}) u)
          1 + l.foldr (fun v acc ↦
            if _ : v ∈ M \ {u} ∧ abelianLength v < abelianLength u then
              max (abelianDepth n M v) acc
            else acc) 0 :=
  abelianDepth.eq_1 n M u

/-- Recursive monoid depth on `F_n` defined by well-founded recursion on `freeLength u`. -/
noncomputable def freeDepth (n : ℕ) (M : Set (FreeMonoid (Fin n))) : FreeMonoid (Fin n) → ℕ
  | u => by
    classical
    exact if u ∈ freeGenSet n ∨ freeLength u = 0 then
      0
    else
      let l := Classical.choose (freeAugLength_spec n (M \ {u}) u)
      1 + l.foldr (fun v acc ↦
        if hv : v ∈ M \ {u} ∧ freeLength v < freeLength u then
          max (freeDepth n M v) acc
        else acc) 0
termination_by u => freeLength u
decreasing_by
  exact hv.2

/-- Definitional unfolding of `freeDepth`. -/
theorem freeDepth_def (n : ℕ) (M : Set (FreeMonoid (Fin n))) (u : FreeMonoid (Fin n)) :
    freeDepth n M u =
      by
        classical
        exact if u ∈ freeGenSet n ∨ freeLength u = 0 then
          0
        else
          let l := Classical.choose (freeAugLength_spec n (M \ {u}) u)
          1 + l.foldr (fun v acc ↦
            if _ : v ∈ M \ {u} ∧ freeLength v < freeLength u then
              max (freeDepth n M v) acc
            else acc) 0 :=
  freeDepth.eq_1 n M u

/-- Reductive compression `T₀(u) = (|S|_G + |B|_G) / (|S|_{G'\{u}} + |B|_{G'\{u}})`. -/
noncomputable def reductiveCompression
    (unwrappedStmt unwrappedBody wrappedStmt wrappedBody : ℝ) : ℝ :=
  (unwrappedStmt + unwrappedBody) / (wrappedStmt + wrappedBody)

/-- Definitional unfolding of `reductiveCompression`. -/
theorem reductiveCompression_def
    (unwrappedStmt unwrappedBody wrappedStmt wrappedBody : ℝ) :
    reductiveCompression unwrappedStmt unwrappedBody wrappedStmt wrappedBody =
      (unwrappedStmt + unwrappedBody) / (wrappedStmt + wrappedBody) :=
  rfl

/-- Deductive compression ("interest") `I₀(u) = |B|_{G'\{u}} / |S|_{G'\{u}}`. -/
noncomputable def deductiveCompression (wrappedStmt wrappedBody : ℝ) : ℝ :=
  wrappedBody / wrappedStmt

/-- Definitional unfolding of `deductiveCompression`. -/
theorem deductiveCompression_def (wrappedStmt wrappedBody : ℝ) :
    deductiveCompression wrappedStmt wrappedBody = wrappedBody / wrappedStmt :=
  rfl

/-- Biased PageRank transition matrix entry
`P(v, u) = α * w(u, v) / W(u) + (1 - α) * J₀(v) / Z`. -/
noncomputable def pageRankTransition {V : Type*} [Fintype V]
    (w : V → V → ℝ) (J₀ : V → ℝ) (α : ℝ) (v u : V) : ℝ :=
  α * (w u v / ∑ x : V, w u x) + (1 - α) * (J₀ v / ∑ x : V, J₀ x)

/-- Definitional unfolding of `pageRankTransition`. -/
theorem pageRankTransition_def {V : Type*} [Fintype V]
    (w : V → V → ℝ) (J₀ : V → ℝ) (α : ℝ) (v u : V) :
    pageRankTransition w J₀ α v u =
      α * (w u v / ∑ x : V, w u x) + (1 - α) * (J₀ v / ∑ x : V, J₀ x) :=
  rfl

end CompressionMetrics

end Papers.arxiv_2603_20396

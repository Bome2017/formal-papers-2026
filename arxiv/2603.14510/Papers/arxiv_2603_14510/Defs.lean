module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marques, Melvyn B. Nathanson,
   "Arithmetical structure of sumset intersections", arXiv:2603.14510,
   https://arxiv.org/abs/2603.14510. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetIntersection

import Mathlib.Tactic.Linarith

/-!
# Definitions and Elementary Observations on Sumset Intersections

Core definitions and Section 1 elementary observations from Diego Marques and Melvyn B. Nathanson,
*Arithmetical structure of sumset intersections* (`arXiv:2603.14510`), built on top of
`PaperLib.Combinatorics.Additive.SumsetIntersection`:

1. **Sumset intersection set (`sumsetInterSet`)**: for a sequence `A_q : ℕ+ → Set X` in an
   additive magma `X`, the set of orders `h : ℕ+` at which `h`-fold sumset formation commutes
   with the intersection: `Set.iterAdd h (⋂ q, A_q q) = ⋂ q, Set.iterAdd h (A_q q)`.
2. **Decreasing, asymptotically strictly decreasing, and eventually constant sequences**:
   equivalence between `StrictAnti A_q` and `Antitone A_q ∧ ∀ q, A_q q ≠ A_q (q + 1)`, and
   equivalence between non-asymptotically-strictly-decreasing antitone sequences and eventually
   constant sequences (`IsEventuallyConstant`).
3. **Elementary Section 1 observations**: `1 ∈ sumsetInterSet A_q`, membership equivalence via
   the reverse inclusion, `sumsetInterSet A_q = Set.univ` for eventually constant decreasing
   sequences, `Set.iterAdd h A = {x | 0 < Set.iterAddRepCount A h x}`, and infinite ambient
   representations in `ℤ` for `h ≥ 2`.
4. **Uniformly bounded below sequences (`IsUniformlyBoundedBelow`)** and **congruence intervals
   (`congClass`, `congInterval`)** used in Sections 1 and 2.

## Main declarations

* `Papers.arxiv_2603_14510.sumsetInterSet`
* `Papers.arxiv_2603_14510.IsEventuallyConstant`
* `Papers.arxiv_2603_14510.IsUniformlyBoundedBelow`
* `Papers.arxiv_2603_14510.congClass`, `Papers.arxiv_2603_14510.congInterval`
* `Papers.arxiv_2603_14510.strictAnti_iff_antitone_ne_succ`
* `Papers.arxiv_2603_14510.antitone_not_isAsympStrictAnti_iff_isEventuallyConstant`
* `Papers.arxiv_2603_14510.one_mem_sumsetInterSet`
* `Papers.arxiv_2603_14510.sumsetInterSet_eq_univ_of_isEventuallyConstant`
* `Papers.arxiv_2603_14510.iterAdd_eq_setOf_iterAddRepCount_pos`
* `Papers.arxiv_2603_14510.iterAddRepCount_univ_int_eq_top`

## Source correspondence

* Section 1 (lines 220–273, 307–309) and Section 2 (lines 352–355) of
  `Sumset_intersection_problems-Marques.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14510

open Filter

section DecreasingSequences

/-- A sequence `f : ℕ+ → α` is *eventually constant* if there exists `q₀ : ℕ+` such that
`f q = f q₀` for all `q ≥ q₀`. -/
@[expose] def IsEventuallyConstant {α : Type*} (f : ℕ+ → α) : Prop :=
  ∃ q₀ : ℕ+, ∀ q ≥ q₀, f q = f q₀

/-- Definitional unfolding of `IsEventuallyConstant`. -/
theorem isEventuallyConstant_def {α : Type*} (f : ℕ+ → α) :
    IsEventuallyConstant f = ∃ q₀ : ℕ+, ∀ q ≥ q₀, f q = f q₀ :=
  rfl

/-- Logical characterization of `IsEventuallyConstant`. -/
@[simp, grind =]
theorem isEventuallyConstant_iff {α : Type*} {f : ℕ+ → α} :
    IsEventuallyConstant f ↔ ∃ q₀ : ℕ+, ∀ q ≥ q₀, f q = f q₀ :=
  Iff.rfl

/-- An antitone sequence `f : ℕ+ → α` is strictly decreasing if and only if
`f q ≠ f (q + 1)` for all `q : ℕ+`. -/
theorem strictAnti_iff_antitone_ne_succ {α : Type*} [PartialOrder α] {f : ℕ+ → α} :
    StrictAnti f ↔ Antitone f ∧ ∀ q : ℕ+, f q ≠ f (q + 1) := by
  refine ⟨fun hf ↦ ⟨hf.antitone, fun q ↦ (hf (PNat.lt_add_right q 1)).ne'⟩, ?_⟩
  rintro ⟨hanti, hne⟩ p q hpq
  have hp1_le_q : p + 1 ≤ q := PNat.add_one_le_iff.mpr hpq
  have hlt : f (p + 1) < f p := lt_of_le_of_ne (hanti (PNat.lt_add_right p 1).le) (hne p).symm
  exact lt_of_le_of_lt (hanti hp1_le_q) hlt

/-- A decreasing sequence `f : ℕ+ → α` fails to be asymptotically strictly decreasing if and only
if it is eventually constant. -/
theorem antitone_not_isAsympStrictAnti_iff_isEventuallyConstant {α : Type*} [PartialOrder α]
    {f : ℕ+ → α} (hanti : Antitone f) :
    ¬ Filter.IsAsympStrictAnti f ↔ IsEventuallyConstant f := by
  rw [Filter.isAsympStrictAnti_iff_not_eventually_const]
  simp [hanti, IsEventuallyConstant]

/-- If `A_q : ℕ+ → Set X` is antitone and eventually constant at `q₀`, then
`⋂ q, A_q q = A_q q₀`. -/
theorem iInter_eq_of_antitone_of_isEventuallyConstant {X : Type*} {A_q : ℕ+ → Set X}
    (hanti : Antitone A_q) {q₀ : ℕ+} (hconst : ∀ q ≥ q₀, A_q q = A_q q₀) :
    (⋂ q, A_q q) = A_q q₀ := by
  refine Set.Subset.antisymm (Set.iInter_subset A_q q₀) (Set.subset_iInter fun q ↦ ?_)
  rcases le_total q q₀ with hqq₀ | hq₀q
  · exact hanti hqq₀
  · rw [hconst q hq₀q]

/-- Every strictly decreasing sequence of subsets `A_q : ℕ+ → Set X` consists of nonempty sets. -/
theorem nonempty_of_strictAnti {X : Type*} {A_q : ℕ+ → Set X} (hstrict : StrictAnti A_q)
    (q : ℕ+) : (A_q q).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : A_q (q + 1) ⊆ A_q q := hstrict.antitone (PNat.lt_add_right q 1).le
  rw [hemp, Set.subset_empty_iff] at hsub
  exact (hstrict (PNat.lt_add_right q 1)).ne (hsub.trans hemp.symm)

end DecreasingSequences

section SumsetInterSet

variable {X : Type*} [Add X]

/-- The set `ℋ(A_q)` of positive integers `h : ℕ+` for which `h`-fold sumset formation commutes
with the intersection `⋂ q, A_q q`. -/
@[expose] def sumsetInterSet (A_q : ℕ+ → Set X) : Set ℕ+ :=
  {h : ℕ+ | Set.iterAdd h (⋂ q, A_q q) = ⋂ q, Set.iterAdd h (A_q q)}

/-- Definitional unfolding of `sumsetInterSet`. -/
theorem sumsetInterSet_def (A_q : ℕ+ → Set X) :
    sumsetInterSet A_q = {h : ℕ+ | Set.iterAdd h (⋂ q, A_q q) = ⋂ q, Set.iterAdd h (A_q q)} :=
  rfl

/-- Membership characterization for `sumsetInterSet`. -/
@[simp, grind =]
theorem mem_sumsetInterSet_iff {A_q : ℕ+ → Set X} {h : ℕ+} :
    h ∈ sumsetInterSet A_q ↔ Set.iterAdd h (⋂ q, A_q q) = ⋂ q, Set.iterAdd h (A_q q) :=
  Iff.rfl

/-- `1 ∈ sumsetInterSet A_q` for every sequence `A_q : ℕ+ → Set X`. -/
theorem one_mem_sumsetInterSet (A_q : ℕ+ → Set X) : 1 ∈ sumsetInterSet A_q := by
  simp [sumsetInterSet_def]

/-- `h ∈ sumsetInterSet A_q` if and only if every element of `⋂ q, Set.iterAdd h (A_q q)` lies
in `Set.iterAdd h (⋂ q, A_q q)`. -/
theorem mem_sumsetInterSet_iff_iInter_subset {A_q : ℕ+ → Set X} {h : ℕ+} :
    h ∈ sumsetInterSet A_q ↔ ⋂ q, Set.iterAdd h (A_q q) ⊆ Set.iterAdd h (⋂ q, A_q q) := by
  refine ⟨fun hh ↦ ?_, fun hsub ↦ Set.Subset.antisymm (Set.iterAdd_iInter_subset A_q h) hsub⟩
  rw [mem_sumsetInterSet_iff] at hh
  exact hh.symm.subset

/-- If a decreasing sequence `A_q : ℕ+ → Set X` is eventually constant, then
`sumsetInterSet A_q = Set.univ`. -/
theorem sumsetInterSet_eq_univ_of_isEventuallyConstant {A_q : ℕ+ → Set X}
    (hanti : Antitone A_q) (hconst : IsEventuallyConstant A_q) :
    sumsetInterSet A_q = Set.univ := by
  obtain ⟨q₀, hq₀⟩ := hconst
  have hinter : (⋂ q, A_q q) = A_q q₀ :=
    iInter_eq_of_antitone_of_isEventuallyConstant hanti hq₀
  ext h
  simp only [mem_sumsetInterSet_iff, Set.mem_univ, iff_true, hinter]
  refine Set.Subset.antisymm (Set.subset_iInter fun q ↦ ?_) (Set.iInter_subset _ q₀)
  rcases le_total q q₀ with hqq₀ | hq₀q
  · exact Set.iterAdd_mono h (hanti hqq₀)
  · rw [hq₀ q hq₀q]

/-- If a decreasing sequence `A_q : ℕ+ → Set X` is not asymptotically strictly decreasing, then
`sumsetInterSet A_q = Set.univ`. -/
theorem sumsetInterSet_eq_univ_of_not_isAsympStrictAnti {A_q : ℕ+ → Set X}
    (hanti : Antitone A_q) (hnot : ¬ Filter.IsAsympStrictAnti A_q) :
    sumsetInterSet A_q = Set.univ :=
  sumsetInterSet_eq_univ_of_isEventuallyConstant hanti
    ((antitone_not_isAsympStrictAnti_iff_isEventuallyConstant hanti).mp hnot)

/-- The `h`-fold sumset `Set.iterAdd h A` equals the set of elements with positive `h`-fold
representation count. -/
theorem iterAdd_eq_setOf_iterAddRepCount_pos (A : Set X) (h : ℕ+) :
    Set.iterAdd h A = {x : X | 0 < Set.iterAddRepCount A h x} := by
  ext x
  simp only [Set.mem_ofPred_eq, pos_iff_ne_zero, ne_eq,
    Set.iterAddRepCount_eq_zero_iff_notMem_iterAdd, not_not]

end SumsetInterSet

section IntProperties

/-- In the additive semigroup `ℤ`, every integer `x : ℤ` has infinitely many `h`-tuple
representations (`Set.iterAddRepCount Set.univ h x = ⊤`) for all `h ≥ 2`. -/
theorem iterAddRepCount_univ_int_eq_top {h : ℕ+} (hh : 2 ≤ h) (x : ℤ) :
    Set.iterAddRepCount (Set.univ : Set ℤ) h x = ⊤ := by
  rw [Set.iterAddRepCount_def, Set.encard_eq_top_iff]
  let f : ℕ → Fin h → ℤ := fun n i ↦
    if i.val = 0 then (n : ℤ)
    else if i.val = 1 then x - (n : ℤ)
    else 0
  have h2 : 2 ≤ (h : ℕ) := hh
  let i0 : Fin h := ⟨0, by omega⟩
  let i1 : Fin h := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h0 := congrFun hmn i0
    simp only [f, i0, ↓reduceIte] at h0
    exact Int.ofNat.inj h0
  have hf_mem : ∀ n : ℕ, f n ∈ Set.iterAddRepSet (Set.univ : Set ℤ) h x := by
    intro n
    rw [Set.mem_iterAddRepSet_iff]
    refine ⟨fun _ ↦ Set.mem_univ _, ?_⟩
    rw [Set.tupleAdd_eq_sum]
    have hsplit : (∑ i : Fin h, f n i) =
        f n i0 + (f n i1 + ∑ i ∈ (Finset.univ.erase i0).erase i1, f n i) := by
      rw [← Finset.add_sum_erase Finset.univ (f n) (Finset.mem_univ i0)]
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) (f n)
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, f n i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hne0 : i.val ≠ 0 := fun hval ↦ hi0 (Fin.ext hval)
      have hne1 : i.val ≠ 1 := fun hval ↦ hi1 (Fin.ext hval)
      simp only [f, hne0, hne1, ↓reduceIte]
    have hf0 : f n i0 = (n : ℤ) := by simp [f, i0]
    have hf1 : f n i1 = x - (n : ℤ) := by simp [f, i1]
    rw [hsplit, hf0, hf1, hrest]
    ring
  exact (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr hf_mem)

/-- A sequence `(A_q)` of sets of integers is *uniformly bounded below* if there is an integer
`m₀ : ℤ` bounding every element of every `A_q q` from below (`m₀ ≤ x`). -/
@[expose] def IsUniformlyBoundedBelow (A_q : ℕ+ → Set ℤ) : Prop :=
  ∃ m₀ : ℤ, ∀ q : ℕ+, ∀ x ∈ A_q q, m₀ ≤ x

/-- Definitional unfolding of `IsUniformlyBoundedBelow`. -/
theorem isUniformlyBoundedBelow_def (A_q : ℕ+ → Set ℤ) :
    IsUniformlyBoundedBelow A_q = ∃ m₀ : ℤ, ∀ q : ℕ+, ∀ x ∈ A_q q, m₀ ≤ x :=
  rfl

/-- Logical characterization of `IsUniformlyBoundedBelow`. -/
@[simp, grind =]
theorem isUniformlyBoundedBelow_iff {A_q : ℕ+ → Set ℤ} :
    IsUniformlyBoundedBelow A_q ↔ ∃ m₀ : ℤ, ∀ q : ℕ+, ∀ x ∈ A_q q, m₀ ≤ x :=
  Iff.rfl

/-- For a sequence of nonempty sets of integers, `IsUniformlyBoundedBelow A_q` is equivalent to
the existence of `m₀ : ℤ` such that every `A_q q` has a minimum element `≥ m₀` (matching the
definition `min A_q ≥ m₀` in Section 1 of the paper). -/
theorem isUniformlyBoundedBelow_iff_exists_isLeast {A_q : ℕ+ → Set ℤ}
    (hne : ∀ q : ℕ+, (A_q q).Nonempty) :
    IsUniformlyBoundedBelow A_q ↔
      ∃ m₀ : ℤ, ∀ q : ℕ+, ∃ a : ℤ, IsLeast (A_q q) a ∧ m₀ ≤ a := by
  constructor
  · rintro ⟨m₀, hm₀⟩
    refine ⟨m₀, fun q ↦ ?_⟩
    obtain ⟨a, haA, hmin⟩ :=
      Int.exists_least_of_bdd (P := fun z ↦ z ∈ A_q q) ⟨m₀, hm₀ q⟩ (hne q)
    exact ⟨a, ⟨haA, hmin⟩, hm₀ q a haA⟩
  · rintro ⟨m₀, hmin⟩
    refine ⟨m₀, fun q x hx ↦ ?_⟩
    obtain ⟨a, ⟨_, hale⟩, hm₀a⟩ := hmin q
    exact hm₀a.trans (hale hx)

/-- For a strictly decreasing sequence of sets of integers, `IsUniformlyBoundedBelow A_q` is
equivalent to the existence of `m₀ : ℤ` such that every `A_q q` has minimum `≥ m₀`. -/
theorem isUniformlyBoundedBelow_iff_exists_isLeast_of_strictAnti {A_q : ℕ+ → Set ℤ}
    (hstrict : StrictAnti A_q) :
    IsUniformlyBoundedBelow A_q ↔
      ∃ m₀ : ℤ, ∀ q : ℕ+, ∃ a : ℤ, IsLeast (A_q q) a ∧ m₀ ≤ a :=
  isUniformlyBoundedBelow_iff_exists_isLeast (nonempty_of_strictAnti hstrict)

/-- Congruence class `a + mℤ` in `ℤ`. -/
@[expose] def congClass (a m : ℤ) : Set ℤ :=
  {x : ℤ | ∃ k : ℤ, x = a + m * k}

/-- Definitional unfolding of `congClass`. -/
theorem congClass_def (a m : ℤ) : congClass a m = {x : ℤ | ∃ k : ℤ, x = a + m * k} := rfl

/-- Membership characterization for `congClass`. -/
@[simp, grind =]
theorem mem_congClass_iff {a m x : ℤ} : x ∈ congClass a m ↔ ∃ k : ℤ, x = a + m * k := Iff.rfl

/-- Membership in `congClass a m` is equivalent to `x % m = a % m`. -/
theorem mem_congClass_iff_emod {a m x : ℤ} :
    x ∈ congClass a m ↔ x % m = a % m := by
  rw [mem_congClass_iff]
  constructor
  · rintro ⟨k, rfl⟩
    simp [Int.add_emod]
  · intro h
    refine ⟨(x - a) / m, ?_⟩
    have hdvd : m ∣ x - a :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, sub_self, Int.zero_emod])
    linarith [Int.mul_ediv_cancel' hdvd]

/-- Congruence interval `[u, v] + mℤ = ⋃ a ∈ [u, v], (a + mℤ)`. -/
@[expose] def congInterval (u v m : ℤ) : Set ℤ :=
  ⋃ a ∈ Set.Icc u v, congClass a m

/-- Definitional unfolding of `congInterval`. -/
theorem congInterval_def (u v m : ℤ) :
    congInterval u v m = ⋃ a ∈ Set.Icc u v, congClass a m := rfl

/-- Membership characterization for `congInterval`. -/
@[simp, grind =]
theorem mem_congInterval_iff {u v m x : ℤ} :
    x ∈ congInterval u v m ↔ ∃ a ∈ Set.Icc u v, x ∈ congClass a m := by
  simp [congInterval_def]

end IntProperties

end Papers.arxiv_2603_14510

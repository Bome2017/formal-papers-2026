module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, "Submodular Max-Min
   Allocation under Identical Valuations", arXiv:2604.12417v1, https://arxiv.org/abs/2604.12417v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Appendix A Submodular Facts, and Hardness Reduction

This module provides the foundational definitions and basic submodular identities for
Kimon Boehmer, *Submodular Max-Min Allocation under Identical Valuations* (`arXiv:2604.12417`):

- Section 2 (`sec:preliminaries`): monotone submodular valuations via
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and `marginalGain`, partial and complete
  allocations (`PartialAllocation`), `fSum`, `fMin`, and optimal max-min values (`optMin`,
  `optMinCard`, `optMinConstrained`).
- Section 2.1 (Corollary 2.1, `khot2008inapproximability`): `fMin_le_avg` and the self-contained
  reduction from the Khot–Lipton–Markakis–Mehta max-sum gap promise problem to
  `(1 - e⁻¹ + ε)`-approximation of identical-valuation submodular max-min allocation.
- Appendix A (`app:basic`): Lemma A.1 (`lem:subm-add`, with both unconditional submodularity,
  sharp monotonicity for `0 ≤ t`, and counterexample for `t < 0`), Observations A.2–A.6
  (`obs:restr`, `obs:telescopic`, `obs:telescopic-submod`, `obs:marg`, `obs:zero-contribution`),
  plus submodular backward- and forward-marginal bounds used in Section 4.
-/

public section

namespace Papers.arxiv_2604_12417

open Cslib.Algorithms.Lean.Submodular

/-! ### Section 2: Marginal Contributions and Appendix A Submodular Identities -/

section SubmodularBasics

variable {J : Type*}

/-- Observation A.2 (`obs:restr`, `main.tex:827-829`): restriction of `f` to a subset `J' ⊆ J`
modeled as the subtype `{j : J // j ∈ J'}`. -/
def restrictVal (f : Finset J → ℝ) (J' : Finset J) (S : Finset {j : J // j ∈ J'}) : ℝ :=
  f (S.map (Function.Embedding.subtype _))

/-- Restriction of a monotone function to a subset is monotone (`obs:restr`). -/
theorem monotone_restrictVal {f : Finset J → ℝ} (hmono : Monotone f) (J' : Finset J) :
    Monotone (restrictVal f J') := by
  intro A B hAB
  unfold restrictVal
  exact hmono (Finset.map_subset_map.mpr hAB)

/-- Restriction preserves `f ∅ = 0`. -/
@[simp] theorem restrictVal_empty {f : Finset J → ℝ} (h0 : f ∅ = 0) (J' : Finset J) :
    restrictVal f J' ∅ = 0 := by
  simp [restrictVal, h0]

/-- Restriction on a singleton evaluates `f` on the underlying singleton. -/
@[simp] theorem restrictVal_singleton (f : Finset J → ℝ) (J' : Finset J)
    (j : {x : J // x ∈ J'}) :
    restrictVal f J' {j} = f {j.1} := by
  simp [restrictVal]

variable [DecidableEq J]

/-- Evaluation of `restrictVal` via `Finset.image Subtype.val`. -/
theorem restrictVal_eq_val_image (f : Finset J → ℝ) (J' : Finset J)
    (S : Finset {j : J // j ∈ J'}) :
    restrictVal f J' S = f (S.image Subtype.val) := by
  unfold restrictVal
  rw [Finset.map_eq_image]
  rfl

/-- Marginal gain under `restrictVal` equals the underlying marginal gain on the image. -/
theorem marginalGain_restrictVal (f : Finset J → ℝ) (J' : Finset J)
    (S : Finset {x : J // x ∈ J'}) (j : {x : J // x ∈ J'}) :
    marginalGain (restrictVal f J') S j = marginalGain f (S.image Subtype.val) j.1 := by
  simp [marginalGain, restrictVal_eq_val_image, Finset.image_insert]

/-- Restriction of a submodular function to a subset is submodular (`obs:restr`). -/
theorem isSubmodular_restrictVal {f : Finset J → ℝ} (hf : IsSubmodular f) (J' : Finset J) :
    IsSubmodular (restrictVal f J') := by
  intro A B
  unfold restrictVal
  rw [Finset.map_union, Finset.map_inter]
  exact hf _ _

/-- Marginal contribution `Δ_f(S | T) := f (S ∪ T) - f T` of a set `S` with respect to `T`. -/
def setMarginal (f : Finset J → ℝ) (S T : Finset J) : ℝ :=
  f (S ∪ T) - f T

/-- Removal marginal `Δ_f(-j | S) := f S - f (S.erase j)` of an item `j` from `S`. -/
def removeMarginal (f : Finset J → ℝ) (j : J) (S : Finset J) : ℝ :=
  f S - f (S.erase j)

/-- Singleton `setMarginal` coincides with `Cslib.Algorithms.Lean.Submodular.marginalGain`. -/
@[simp] theorem setMarginal_singleton (f : Finset J → ℝ) (j : J) (T : Finset J) :
    setMarginal f {j} T = marginalGain f T j := by
  simp [setMarginal, marginalGain]

/-- `setMarginal` of the empty set is `0`. -/
@[simp] theorem setMarginal_empty (f : Finset J → ℝ) (T : Finset J) :
    setMarginal f ∅ T = 0 := by
  simp [setMarginal]

/-- Observation A.5 (`obs:marg`, `main.tex:838-840`): `f (S ∪ T) = f S + Δ_f(T | S)`. -/
theorem val_union_eq_add_setMarginal (f : Finset J → ℝ) (S T : Finset J) :
    f (S ∪ T) = f S + setMarginal f T S := by
  unfold setMarginal
  rw [Finset.union_comm T S]
  ring

/-- Observation A.6 (`obs:zero-contribution`, `main.tex:841-843`):
for `S ⊆ T`, `Δ_f(S | T) = 0`. -/
theorem setMarginal_eq_zero_of_subset (f : Finset J → ℝ) {S T : Finset J} (hST : S ⊆ T) :
    setMarginal f S T = 0 := by
  unfold setMarginal
  rw [Finset.union_eq_right.mpr hST, sub_self]

/-- Nonnegativity of `setMarginal` for monotone `f`. -/
theorem setMarginal_nonneg {f : Finset J → ℝ} (hmono : Monotone f) (S T : Finset J) :
    0 ≤ setMarginal f S T :=
  sub_nonneg.mpr (hmono Finset.subset_union_right)

/-- Nonnegativity of `removeMarginal` for monotone `f`. -/
theorem removeMarginal_nonneg {f : Finset J → ℝ} (hmono : Monotone f) (j : J) (S : Finset J) :
    0 ≤ removeMarginal f j S :=
  sub_nonneg.mpr (hmono (Finset.erase_subset j S))

/-- `removeMarginal f j S` equals `marginalGain f (S.erase j) j` whenever `j ∈ S`. -/
theorem removeMarginal_eq_marginalGain {f : Finset J → ℝ} {j : J} {S : Finset J} (hj : j ∈ S) :
    removeMarginal f j S = marginalGain f (S.erase j) j := by
  unfold removeMarginal marginalGain
  rw [Finset.insert_erase hj]

/-- Observation A.3 (`obs:telescopic`, `main.tex:830-833`): telescoping identity for
`Δ_f(S | T)` along any list `l` enumerating `S`. -/
theorem setMarginal_toFinset_eq_sum (f : Finset J → ℝ) (l : List J) (T : Finset J) :
    setMarginal f l.toFinset T =
      ∑ i : Fin l.length, marginalGain f (T ∪ (l.take i.1).toFinset) l[i.1] := by
  induction l generalizing T with
  | nil => simp
  | cons a rest ih =>
    have h1 : setMarginal f (a :: rest).toFinset T =
        marginalGain f T a + setMarginal f rest.toFinset (insert a T) := by
      unfold setMarginal marginalGain
      simp only [List.toFinset_cons, Finset.insert_union, Finset.union_insert]
      ring
    rw [h1, ih (insert a T)]
    change marginalGain f T a +
        ∑ i : Fin rest.length,
          marginalGain f (insert a T ∪ (rest.take i.1).toFinset) rest[i.1] =
      ∑ i : Fin (rest.length + 1),
        marginalGain f (T ∪ ((a :: rest).take i.1).toFinset) (a :: rest)[i.1]
    rw [Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, List.take_succ_cons, List.toFinset_cons, List.getElem_cons_succ,
        Finset.union_insert, Finset.insert_union]

/-- Observation A.4 (`obs:telescopic-submod`, `main.tex:835-837`):
`Δ_f(S | T) ≤ ∑ j ∈ S, Δ_f(j | T)` for every submodular function `f`. -/
theorem setMarginal_le_sum_marginalGain {f : Finset J → ℝ} (hf : IsSubmodular f)
    (S T : Finset J) :
    setMarginal f S T ≤ ∑ j ∈ S, marginalGain f T j := by
  have h1 : f (T ∪ S) - f T ≤ ∑ j ∈ S \ T, marginalGain f T j :=
    hf.sub_le_sum_marginalGain_sdiff T S
  have h2 : ∑ j ∈ S \ T, marginalGain f T j = ∑ j ∈ S, marginalGain f T j := by
    refine Finset.sum_subset Finset.sdiff_subset fun j hjS hjnot ↦ ?_
    have hjT : j ∈ T := by
      by_contra hnot
      exact hjnot (Finset.mem_sdiff.mpr ⟨hjS, hnot⟩)
    exact marginalGain_of_mem hjT
  unfold setMarginal
  rw [Finset.union_comm S T, ← h2]
  exact h1

/-- Subadditivity of a submodular function with `f ∅ = 0`: `f (S ∪ T) ≤ f S + f T`. -/
theorem val_union_le_add {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (h0 : f ∅ = 0) (S T : Finset J) :
    f (S ∪ T) ≤ f S + f T := by
  have hnonneg : 0 ≤ f (S ∩ T) := by
    rw [← h0]
    exact hmono (Finset.empty_subset _)
  linarith [hf S T]

/-- Subadditivity of `f` on `Finset`: `f S ≤ ∑ j ∈ S, f {j}` when `f ∅ = 0`. -/
theorem val_le_sum_singleton {f : Finset J → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    (S : Finset J) :
    f S ≤ ∑ j ∈ S, f {j} := by
  have h := setMarginal_le_sum_marginalGain hf S ∅
  simp only [setMarginal, Finset.union_empty, h0, sub_zero,
    marginalGain_empty_of_map_empty h0] at h
  exact h

/-- `f S - f T ≤ ∑ j ∈ S, Δ_f(j | T)` for monotone submodular `f`. -/
theorem val_sub_le_sum_marginalGain {f : Finset J → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (S T : Finset J) :
    f S - f T ≤ ∑ j ∈ S, marginalGain f T j :=
  hf.sub_le_sum_marginalGain_full_of_monotone hmono T S

/-- Lemma A.1 (`lem:subm-add`, `main.tex:812-816`): extension `f_t : 2^{J ∪ {z}} → ℝ` adding an
item `none` of additive value `t` to `f : 2^J → ℝ`. -/
def addItemVal (f : Finset J → ℝ) (t : ℝ) (S : Finset (Option J)) : ℝ :=
  f S.eraseNone + if (none : Option J) ∈ S then t else 0

private theorem eraseNone_insert_none (S : Finset (Option J)) :
    (insert none S).eraseNone = S.eraseNone := by
  ext x
  simp [Finset.mem_eraseNone]

/-- Evaluation of `addItemVal` on sets not containing the new item `none`. -/
@[simp] theorem addItemVal_of_notMem (f : Finset J → ℝ) (t : ℝ) {S : Finset (Option J)}
    (h : (none : Option J) ∉ S) :
    addItemVal f t S = f S.eraseNone := by
  simp [addItemVal, h]

/-- Evaluation of `addItemVal` on sets containing the new item `none`. -/
@[simp] theorem addItemVal_insert_none (f : Finset J → ℝ) (t : ℝ) (S : Finset (Option J)) :
    addItemVal f t (insert none S) = f S.eraseNone + t := by
  simp [addItemVal, eraseNone_insert_none]

/-- `addItemVal` preserves `f ∅ = 0`. -/
theorem addItemVal_empty {f : Finset J → ℝ} (h0 : f ∅ = 0) (t : ℝ) :
    addItemVal f t ∅ = 0 := by
  simp [addItemVal, h0]

/-- `addItemVal` on `{none}` equals `t` when `f ∅ = 0`. -/
@[simp] theorem addItemVal_singleton_none {f : Finset J → ℝ} (h0 : f ∅ = 0) (t : ℝ) :
    addItemVal f t {none} = t := by
  simp [addItemVal, h0]

/-- `addItemVal` on `{some j}` equals `f {j}`. -/
@[simp] theorem addItemVal_singleton_some (f : Finset J → ℝ) (t : ℝ) (j : J) :
    addItemVal f t {some j} = f {j} := by
  have hnot : (none : Option J) ∉ ({some j} : Finset (Option J)) := by simp
  rw [addItemVal_of_notMem f t hnot]
  rfl

/-- `addItemVal` on `S.image some` equals `f S`. -/
@[simp] theorem addItemVal_image_some (f : Finset J → ℝ) (t : ℝ) (S : Finset J) :
    addItemVal f t (S.image some) = f S := by
  have hnot : (none : Option J) ∉ S.image some := by simp
  rw [addItemVal_of_notMem f t hnot]
  congr 1
  ext x
  simp

/-- Lemma A.1 (`lem:subm-add`, `main.tex:812-816`), submodularity part: `f_t` is submodular
for every `t : ℝ`. -/
theorem isSubmodular_addItemVal {f : Finset J → ℝ} (hf : IsSubmodular f) (t : ℝ) :
    IsSubmodular (addItemVal f t) := by
  intro A B
  have hunion : (A ∪ B).eraseNone = A.eraseNone ∪ B.eraseNone := by
    ext x
    simp [Finset.mem_eraseNone]
  have hinter : (A ∩ B).eraseNone = A.eraseNone ∩ B.eraseNone := by
    ext x
    simp [Finset.mem_eraseNone]
  unfold addItemVal
  rw [hunion, hinter]
  have hsub := hf A.eraseNone B.eraseNone
  by_cases hA : (none : Option J) ∈ A <;> by_cases hB : (none : Option J) ∈ B <;>
    simp [hA, hB] <;> linarith

/-- Lemma A.1 (`lem:subm-add`, `main.tex:812-816`), sharp monotonicity repair: `f_t` is monotone
when `0 ≤ t`. -/
theorem monotone_addItemVal {f : Finset J → ℝ} (hmono : Monotone f) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (addItemVal f t) := by
  intro A B hAB
  have herase : A.eraseNone ⊆ B.eraseNone := by
    intro x hx
    rw [Finset.mem_eraseNone] at hx ⊢
    exact hAB hx
  have hle := hmono herase
  unfold addItemVal
  by_cases hA : (none : Option J) ∈ A
  · have hB : (none : Option J) ∈ B := hAB hA
    simp only [hA, hB, ↓reduceIte]
    linarith
  · by_cases hB : (none : Option J) ∈ B <;> simp only [hA, hB, ↓reduceIte] <;> linarith

/-- Counterexample witnessing that Lemma A.1 (`lem:subm-add`, `main.tex:812-816`) requires `0 ≤ t`
for monotonicity: for any `t < 0` and any monotone submodular `f`, `addItemVal f t` fails
monotonicity on `∅ ⊆ {none}`. -/
theorem not_monotone_addItemVal_of_neg {f : Finset J → ℝ} {t : ℝ} (ht : t < 0) :
    ¬ Monotone (addItemVal f t) := by
  intro hmono
  have hle := hmono (Finset.empty_subset ({none} : Finset (Option J)))
  simp [addItemVal] at hle
  linarith

private theorem sum_toFinset_eq_sum_fin {β : Type*} [AddCommMonoid β] (l : List J)
    (hl : l.Nodup) (g : J → β) :
    ∑ j ∈ l.toFinset, g j = ∑ i : Fin l.length, g l[i.1] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ih hl.2]
    change g a + ∑ i : Fin rest.length, g rest[i.1] =
      ∑ i : Fin (rest.length + 1), g (a :: rest)[i.1]
    rw [Fin.sum_univ_succ]
    simp

/-- Backward-marginal sum bound used in Theorem 1.3 (`th:3`): for any submodular `f` with `f ∅ = 0`,
`∑ j ∈ S, Δ_f(-j | S) ≤ f S`. -/
theorem sum_removeMarginal_le {f : Finset J → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    (S : Finset J) :
    ∑ j ∈ S, removeMarginal f j S ≤ f S := by
  obtain ⟨l, hl_nodup, hl_eq⟩ := S.exists_list_nodup_eq
  have htel := setMarginal_toFinset_eq_sum f l ∅
  rw [hl_eq] at htel
  simp only [setMarginal, Finset.union_empty, h0, sub_zero, Finset.empty_union] at htel
  rw [htel, ← hl_eq, sum_toFinset_eq_sum_fin l hl_nodup]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmem : l[i.1] ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.2)
  rw [removeMarginal_eq_marginalGain hmem]
  have hsub : (l.take i.1).toFinset ⊆ l.toFinset.erase l[i.1] := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hk_lt
    have hki : k < i.1 := lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
    have hkl : k < l.length := lt_trans hki i.2
    rw [List.getElem_take] at hk_eq
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hxeq
      have hdup := (List.Nodup.getElem_inj_iff hl_nodup (hi := hkl) (hj := i.2)).mp
        (hk_eq.trans hxeq)
      omega
    · rw [List.mem_toFinset, ← hk_eq]
      exact List.getElem_mem hkl
  exact hf.marginalGain_le l[i.1] hsub (Finset.notMem_erase _ _)

/-- Forward-marginal removal bound used in the repaired proof of Theorem 1.5 (`th:8`):
for any monotone submodular `f`, any list `l`, and any subset `R`, removing `R` from `l.toFinset`
decreases `f` by at most the sum of forward marginal gains of elements of `R` along `l`. -/
theorem sub_sdiff_le_sum_forwardMarginal {f : Finset J → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) (l : List J) (R : Finset J) :
    f l.toFinset - f (l.toFinset \ R) ≤
      ∑ i : Fin l.length,
        if l[i.1] ∈ R then marginalGain f (l.take i.1).toFinset l[i.1] else 0 := by
  have htel := setMarginal_toFinset_eq_sum f l (l.toFinset \ R)
  have hunion : l.toFinset ∪ (l.toFinset \ R) = l.toFinset :=
    Finset.union_eq_left.mpr Finset.sdiff_subset
  rw [setMarginal, hunion] at htel
  rw [htel]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hmem : l[i.1] ∈ R
  · simp only [hmem, ↓reduceIte]
    exact hf.marginalGain_le_of_monotone hmono l[i.1] Finset.subset_union_right
  · simp only [hmem, ↓reduceIte]
    have hmem_sdiff : l[i.1] ∈ (l.toFinset \ R) ∪ (l.take i.1).toFinset :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.2),
        hmem⟩)
    rw [marginalGain_of_mem hmem_sdiff]

end SubmodularBasics

/-! ### Section 2: Allocations, Objective Functions, and Optimal Values -/

/-- A partial allocation of items `J` to players `P` assigns pairwise-disjoint bundles
`bundle p : Finset J` to each player `p : P`. -/
@[ext]
structure PartialAllocation (P J : Type*) where
  /-- Bundle of items assigned to each player. -/
  bundle : P → Finset J
  /-- Distinct players receive disjoint bundles. -/
  pairwiseDisjoint : Pairwise fun p₁ p₂ ↦ Disjoint (bundle p₁) (bundle p₂)

namespace PartialAllocation

variable {P J : Type*}

/-- The empty partial allocation assigning `∅` to every player. -/
@[expose] def empty : PartialAllocation P J where
  bundle _ := ∅
  pairwiseDisjoint _ _ _ := Finset.disjoint_empty_left _

@[simp] theorem empty_bundle (p : P) : (empty : PartialAllocation P J).bundle p = ∅ := rfl

/-- If an item belongs to both `A.bundle p₁` and `A.bundle p₂`, then `p₁ = p₂`. -/
theorem eq_of_mem_bundle {A : PartialAllocation P J} {p₁ p₂ : P} {j : J}
    (h₁ : j ∈ A.bundle p₁) (h₂ : j ∈ A.bundle p₂) : p₁ = p₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (A.pairwiseDisjoint hne) h₁ h₂

/-- The set of all items allocated to some player under `A`. -/
def allocated [Fintype P] [DecidableEq J] (A : PartialAllocation P J) : Finset J :=
  Finset.univ.biUnion A.bundle

/-- Membership in `A.allocated`. -/
@[simp] theorem mem_allocated [Fintype P] [DecidableEq J] {A : PartialAllocation P J} {j : J} :
    j ∈ A.allocated ↔ ∃ p : P, j ∈ A.bundle p := by
  simp [allocated]

/-- Allocated items of the empty allocation is `∅`. -/
@[simp] theorem allocated_empty [Fintype P] [DecidableEq J] :
    (empty : PartialAllocation P J).allocated = ∅ := by
  ext j
  simp

/-- Card of `A.allocated` is the sum of bundle sizes. -/
theorem card_allocated [Fintype P] [DecidableEq J] (A : PartialAllocation P J) :
    A.allocated.card = ∑ p : P, (A.bundle p).card := by
  unfold allocated
  exact Finset.card_biUnion fun p₁ _ p₂ _ hne ↦ A.pairwiseDisjoint hne

/-- Sum over `A.allocated` splits as a double sum over players and bundles. -/
theorem sum_allocated {β : Type*} [AddCommMonoid β] [Fintype P] [DecidableEq J]
    (A : PartialAllocation P J) (g : J → β) :
    ∑ j ∈ A.allocated, g j = ∑ p : P, ∑ j ∈ A.bundle p, g j := by
  unfold allocated
  exact Finset.sum_biUnion fun p₁ _ p₂ _ hne ↦ A.pairwiseDisjoint hne

/-- An allocation is complete if every item `j : J` is assigned to some player. -/
def IsComplete (A : PartialAllocation P J) : Prop :=
  ∀ j : J, ∃ p : P, j ∈ A.bundle p

/-- Characterization of `IsComplete`. -/
theorem isComplete_iff {A : PartialAllocation P J} :
    A.IsComplete ↔ ∀ j : J, ∃ p : P, j ∈ A.bundle p := Iff.rfl

/-- Completeness is equivalent to `A.allocated = Finset.univ`. -/
theorem isComplete_iff_allocated_eq_univ [Fintype P] [Fintype J] [DecidableEq J]
    {A : PartialAllocation P J} :
    A.IsComplete ↔ A.allocated = Finset.univ := by
  simp [IsComplete, Finset.ext_iff]

/-- Sum of player valuations `f_sum(A) := ∑ p ∈ P, f (A_p)`. -/
def fSum [Fintype P] (f : Finset J → ℝ) (A : PartialAllocation P J) : ℝ :=
  ∑ p : P, f (A.bundle p)

/-- Minimum player valuation `f_min(A) := min_{p ∈ P} f (A_p)`. -/
def fMin [Fintype P] [Nonempty P] (f : Finset J → ℝ) (A : PartialAllocation P J) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p ↦ f (A.bundle p))

/-- `fMin f A ≤ f (A.bundle p)` for every player `p`. -/
theorem fMin_le [Fintype P] [Nonempty P] (f : Finset J → ℝ) (A : PartialAllocation P J) (p : P) :
    A.fMin f ≤ f (A.bundle p) :=
  Finset.inf'_le (fun r ↦ f (A.bundle r)) (Finset.mem_univ p)

/-- Lower bound characterization of `fMin`. -/
theorem le_fMin_iff [Fintype P] [Nonempty P] {f : Finset J → ℝ} {A : PartialAllocation P J}
    {v : ℝ} :
    v ≤ A.fMin f ↔ ∀ p : P, v ≤ f (A.bundle p) := by
  simp [fMin]

/-- Existence of a min player `q` attaining `f (A.bundle q) = A.fMin f`. -/
theorem exists_min_player [Fintype P] [Nonempty P] (f : Finset J → ℝ)
    (A : PartialAllocation P J) :
    ∃ q : P, f (A.bundle q) = A.fMin f := by
  obtain ⟨q, _, hq⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun p : P ↦ f (A.bundle p))
  exact ⟨q, hq.symm⟩

/-- Nonnegativity of `fMin` for monotone `f` with `f ∅ = 0`. -/
theorem fMin_nonneg [Fintype P] [Nonempty P] {f : Finset J → ℝ} (hmono : Monotone f)
    (h0 : f ∅ = 0) (A : PartialAllocation P J) :
    0 ≤ A.fMin f := by
  rw [le_fMin_iff]
  intro p
  rw [← h0]
  exact hmono (Finset.empty_subset _)

/-- Permuting bundles across players via `σ : Equiv.Perm P`. -/
def relabel (A : PartialAllocation P J) (σ : Equiv.Perm P) : PartialAllocation P J where
  bundle p := A.bundle (σ p)
  pairwiseDisjoint _ _ hne := A.pairwiseDisjoint (σ.injective.ne hne)

@[simp] theorem relabel_bundle (A : PartialAllocation P J) (σ : Equiv.Perm P) (p : P) :
    (A.relabel σ).bundle p = A.bundle (σ p) := by
  simp [relabel]

@[simp] theorem relabel_isComplete (A : PartialAllocation P J) (σ : Equiv.Perm P) :
    (A.relabel σ).IsComplete ↔ A.IsComplete :=
  ⟨fun h j ↦ let ⟨p, hp⟩ := h j; ⟨σ p, by simpa using hp⟩,
   fun h j ↦ let ⟨p, hp⟩ := h j; ⟨σ.symm p, by simpa using hp⟩⟩

@[simp] theorem relabel_fMin [Fintype P] [Nonempty P] (f : Finset J → ℝ)
    (A : PartialAllocation P J) (σ : Equiv.Perm P) :
    (A.relabel σ).fMin f = A.fMin f := by
  refine le_antisymm ?_ ?_
  · rw [le_fMin_iff]
    intro p
    simpa using (A.relabel σ).fMin_le f (σ.symm p)
  · rw [le_fMin_iff]
    intro p
    exact A.fMin_le f (σ p)

/-- Giving an unallocated item `j` to player `p`. -/
def giveItem [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J) (p : P) (j : J)
    (hj : ∀ r : P, j ∉ A.bundle r) : PartialAllocation P J where
  bundle r := if r = p then insert j (A.bundle p) else A.bundle r
  pairwiseDisjoint r₁ r₂ hne := by
    by_cases h1 : r₁ = p <;> by_cases h2 : r₂ = p
    · exact absurd (h1.trans h2.symm) hne
    · simp only [h1, h2, ↓reduceIte]
      exact Finset.disjoint_insert_left.mpr ⟨hj r₂, h1 ▸ A.pairwiseDisjoint hne⟩
    · simp only [h1, h2, ↓reduceIte]
      exact Finset.disjoint_insert_right.mpr ⟨hj r₁, h2 ▸ A.pairwiseDisjoint hne⟩
    · simp only [h1, h2, ↓reduceIte]
      exact A.pairwiseDisjoint hne

@[simp] theorem giveItem_bundle_self [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J)
    (p : P) (j : J) (hj : ∀ r : P, j ∉ A.bundle r) :
    (A.giveItem p j hj).bundle p = insert j (A.bundle p) := by
  simp [giveItem]

theorem giveItem_bundle_of_ne [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J)
    {p r : P} (j : J) (hj : ∀ s : P, j ∉ A.bundle s) (hrp : r ≠ p) :
    (A.giveItem p j hj).bundle r = A.bundle r := by
  simp [giveItem, hrp]

/-- Transferring an item `j ∈ A.bundle p` from player `p` to player `q`. -/
def transferItem [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J) (p q : P) (j : J)
    (hj : j ∈ A.bundle p) : PartialAllocation P J where
  bundle r :=
    if r = q then insert j (A.bundle q)
    else if r = p then (A.bundle p).erase j
    else A.bundle r
  pairwiseDisjoint r₁ r₂ hne := by
    have hj_not : ∀ r : P, r ≠ p → j ∉ A.bundle r := fun r hr hmem ↦
      hr (A.eq_of_mem_bundle hmem hj)
    by_cases h1q : r₁ = q <;> by_cases h2q : r₂ = q
    · exact absurd (h1q.trans h2q.symm) hne
    · simp only [h1q, h2q, ↓reduceIte]
      by_cases h2p : r₂ = p
      · simp only [h2p, ↓reduceIte]
        exact Finset.disjoint_insert_left.mpr
          ⟨Finset.notMem_erase j _,
            Disjoint.mono_right (Finset.erase_subset j _) (h1q ▸ h2p ▸ A.pairwiseDisjoint hne)⟩
      · simp only [h2p, ↓reduceIte]
        exact Finset.disjoint_insert_left.mpr ⟨hj_not r₂ h2p, h1q ▸ A.pairwiseDisjoint hne⟩
    · simp only [h1q, h2q, ↓reduceIte]
      by_cases h1p : r₁ = p
      · simp only [h1p, ↓reduceIte]
        exact Finset.disjoint_insert_right.mpr
          ⟨Finset.notMem_erase j _,
            Disjoint.mono_left (Finset.erase_subset j _) (h1p ▸ h2q ▸ A.pairwiseDisjoint hne)⟩
      · simp only [h1p, ↓reduceIte]
        exact Finset.disjoint_insert_right.mpr ⟨hj_not r₁ h1p, h2q ▸ A.pairwiseDisjoint hne⟩
    · simp only [h1q, h2q, ↓reduceIte]
      by_cases h1p : r₁ = p <;> by_cases h2p : r₂ = p
      · exact absurd (h1p.trans h2p.symm) hne
      · simp only [h1p, h2p, ↓reduceIte]
        exact Disjoint.mono_left (Finset.erase_subset j _) (h1p ▸ A.pairwiseDisjoint hne)
      · simp only [h1p, h2p, ↓reduceIte]
        exact Disjoint.mono_right (Finset.erase_subset j _) (h2p ▸ A.pairwiseDisjoint hne)
      · simp only [h1p, h2p, ↓reduceIte]
        exact A.pairwiseDisjoint hne

@[simp] theorem transferItem_bundle_to [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J)
    (p q : P) (j : J) (hj : j ∈ A.bundle p) :
    (A.transferItem p q j hj).bundle q = insert j (A.bundle q) := by
  simp [transferItem]

theorem transferItem_bundle_from [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J)
    {p q : P} (j : J) (hpq : p ≠ q) (hj : j ∈ A.bundle p) :
    (A.transferItem p q j hj).bundle p = (A.bundle p).erase j := by
  simp [transferItem, hpq]

theorem transferItem_bundle_other [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J)
    {p q r : P} (j : J) (hj : j ∈ A.bundle p) (hrp : r ≠ p) (hrq : r ≠ q) :
    (A.transferItem p q j hj).bundle r = A.bundle r := by
  simp [transferItem, hrp, hrq]

theorem transferItem_isComplete [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J)
    (p q : P) (j : J) (hj : j ∈ A.bundle p) (hcomp : A.IsComplete) :
    (A.transferItem p q j hj).IsComplete := by
  intro x
  by_cases hxj : x = j
  · exact ⟨q, by simp [hxj]⟩
  · obtain ⟨r, hr⟩ := hcomp x
    by_cases hrq : r = q
    · exact ⟨q, by simp [hrq ▸ hr]⟩
    · by_cases hrp : r = p
      · exact ⟨p, by
          rw [transferItem_bundle_from A j (hrp ▸ hrq) hj]
          exact Finset.mem_erase.mpr ⟨hxj, hrp ▸ hr⟩⟩
      · exact ⟨r, by rwa [transferItem_bundle_other A j hj hrp hrq]⟩

/-- Replacing player `q`'s bundle by `C` while removing `C` from every other player's bundle
(used in the proof of Theorem 3 `th:8`). -/
def replaceBundle [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J) (q : P)
    (C : Finset J) : PartialAllocation P J where
  bundle r := if r = q then C else A.bundle r \ C
  pairwiseDisjoint r₁ r₂ hne := by
    by_cases h1 : r₁ = q <;> by_cases h2 : r₂ = q
    · exact absurd (h1.trans h2.symm) hne
    · simp only [h1, h2, ↓reduceIte]
      exact Finset.disjoint_sdiff
    · simp only [h1, h2, ↓reduceIte]
      exact Finset.disjoint_sdiff.symm
    · simp only [h1, h2, ↓reduceIte]
      exact (A.pairwiseDisjoint hne).mono Finset.sdiff_subset Finset.sdiff_subset

@[simp] theorem replaceBundle_self [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J)
    (q : P) (C : Finset J) :
    (A.replaceBundle q C).bundle q = C := by
  simp [replaceBundle]

theorem replaceBundle_of_ne [DecidableEq P] [DecidableEq J] (A : PartialAllocation P J)
    {q r : P} (C : Finset J) (hrq : r ≠ q) :
    (A.replaceBundle q C).bundle r = A.bundle r \ C := by
  simp [replaceBundle, hrq]

/-- Change in `fSum` when giving an unallocated item `j` to player `q`. -/
theorem fSum_giveItem [Fintype P] [DecidableEq P] [DecidableEq J] (f : Finset J → ℝ)
    (A : PartialAllocation P J) (q : P) (j : J) (hj : ∀ r : P, j ∉ A.bundle r) :
    (A.giveItem q j hj).fSum f - A.fSum f = marginalGain f (A.bundle q) j := by
  simp only [fSum]
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  have hrest : ∑ r ∈ Finset.univ.erase q, (f ((A.giveItem q j hj).bundle r) - f (A.bundle r)) =
      0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [A.giveItem_bundle_of_ne j hj (Finset.mem_erase.mp hr).1, sub_self]
  rw [hrest, add_zero, A.giveItem_bundle_self q j hj, marginalGain]

/-- Change in `fSum` when transferring `j ∈ A.bundle p` from `p` to `q ≠ p`. -/
theorem fSum_transferItem [Fintype P] [DecidableEq P] [DecidableEq J] (f : Finset J → ℝ)
    (A : PartialAllocation P J) {p q : P} (j : J) (hpq : p ≠ q) (hj : j ∈ A.bundle p) :
    (A.transferItem p q j hj).fSum f - A.fSum f =
      marginalGain f (A.bundle q) j - removeMarginal f j (A.bundle p) := by
  simp only [fSum]
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
  have hrest : ∑ r ∈ (Finset.univ.erase q).erase p,
      (f ((A.transferItem p q j hj).bundle r) - f (A.bundle r)) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
      have hrq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      rw [A.transferItem_bundle_other j hj hrp hrq, sub_self]
  rw [hrest, add_zero, A.transferItem_bundle_to p q j hj, A.transferItem_bundle_from j hpq hj]
  simp only [marginalGain, removeMarginal]
  ring

/-- Change in `fSum` when replacing `q`'s bundle by `C` and removing `C` from all `p ≠ q`. -/
theorem fSum_replaceBundle [Fintype P] [DecidableEq P] [DecidableEq J] (f : Finset J → ℝ)
    (A : PartialAllocation P J) (q : P) (C : Finset J) :
    (A.replaceBundle q C).fSum f - A.fSum f =
      (f C - f (A.bundle q)) -
        ∑ p ∈ Finset.univ.erase q, (f (A.bundle p) - f (A.bundle p \ C)) := by
  simp only [fSum]
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    A.replaceBundle_self]
  have hrest : ∑ p ∈ Finset.univ.erase q, (f ((A.replaceBundle q C).bundle p) - f (A.bundle p)) =
      - ∑ p ∈ Finset.univ.erase q, (f (A.bundle p) - f (A.bundle p \ C)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [A.replaceBundle_of_ne C (Finset.mem_erase.mp hp).1]
    ring
  rw [hrest]
  ring

/-- Completing any partial allocation by assigning all unallocated items to a fixed player `p₀`. -/
def completeAt [DecidableEq P] [Fintype P] [Fintype J] [DecidableEq J]
    (A : PartialAllocation P J) (p₀ : P) : PartialAllocation P J where
  bundle r := if r = p₀ then A.bundle p₀ ∪ (Finset.univ \ A.allocated) else A.bundle r
  pairwiseDisjoint r₁ r₂ hne := by
    have hdisj : ∀ r : P, Disjoint (Finset.univ \ A.allocated) (A.bundle r) := fun r ↦
      Finset.disjoint_left.mpr fun j hj hr ↦
        (Finset.mem_sdiff.mp hj).2 (mem_allocated.mpr ⟨r, hr⟩)
    by_cases h1 : r₁ = p₀ <;> by_cases h2 : r₂ = p₀
    · exact absurd (h1.trans h2.symm) hne
    · simp only [h1, h2, ↓reduceIte]
      exact Finset.disjoint_union_left.mpr ⟨h1 ▸ A.pairwiseDisjoint hne, hdisj r₂⟩
    · simp only [h1, h2, ↓reduceIte]
      exact Finset.disjoint_union_right.mpr ⟨h2 ▸ A.pairwiseDisjoint hne, (hdisj r₁).symm⟩
    · simp only [h1, h2, ↓reduceIte]
      exact A.pairwiseDisjoint hne

theorem completeAt_isComplete [DecidableEq P] [Fintype P] [Fintype J] [DecidableEq J]
    (A : PartialAllocation P J) (p₀ : P) :
    (A.completeAt p₀).IsComplete := by
  intro j
  by_cases hj : j ∈ A.allocated
  · obtain ⟨r, hr⟩ := mem_allocated.mp hj
    by_cases hrp : r = p₀
    · exact ⟨p₀, by simp [completeAt, hrp ▸ hr]⟩
    · exact ⟨r, by simp [completeAt, hrp, hr]⟩
  · exact ⟨p₀, by simp [completeAt, hj]⟩

theorem fMin_le_completeAt [DecidableEq P] [Fintype P] [Nonempty P] [Fintype J] [DecidableEq J]
    {f : Finset J → ℝ} (hmono : Monotone f) (A : PartialAllocation P J) (p₀ : P) :
    A.fMin f ≤ (A.completeAt p₀).fMin f := by
  rw [le_fMin_iff]
  intro r
  by_cases hr : r = p₀
  · subst hr
    exact (A.fMin_le f r).trans (hmono (by simp [completeAt]))
  · simpa [completeAt, hr] using A.fMin_le f r

/-- Completing a partial allocation up to exact cardinality `k` (assuming `A.allocated.card ≤ k`
and `k ≤ Fintype.card J`) by adding `k - A.allocated.card` unallocated items to a fixed player. -/
theorem exists_card_eq_of_le [Fintype P] [Nonempty P] [Fintype J] [DecidableEq J]
    {f : Finset J → ℝ} (hmono : Monotone f) (A : PartialAllocation P J) {k : ℕ}
    (hAk : A.allocated.card ≤ k) (hkJ : k ≤ Fintype.card J) :
    ∃ B : PartialAllocation P J, B.allocated.card = k ∧ A.fMin f ≤ B.fMin f := by
  classical
  have hrem : k - A.allocated.card ≤ (Finset.univ \ A.allocated).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hrem
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let B : PartialAllocation P J :=
    { bundle := fun r ↦ if r = p₀ then A.bundle p₀ ∪ S else A.bundle r
      pairwiseDisjoint := fun r₁ r₂ hne ↦ by
        have hdisj : ∀ r : P, Disjoint S (A.bundle r) := fun r ↦
          Finset.disjoint_left.mpr fun j hj hr ↦
            (Finset.mem_sdiff.mp (hS_sub hj)).2 (mem_allocated.mpr ⟨r, hr⟩)
        by_cases h1 : r₁ = p₀ <;> by_cases h2 : r₂ = p₀
        · exact absurd (h1.trans h2.symm) hne
        · simp only [h1, h2, ↓reduceIte]
          exact Finset.disjoint_union_left.mpr ⟨h1 ▸ A.pairwiseDisjoint hne, hdisj r₂⟩
        · simp only [h1, h2, ↓reduceIte]
          exact Finset.disjoint_union_right.mpr ⟨h2 ▸ A.pairwiseDisjoint hne, (hdisj r₁).symm⟩
        · simp only [h1, h2, ↓reduceIte]
          exact A.pairwiseDisjoint hne }
  refine ⟨B, ?_, ?_⟩
  · have hBall : B.allocated = A.allocated ∪ S := by
      ext j
      simp only [mem_allocated, Finset.mem_union]
      constructor
      · rintro ⟨r, hr⟩
        by_cases hrp : r = p₀
        · subst hrp
          simp only [B, ↓reduceIte, Finset.mem_union] at hr
          exact hr.imp (fun h ↦ ⟨r, h⟩) id
        · simp only [B, hrp, ↓reduceIte] at hr
          exact Or.inl ⟨r, hr⟩
      · rintro (⟨r, hr⟩ | hjS)
        · by_cases hrp : r = p₀
          · exact ⟨p₀, by simp [B, hrp ▸ hr]⟩
          · exact ⟨r, by simp [B, hrp, hr]⟩
        · exact ⟨p₀, by simp [B, hjS]⟩
    have hdisj : Disjoint A.allocated S :=
      Finset.disjoint_right.mpr fun j hjS ↦ (Finset.mem_sdiff.mp (hS_sub hjS)).2
    rw [hBall, Finset.card_union_of_disjoint hdisj, hS_card]
    omega
  · rw [le_fMin_iff]
    intro r
    by_cases hr : r = p₀
    · subst hr
      exact (A.fMin_le f r).trans (hmono (by simp [B]))
    · simpa [B, hr] using A.fMin_le f r

/-- Every finite type of partial allocations is finite. -/
instance instFinite [Finite P] [Finite J] : Finite (PartialAllocation P J) := by
  classical
  have _ : Fintype P := Fintype.ofFinite P
  have _ : Fintype J := Fintype.ofFinite J
  exact Finite.of_injective PartialAllocation.bundle fun _ _ h ↦ PartialAllocation.ext h

end PartialAllocation

/-! ### Optimal Values (`optMin`, `optMinCard`, `optMinConstrained`) -/

section OptimalValues

private theorem csSup_mem_of_finite {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sSup S ∈ S := by
  have hne' : hfin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hne
  let m := hfin.toFinset.max' hne'
  have hm_mem : m ∈ S := (Set.Finite.mem_toFinset hfin).mp (Finset.max'_mem _ hne')
  have hgreat : IsGreatest S m := ⟨hm_mem, fun x hx ↦
    Finset.le_max' _ x ((Set.Finite.mem_toFinset hfin).mpr hx)⟩
  rw [hgreat.csSup_eq]
  exact hm_mem

variable (P J : Type*) [Fintype P] [Nonempty P] [Finite J]

/-- Optimal max-min value `OPT(P, J, f)` over all partial allocations whose bundles satisfy a
constraint predicate `ℱ : Finset J → Prop`. -/
noncomputable def optMinConstrained (f : Finset J → ℝ) (ℱ : Finset J → Prop) : ℝ :=
  sSup {v : ℝ | ∃ A : PartialAllocation P J, (∀ p : P, ℱ (A.bundle p)) ∧ A.fMin f = v}

/-- Optimal unconstrained max-min value `OPT(P, J, f)` over all complete allocations. -/
noncomputable def optMin (f : Finset J → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ A : PartialAllocation P J, A.IsComplete ∧ A.fMin f = v}

/-- Optimal max-min value under a global cardinality constraint `|A.allocated| ≤ k`. -/
noncomputable def optMinCard [DecidableEq J] (f : Finset J → ℝ) (k : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ A : PartialAllocation P J, A.allocated.card ≤ k ∧ A.fMin f = v}

variable {P J}

/-- Existence of an optimal constrained partial allocation whenever `ℱ ∅` holds. -/
theorem exists_optMinConstrained (f : Finset J → ℝ) {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅) :
    ∃ A : PartialAllocation P J,
      (∀ p : P, ℱ (A.bundle p)) ∧ A.fMin f = optMinConstrained P J f ℱ := by
  let S : Set ℝ :=
    {v : ℝ | ∃ A : PartialAllocation P J, (∀ p : P, ℱ (A.bundle p)) ∧ A.fMin f = v}
  have hfin : S.Finite :=
    (Set.finite_range (PartialAllocation.fMin f)).subset fun v ⟨A, _, hA⟩ ↦ ⟨A, hA⟩
  have hne : S.Nonempty := ⟨PartialAllocation.empty.fMin f, PartialAllocation.empty,
    fun _ ↦ hℱ0, rfl⟩
  exact csSup_mem_of_finite hfin hne

/-- Every feasible constrained partial allocation has `A.fMin f ≤ optMinConstrained P J f ℱ`. -/
theorem fMin_le_optMinConstrained (f : Finset J → ℝ) {ℱ : Finset J → Prop}
    {A : PartialAllocation P J} (hA : ∀ p : P, ℱ (A.bundle p)) :
    A.fMin f ≤ optMinConstrained P J f ℱ := by
  let S : Set ℝ :=
    {v : ℝ | ∃ B : PartialAllocation P J, (∀ p : P, ℱ (B.bundle p)) ∧ B.fMin f = v}
  have hfin : S.Finite :=
    (Set.finite_range (PartialAllocation.fMin f)).subset fun v ⟨B, _, hB⟩ ↦ ⟨B, hB⟩
  exact le_csSup hfin.bddAbove ⟨A, hA, rfl⟩

/-- Upper bound criterion for `optMinConstrained`. -/
theorem optMinConstrained_le {f : Finset J → ℝ} {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅) {v : ℝ}
    (hv : ∀ A : PartialAllocation P J, (∀ p : P, ℱ (A.bundle p)) → A.fMin f ≤ v) :
    optMinConstrained P J f ℱ ≤ v := by
  obtain ⟨A, hA, hEq⟩ := exists_optMinConstrained (P := P) (J := J) f hℱ0
  rw [← hEq]
  exact hv A hA

/-- Existence of an optimal complete allocation attaining `optMin P J f`. -/
theorem exists_optMin (f : Finset J → ℝ) :
    ∃ A : PartialAllocation P J, A.IsComplete ∧ A.fMin f = optMin P J f := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  let S : Set ℝ := {v : ℝ | ∃ A : PartialAllocation P J, A.IsComplete ∧ A.fMin f = v}
  have hfin : S.Finite :=
    (Set.finite_range (PartialAllocation.fMin f)).subset fun v ⟨A, _, hA⟩ ↦ ⟨A, hA⟩
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let A₀ : PartialAllocation P J := PartialAllocation.empty.completeAt p₀
  have hne : S.Nonempty := ⟨A₀.fMin f, A₀, PartialAllocation.empty.completeAt_isComplete p₀, rfl⟩
  exact csSup_mem_of_finite hfin hne

/-- Every complete allocation satisfies `A.fMin f ≤ optMin P J f`. -/
theorem fMin_le_optMin (f : Finset J → ℝ) {A : PartialAllocation P J} (hA : A.IsComplete) :
    A.fMin f ≤ optMin P J f := by
  let S : Set ℝ := {v : ℝ | ∃ B : PartialAllocation P J, B.IsComplete ∧ B.fMin f = v}
  have hfin : S.Finite :=
    (Set.finite_range (PartialAllocation.fMin f)).subset fun v ⟨B, _, hB⟩ ↦ ⟨B, hB⟩
  exact le_csSup hfin.bddAbove ⟨A, hA, rfl⟩

/-- For monotone `f`, even partial allocations satisfy `A.fMin f ≤ optMin P J f`. -/
theorem fMin_le_optMin_of_monotone {f : Finset J → ℝ} (hmono : Monotone f)
    (A : PartialAllocation P J) :
    A.fMin f ≤ optMin P J f := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  obtain ⟨p₀⟩ := ‹Nonempty P›
  exact (A.fMin_le_completeAt hmono p₀).trans
    (fMin_le_optMin f (A.completeAt_isComplete p₀))

/-- Upper bound criterion for `optMin`. -/
theorem optMin_le {f : Finset J → ℝ} {v : ℝ}
    (hv : ∀ A : PartialAllocation P J, A.IsComplete → A.fMin f ≤ v) :
    optMin P J f ≤ v := by
  obtain ⟨A, hA, hEq⟩ := exists_optMin (P := P) (J := J) f
  rw [← hEq]
  exact hv A hA

/-- For monotone `f`, `optMin P J f = optMinConstrained P J f (fun _ ↦ True)`. -/
theorem optMin_eq_optMinConstrained_true {f : Finset J → ℝ} (hmono : Monotone f) :
    optMin P J f = optMinConstrained P J f (fun _ ↦ True) := by
  refine le_antisymm ?_ ?_
  · exact optMin_le fun A _ ↦ fMin_le_optMinConstrained f (fun _ ↦ trivial)
  · exact optMinConstrained_le trivial fun A _ ↦ fMin_le_optMin_of_monotone hmono A

/-- Nonnegativity of `optMin` for monotone `f` with `f ∅ = 0`. -/
theorem optMin_nonneg {f : Finset J → ℝ} (hmono : Monotone f) (h0 : f ∅ = 0) :
    0 ≤ optMin P J f :=
  (PartialAllocation.empty.fMin_nonneg hmono h0).trans (fMin_le_optMin_of_monotone hmono _)

/-- Nonnegativity of `optMinConstrained` for monotone `f` with `f ∅ = 0` and `ℱ ∅`. -/
theorem optMinConstrained_nonneg {f : Finset J → ℝ} (hmono : Monotone f) (h0 : f ∅ = 0)
    {ℱ : Finset J → Prop} (hℱ0 : ℱ ∅) :
    0 ≤ optMinConstrained P J f ℱ :=
  (PartialAllocation.empty.fMin_nonneg hmono h0).trans
    (fMin_le_optMinConstrained f (fun _ ↦ hℱ0))

/-- Existence of an optimal `k`-cardinality partial allocation attaining `optMinCard P J f k`. -/
theorem exists_optMinCard [DecidableEq J] (f : Finset J → ℝ) (k : ℕ) :
    ∃ A : PartialAllocation P J, A.allocated.card ≤ k ∧ A.fMin f = optMinCard P J f k := by
  let S : Set ℝ := {v : ℝ | ∃ A : PartialAllocation P J, A.allocated.card ≤ k ∧ A.fMin f = v}
  have hfin : S.Finite :=
    (Set.finite_range (PartialAllocation.fMin f)).subset fun v ⟨A, _, hA⟩ ↦ ⟨A, hA⟩
  have hempty : (PartialAllocation.empty : PartialAllocation P J).allocated.card ≤ k := by
    simp
  have hne : S.Nonempty := ⟨PartialAllocation.empty.fMin f, PartialAllocation.empty, hempty, rfl⟩
  exact csSup_mem_of_finite hfin hne

/-- Every `k`-cardinality partial allocation satisfies `A.fMin f ≤ optMinCard P J f k`. -/
theorem fMin_le_optMinCard [DecidableEq J] (f : Finset J → ℝ) {k : ℕ}
    {A : PartialAllocation P J} (hA : A.allocated.card ≤ k) :
    A.fMin f ≤ optMinCard P J f k := by
  let S : Set ℝ := {v : ℝ | ∃ B : PartialAllocation P J, B.allocated.card ≤ k ∧ B.fMin f = v}
  have hfin : S.Finite :=
    (Set.finite_range (PartialAllocation.fMin f)).subset fun v ⟨B, _, hB⟩ ↦ ⟨B, hB⟩
  exact le_csSup hfin.bddAbove ⟨A, hA, rfl⟩

/-- Nonnegativity of `optMinCard` for monotone `f` with `f ∅ = 0`. -/
theorem optMinCard_nonneg [DecidableEq J] {f : Finset J → ℝ} (hmono : Monotone f)
    (h0 : f ∅ = 0) (k : ℕ) :
    0 ≤ optMinCard P J f k := by
  have hempty : (PartialAllocation.empty : PartialAllocation P J).allocated.card ≤ k := by
    simp
  exact (PartialAllocation.empty.fMin_nonneg hmono h0).trans (fMin_le_optMinCard f hempty)

omit [Nonempty P] [Finite J] in
/-- If `|A.allocated| < |P|`, some player receives `∅`. -/
theorem exists_bundle_empty_of_card_lt [DecidableEq J] (A : PartialAllocation P J)
    (hlt : A.allocated.card < Fintype.card P) :
    ∃ p : P, A.bundle p = ∅ := by
  by_contra hall
  push Not at hall
  have h1 : ∀ p : P, 1 ≤ (A.bundle p).card := fun p ↦ Finset.one_le_card.mpr (hall p)
  have hsum : Fintype.card P ≤ A.allocated.card := by
    rw [A.card_allocated]
    calc Fintype.card P = ∑ _p : P, 1 := by simp
      _ ≤ ∑ p : P, (A.bundle p).card := Finset.sum_le_sum fun p _ ↦ h1 p
  omega

/-- If `k < Fintype.card P`, then `optMinCard P J f k = 0` when `f` is monotone and `f ∅ = 0`. -/
theorem optMinCard_eq_zero_of_lt [DecidableEq J] {f : Finset J → ℝ} (hmono : Monotone f)
    (h0 : f ∅ = 0) {k : ℕ} (hlt : k < Fintype.card P) :
    optMinCard P J f k = 0 := by
  refine le_antisymm ?_ (optMinCard_nonneg (P := P) (J := J) hmono h0 k)
  obtain ⟨A, hAk, hEq⟩ := exists_optMinCard (P := P) (J := J) f k
  rw [← hEq]
  obtain ⟨p, hp⟩ := exists_bundle_empty_of_card_lt A (lt_of_le_of_lt hAk hlt)
  exact (A.fMin_le f p).trans (by simp [hp, h0])

end OptimalValues

/-- If `Fintype.card J < Fintype.card P`, then `optMin P J f = 0` when `f` is monotone and
`f ∅ = 0` (`main.tex:319`). -/
theorem optMin_eq_zero_of_card_lt {P J : Type*} [Fintype P] [Nonempty P] [Fintype J]
    {f : Finset J → ℝ} (hmono : Monotone f) (h0 : f ∅ = 0)
    (hlt : Fintype.card J < Fintype.card P) :
    optMin P J f = 0 := by
  classical
  refine le_antisymm ?_ (optMin_nonneg hmono h0)
  refine optMin_le fun A _ ↦ ?_
  have hcard : A.allocated.card < Fintype.card P :=
    lt_of_le_of_lt (Finset.card_le_univ _) hlt
  obtain ⟨p, hp⟩ := exists_bundle_empty_of_card_lt A hcard
  exact (A.fMin_le f p).trans (by simp [hp, h0])

/-! ### Section 2.1: Hardness Reduction from Khot–Lipton–Markakis–Mehta (2008) -/

section HardnessReduction

/-- For every allocation `A`, the minimum player value is at most the average player value
(`main.tex:267`). -/
theorem fMin_le_avg {P J : Type*} [Fintype P] [Nonempty P] (f : Finset J → ℝ)
    (A : PartialAllocation P J) :
    A.fMin f ≤ A.fSum f / (Fintype.card P : ℝ) := by
  have hm : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hm]
  have hsum : (Fintype.card P : ℝ) * A.fMin f ≤ ∑ p : P, f (A.bundle p) := by
    calc (Fintype.card P : ℝ) * A.fMin f = ∑ _p : P, A.fMin f := by simp
      _ ≤ ∑ p : P, f (A.bundle p) := Finset.sum_le_sum fun p _ ↦ A.fMin_le f p
  simpa [PartialAllocation.fSum, mul_comm] using hsum

/-- YES promise of the Khot–Lipton–Markakis–Mehta (2008) identical-valuation max-sum gap problem:
every player can simultaneously receive value at least `1`. -/
def IsKLMMYes (P J : Type*) (f : Finset J → ℝ) : Prop :=
  ∃ A : PartialAllocation P J, A.IsComplete ∧ ∀ p : P, 1 ≤ f (A.bundle p)

/-- NO promise of the Khot–Lipton–Markakis–Mehta (2008) identical-valuation max-sum gap problem:
no complete allocation achieves average value exceeding `1 - e⁻¹ + ε`. -/
def IsKLMMNo (P J : Type*) [Fintype P] (f : Finset J → ℝ) (ε : ℝ) : Prop :=
  ∀ A : PartialAllocation P J, A.IsComplete →
    A.fSum f / (Fintype.card P : ℝ) ≤ 1 - Real.exp (-1) + ε

/-- Section 2.1 Corollary 2.1 reduction (`main.tex:265-270`, `khot2008inapproximability`):
any `(1 - e⁻¹ + ε)`-approximation algorithm (`ε > 0`) for identical-valuation submodular max-min
allocation distinguishes YES instances (`IsKLMMYes`) from NO instances (`IsKLMMNo · (ε / 2)`)
of the Khot–Lipton–Markakis–Mehta max-sum gap promise problem by thresholding at
`1 - e⁻¹ + ε / 2`. -/
theorem approx_distinguishes_klmmGap {P J : Type*} [Fintype P] [Nonempty P] [Finite J]
    {f : Finset J → ℝ} {ε : ℝ} (hε : 0 < ε)
    {A : PartialAllocation P J} (hA : A.IsComplete)
    (happrox : (1 - Real.exp (-1) + ε) * optMin P J f ≤ A.fMin f) :
    (IsKLMMYes P J f → 1 - Real.exp (-1) + ε / 2 < A.fMin f) ∧
    (IsKLMMNo P J f (ε / 2) → A.fMin f ≤ 1 - Real.exp (-1) + ε / 2) := by
  refine ⟨fun ⟨Astar, hcomp, h1⟩ ↦ ?_, fun hno ↦ (fMin_le_avg f A).trans (hno A hA)⟩
  have hopt : 1 ≤ optMin P J f := by
    have hmin : 1 ≤ Astar.fMin f := PartialAllocation.le_fMin_iff.mpr h1
    exact hmin.trans (fMin_le_optMin f hcomp)
  have hexp_lt : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hfac_pos : 0 < 1 - Real.exp (-1) + ε := by linarith
  have h1' : 1 - Real.exp (-1) + ε ≤ (1 - Real.exp (-1) + ε) * optMin P J f := by
    nlinarith
  linarith

end HardnessReduction

end Papers.arxiv_2604_12417

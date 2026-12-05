module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El'mira Yu. Kalimulina, "A gap theorem for
   non-trivial maximal intersecting families and an exact weighted asymptotic",
   arXiv:2607.16040, https://arxiv.org/abs/2607.16040v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
public import Mathlib.Combinatorics.SetFamily.Intersecting

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Definitions and Combinatorial Foundations for Intersecting Families

Core definitions, APIs, and foundational lemmas from Sections 1 and 2 (together with shared
definitions used in Sections 3--5) of El'mira Yu. Kalimulina, *A gap theorem for non-trivial
maximal intersecting families and an exact weighted asymptotic* (`arXiv:2607.16040`).

## Main declarations

- **Model and disjointness graph**: `nonemptySubsets`, `disjointnessGraph`, `intFam`,
  `indepFinsetsEquivIntFam`, `card_intFam_eq_merrifieldSimmonsIndex`, `hypercubeOrderIso`.
- **Kernels, stars, candidates, and maximal linked systems**: `ker`, `IsKernelBearing`,
  `IsKernelFree`, `Star`, `oneFlipStar`, `akBall`, `triangleSystem`, `oneDefect`, `IsMLS`,
  `mlsFinset`, `kernelFreeMLSFinset`, `lambda`, `isMLS_and_isKernelBearing_iff_exists_star`,
  `IsMLS.singleton_notMem_of_isKernelFree`, `IsMLS.compl_singleton_mem_of_isKernelFree`,
  `not_exists_kernelFree_intFam_of_le_two`.
- **Biased measure**: `mu_p`, `mu_p_star`, `mu_p_oneFlipStar`, `kernelFreeIntFam`,
  `maxNontrivialMu`, `maxNontrivialMu_eq_sup_kernelFreeMLS`.

## Source correspondence

- Section 1.1 and geometric hypercube remark: `nonemptySubsets`,
  `disjointnessGraph`, `intFam`, `indepFinsetsEquivIntFam`, `hypercubeOrderIso`.
- Section 1.2: `mu_p`, `maxNontrivialMu`, `oneFlipStar`, `triangleSystem`.
- Section 2: `ker`, `IsKernelBearing`, `IsKernelFree`, `Star`, `IsMLS`,
  `isMLS_and_isKernelBearing_iff_exists_star`, `maxNontrivialMu_eq_sup_kernelFreeMLS`,
  `IsMLS.singleton_notMem_of_isKernelFree`, `mu_p_star`.
- Section 5.1: `oneDefect`, `akBall`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

/-! ### 1. Model, Disjointness Graph, and Hypercube Realisation -/

section DisjointnessModel

/-- The finset $V_n = 2^{[n]} \setminus \{\emptyset\}$ of nonempty subsets of `Fin n`. -/
def nonemptySubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter Finset.Nonempty

/-- Definitional unfolding of `nonemptySubsets`. -/
lemma nonemptySubsets_def (n : ℕ) :
    nonemptySubsets n = Finset.univ.filter Finset.Nonempty := rfl

/-- Membership characterization for `nonemptySubsets`. -/
@[simp, grind =]
lemma mem_nonemptySubsets_iff {n : ℕ} {S : Finset (Fin n)} :
    S ∈ nonemptySubsets n ↔ S.Nonempty := by
  simp [nonemptySubsets]

/-- There are $2^n - 1$ nonempty subsets of `Fin n`. -/
theorem card_nonemptySubsets (n : ℕ) : #(nonemptySubsets n) = 2 ^ n - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n)))) (p := Finset.Nonempty)
  have hnot : (Finset.univ.filter fun S : Finset (Fin n) ↦ ¬ S.Nonempty) = {∅} := by
    ext S
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [hnot, Finset.card_singleton, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    at hpart
  rw [nonemptySubsets_def]
  omega

/-- The disjointness graph $D_n$ on `nonemptySubsets n`, with adjacency given by disjointness. -/
def disjointnessGraph (n : ℕ) : SimpleGraph (nonemptySubsets n) where
  Adj S T := Disjoint S.1 T.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun S h ↦ by
    have hne : S.1.Nonempty := mem_nonemptySubsets_iff.mp S.2
    exact hne.ne_empty (disjoint_self.mp h)⟩

/-- Adjacency characterization for `disjointnessGraph`. -/
@[simp, grind =]
lemma disjointnessGraph_adj_iff {n : ℕ} (S T : nonemptySubsets n) :
    (disjointnessGraph n).Adj S T ↔ Disjoint S.1 T.1 := Iff.rfl

/-- The finset $\mathrm{Int}_n$ of all intersecting families of nonempty subsets of `Fin n`. -/
noncomputable def intFam (n : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter fun ℱ ↦ ∅ ∉ ℱ ∧ (ℱ : Set (Finset (Fin n))).Intersecting

/-- Definitional unfolding of `intFam`. -/
lemma intFam_def (n : ℕ) :
    intFam n = by
      classical
      exact Finset.univ.filter fun ℱ ↦ ∅ ∉ ℱ ∧ (ℱ : Set (Finset (Fin n))).Intersecting := by
  rfl

/-- Membership characterization for `intFam`. -/
@[simp, grind =]
lemma mem_intFam_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ ∈ intFam n ↔ ∅ ∉ ℱ ∧ (ℱ : Set (Finset (Fin n))).Intersecting := by
  classical
  simp [intFam]

/-- Membership in `intFam` is equivalent to `Set.Intersecting`. -/
lemma mem_intFam_iff_intersecting {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ ∈ intFam n ↔ (ℱ : Set (Finset (Fin n))).Intersecting := by
  rw [mem_intFam_iff]
  exact ⟨And.right, fun h ↦ ⟨by simpa using h.bot_notMem, h⟩⟩

/-- The empty family is an intersecting family. -/
lemma empty_mem_intFam (n : ℕ) : (∅ : Finset (Finset (Fin n))) ∈ intFam n := by
  rw [mem_intFam_iff]
  exact ⟨Finset.notMem_empty ∅, by simp [Set.intersecting_empty]⟩

/-- Every subfamily of an intersecting family is intersecting. -/
lemma mem_intFam_of_subset {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))}
    (h𝒢 : 𝒢 ∈ intFam n) (hSub : ℱ ⊆ 𝒢) : ℱ ∈ intFam n := by
  rw [mem_intFam_iff] at h𝒢 ⊢
  exact ⟨fun h ↦ h𝒢.1 (hSub h), h𝒢.2.mono hSub⟩

/-- A set of vertices of `disjointnessGraph n` is independent iff its underlying sets form an
intersecting family. -/
theorem isIndepSet_disjointnessGraph_iff {n : ℕ} (I : Set (nonemptySubsets n)) :
    (disjointnessGraph n).IsIndepSet I ↔ (Subtype.val '' I).Intersecting := by
  constructor
  · intro hI A hA B hB hdisj
    obtain ⟨a, haI, rfl⟩ := hA
    obtain ⟨b, hbI, rfl⟩ := hB
    by_cases hab : a = b
    · subst hab
      have hne : a.1.Nonempty := mem_nonemptySubsets_iff.mp a.2
      exact hne.ne_empty (disjoint_self.mp hdisj)
    · exact hI haI hbI hab ((disjointnessGraph_adj_iff a b).mpr hdisj)
  · intro hInt a ha b hb _ hadj
    exact hInt ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ((disjointnessGraph_adj_iff a b).mp hadj)

/-- Canonical bijection between independent sets of `disjointnessGraph n` and `intFam n`. -/
noncomputable def indepFinsetsEquivIntFam (n : ℕ) :
    (disjointnessGraph n).indepFinsets ≃ intFam n where
  toFun I :=
    ⟨I.1.map ⟨Subtype.val, Subtype.val_injective⟩, by
      rw [mem_intFam_iff_intersecting]
      have hInd : (disjointnessGraph n).IsIndepSet (I.1 : Set (nonemptySubsets n)) :=
        ((disjointnessGraph n).mem_indepFinsets I.1).mp I.2
      rw [Finset.coe_map, Function.Embedding.coeFn_mk]
      exact (isIndepSet_disjointnessGraph_iff (I.1 : Set (nonemptySubsets n))).mp hInd⟩
  invFun ℱ :=
    ⟨ℱ.1.subtype (· ∈ nonemptySubsets n), by
      rw [(disjointnessGraph n).mem_indepFinsets, isIndepSet_disjointnessGraph_iff]
      have hInt : (ℱ.1 : Set (Finset (Fin n))).Intersecting :=
        mem_intFam_iff_intersecting.mp ℱ.2
      refine hInt.mono ?_
      rintro S ⟨a, ha, rfl⟩
      simpa using ha⟩
  left_inv I := by ext S; simp
  right_inv ℱ := by
    ext S
    have hmem : S ∈ ℱ.1 → S ∈ nonemptySubsets n := fun hS ↦ by
      rw [mem_nonemptySubsets_iff, Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact (mem_intFam_iff.mp ℱ.2).1 hS
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨T, hT, hTS⟩
      exact hTS ▸ (Finset.mem_subtype.mp (by simpa using hT))
    · intro hS
      exact ⟨⟨S, hmem hS⟩, hS, rfl⟩

/-- Forward map characterization for `indepFinsetsEquivIntFam`. -/
@[simp]
lemma indepFinsetsEquivIntFam_apply {n : ℕ} (I : (disjointnessGraph n).indepFinsets) :
    (indepFinsetsEquivIntFam n I : Finset (Finset (Fin n))) =
      I.1.map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Inverse map characterization for `indepFinsetsEquivIntFam`. -/
@[simp]
lemma indepFinsetsEquivIntFam_symm_apply {n : ℕ} (ℱ : intFam n) :
    ((indepFinsetsEquivIntFam n).symm ℱ : Finset (nonemptySubsets n)) =
      ℱ.1.subtype (· ∈ nonemptySubsets n) := rfl

/-- The cardinality of $\mathrm{Int}_n$ equals the Merrifield–Simmons index of $D_n$. -/
theorem card_intFam_eq_merrifieldSimmonsIndex (n : ℕ) :
    #(intFam n) = (disjointnessGraph n).merrifieldSimmonsIndex := by
  rw [(disjointnessGraph n).merrifieldSimmonsIndex_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (indepFinsetsEquivIntFam n)).symm

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Order isomorphism between `Finset (Fin n)` and the Boolean hypercube `Fin n → Fin 2` via
indicator vectors. -/
def hypercubeOrderIso (n : ℕ) : Finset (Fin n) ≃o (Fin n → Fin 2) where
  toFun S i := if i ∈ S then 1 else 0
  invFun x := Finset.univ.filter fun i ↦ x i = 1
  left_inv S := by ext i; simp
  right_inv x := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin2_eq_zero_or_one (x i) with hxi | hxi <;> simp [hxi]
  map_rel_iff' := by
    intro S T
    simp only [Equiv.coe_fn_mk, Pi.le_def]
    constructor
    · intro h i hiS
      have hi := h i
      simp only [hiS, ↓reduceIte] at hi
      by_contra hiT
      simp only [hiT, ↓reduceIte] at hi
      exact absurd hi (by decide)
    · intro hST i
      by_cases hiS : i ∈ S
      · simp [hiS, hST hiS]
      · simp [hiS]

/-- Forward application of `hypercubeOrderIso`. -/
@[simp]
lemma hypercubeOrderIso_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    hypercubeOrderIso n S i = if i ∈ S then 1 else 0 := rfl

/-- Inverse application of `hypercubeOrderIso`. -/
@[simp]
lemma hypercubeOrderIso_symm_apply {n : ℕ} (x : Fin n → Fin 2) :
    (hypercubeOrderIso n).symm x = Finset.univ.filter fun i ↦ x i = 1 := rfl

/-- Nonempty subsets correspond under `hypercubeOrderIso` to nonzero vertices of the hypercube. -/
theorem mem_nonemptySubsets_iff_hypercubeOrderIso_ne_zero {n : ℕ} (S : Finset (Fin n)) :
    S ∈ nonemptySubsets n ↔ hypercubeOrderIso n S ≠ 0 := by
  rw [mem_nonemptySubsets_iff, Finset.nonempty_iff_ne_empty]
  have hzero : hypercubeOrderIso n ∅ = 0 := by
    funext i
    simp only [hypercubeOrderIso_apply, Finset.notMem_empty, ↓reduceIte, Pi.zero_apply]
  rw [ne_eq, ne_eq, ← (hypercubeOrderIso n).injective.eq_iff, hzero]

/-- Covering edges in `Finset (Fin n)` correspond to covering edges in the hypercube. -/
theorem covBy_iff_hypercubeOrderIso_covBy {n : ℕ} (S T : Finset (Fin n)) :
    S ⋖ T ↔ hypercubeOrderIso n S ⋖ hypercubeOrderIso n T :=
  (apply_covBy_apply_iff (hypercubeOrderIso n)).symm

private lemma fin2_lt_iff_eq_zero_and_eq_one (a b : Fin 2) :
    a < b ↔ a = 0 ∧ b = 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Covering edges in `Fin n → Fin 2` are exactly the directed Hamming-1 edges. -/
theorem hypercube_covBy_iff {n : ℕ} (x y : Fin n → Fin 2) :
    x ⋖ y ↔ x ≤ y ∧ #(Finset.univ.filter fun i ↦ x i ≠ y i) = 1 := by
  constructor
  · intro hcov
    have hlt := hcov.lt
    have hle := hlt.le
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra hno
      push Not at hno
      exact hlt.ne (funext hno)
    have huniq : Finset.univ.filter (fun i ↦ x i ≠ y i) = {i₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ hi₀⟩
      by_contra hne
      let z : Fin n → Fin 2 := Function.update y j (x j)
      have hxz : x < z := lt_of_le_of_ne (fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [z]
        · simp [z, hkj, hle k]) (fun heq ↦ by
        have hval := congrFun heq i₀
        simp only [z, Function.update_of_ne (Ne.symm hne)] at hval
        exact hi₀ hval)
      have hzy : z < y := lt_of_le_of_ne (fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [z, hle k]
        · simp [z, hkj]) (fun heq ↦ by
        have hval := congrFun heq j
        simp only [z, Function.update_self] at hval
        exact hj hval)
      exact hcov.2 hxz hzy
    exact ⟨hle, by rw [huniq, Finset.card_singleton]⟩
  · rintro ⟨hle, hcard⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    have hi₀_ne : x i₀ ≠ y i₀ := by
      have hm : i₀ ∈ Finset.univ.filter (fun i ↦ x i ≠ y i) := by
        rw [hi₀]; exact Finset.mem_singleton_self i₀
      exact (Finset.mem_filter.mp hm).2
    have hlt : x < y := lt_of_le_of_ne hle fun heq ↦ hi₀_ne (congrFun heq i₀)
    refine ⟨hlt, fun z hxz hzy ↦ ?_⟩
    have hagree : ∀ j ≠ i₀, z j = x j ∧ x j = y j := fun j hj ↦ by
      have hxyj : x j = y j := by
        by_contra hne
        have hjmem : j ∈ Finset.univ.filter (fun i ↦ x i ≠ y i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hi₀, Finset.mem_singleton] at hjmem
        exact hj hjmem
      have hxzj := hxz.le j
      have hzyj := hzy.le j
      rw [← hxyj] at hzyj
      exact ⟨le_antisymm hzyj hxzj, hxyj⟩
    have hlt_i₀ : x i₀ < y i₀ := lt_of_le_of_ne (hle i₀) hi₀_ne
    rcases (fin2_lt_iff_eq_zero_and_eq_one (x i₀) (y i₀)).mp hlt_i₀ with ⟨hx0, hy1⟩
    rcases fin2_eq_zero_or_one (z i₀) with hzi | hzi
    · exact hxz.ne (funext fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; rw [hx0, hzi]
        · exact (hagree j hj).1.symm)
    · exact hzy.ne (funext fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; rw [hzi, hy1]
        · exact (hagree j hj).1.trans (hagree j hj).2)

/-- Covering edges in `Finset (Fin n)` match Hamming-1 edges under `hypercubeOrderIso`. -/
theorem covBy_iff_hammingOne {n : ℕ} (S T : Finset (Fin n)) :
    S ⋖ T ↔ S ⊆ T ∧ #(Finset.univ.filter fun i ↦
      hypercubeOrderIso n S i ≠ hypercubeOrderIso n T i) = 1 := by
  rw [covBy_iff_hypercubeOrderIso_covBy, hypercube_covBy_iff, (hypercubeOrderIso n).le_iff_le]

/-- Under `hypercubeOrderIso`, `Sᶜ` maps to the antipodal involution `fun i ↦ 1 - x i`. -/
theorem hypercubeOrderIso_compl {n : ℕ} (S : Finset (Fin n)) :
    hypercubeOrderIso n Sᶜ = fun i ↦ 1 - hypercubeOrderIso n S i := by
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

end DisjointnessModel

/-! ### 2. Kernels, Stars, Extremal Candidates, and Maximal Linked Systems -/

section KernelAndMLS

/-- The kernel $\ker(\mathcal{F}) = \bigcap_{S \in \mathcal{F}} S$, with $\ker(\emptyset) = [n]$. -/
def ker (n : ℕ) (ℱ : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∀ S ∈ ℱ, i ∈ S

/-- Definitional unfolding of `ker`. -/
lemma ker_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    ker n ℱ = Finset.univ.filter fun i ↦ ∀ S ∈ ℱ, i ∈ S := rfl

/-- The empty family has kernel `Finset.univ`. -/
@[simp]
lemma ker_empty (n : ℕ) : ker n ∅ = Finset.univ := by ext i; simp [ker]

/-- Membership characterization for `ker`. -/
@[simp, grind =]
lemma mem_ker_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} {i : Fin n} :
    i ∈ ker n ℱ ↔ ∀ S ∈ ℱ, i ∈ S := by simp [ker]

/-- Taking a larger family shrinks the kernel. -/
lemma ker_anti {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))} (h : ℱ ⊆ 𝒢) :
    ker n 𝒢 ⊆ ker n ℱ := fun _ hi ↦
  mem_ker_iff.mpr fun S hS ↦ mem_ker_iff.mp hi S (h hS)

/-- A family is kernel-bearing (trivial) if its kernel is nonempty. -/
def IsKernelBearing (n : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  (ker n ℱ).Nonempty

/-- Definitional unfolding of `IsKernelBearing`. -/
lemma isKernelBearing_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    IsKernelBearing n ℱ ↔ (ker n ℱ).Nonempty := Iff.rfl

/-- A family is kernel-bearing iff some element belongs to all of its members. -/
lemma isKernelBearing_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsKernelBearing n ℱ ↔ ∃ i : Fin n, ∀ S ∈ ℱ, i ∈ S := by
  simp [isKernelBearing_def, Finset.Nonempty]

/-- Decidability of `IsKernelBearing`. -/
instance decidableIsKernelBearing (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Decidable (IsKernelBearing n ℱ) :=
  decidable_of_iff (ker n ℱ).Nonempty (isKernelBearing_def n ℱ).symm

/-- For $1 \le n$, the empty family is kernel-bearing. -/
lemma isKernelBearing_empty {n : ℕ} (hn : 1 ≤ n) :
    IsKernelBearing n (∅ : Finset (Finset (Fin n))) :=
  isKernelBearing_iff.mpr ⟨⟨0, hn⟩, fun _ hS ↦ absurd hS (Finset.notMem_empty _)⟩

/-- A family is kernel-free (non-trivial) if its kernel is empty. -/
def IsKernelFree (n : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ¬ IsKernelBearing n ℱ

/-- Definitional unfolding of `IsKernelFree`. -/
lemma isKernelFree_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    IsKernelFree n ℱ ↔ ¬ IsKernelBearing n ℱ := Iff.rfl

/-- Decidability of `IsKernelFree`. -/
instance decidableIsKernelFree (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Decidable (IsKernelFree n ℱ) :=
  inferInstanceAs (Decidable (¬ IsKernelBearing n ℱ))

/-- A family is kernel-free iff its kernel is `∅`. -/
lemma isKernelFree_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsKernelFree n ℱ ↔ ker n ℱ = ∅ := by
  rw [isKernelFree_def, isKernelBearing_def, Finset.not_nonempty_iff_eq_empty]

/-- A family is kernel-free iff for every coordinate some member avoids it. -/
lemma isKernelFree_iff_forall {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsKernelFree n ℱ ↔ ∀ i : Fin n, ∃ S ∈ ℱ, i ∉ S := by
  rw [isKernelFree_def, isKernelBearing_iff]; push Not; rfl

/-- Every superset of a kernel-free family is kernel-free. -/
lemma isKernelFree_mono {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin n))}
    (h : ℱ ⊆ 𝒢) (hℱ : IsKernelFree n ℱ) : IsKernelFree n 𝒢 := fun h𝒢 ↦
  let ⟨i, hi⟩ := h𝒢
  hℱ ⟨i, ker_anti h hi⟩

/-- For $1 \le n$, every kernel-free family is nonempty. -/
lemma IsKernelFree.nonempty {n : ℕ} (hn : 1 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsKernelFree n ℱ) : ℱ.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact hℱ (isKernelBearing_empty hn)

/-- The star $\Star(i) = \{S \in V_n : i \in S\}$ centered at $i \in [n]$. -/
def Star (n : ℕ) (i : Fin n) : Finset (Finset (Fin n)) :=
  (nonemptySubsets n).filter (i ∈ ·)

/-- Definitional unfolding of `Star`. -/
lemma star_def (n : ℕ) (i : Fin n) :
    Star n i = (nonemptySubsets n).filter (i ∈ ·) := rfl

/-- Membership characterization for `Star`. -/
@[simp, grind =]
lemma mem_star_iff {n : ℕ} {i : Fin n} {S : Finset (Fin n)} :
    S ∈ Star n i ↔ i ∈ S := by
  simp only [Star, Finset.mem_filter, mem_nonemptySubsets_iff, and_iff_right_iff_imp]
  exact fun hi ↦ ⟨i, hi⟩

/-- Under `hypercubeOrderIso`, `Star n i` is the facet $\{x \in Q_n : x_i = 1\}$. -/
theorem mem_star_iff_hypercubeOrderIso {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    S ∈ Star n i ↔ hypercubeOrderIso n S i = 1 := by
  rw [mem_star_iff, hypercubeOrderIso_apply]
  by_cases hi : i ∈ S <;> simp [hi]

/-- Each star `Star n i` has cardinality $2^{n-1}$. -/
theorem card_star (n : ℕ) (i : Fin n) : #(Star n i) = 2 ^ (n - 1) := by
  have hbij : #(Star n i) = #((Finset.univ.erase i).powerset) := by
    refine Finset.card_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase i (Finset.subset_univ S)
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hi₁ : i ∈ S₁ := mem_star_iff.mp hS₁
      have hi₂ : i ∈ S₂ := mem_star_iff.mp hS₂
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, hEq]
    · intro T hT
      have hTi : i ∉ T := fun hi ↦ (Finset.notMem_erase i Finset.univ)
        ((Finset.mem_powerset.mp hT) hi)
      refine ⟨insert i T, mem_star_iff.mpr (Finset.mem_insert_self i T),
        Finset.erase_insert hTi⟩
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Every star belongs to `intFam n`. -/
lemma star_mem_intFam (n : ℕ) (i : Fin n) : Star n i ∈ intFam n := by
  rw [mem_intFam_iff]
  refine ⟨by simp, fun S hS T hT hdisj ↦ ?_⟩
  exact Finset.disjoint_left.mp hdisj (mem_star_iff.mp hS) (mem_star_iff.mp hT)

/-- The kernel of `Star n i` is `{i}`. -/
@[simp]
theorem ker_star (n : ℕ) (i : Fin n) : ker n (Star n i) = {i} := by
  ext j
  simp only [mem_ker_iff, mem_star_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ Finset.mem_singleton.mp (h {i} (Finset.mem_singleton_self i)),
    fun h _ hiS ↦ h ▸ hiS⟩

/-- Stars are pairwise distinct. -/
theorem star_injective (n : ℕ) : Function.Injective (Star n) := by
  intro i j hEq
  have hk := congrArg (ker n) hEq
  rw [ker_star, ker_star] at hk
  exact Finset.singleton_injective hk

/-- The one-flip star
$\mathcal{F}_a^* = (\Star(a) \setminus \{\{a\}\}) \cup \{[n] \setminus \{a\}\}$. -/
def oneFlipStar (n : ℕ) (a : Fin n) : Finset (Finset (Fin n)) :=
  insert ({a}ᶜ) ((Star n a).erase {a})

/-- Definitional unfolding of `oneFlipStar`. -/
lemma oneFlipStar_def (n : ℕ) (a : Fin n) :
    oneFlipStar n a = insert ({a}ᶜ) ((Star n a).erase {a}) := rfl

/-- Membership characterization for `oneFlipStar`. -/
@[simp, grind =]
lemma mem_oneFlipStar_iff {n : ℕ} {a : Fin n} {S : Finset (Fin n)} :
    S ∈ oneFlipStar n a ↔ S = {a}ᶜ ∨ (a ∈ S ∧ S ≠ {a}) := by
  simp [oneFlipStar, and_comm]

/-- Each one-flip star has cardinality $2^{n-1}$. -/
theorem card_oneFlipStar (n : ℕ) (a : Fin n) : #(oneFlipStar n a) = 2 ^ (n - 1) := by
  have hnot : {a}ᶜ ∉ (Star n a).erase {a} := fun h ↦ by
    have hmem := mem_star_iff.mp (Finset.mem_erase.mp h).2
    simp at hmem
  have hsing : {a} ∈ Star n a := mem_star_iff.mpr (Finset.mem_singleton_self a)
  have hpos : 1 ≤ #(Star n a) := Finset.card_pos.mpr ⟨{a}, hsing⟩
  rw [oneFlipStar_def, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hsing,
    card_star, Nat.sub_add_cancel (by rwa [card_star] at hpos)]

/-- For $2 \le n$, every one-flip star belongs to `intFam n`. -/
lemma oneFlipStar_mem_intFam {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    oneFlipStar n a ∈ intFam n := by
  have hcompl_ne : ({a}ᶜ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
  rw [mem_intFam_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_oneFlipStar_iff]
    rintro (h | ⟨ha, _⟩)
    · exact hcompl_ne.ne_empty h.symm
    · exact Finset.notMem_empty a ha
  · intro S hS T hT hdisj
    rw [Finset.mem_coe, mem_oneFlipStar_iff] at hS hT
    rcases hS with rfl | ⟨haS, hneS⟩ <;> rcases hT with rfl | ⟨haT, hneT⟩
    · exact hcompl_ne.ne_empty (disjoint_self.mp hdisj)
    · have hsub : ∃ b ∈ T, b ≠ a := by
        by_contra hno; push Not at hno
        exact hneT (Finset.eq_singleton_iff_unique_mem.mpr ⟨haT, hno⟩)
      obtain ⟨b, hbT, hba⟩ := hsub
      exact Finset.disjoint_left.mp hdisj (Finset.mem_compl.mpr (by simpa using hba)) hbT
    · have hsub : ∃ b ∈ S, b ≠ a := by
        by_contra hno; push Not at hno
        exact hneS (Finset.eq_singleton_iff_unique_mem.mpr ⟨haS, hno⟩)
      obtain ⟨b, hbS, hba⟩ := hsub
      exact Finset.disjoint_left.mp hdisj hbS (Finset.mem_compl.mpr (by simpa using hba))
    · exact Finset.disjoint_left.mp hdisj haS haT

/-- For $3 \le n$, every one-flip star is kernel-free. -/
lemma isKernelFree_oneFlipStar {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    IsKernelFree n (oneFlipStar n a) := by
  rw [isKernelFree_iff_forall]
  intro i
  by_cases hia : i = a
  · refine ⟨{a}ᶜ, mem_oneFlipStar_iff.mpr (Or.inl rfl), ?_⟩; simp [hia]
  · have hrest : 0 < #((Finset.univ.erase a).erase i) := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hrest
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    refine ⟨{a, j}, mem_oneFlipStar_iff.mpr (Or.inr ⟨by simp, fun hEq ↦ ?_⟩), ?_⟩
    · exact hja (Finset.mem_singleton.mp (hEq ▸ Finset.mem_insert_of_mem (by simp)))
    · simp [hia, hji.symm]

/-- For $4 \le n$, the $n$ one-flip stars are pairwise distinct. -/
theorem oneFlipStar_injective {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (oneFlipStar n) := by
  intro a b hEq
  by_contra hab
  have hrest : 0 < #((Finset.univ.erase a).erase b) := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hrest
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hmem_b : ({b, c} : Finset (Fin n)) ∈ oneFlipStar n b := by
    rw [mem_oneFlipStar_iff]
    refine Or.inr ⟨Finset.mem_insert_self b {c}, fun heq ↦ ?_⟩
    exact hcb (Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem (by simp)))
  rw [← hEq, mem_oneFlipStar_iff] at hmem_b
  rcases hmem_b with hcompl | ⟨ha, _⟩
  · have hcard := congrArg Finset.card hcompl
    rw [Finset.card_pair hcb.symm, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      at hcard
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hab rfl
    · exact hca rfl

/-- The Ahlswede–Khachatrian ball $\{S \subseteq [n] : |S \cap T| \ge t\}$. -/
def akBall (n : ℕ) (T : Finset (Fin n)) (t : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ t ≤ #(S ∩ T)

/-- Definitional unfolding of `akBall`. -/
lemma akBall_def (n : ℕ) (T : Finset (Fin n)) (t : ℕ) :
    akBall n T t = Finset.univ.filter fun S ↦ t ≤ #(S ∩ T) := rfl

/-- Membership characterization for `akBall`. -/
@[simp, grind =]
lemma mem_akBall_iff {n : ℕ} {T : Finset (Fin n)} {t : ℕ} {S : Finset (Fin n)} :
    S ∈ akBall n T t ↔ t ≤ #(S ∩ T) := by simp [akBall]

/-- The triangle system $\mathcal{T}_B = \{S \subseteq [4] : |S \cap B| \ge 2\}$ on `[4]`. -/
def triangleSystem (B : Finset (Fin 4)) : Finset (Finset (Fin 4)) :=
  akBall 4 B 2

/-- Definitional unfolding of `triangleSystem`. -/
lemma triangleSystem_def (B : Finset (Fin 4)) :
    triangleSystem B = akBall 4 B 2 := rfl

/-- Membership characterization for `triangleSystem`. -/
@[simp, grind =]
lemma mem_triangleSystem_iff {B S : Finset (Fin 4)} :
    S ∈ triangleSystem B ↔ 2 ≤ #(S ∩ B) := by simp [triangleSystem]

/-- For a $3$-element subset $B \subseteq [4]$, $\mathcal{T}_B = \binom{B}{2} \cup \binom{[4]}{3}
\cup \{[4]\}$. -/
theorem triangleSystem_eq_union {B : Finset (Fin 4)} (hB : #B = 3) :
    triangleSystem B = B.powersetCard 2 ∪ Finset.univ.powersetCard 3 ∪ {Finset.univ} := by
  ext S
  simp only [mem_triangleSystem_iff, Finset.mem_union, Finset.mem_powersetCard,
    Finset.mem_singleton, Finset.subset_univ, true_and]
  constructor
  · intro h2
    have hcard : #S ≤ 4 := by simpa using S.card_le_univ
    have hge2 : 2 ≤ #S := h2.trans (Finset.card_le_card Finset.inter_subset_left)
    rcases (by omega : #S = 2 ∨ #S = 3 ∨ #S = 4) with hS2 | hS3 | hS4
    · left; left
      have hsub : S ⊆ B := by
        have hle : #(S ∩ B) ≤ #S := Finset.card_le_card Finset.inter_subset_left
        have hEq : S ∩ B = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact hEq ▸ Finset.inter_subset_right
      exact ⟨hsub, hS2⟩
    · left; right; exact hS3
    · right; exact Finset.eq_univ_of_card S (by simpa using hS4)
  · rintro ((⟨hSB, hS2⟩ | hS3) | rfl)
    · rw [Finset.inter_eq_left.mpr hSB]; omega
    · have hun : #(S ∪ B) ≤ 4 := by simpa using (S ∪ B).card_le_univ
      have hinc := Finset.card_union_add_card_inter S B
      omega
    · simp [hB]

/-- Every `triangleSystem B` with `#B = 3` belongs to `intFam 4`. -/
lemma triangleSystem_mem_intFam {B : Finset (Fin 4)} (hB : #B = 3) :
    triangleSystem B ∈ intFam 4 := by
  rw [mem_intFam_iff]
  refine ⟨by simp, fun S hS T hT hdisj ↦ ?_⟩
  rw [Finset.mem_coe, mem_triangleSystem_iff] at hS hT
  have hsub : (S ∩ B) ∪ (T ∩ B) ⊆ B :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hd : Disjoint (S ∩ B) (T ∩ B) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hB] at hle
  omega

/-- Every `triangleSystem B` with `#B = 3` is kernel-free. -/
lemma isKernelFree_triangleSystem {B : Finset (Fin 4)} (hB : #B = 3) :
    IsKernelFree 4 (triangleSystem B) := by
  rw [isKernelFree_iff_forall]
  intro i
  by_cases hi : i ∈ B
  · have hcard : #(B.erase i) = 2 := by rw [Finset.card_erase_of_mem hi, hB]
    refine ⟨B.erase i, mem_triangleSystem_iff.mpr ?_, Finset.notMem_erase i B⟩
    rw [Finset.inter_eq_left.mpr (Finset.erase_subset i B), hcard]
  · refine ⟨B, mem_triangleSystem_iff.mpr ?_, hi⟩
    rw [Finset.inter_self, hB]; omega

/-- The one-defect system $U_{i, B} = \{S \ni i : S \cap B \neq \emptyset\} \cup
\{S \not\ni i : B \subseteq S\}$. -/
def oneDefect (n : ℕ) (i : Fin n) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ (i ∈ S ∧ (S ∩ B).Nonempty) ∨ (i ∉ S ∧ B ⊆ S)

/-- Definitional unfolding of `oneDefect`. -/
lemma oneDefect_def (n : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    oneDefect n i B =
      Finset.univ.filter fun S ↦ (i ∈ S ∧ (S ∩ B).Nonempty) ∨ (i ∉ S ∧ B ⊆ S) := rfl

/-- Membership characterization for `oneDefect`. -/
@[simp, grind =]
lemma mem_oneDefect_iff {n : ℕ} {i : Fin n} {B S : Finset (Fin n)} :
    S ∈ oneDefect n i B ↔ (i ∈ S ∧ (S ∩ B).Nonempty) ∨ (i ∉ S ∧ B ⊆ S) := by
  simp [oneDefect]

/-- The one-defect system $U_{i, [n] \setminus \{i\}}$ equals the one-flip star
$\mathcal{F}_i^*$. -/
theorem oneDefect_compl_singleton_eq_oneFlipStar {n : ℕ} (i : Fin n) :
    oneDefect n i ({i}ᶜ) = oneFlipStar n i := by
  ext S
  rw [mem_oneDefect_iff, mem_oneFlipStar_iff]
  by_cases hi : i ∈ S
  · have hne : (S ∩ {i}ᶜ).Nonempty ↔ S ≠ {i} := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, ne_eq]
      constructor
      · intro hne heq; apply hne; subst heq; ext x; simp
      · intro hne hemp; apply hne; ext x
        simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hi⟩
        by_contra hxi
        have hxmem : x ∈ S ∩ ({i}ᶜ : Finset (Fin n)) :=
          Finset.mem_inter.mpr ⟨hx, Finset.mem_compl.mpr (by simpa using hxi)⟩
        rw [hemp] at hxmem; exact Finset.notMem_empty x hxmem
    have hneq : S ≠ {i}ᶜ := fun hEq ↦ by
      have hic : i ∈ ({i}ᶜ : Finset (Fin n)) := hEq ▸ hi; simp at hic
    simp [hi, hne, hneq]
  · have hcompl : {i}ᶜ ⊆ S ↔ S = {i}ᶜ := by
      refine ⟨fun h ↦ Finset.Subset.antisymm ?_ h, fun h ↦ h ▸ Finset.Subset.rfl⟩
      intro x hx
      simp only [Finset.mem_compl, Finset.mem_singleton]
      exact fun hxi ↦ hi (hxi ▸ hx)
    simp [hi, hcompl]

/-- A maximal linked system (MLS) on `Fin n`: an inclusion-maximal member of `intFam n`. -/
def IsMLS (n : ℕ) (M : Finset (Finset (Fin n))) : Prop :=
  M ∈ intFam n ∧ ∀ ℱ ∈ intFam n, M ⊆ ℱ → ℱ = M

/-- Definitional unfolding of `IsMLS`. -/
lemma isMLS_def (n : ℕ) (M : Finset (Finset (Fin n))) :
    IsMLS n M ↔ M ∈ intFam n ∧ ∀ ℱ ∈ intFam n, M ⊆ ℱ → ℱ = M := Iff.rfl

/-- An MLS belongs to `intFam n`. -/
lemma IsMLS.mem_intFam {n : ℕ} {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    M ∈ intFam n := hM.1

/-- An MLS is intersecting. -/
lemma IsMLS.intersecting {n : ℕ} {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    (M : Set (Finset (Fin n))).Intersecting :=
  (mem_intFam_iff.mp hM.1).2

/-- The empty set does not belong to an MLS. -/
lemma IsMLS.empty_notMem {n : ℕ} {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    ∅ ∉ M :=
  (mem_intFam_iff.mp hM.1).1

/-- `IsMLS n M` is equivalent to `Maximal` intersecting in `Finset (Finset (Fin n))`. -/
theorem isMLS_iff_maximal {n : ℕ} (M : Finset (Finset (Fin n))) :
    IsMLS n M ↔
      Maximal (fun ℱ : Finset (Finset (Fin n)) ↦ (ℱ : Set (Finset (Fin n))).Intersecting) M := by
  rw [isMLS_def, Maximal]
  simp only [mem_intFam_iff_intersecting]
  constructor
  · rintro ⟨hM, hmax⟩
    exact ⟨hM, fun ℱ hℱ hsub ↦ (hmax ℱ hℱ hsub).subset⟩
  · rintro ⟨hM, hmax⟩
    exact ⟨hM, fun ℱ hℱ hsub ↦ Finset.Subset.antisymm (hmax hℱ hsub) hsub⟩

/-- Every MLS is upward closed. -/
theorem IsMLS.isUpperSet {n : ℕ} {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    IsUpperSet (M : Set (Finset (Fin n))) :=
  hM.intersecting.isUpperSet' fun ℱ hℱ hsub ↦
    (hM.2 ℱ (mem_intFam_iff_intersecting.mpr hℱ) hsub).symm

/-- For $1 \le n$, an MLS contains `Finset.univ`. -/
theorem IsMLS.univ_mem {n : ℕ} (hn : 1 ≤ n) {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    Finset.univ ∈ M := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_fin]; omega
  by_contra hnot
  have hIns : insert (Finset.univ : Finset (Fin n)) M ∈ intFam n := by
    rw [mem_intFam_iff_intersecting, Finset.coe_insert]
    refine hM.intersecting.insert hne.ne_empty fun S hS hdisj ↦ ?_
    rw [Finset.disjoint_left] at hdisj
    have hSE : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hdisj (Finset.mem_univ x) hx
    exact hM.empty_notMem (hSE ▸ hS)
  have hEq := hM.2 _ hIns (Finset.subset_insert _ _)
  exact hnot (hEq ▸ Finset.mem_insert_self _ _)

private lemma nontriv_finset_fin {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Finset (Fin n)) :=
  ⟨⟨∅, Finset.univ, fun h ↦ by
    have hc := congrArg Finset.card h
    rw [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hc
    omega⟩⟩

/-- For $1 \le n$, an MLS contains exactly one set from every complementary pair `(S, Sᶜ)`. -/
theorem isMLS_iff_compl_all {n : ℕ} (hn : 1 ≤ n) (M : Finset (Finset (Fin n))) :
    IsMLS n M ↔ M ∈ intFam n ∧ ∀ S : Finset (Fin n), S ∈ M ↔ Sᶜ ∉ M := by
  have hNe : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hNontriv : Nontrivial (Finset (Fin n)) := nontriv_finset_fin hn
  constructor
  · intro hM
    refine ⟨hM.1, fun S ↦ ⟨fun hS hSc ↦ hM.intersecting hS hSc disjoint_compl_right, fun hSc ↦ ?_⟩⟩
    have hmax : 2 * #M = Fintype.card (Finset (Fin n)) :=
      (hM.intersecting.is_max_iff_card_eq).mp fun ℱ hℱ hsub ↦
        (hM.2 ℱ (mem_intFam_iff_intersecting.mpr hℱ) hsub).symm
    have huniv : M.disjUnion (M.map ⟨compl, compl_injective⟩)
        hM.intersecting.disjoint_map_compl = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_disjUnion, Finset.card_map, ← Nat.two_mul, hmax]
    have hmem : S ∈ M.disjUnion (M.map ⟨compl, compl_injective⟩)
        hM.intersecting.disjoint_map_compl := huniv ▸ Finset.mem_univ S
    rw [Finset.mem_disjUnion, Finset.mem_map] at hmem
    rcases hmem with hS | ⟨T, hTM, hTc⟩
    · exact hS
    · exfalso
      apply hSc
      have hEq : Sᶜ = T := by
        calc
          Sᶜ = Tᶜᶜ := congrArg compl hTc.symm
          _ = T := compl_compl T
      exact hEq ▸ hTM
  · rintro ⟨hM, hcompl⟩
    refine ⟨hM, fun ℱ hℱ hsub ↦ ?_⟩
    rw [Finset.Subset.antisymm_iff]
    refine ⟨?_, hsub⟩
    intro S hS
    by_contra hnot
    have hSc : Sᶜ ∈ M := (hcompl S).not_left.mp hnot
    exact (mem_intFam_iff.mp hℱ).2 hS (hsub hSc) disjoint_compl_right

/-- For $1 \le n$, an MLS is characterized by membership in `intFam n`, containing `Finset.univ`,
and selecting one member from each nontrivial complementary pair. -/
theorem isMLS_iff_compl {n : ℕ} (hn : 1 ≤ n) (M : Finset (Finset (Fin n))) :
    IsMLS n M ↔
      M ∈ intFam n ∧ Finset.univ ∈ M ∧
        ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → (S ∈ M ↔ Sᶜ ∉ M) := by
  rw [isMLS_iff_compl_all hn]
  constructor
  · rintro ⟨hM, hcompl⟩
    refine ⟨hM, (hcompl Finset.univ).mpr (by simpa using (mem_intFam_iff.mp hM).1),
      fun S _ _ ↦ hcompl S⟩
  · rintro ⟨hM, huniv, hpair⟩
    refine ⟨hM, fun S ↦ ?_⟩
    by_cases hE : S = ∅
    · subst hE; simp [(mem_intFam_iff.mp hM).1, huniv]
    · by_cases hU : S = Finset.univ
      · subst hU; simp [huniv, (mem_intFam_iff.mp hM).1]
      · exact hpair S (Finset.nonempty_iff_ne_empty.mpr hE) hU

/-- For $1 \le n$, every MLS has cardinality $2^{n-1}$. -/
theorem IsMLS.card_eq {n : ℕ} (hn : 1 ≤ n) {M : Finset (Finset (Fin n))} (hM : IsMLS n M) :
    #M = 2 ^ (n - 1) := by
  have hNe : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hNontriv : Nontrivial (Finset (Fin n)) := nontriv_finset_fin hn
  have hmax : 2 * #M = Fintype.card (Finset (Fin n)) :=
    (hM.intersecting.is_max_iff_card_eq).mp fun ℱ hℱ hsub ↦
      (hM.2 ℱ (mem_intFam_iff_intersecting.mpr hℱ) hsub).symm
  rw [Fintype.card_finset, Fintype.card_fin] at hmax
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, pow_add, pow_one, mul_comm _ 2] at hmax ⊢
  omega

/-- For $1 \le n$, `S ∈ M ↔ Sᶜ ∉ M` for every `S` when `IsMLS n M`. -/
lemma IsMLS.mem_iff_compl_notMem {n : ℕ} (hn : 1 ≤ n) {M : Finset (Finset (Fin n))}
    (hM : IsMLS n M) (S : Finset (Fin n)) : S ∈ M ↔ Sᶜ ∉ M :=
  ((isMLS_iff_compl_all hn M).mp hM).2 S

/-- For any MLS `M`, if `S ∈ M` then `Sᶜ ∉ M`. -/
lemma IsMLS.compl_notMem_of_mem {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMLS n M) {S : Finset (Fin n)} (hS : S ∈ M) : Sᶜ ∉ M := fun hSc ↦
  hM.intersecting hS hSc disjoint_compl_right

/-- For $1 \le n$ and any MLS `M`, if `S ∉ M` then `Sᶜ ∈ M`. -/
lemma IsMLS.compl_mem_of_notMem {n : ℕ} (hn : 1 ≤ n) {M : Finset (Finset (Fin n))}
    (hM : IsMLS n M) {S : Finset (Fin n)} (hS : S ∉ M) : Sᶜ ∈ M :=
  (hM.mem_iff_compl_notMem hn S).not_left.mp hS

/-- Every intersecting family extends to an MLS. -/
theorem exists_isMLS_superset {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) :
    ∃ M, IsMLS n M ∧ ℱ ⊆ M := by
  by_cases hn : n = 0
  · subst hn
    have hE : ℱ = ∅ := by
      ext S
      have hS0 : S = ∅ := Subsingleton.elim S ∅
      subst hS0
      simp [(mem_intFam_iff.mp hℱ).1]
    subst hE
    refine ⟨∅, ⟨empty_mem_intFam 0, fun 𝒢 h𝒢 _ ↦ ?_⟩, Finset.Subset.rfl⟩
    ext S
    have hS0 : S = ∅ := Subsingleton.elim S ∅
    subst hS0
    simp [(mem_intFam_iff.mp h𝒢).1]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hNe : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    have hNontriv : Nontrivial (Finset (Fin n)) := nontriv_finset_fin hn1
    obtain ⟨M, hsub, hcard, hInt⟩ := (mem_intFam_iff_intersecting.mp hℱ).exists_card_eq
    refine ⟨M, ?_, hsub⟩
    refine ⟨mem_intFam_iff_intersecting.mpr hInt, fun 𝒢 h𝒢 hMG ↦ ?_⟩
    exact ((hInt.is_max_iff_card_eq.mpr hcard) 𝒢 (mem_intFam_iff_intersecting.mp h𝒢) hMG).symm

/-- Every kernel-free intersecting family extends to a kernel-free MLS. -/
theorem exists_kernelFreeMLS_superset {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    ∃ M, IsMLS n M ∧ IsKernelFree n M ∧ ℱ ⊆ M := by
  obtain ⟨M, hM, hsub⟩ := exists_isMLS_superset hℱ
  exact ⟨M, hM, isKernelFree_mono hsub hkf, hsub⟩

/-- The finset of all MLS on `Fin n`. -/
noncomputable def mlsFinset (n : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact (intFam n).filter (IsMLS n)

/-- Definitional unfolding of `mlsFinset`. -/
lemma mlsFinset_def (n : ℕ) [DecidablePred (IsMLS n)] :
    mlsFinset n = (intFam n).filter (IsMLS n) := by
  classical
  ext M; simp [mlsFinset]

/-- Membership characterization for `mlsFinset`. -/
@[simp, grind =]
lemma mem_mlsFinset_iff {n : ℕ} {M : Finset (Finset (Fin n))} :
    M ∈ mlsFinset n ↔ IsMLS n M := by
  classical
  simp only [mlsFinset, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨h.mem_intFam, h⟩⟩

/-- The finset of all kernel-free MLS on `Fin n`. -/
noncomputable def kernelFreeMLSFinset (n : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact (mlsFinset n).filter (IsKernelFree n)

/-- Definitional unfolding of `kernelFreeMLSFinset`. -/
lemma kernelFreeMLSFinset_def (n : ℕ) :
    kernelFreeMLSFinset n = (mlsFinset n).filter (IsKernelFree n) := by
  classical
  ext M; simp [kernelFreeMLSFinset]

/-- Membership characterization for `kernelFreeMLSFinset`. -/
@[simp, grind =]
lemma mem_kernelFreeMLSFinset_iff {n : ℕ} {M : Finset (Finset (Fin n))} :
    M ∈ kernelFreeMLSFinset n ↔ IsMLS n M ∧ IsKernelFree n M := by
  classical
  simp [kernelFreeMLSFinset]

/-- The number $\lambda(n)$ of kernel-free MLS on `Fin n`. -/
noncomputable def lambda (n : ℕ) : ℕ := #(kernelFreeMLSFinset n)

/-- Definitional unfolding of `lambda`. -/
lemma lambda_def (n : ℕ) : lambda n = #(kernelFreeMLSFinset n) := rfl

/-- Every star `Star n i` is an MLS. -/
theorem isMLS_star (n : ℕ) (i : Fin n) : IsMLS n (Star n i) := by
  have hn : 1 ≤ n := i.pos
  rw [isMLS_iff_compl_all hn]
  refine ⟨star_mem_intFam n i, fun S ↦ ?_⟩
  simp [mem_star_iff]

/-- Every star is kernel-bearing. -/
lemma isKernelBearing_star (n : ℕ) (i : Fin n) : IsKernelBearing n (Star n i) := by
  rw [isKernelBearing_def, ker_star]
  exact Finset.singleton_nonempty i

/-- The kernel-bearing MLS on `Fin n` are precisely the $n$ stars `Star n i`. -/
theorem isMLS_and_isKernelBearing_iff_exists_star {n : ℕ} (M : Finset (Finset (Fin n))) :
    (IsMLS n M ∧ IsKernelBearing n M) ↔ ∃ i : Fin n, M = Star n i := by
  constructor
  · rintro ⟨hM, i, hi⟩
    have hsub : M ⊆ Star n i := fun S hS ↦ mem_star_iff.mpr (mem_ker_iff.mp hi S hS)
    exact ⟨i, (hM.2 (Star n i) (star_mem_intFam n i) hsub).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨isMLS_star n i, isKernelBearing_star n i⟩

/-- Singleton lemma, part 1: a kernel-free MLS contains no singleton `{i}`. -/
theorem IsMLS.singleton_notMem_of_isKernelFree {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMLS n M) (hkf : IsKernelFree n M) (i : Fin n) : {i} ∉ M := by
  intro hsing
  apply hkf
  refine isKernelBearing_iff.mpr ⟨i, fun S hS ↦ ?_⟩
  have hnd : ¬ Disjoint ({i} : Finset (Fin n)) S := hM.intersecting hsing hS
  simpa [Finset.disjoint_singleton_left] using hnd

/-- Singleton lemma, part 2: a kernel-free MLS contains every co-singleton `{i}ᶜ`. -/
theorem IsMLS.compl_singleton_mem_of_isKernelFree {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : IsMLS n M) (hkf : IsKernelFree n M) (i : Fin n) : {i}ᶜ ∈ M :=
  hM.compl_mem_of_notMem i.pos (hM.singleton_notMem_of_isKernelFree hkf i)

/-- For $2 \le n$, every one-flip star `oneFlipStar n a` is an MLS. -/
theorem isMLS_oneFlipStar {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    IsMLS n (oneFlipStar n a) := by
  have hn1 : 1 ≤ n := by omega
  rw [isMLS_iff_compl_all hn1]
  refine ⟨oneFlipStar_mem_intFam hn a, fun S ↦ ?_⟩
  rw [mem_oneFlipStar_iff, mem_oneFlipStar_iff]
  have hnot_compl : Sᶜ = {a}ᶜ ↔ S = {a} :=
    ⟨fun h ↦ by simpa using congrArg compl h, fun h ↦ by simp [h]⟩
  have hnot_sing : Sᶜ = {a} ↔ S = {a}ᶜ :=
    ⟨fun h ↦ by simpa using congrArg compl h, fun h ↦ by simp [h]⟩
  by_cases ha : a ∈ S
  · have hSc_ne_sing : Sᶜ ≠ {a} := fun hEq ↦ by
      have ha_c : a ∈ Sᶜ := hEq ▸ Finset.mem_singleton_self a
      exact (Finset.mem_compl.mp ha_c) ha
    have hS_ne_compl : S ≠ {a}ᶜ := fun hEq ↦ by
      have ha_c : a ∈ ({a}ᶜ : Finset (Fin n)) := hEq ▸ ha
      simp at ha_c
    simp [ha, hSc_ne_sing, hS_ne_compl, hnot_compl]
  · have hSc_a : a ∈ Sᶜ := Finset.mem_compl.mpr ha
    have hS_ne_sing : S ≠ {a} := fun hEq ↦ ha (hEq ▸ Finset.mem_singleton_self a)
    simp [ha, hSc_a, hS_ne_sing, hnot_sing]

/-- For $\#B = 3$, `triangleSystem B` is an MLS on `Fin 4`. -/
theorem isMLS_triangleSystem {B : Finset (Fin 4)} (hB : #B = 3) :
    IsMLS 4 (triangleSystem B) := by
  rw [isMLS_iff_compl_all (by decide)]
  refine ⟨triangleSystem_mem_intFam hB, fun S ↦ ?_⟩
  rw [mem_triangleSystem_iff, mem_triangleSystem_iff]
  have hsplit : #(S ∩ B) + #(Sᶜ ∩ B) = #B := by
    have hd : Disjoint (S ∩ B) (Sᶜ ∩ B) :=
      disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
    have hu : (S ∩ B) ∪ (Sᶜ ∩ B) = B := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  omega

/-- Every one-defect system `oneDefect n i B` with `B.Nonempty` is an MLS. -/
theorem isMLS_oneDefect {n : ℕ} {i : Fin n} {B : Finset (Fin n)}
    (hB : B.Nonempty) : IsMLS n (oneDefect n i B) := by
  rw [isMLS_iff_compl_all i.pos]
  refine ⟨?_, fun S ↦ ?_⟩
  · rw [mem_intFam_iff]
    refine ⟨?_, fun S hS T hT hdisj ↦ ?_⟩
    · rw [mem_oneDefect_iff]
      rintro (⟨hi, _⟩ | ⟨_, hsub⟩)
      · exact Finset.notMem_empty i hi
      · exact hB.ne_empty (Finset.subset_empty.mp hsub)
    · rw [Finset.mem_coe, mem_oneDefect_iff] at hS hT
      rcases hS with ⟨hiS, ⟨b, hb⟩⟩ | ⟨_, hBS⟩ <;>
        rcases hT with ⟨hiT, ⟨b', hb'⟩⟩ | ⟨_, hBT⟩
      · exact Finset.disjoint_left.mp hdisj hiS hiT
      · rw [Finset.mem_inter] at hb
        exact Finset.disjoint_left.mp hdisj hb.1 (hBT hb.2)
      · rw [Finset.mem_inter] at hb'
        exact Finset.disjoint_left.mp hdisj (hBS hb'.2) hb'.1
      · obtain ⟨b₀, hb₀⟩ := hB
        exact Finset.disjoint_left.mp hdisj (hBS hb₀) (hBT hb₀)
  · rw [mem_oneDefect_iff, mem_oneDefect_iff]
    by_cases hiS : i ∈ S
    · have hiSc : i ∉ Sᶜ := by simp [hiS]
      have heq : (S ∩ B).Nonempty ↔ ¬ B ⊆ Sᶜ := by
        rw [Finset.not_subset]
        simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_compl]
        exact ⟨fun ⟨x, hxS, hxB⟩ ↦ ⟨x, hxB, fun h ↦ h hxS⟩,
          fun ⟨x, hxB, hxS⟩ ↦ ⟨x, by simpa using hxS, hxB⟩⟩
      simp [hiS, hiSc, heq]
    · have hiSc : i ∈ Sᶜ := by simp [hiS]
      have heq : B ⊆ S ↔ ¬ (Sᶜ ∩ B).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem]
        simp only [Finset.mem_inter, Finset.mem_compl]
        constructor
        · intro h x hmem
          exact hmem.1 (h hmem.2)
        · intro h x hxB
          by_contra hxS
          exact h x ⟨by simpa using hxS, hxB⟩
      simp [hiS, hiSc, heq]

/-- For $1 \le n \le 2$, there is no kernel-free intersecting family on `Fin n`. -/
theorem not_exists_kernelFree_intFam_of_le_two {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    ¬ ∃ ℱ ∈ intFam n, IsKernelFree n ℱ := by
  rintro ⟨ℱ, hℱ, hkf⟩
  obtain ⟨M, hM, hMkf, _⟩ := exists_kernelFreeMLS_superset hℱ hkf
  have hle : n = 1 ∨ n = 2 := by omega
  rcases hle with rfl | rfl
  · have hnot := hM.singleton_notMem_of_isKernelFree hMkf 0
    have huniv : ({0} : Finset (Fin 1)) = Finset.univ := by ext x; fin_cases x; simp
    exact hnot (huniv ▸ hM.univ_mem hn1)
  · have hnot1 := hM.singleton_notMem_of_isKernelFree hMkf 1
    have hmem0c := hM.compl_singleton_mem_of_isKernelFree hMkf 0
    have hc0 : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
    exact hnot1 (hc0 ▸ hmem0c)

end KernelAndMLS

/-! ### 3. $p$-Biased Measure, Weight Exponents, and Partition Functions -/

section MeasureAndPartition

/-- The $p$-biased measure $\mu_p(\mathcal{F})$ of a family `ℱ : Finset (Finset (Fin n))`. -/
noncomputable def mu_p (n : ℕ) (p : ℝ) (ℱ : Finset (Finset (Fin n))) : ℝ :=
  BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset (Fin n)))

/-- Definitional unfolding of `mu_p`. -/
lemma mu_p_def (n : ℕ) (p : ℝ) (ℱ : Finset (Finset (Fin n))) :
    mu_p n p ℱ = BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset (Fin n))) := rfl

/-- Explicit sum formula
$\mu_p(\mathcal{F}) = \sum_{S \in \mathcal{F}} p^{|S|}(1 - p)^{n - |S|}$. -/
theorem mu_p_eq_sum (n : ℕ) (p : ℝ) (ℱ : Finset (Finset (Fin n))) :
    mu_p n p ℱ = ∑ S ∈ ℱ, p ^ #S * (1 - p) ^ (n - #S) := by
  classical
  rw [mu_p_def, BooleanFunction.pBiasedMeasure_def, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun S : Finset (Fin n) ↦ S ∈ (ℱ : Set (Finset (Fin n)))) =
      ℱ := by ext S; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [BooleanFunction.pBiasedWeight_def, Fintype.card_fin]

/-- For $p \neq 1$,
$\mu_p(\mathcal{F}) = (1 - p)^n \sum_{S \in \mathcal{F}} (p / (1 - p))^{|S|}$. -/
theorem mu_p_eq_lam_sum (n : ℕ) {p : ℝ} (hp : p ≠ 1) (ℱ : Finset (Finset (Fin n))) :
    mu_p n p ℱ = (1 - p) ^ n * ∑ S ∈ ℱ, (p / (1 - p)) ^ #S := by
  have hq : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [mu_p_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : #S ≤ n := by simpa using S.card_le_univ
  have hpow : (1 - p) ^ n = (1 - p) ^ #S * (1 - p) ^ (n - #S) := by
    rw [← pow_add, Nat.add_sub_of_le hcard]
  rw [hpow, div_pow]
  field_simp

/-- Empty family has $p$-biased measure $0$. -/
@[simp]
lemma mu_p_empty (n : ℕ) (p : ℝ) : mu_p n p ∅ = 0 := by simp [mu_p_def]

/-- Singleton family has $p$-biased measure $p^{|S|}(1 - p)^{n - |S|}$. -/
@[simp]
lemma mu_p_singleton (n : ℕ) (p : ℝ) (S : Finset (Fin n)) :
    mu_p n p {S} = p ^ #S * (1 - p) ^ (n - #S) := by
  rw [mu_p_eq_sum, Finset.sum_singleton]

/-- Monotonicity of $\mu_p$ for $0 \le p \le 1$. -/
lemma mu_p_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ℱ 𝒢 : Finset (Finset (Fin n))} (h : ℱ ⊆ 𝒢) : mu_p n p ℱ ≤ mu_p n p 𝒢 :=
  BooleanFunction.pBiasedMeasure_mono ⟨hp0, hp1⟩ (Finset.coe_subset.mpr h)

/-- Nonnegativity of $\mu_p$ for $0 \le p \le 1$. -/
lemma mu_p_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ℱ : Finset (Finset (Fin n))) : 0 ≤ mu_p n p ℱ :=
  BooleanFunction.pBiasedMeasure_nonneg ⟨hp0, hp1⟩ _

/-- Upper bound $\mu_p(\mathcal{F}) \le 1$ for $0 \le p \le 1$. -/
lemma mu_p_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ℱ : Finset (Finset (Fin n))) : mu_p n p ℱ ≤ 1 :=
  BooleanFunction.pBiasedMeasure_le_one ⟨hp0, hp1⟩ _

/-- Strict positivity of $\mu_p$ for nonempty families when $0 < p < 1$. -/
lemma mu_p_pos_of_nonempty {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty) : 0 < mu_p n p ℱ := by
  rw [mu_p_eq_sum]
  exact Finset.sum_pos (fun S _ ↦ mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)) hℱ

/-- Additivity of $\mu_p$ on disjoint families. -/
lemma mu_p_union_of_disjoint {n : ℕ} (p : ℝ) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hd : Disjoint ℱ 𝒢) : mu_p n p (ℱ ∪ 𝒢) = mu_p n p ℱ + mu_p n p 𝒢 := by
  rw [mu_p_eq_sum, mu_p_eq_sum, mu_p_eq_sum, Finset.sum_union hd]

/-- Insertion formula for $\mu_p$. -/
lemma mu_p_insert {n : ℕ} (p : ℝ) {S : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    (hS : S ∉ ℱ) : mu_p n p (insert S ℱ) = p ^ #S * (1 - p) ^ (n - #S) + mu_p n p ℱ := by
  rw [mu_p_eq_sum, mu_p_eq_sum, Finset.sum_insert hS]

/-- Exact $p$-biased measure of a star: $\mu_p(\Star(a)) = p$. -/
theorem mu_p_star (n : ℕ) (p : ℝ) (a : Fin n) : mu_p n p (Star n a) = p := by
  have hset : (Star n a : Set (Finset (Fin n))) =
      BooleanFunction.principalUpper ({a} : Finset (Fin n)) := by
    ext S; simp [mem_star_iff, Finset.singleton_subset_iff]
  rw [mu_p_def, hset, BooleanFunction.pBiasedMeasure_principalUpper, Finset.card_singleton, pow_one]

/-- Exact $p$-biased measure of a one-flip star for $2 \le n$:
$\mu_p(\mathcal{F}_a^*) = p - p(1 - p)^{n-1} + (1 - p)p^{n-1}$. -/
theorem mu_p_oneFlipStar {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (a : Fin n) :
    mu_p n p (oneFlipStar n a) = p - p * (1 - p) ^ (n - 1) + (1 - p) * p ^ (n - 1) := by
  have hnot : ({a}ᶜ : Finset (Fin n)) ∉ (Star n a).erase {a} := by
    intro h
    have hmem := mem_star_iff.mp (Finset.mem_erase.mp h).2
    simp at hmem
  have hsing : ({a} : Finset (Fin n)) ∈ Star n a := mem_star_iff.mpr (Finset.mem_singleton_self a)
  have hnot_er : ({a} : Finset (Fin n)) ∉ (Star n a).erase {a} := Finset.notMem_erase _ _
  have hsplit := mu_p_insert p hnot_er
  rw [Finset.insert_erase hsing, mu_p_star] at hsplit
  rw [oneFlipStar_def, mu_p_insert p hnot]
  have hc1 : #({a}ᶜ : Finset (Fin n)) = n - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hc2 : n - #({a}ᶜ : Finset (Fin n)) = 1 := by rw [hc1]; omega
  have hc3 : #({a} : Finset (Fin n)) = 1 := Finset.card_singleton a
  rw [hc2, hc1, pow_one]
  rw [hc3, pow_one] at hsplit
  linarith

/-- The finset of all kernel-free intersecting families on `Fin n`. -/
noncomputable def kernelFreeIntFam (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  (intFam n).filter (IsKernelFree n)

/-- Definitional unfolding of `kernelFreeIntFam`. -/
lemma kernelFreeIntFam_def (n : ℕ) :
    kernelFreeIntFam n = (intFam n).filter (IsKernelFree n) := rfl

/-- Membership characterization for `kernelFreeIntFam`. -/
@[simp, grind =]
lemma mem_kernelFreeIntFam_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ ∈ kernelFreeIntFam n ↔ ℱ ∈ intFam n ∧ IsKernelFree n ℱ := by
  simp [kernelFreeIntFam]

/-- The maximum $p$-biased measure $M_2(n, p)$ over kernel-free intersecting families on `Fin n`. -/
noncomputable def maxNontrivialMu (n : ℕ) (p : ℝ) : ℝ :=
  sSup ((mu_p n p) '' (kernelFreeIntFam n : Set (Finset (Finset (Fin n)))))

/-- Definitional unfolding of `maxNontrivialMu`. -/
lemma maxNontrivialMu_def (n : ℕ) (p : ℝ) :
    maxNontrivialMu n p =
      sSup ((mu_p n p) '' (kernelFreeIntFam n : Set (Finset (Finset (Fin n))))) := rfl

/-- Every kernel-free intersecting family has measure at most `maxNontrivialMu n p`. -/
lemma le_maxNontrivialMu {n : ℕ} (p : ℝ) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ∈ intFam n) (hkf : IsKernelFree n ℱ) :
    mu_p n p ℱ ≤ maxNontrivialMu n p := by
  rw [maxNontrivialMu_def]
  refine le_csSup ((Finset.finite_toSet _).image (mu_p n p)).bddAbove ?_
  exact ⟨ℱ, mem_kernelFreeIntFam_iff.mpr ⟨hℱ, hkf⟩, rfl⟩

/-- For $3 \le n$, `maxNontrivialMu n p` is attained by some kernel-free intersecting family. -/
theorem exists_kernelFreeIntFam_eq_maxNontrivialMu {n : ℕ} (hn : 3 ≤ n) (p : ℝ) :
    ∃ ℱ ∈ kernelFreeIntFam n, mu_p n p ℱ = maxNontrivialMu n p := by
  have hne : (kernelFreeIntFam n).Nonempty := by
    let a : Fin n := ⟨0, by omega⟩
    exact ⟨oneFlipStar n a, mem_kernelFreeIntFam_iff.mpr ⟨oneFlipStar_mem_intFam (by omega) a,
      isKernelFree_oneFlipStar hn a⟩⟩
  obtain ⟨ℱ, hℱ, hmax⟩ := Finset.exists_max_image (kernelFreeIntFam n) (mu_p n p) hne
  refine ⟨ℱ, hℱ, le_antisymm ?_ ?_⟩
  · exact le_maxNontrivialMu p (mem_kernelFreeIntFam_iff.mp hℱ).1
      (mem_kernelFreeIntFam_iff.mp hℱ).2
  · rw [maxNontrivialMu_def]
    refine csSup_le ⟨mu_p n p ℱ, ℱ, hℱ, rfl⟩ ?_
    rintro _ ⟨𝒢, h𝒢, rfl⟩
    exact hmax 𝒢 h𝒢

/-- Reduction lemma: for $3 \le n$ and $0 \le p \le 1$, $M_2(n, p)$ equals the maximum of
$\mu_p$ over kernel-free MLS on `Fin n`. -/
theorem maxNontrivialMu_eq_sup_kernelFreeMLS {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    maxNontrivialMu n p =
      sSup ((mu_p n p) '' (kernelFreeMLSFinset n : Set (Finset (Finset (Fin n))))) := by
  have hne_mls :
      ((mu_p n p) '' (kernelFreeMLSFinset n : Set (Finset (Finset (Fin n))))).Nonempty := by
    let a : Fin n := ⟨0, by omega⟩
    obtain ⟨M, hM, hMkf, _⟩ := exists_kernelFreeMLS_superset
      (oneFlipStar_mem_intFam (by omega) a) (isKernelFree_oneFlipStar hn a)
    exact ⟨mu_p n p M, M, mem_kernelFreeMLSFinset_iff.mpr ⟨hM, hMkf⟩, rfl⟩
  have hne_int :
      ((mu_p n p) '' (kernelFreeIntFam n : Set (Finset (Finset (Fin n))))).Nonempty := by
    obtain ⟨ℱ, hℱ, _⟩ := exists_kernelFreeIntFam_eq_maxNontrivialMu hn p
    exact ⟨mu_p n p ℱ, ℱ, hℱ, rfl⟩
  rw [maxNontrivialMu_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_int ?_
    rintro _ ⟨ℱ, hℱ, rfl⟩
    rw [Finset.mem_coe, mem_kernelFreeIntFam_iff] at hℱ
    obtain ⟨M, hM, hMkf, hsub⟩ := exists_kernelFreeMLS_superset hℱ.1 hℱ.2
    exact (mu_p_mono hp0 hp1 hsub).trans (le_csSup ((Finset.finite_toSet _).image _).bddAbove
      ⟨M, mem_kernelFreeMLSFinset_iff.mpr ⟨hM, hMkf⟩, rfl⟩)
  · refine csSup_le hne_mls ?_
    rintro _ ⟨M, hM, rfl⟩
    rw [Finset.mem_coe, mem_kernelFreeMLSFinset_iff] at hM
    exact le_csSup ((Finset.finite_toSet _).image _).bddAbove
      ⟨M, mem_kernelFreeIntFam_iff.mpr ⟨hM.1.mem_intFam, hM.2⟩, rfl⟩

/-- For $3 \le n$ and $0 \le p \le 1$, `maxNontrivialMu n p` is attained by a kernel-free MLS. -/
theorem exists_kernelFreeMLS_eq_maxNontrivialMu {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ M ∈ kernelFreeMLSFinset n, mu_p n p M = maxNontrivialMu n p := by
  obtain ⟨ℱ, hℱ, hEq⟩ := exists_kernelFreeIntFam_eq_maxNontrivialMu hn p
  rw [mem_kernelFreeIntFam_iff] at hℱ
  obtain ⟨M, hM, hMkf, hsub⟩ := exists_kernelFreeMLS_superset hℱ.1 hℱ.2
  refine ⟨M, mem_kernelFreeMLSFinset_iff.mpr ⟨hM, hMkf⟩, le_antisymm ?_ ?_⟩
  · exact le_maxNontrivialMu p hM.mem_intFam hMkf
  · rw [← hEq]; exact mu_p_mono hp0 hp1 hsub

end MeasureAndPartition

end Papers.arxiv_2607_16040

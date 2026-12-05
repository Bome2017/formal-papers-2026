module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

import Mathlib.Data.Fin.VecNotation

/-!
# Coordinate Vectors on `Fin n` and Elementary Exchange

This module establishes the coordinate-vector foundations on `Fin n → ℕ`, `Fin n → ℤ`, and
`Fin n →₀ ℕ` for Ari Pomeranz, *Caged Retractions of Polymatroids* (`arXiv:2608.17130`).

## Main declarations

- `vecSum`: subset coordinate sum $\alpha(S) = \sum_{i \in S} \alpha_i$ on `Fin n → ℕ`.
- `vecSize`: total degree $|\alpha| = \sum_{i \in [n]} \alpha_i$ on `Fin n → ℕ`.
- `simplex`: discrete simplex $\Delta_n^r = \{\alpha \in \mathbb{N}^n \mid |\alpha| = r\}$.
- `elemExch`: elementary exchange $\alpha + e_i - e_j$ on `Fin n → ℕ`.
- `toIntVec`: coordinatewise cast from `Fin n → ℕ` to `Fin n → ℤ`.
- `finsuppEquivFin`: additive equivalence `(Fin n →₀ ℕ) ≃+ (Fin n → ℕ)`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- Section 2.1, discrete simplex and coordinate sum notation: `vecSum`, `vecSize`, `simplex`,
  `elemExch`, `toIntVec`, `finsuppEquivFin`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function
open scoped BigOperators

/-! ### 1. Coordinate Sums, Sizes, and Discrete Simplices -/

section Vectors

/-- Coordinate sum $\alpha(S) = \sum_{i \in S} \alpha_i$ of a vector $\alpha \in \mathbb{N}^n$. -/
def vecSum {n : ℕ} (α : Fin n → ℕ) (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, α i

lemma vecSum_def {n : ℕ} (α : Fin n → ℕ) (S : Finset (Fin n)) :
    vecSum α S = ∑ i ∈ S, α i := by rfl

@[simp] lemma vecSum_empty {n : ℕ} (α : Fin n → ℕ) : vecSum α ∅ = 0 := by simp [vecSum_def]

@[simp] lemma vecSum_singleton {n : ℕ} (α : Fin n → ℕ) (i : Fin n) : vecSum α {i} = α i := by
  simp [vecSum_def]

lemma vecSum_union_disjoint {n : ℕ} (α : Fin n → ℕ) {S T : Finset (Fin n)} (h : Disjoint S T) :
    vecSum α (S ∪ T) = vecSum α S + vecSum α T := by
  rw [vecSum_def, vecSum_def, vecSum_def]; exact Finset.sum_union h

lemma vecSum_union_add_inter {n : ℕ} (α : Fin n → ℕ) (S T : Finset (Fin n)) :
    vecSum α (S ∪ T) + vecSum α (S ∩ T) = vecSum α S + vecSum α T := by
  simp only [vecSum_def]; exact Finset.sum_union_inter

lemma vecSum_mono_vec {n : ℕ} {α β : Fin n → ℕ} (h : α ≤ β) (S : Finset (Fin n)) :
    vecSum α S ≤ vecSum β S := by
  simp only [vecSum_def]; exact Finset.sum_le_sum fun i _ ↦ h i

lemma vecSum_mono_set {n : ℕ} (α : Fin n → ℕ) {S T : Finset (Fin n)} (h : S ⊆ T) :
    vecSum α S ≤ vecSum α T := by
  simp only [vecSum_def]; exact Finset.sum_le_sum_of_subset h

@[simp] lemma vecSum_add {n : ℕ} (α β : Fin n → ℕ) (S : Finset (Fin n)) :
    vecSum (α + β) S = vecSum α S + vecSum β S := by
  simp only [vecSum_def]; exact Finset.sum_add_distrib

@[simp] lemma vecSum_one {n : ℕ} (S : Finset (Fin n)) : vecSum (1 : Fin n → ℕ) S = S.card := by
  simp [vecSum_def]

/-- Total size $|\alpha| = \sum_{i=1}^n \alpha_i$ of a vector $\alpha \in \mathbb{N}^n$. -/
def vecSize {n : ℕ} (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i

lemma vecSize_def {n : ℕ} (α : Fin n → ℕ) : vecSize α = ∑ i : Fin n, α i := by rfl

@[simp] lemma vecSize_eq_vecSum_univ {n : ℕ} (α : Fin n → ℕ) :
    vecSum α Finset.univ = vecSize α := by rw [vecSum_def, vecSize_def]

@[simp] lemma vecSize_add {n : ℕ} (α β : Fin n → ℕ) :
    vecSize (α + β) = vecSize α + vecSize β := by
  simp only [vecSize_def]; exact Finset.sum_add_distrib

lemma vecSize_mono {n : ℕ} {α β : Fin n → ℕ} (h : α ≤ β) : vecSize α ≤ vecSize β := by
  simp only [vecSize_def]; exact Finset.sum_le_sum fun i _ ↦ h i

lemma vecSize_lt_of_lt {n : ℕ} {α β : Fin n → ℕ} (h : α < β) : vecSize α < vecSize β := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have hex : ∃ i, α i < β i := by
    by_contra! hge
    exact hne (funext fun i ↦ le_antisymm (hle i) (hge i))
  obtain ⟨i, hi⟩ := hex
  rw [vecSize_def, vecSize_def]
  exact Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨i, Finset.mem_univ i, hi⟩

/-- The discrete simplex $\Delta_n^r = \{\alpha \in \mathbb{N}^n \mid |\alpha| = r\}$. -/
def simplex (n r : ℕ) : Set (Fin n → ℕ) := {α | vecSize α = r}

lemma simplex_def (n r : ℕ) : simplex n r = {α | vecSize α = r} := by rfl

@[simp] lemma mem_simplex_iff {n r : ℕ} {α : Fin n → ℕ} :
    α ∈ simplex n r ↔ vecSize α = r := Iff.rfl

lemma simplex_finite (n r : ℕ) : (simplex n r).Finite := by
  let f : simplex n r → (Fin n → Fin (r + 1)) := fun α i ↦
    ⟨α.1 i, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (f := α.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
        (by simpa [vecSize_def] using mem_simplex_iff.mp α.2)⟩
  have hinj : Injective f := fun α β h ↦ Subtype.ext <| funext fun i ↦
    congrArg Fin.val (congrFun h i)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

lemma simplex_nonempty_iff {n r : ℕ} : (simplex n r).Nonempty ↔ r = 0 ∨ 0 < n := by
  constructor
  · rintro ⟨α, hα⟩
    by_cases hn : 0 < n
    · exact Or.inr hn
    · left
      have h0 : n = 0 := by omega
      subst h0
      simpa [simplex_def, vecSize_def] using hα.symm
  · rintro (rfl | hn)
    · exact ⟨0, by simp [simplex_def, vecSize_def]⟩
    · refine ⟨Pi.single ⟨0, hn⟩ r, ?_⟩
      simp [simplex_def, vecSize_def]

/-! ### 2. Elementary Exchange, Integer Casts, and `Finsupp` Equivalence -/

/-- Elementary exchange step $\alpha + e_i - e_j$ on $\mathbb{N}^n$, defined as
`(α + Pi.single i 1) - Pi.single j 1`. -/
def elemExch {n : ℕ} (α : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  (α + Pi.single i 1) - Pi.single j 1

lemma elemExch_def {n : ℕ} (α : Fin n → ℕ) (i j : Fin n) :
    elemExch α i j = (α + Pi.single i 1) - Pi.single j 1 := by rfl

@[simp] lemma elemExch_self {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    elemExch α i i = α := by
  ext k; simp [elemExch_def]

@[simp] lemma elemExch_apply_left {n : ℕ} (α : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    elemExch α i j i = α i + 1 := by
  simp [elemExch_def, Pi.single_eq_of_ne hij]

@[simp] lemma elemExch_apply_right {n : ℕ} (α : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    elemExch α i j j = α j - 1 := by
  simp [elemExch_def, Pi.single_eq_of_ne hij.symm]

lemma elemExch_apply_of_ne {n : ℕ} (α : Fin n → ℕ) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    elemExch α i j k = α k := by
  simp [elemExch_def, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

lemma elemExch_apply {n : ℕ} (α : Fin n → ℕ) (i j k : Fin n) :
    elemExch α i j k = α k + (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  simp [elemExch_def, Pi.single_apply]

lemma vecSize_elemExch {n : ℕ} {α : Fin n → ℕ} {i j : Fin n} (hj : 1 ≤ α j) :
    vecSize (elemExch α i j) = vecSize α := by
  by_cases hij : i = j
  · subst hij; simp
  · have hsum : ∀ k, elemExch α i j k + (if k = j then 1 else 0) =
        α k + (if k = i then 1 else 0) := fun k ↦ by
      rw [elemExch_apply]
      by_cases hkj : k = j
      · subst hkj; have hki : k ≠ i := fun h ↦ hij h.symm
        simp only [hki, ↓reduceIte, add_zero]; omega
      · simp [hkj]
    have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ ↦ hsum k)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← vecSize_def] at h1
    omega

lemma vecSum_elemExch {n : ℕ} {α : Fin n → ℕ} {i j : Fin n} (hj : 1 ≤ α j)
    (S : Finset (Fin n)) :
    vecSum (elemExch α i j) S + (if j ∈ S then 1 else 0) =
      vecSum α S + (if i ∈ S then 1 else 0) := by
  by_cases hij : i = j
  · subst hij; simp
  · have hpt : ∀ k : Fin n, elemExch α i j k + (if k = j then 1 else 0) =
        α k + (if k = i then 1 else 0) := fun k ↦ by
      rw [elemExch_apply]
      by_cases hkj : k = j
      · subst hkj; have hki : k ≠ i := fun h ↦ hij h.symm
        simp only [hki, ↓reduceIte, add_zero]; omega
      · simp [hkj]
    have hsum := Finset.sum_congr (s₁ := S) rfl (fun k _ ↦ hpt k)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', ← vecSum_def] at hsum
    exact hsum

lemma l1Dist_elemExch {n : ℕ} {α β : Fin n → ℕ} {i j : Fin n}
    (hi : α i < β i) (hj : β j < α j) :
    ∑ k : Fin n, ((elemExch α i j k : ℤ) - (β k : ℤ)).natAbs + 2 =
      ∑ k : Fin n, ((α k : ℤ) - (β k : ℤ)).natAbs := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ ((α k : ℤ) - (β k : ℤ)).natAbs)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ ((α k : ℤ) - (β k : ℤ)).natAbs) hj_mem]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      ((elemExch α i j k : ℤ) - (β k : ℤ)).natAbs =
      ∑ k ∈ (Finset.univ.erase i).erase j, ((α k : ℤ) - (β k : ℤ)).natAbs :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [elemExch_apply_of_ne α hki hkj]
  rw [hrest, elemExch_apply_left α hij, elemExch_apply_right α hij]
  omega

/-- Coordinatewise coercion from `Fin n → ℕ` to `Fin n → ℤ`. -/
def toIntVec {n : ℕ} (α : Fin n → ℕ) : Fin n → ℤ := fun i ↦ (α i : ℤ)

lemma toIntVec_def {n : ℕ} (α : Fin n → ℕ) : toIntVec α = fun i ↦ (α i : ℤ) := by rfl

@[simp] lemma toIntVec_apply {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    toIntVec α i = (α i : ℤ) := by rfl

lemma toIntVec_injective {n : ℕ} : Injective (@toIntVec n) := fun _ _ h ↦
  funext fun i ↦ Int.ofNat.inj (congrFun h i)

/-- Additive equivalence between finitely supported functions `Fin n →₀ ℕ` and vectors
`Fin n → ℕ`. -/
noncomputable def finsuppEquivFin {n : ℕ} : (Fin n →₀ ℕ) ≃+ (Fin n → ℕ) :=
  Finsupp.addEquivFunOnFinite

lemma finsuppEquivFin_def {n : ℕ} :
    (@finsuppEquivFin n) = Finsupp.addEquivFunOnFinite := by rfl

@[simp] lemma finsuppEquivFin_apply {n : ℕ} (a : Fin n →₀ ℕ) (i : Fin n) :
    finsuppEquivFin a i = a i := by rfl

@[simp] lemma finsuppEquivFin_symm_apply {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    finsuppEquivFin.symm α i = α i := by rfl

lemma finsuppEquivFin_le_iff {n : ℕ} {a b : Fin n →₀ ℕ} :
    a ≤ b ↔ finsuppEquivFin a ≤ finsuppEquivFin b := Iff.rfl

lemma finsuppEquivFin_degree {n : ℕ} (a : Fin n →₀ ℕ) :
    a.degree = vecSize (finsuppEquivFin a) := by
  rw [Finsupp.degree_apply, vecSize_def]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi

end Vectors

end

end Papers.arxiv_2608_17130

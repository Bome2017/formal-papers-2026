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

public import PaperLib.Combinatorics.Matroid.Intersection
public import Papers.arxiv_2608_17130.GaloisPosets

/-!
# Polymatroid Union, Caged Disjoint Bases, and Bipartite Induction

This module formalizes Sections 4.3 and 4.4 of Ari Pomeranz, *Caged Retractions of Polymatroids*
(`arXiv:2608.17130`): Minkowski sums of M-convex sets, $\kappa$-caged polymatroid union and its
rank formula, the classical matroid union theorem, the caged and matroid disjoint basis theorems,
polymatroid and matroid induction along a bipartite graph, $\kappa$-caged bipartite induction, and
the direct-sum realization of polymatroid union.

## Main declarations

- `minkowskiSum`, `isMConvexSet_minkowskiSum`, `rankOfMConvex_minkowskiSum`, `minkowskiSumFin`,
  `isMConvexSet_minkowskiSumFin`, `rankOfMConvex_minkowskiSumFin`: Minkowski sum of M-convex sets
  and additivity of rank functions.
- `polymatroidUnion`, `isMConvexSet_polymatroidUnion`, `isCaged_polymatroidUnion`,
  `rankOfMConvex_polymatroidUnion`, `rankOfMConvex_polymatroidUnion_eq`: $\kappa$-caged polymatroid
  union and its rank formula.
- `matroidToMConvex_matroidUnion`, `matroidUnion_isBase_iff_maximal`,
  `matroidUnion_bases_eq_maximal`, `matroidUnion_rk_eq_inf'`, `matroid_union`: recovery of the
  classical matroid union theorem via $\mathbf{1}$-retraction.
- `caged_disjoint_basis`, `disjoint_basis_theorem`: caged disjoint basis theorem and the classical
  matroid disjoint basis theorem.
- `bipartiteNbhd`, `IsBipartiteWeight`, `degL`, `degR`, `bipartiteInd`,
  `isMConvexSet_bipartiteInd`, `rankOfMConvex_bipartiteInd`, `bipartite_induction_rank`: induction
  along a bipartite graph and its rank formula.
- `IsBipartiteMatchable`, `inducedMatroid`, `inducedMatroid_ground`, `inducedMatroid_indep_iff`,
  `matroid_bipartite_induction`, `inducedMatroid_rk_eq`: matroid bipartite induction via
  $\mathbf{1}$-retraction.
- `cagedBipartiteInd`, `mem_cagedBipartiteInd_iff`, `isMConvexSet_cagedBipartiteInd`,
  `isCaged_cagedBipartiteInd`, `rankOfMConvex_cagedBipartiteInd`: $\kappa$-caged bipartite
  induction and its rank formula.
- `directSumMConvex`, `isMConvexSet_directSumMConvex`, `directSumGraph`,
  `bipartiteNbhd_directSumGraph_univ`, `bipartiteInd_directSum`, `cagedBipartiteInd_directSum`:
  realization of Minkowski sum and $\kappa$-polymatroid union as bipartite induction on a two-copy
  direct sum.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{prop:sum_polymatroid_is_polymatroid}`: `minkowskiSum`, `isMConvexSet_minkowskiSum`,
  `rankOfMConvex_minkowskiSum`, `minkowskiSumFin`, `isMConvexSet_minkowskiSumFin`,
  `rankOfMConvex_minkowskiSumFin`.
- Section 4.3 ($\kappa$-polymatroid union definition): `polymatroidUnion`,
  `isMConvexSet_polymatroidUnion`, `isCaged_polymatroidUnion`.
- `\label{thm:polymatroid_union_rank}`: `rankOfMConvex_polymatroidUnion`,
  `rankOfMConvex_polymatroidUnion_eq`, `rankOfMConvex_polymatroidUnion_sInf`,
  `rankOfMConvex_polymatroidUnion_of_rank`.
- `\label{corr:matroid_union}`: `matroidToMConvex_matroidUnion`, `matroidUnion_isBase_iff_maximal`,
  `matroidUnion_bases_eq_maximal`, `matroidUnion_rk_eq_inf'`, `matroidUnion_rk_eq_sInf_finset`,
  `matroid_union`.
- `\label{thm:caged_disjoint_basis}`: `caged_disjoint_basis`.
- `\label{corr:disjoint_basis_theorem}`: `disjoint_basis_theorem`.
- `\label{prop:bipartite_induction_rank}`: `bipartiteNbhd`, `IsBipartiteWeight`, `degL`, `degR`,
  `bipartiteInd`, `isMConvexSet_bipartiteInd`, `rankOfMConvex_bipartiteInd`,
  `bipartite_induction_rank`.
- Section 4.4 (matroid bipartite induction corollary): `IsBipartiteMatchable`, `inducedMatroid`,
  `inducedMatroid_ground`, `inducedMatroid_indep_iff`, `matroid_bipartite_induction`,
  `inducedMatroid_rk_eq`.
- Section 4.4 ($\kappa$-caged bipartite induction definition): `cagedBipartiteInd`,
  `mem_cagedBipartiteInd_iff`, `isMConvexSet_cagedBipartiteInd`, `isCaged_cagedBipartiteInd`,
  `rankOfMConvex_cagedBipartiteInd`, `rankOfMConvex_cagedBipartiteInd_eq`.
- Section 4.4 (direct-sum remark): `directSumMConvex`, `isMConvexSet_directSumMConvex`,
  `directSumGraph`, `bipartiteNbhd_directSumGraph_univ`, `bipartiteInd_directSum`,
  `cagedBipartiteInd_directSum`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function

private lemma elemExch_apply_int {n : ℕ} (x : Fin n → ℕ) {i j : Fin n}
    (hj : j = i ∨ 1 ≤ x j) (m : Fin n) :
    (elemExch x i j m : ℤ) =
      (x m : ℤ) + (if m = i then 1 else 0) - (if m = j then 1 else 0) := by
  rw [elemExch_apply]
  by_cases hmi : m = i <;> by_cases hmj : m = j
  · subst hmi hmj; simp
  · subst hmi; simp only [hmj, ↓reduceIte, tsub_zero]; push_cast; rfl
  · subst hmj; simp only [hmi, ↓reduceIte, add_zero]
    have h1 : 1 ≤ x m := hj.resolve_left hmi
    omega
  · simp [hmi, hmj]

/-! ### 1. Minkowski Sum, Caged Polymatroid Union, and Disjoint Bases -/

section PolymatroidUnion

/-- Minkowski sum $J_1 + J_2 = \{\alpha_1 + \alpha_2 \mid \alpha_1 \in J_1,\, \alpha_2 \in J_2\}$
of two subsets of `Fin n → ℕ`. -/
def minkowskiSum {n : ℕ} (J₁ J₂ : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {γ | ∃ α ∈ J₁, ∃ β ∈ J₂, γ = α + β}

lemma minkowskiSum_def {n : ℕ} (J₁ J₂ : Set (Fin n → ℕ)) :
    minkowskiSum J₁ J₂ = {γ | ∃ α ∈ J₁, ∃ β ∈ J₂, γ = α + β} := by rfl

@[simp] lemma mem_minkowskiSum_iff {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)} {γ : Fin n → ℕ} :
    γ ∈ minkowskiSum J₁ J₂ ↔ ∃ α ∈ J₁, ∃ β ∈ J₂, γ = α + β := Iff.rfl

lemma minkowskiSum_comm {n : ℕ} (J₁ J₂ : Set (Fin n → ℕ)) :
    minkowskiSum J₁ J₂ = minkowskiSum J₂ J₁ := by
  ext γ
  simp only [mem_minkowskiSum_iff]
  exact ⟨fun ⟨α, hα, β, hβ, h⟩ ↦ ⟨β, hβ, α, hα, h.trans (add_comm α β)⟩,
    fun ⟨β, hβ, α, hα, h⟩ ↦ ⟨α, hα, β, hβ, h.trans (add_comm β α)⟩⟩

@[simp] lemma minkowskiSum_singleton {n : ℕ} (α β : Fin n → ℕ) :
    minkowskiSum {α} {β} = {α + β} := by
  ext γ
  simp only [mem_minkowskiSum_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, rfl, _, rfl, h⟩ ↦ h, fun h ↦ ⟨α, rfl, β, rfl, h⟩⟩

lemma minkowskiSum_nonempty {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)} :
    (minkowskiSum J₁ J₂).Nonempty ↔ J₁.Nonempty ∧ J₂.Nonempty :=
  ⟨fun ⟨_, α, hα, β, hβ, _⟩ ↦ ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩,
    fun ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ ↦ ⟨α + β, α, hα, β, hβ, rfl⟩⟩

private lemma exists_smaller_l1_step {n : ℕ} {J₁ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) {x α₁' α₂' β₁ : Fin n → ℕ} {i j : Fin n}
    (hα₁' : α₁' ∈ J₁) (hβ₁ : β₁ ∈ J₁) (hj_pos : j = i ∨ 1 ≤ x j)
    (hsum : α₁' + α₂' = elemExch x i j) (hlt : α₁' j < β₁ j) :
    ∃ α₁'' ∈ J₁, ∃ k : Fin n, α₁'' + α₂' = elemExch x i k ∧
      ∑ m : Fin n, ((α₁'' m : ℤ) - (β₁ m : ℤ)).natAbs <
        ∑ m : Fin n, ((α₁' m : ℤ) - (β₁ m : ℤ)).natAbs := by
  obtain ⟨k, hk_lt, hα₁''J, _⟩ := hJ₁.exchange hα₁' hβ₁ hlt
  have hk_pos_α : 1 ≤ α₁' k := by omega
  have hxk_pos : k = i ∨ 1 ≤ x k := by
    by_cases hki : k = i
    · exact Or.inl hki
    · right
      have hk_spec := congrFun hsum k
      simp only [Pi.add_apply, elemExch_apply, hki, ↓reduceIte, add_zero] at hk_spec
      omega
  have hsum'' : elemExch α₁' j k + α₂' = elemExch x i k := by
    ext m
    have h1 := elemExch_apply_int α₁' (i := j) (Or.inr hk_pos_α) m
    have h2 := elemExch_apply_int x hj_pos m
    have h3 := elemExch_apply_int x hxk_pos m
    have hm_spec : (α₁' m : ℤ) + (α₂' m : ℤ) = (elemExch x i j m : ℤ) :=
      congrArg Int.ofNat (congrFun hsum m)
    simp only [Pi.add_apply]
    omega
  have hl1 := l1Dist_elemExch hlt hk_lt
  exact ⟨elemExch α₁' j k, hα₁''J, k, hsum'', by omega⟩

/-- The Minkowski sum `minkowskiSum J₁ J₂` of two M-convex sets on `Fin n` is M-convex. -/
theorem isMConvexSet_minkowskiSum {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) :
    IsMConvexSet (minkowskiSum J₁ J₂) := by
  classical
  refine isMConvexSet_iff_weakExchange.mpr
    ⟨minkowskiSum_nonempty.mpr ⟨hJ₁.nonempty, hJ₂.nonempty⟩, (weakExchangeAxiom_def _).mpr ?_⟩
  rintro x ⟨α₁, hα₁, α₂, hα₂, rfl⟩ y ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩ i hxy
  have hTfin_set : (J₁ ×ˢ (J₂ ×ˢ (Set.univ : Set (Fin n)))).Finite :=
    hJ₁.finite.prod (hJ₂.finite.prod Set.finite_univ)
  let Tfin : Finset ((Fin n → ℕ) × (Fin n → ℕ) × Fin n) :=
    hTfin_set.toFinset.filter fun p ↦ p.1 + p.2.1 = elemExch (α₁ + α₂) i p.2.2
  have hTne : Tfin.Nonempty := ⟨(α₁, α₂, i), Finset.mem_filter.mpr
    ⟨hTfin_set.mem_toFinset.mpr ⟨hα₁, hα₂, Set.mem_univ i⟩, by simp⟩⟩
  let dist : (Fin n → ℕ) × (Fin n → ℕ) × Fin n → ℕ := fun ⟨a₁, a₂, _⟩ ↦
    ∑ m : Fin n, ((a₁ m : ℤ) - (β₁ m : ℤ)).natAbs +
      ∑ m : Fin n, ((a₂ m : ℤ) - (β₂ m : ℤ)).natAbs
  obtain ⟨⟨α₁', α₂', j⟩, hpT, hpmin⟩ := Tfin.exists_min_image dist hTne
  obtain ⟨hpfin, hsum⟩ := Finset.mem_filter.mp hpT
  obtain ⟨hα₁'J, hα₂'J, _⟩ := hTfin_set.mem_toFinset.mp hpfin
  have hα₁' : α₁' ∈ J₁ := hα₁'J
  have hα₂' : α₂' ∈ J₂ := hα₂'J
  have hsum' : α₁' + α₂' = elemExch (α₁ + α₂) i j := hsum
  have hj_pos : j = i ∨ 1 ≤ (α₁ + α₂) j := by
    by_cases hji : j = i
    · exact Or.inl hji
    · right; by_contra! hzero
      have hsz_eq : vecSize (elemExch (α₁ + α₂) i j) = vecSize (α₁ + α₂) := by
        rw [← hsum', vecSize_add, vecSize_add, hJ₁.vecSize_eq hα₁' hα₁, hJ₂.vecSize_eq hα₂' hα₂]
      have hlt_vec : α₁ + α₂ < elemExch (α₁ + α₂) i j := by
        refine lt_of_le_of_ne (fun m ↦ ?_) fun h ↦ by
          have hi_eq := congrFun h i
          rw [elemExch_apply_left _ (Ne.symm hji)] at hi_eq; omega
        rw [elemExch_apply]
        by_cases hmj : m = j
        · subst hmj; simp [show (α₁ + α₂) m = 0 by omega]
        · simp [hmj]
      exact absurd (vecSize_lt_of_lt hlt_vec) (by omega)
  have hy_lt : (β₁ + β₂) j < (α₁ + α₂) j := by
    by_contra! hle
    have hsum_lt : (α₁' + α₂') j < (β₁ + β₂) j := by
      rw [hsum']
      by_cases hji : j = i
      · subst hji; simpa using hxy
      · have h1 : 1 ≤ (α₁ + α₂) j := hj_pos.resolve_left hji
        rw [elemExch_apply_right _ (Ne.symm hji)]; omega
    simp only [Pi.add_apply] at hsum_lt
    by_cases hlt1 : α₁' j < β₁ j
    · obtain ⟨α₁'', hα₁''J, k, hsum'', hdec⟩ :=
        exists_smaller_l1_step hJ₁ hα₁' hβ₁ hj_pos hsum' hlt1
      have hmin :
          ∑ m : Fin n, ((α₁' m : ℤ) - (β₁ m : ℤ)).natAbs +
              ∑ m : Fin n, ((α₂' m : ℤ) - (β₂ m : ℤ)).natAbs ≤
            ∑ m : Fin n, ((α₁'' m : ℤ) - (β₁ m : ℤ)).natAbs +
              ∑ m : Fin n, ((α₂' m : ℤ) - (β₂ m : ℤ)).natAbs :=
        hpmin (α₁'', α₂', k) <| Finset.mem_filter.mpr
          ⟨hTfin_set.mem_toFinset.mpr ⟨hα₁''J, hα₂', Set.mem_univ k⟩, hsum''⟩
      omega
    · have hlt2 : α₂' j < β₂ j := by omega
      obtain ⟨α₂'', hα₂''J, k, hsum'', hdec⟩ :=
        exists_smaller_l1_step hJ₂ hα₂' hβ₂ hj_pos (add_comm α₁' α₂' ▸ hsum') hlt2
      have hmin :
          ∑ m : Fin n, ((α₁' m : ℤ) - (β₁ m : ℤ)).natAbs +
              ∑ m : Fin n, ((α₂' m : ℤ) - (β₂ m : ℤ)).natAbs ≤
            ∑ m : Fin n, ((α₁' m : ℤ) - (β₁ m : ℤ)).natAbs +
              ∑ m : Fin n, ((α₂'' m : ℤ) - (β₂ m : ℤ)).natAbs :=
        hpmin (α₁', α₂'', k) <| Finset.mem_filter.mpr
          ⟨hTfin_set.mem_toFinset.mpr ⟨hα₁', hα₂''J, Set.mem_univ k⟩,
            add_comm α₂'' α₁' ▸ hsum''⟩
      omega
  exact ⟨j, hy_lt, α₁', hα₁', α₂', hα₂', hsum'.symm⟩

/-- Rank additivity for Minkowski sums:
`rankOfMConvex (minkowskiSum J₁ J₂) = rankOfMConvex J₁ + rankOfMConvex J₂`. -/
theorem rankOfMConvex_minkowskiSum {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) :
    rankOfMConvex (minkowskiSum J₁ J₂) = rankOfMConvex J₁ + rankOfMConvex J₂ := by
  funext A
  have hJ := isMConvexSet_minkowskiSum hJ₁ hJ₂
  refine le_antisymm ?_ ?_
  · obtain ⟨_, ⟨α, hα, β, hβ, rfl⟩, hγeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJ A
    rw [← hγeq, vecSum_add]
    exact add_le_add (vecSum_le_rankOfMConvex hJ₁ hα A) (vecSum_le_rankOfMConvex hJ₂ hβ A)
  · obtain ⟨α, hα, hαeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJ₁ A
    obtain ⟨β, hβ, hβeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJ₂ A
    rw [Pi.add_apply, ← hαeq, ← hβeq, ← vecSum_add]
    exact vecSum_le_rankOfMConvex hJ ⟨α, hα, β, hβ, rfl⟩ A

/-- Pointwise rank additivity for Minkowski sums on any subset `A : Finset (Fin n)`. -/
theorem rankOfMConvex_minkowskiSum_apply {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) (A : Finset (Fin n)) :
    rankOfMConvex (minkowskiSum J₁ J₂) A = rankOfMConvex J₁ A + rankOfMConvex J₂ A :=
  congrFun (rankOfMConvex_minkowskiSum hJ₁ hJ₂) A

/-- Iterated Minkowski sum $\sum_{t=1}^m J_t$ of a `Fin m`-indexed family of vector sets on
`Fin n`. -/
def minkowskiSumFin {n m : ℕ} (J : Fin m → Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {γ | ∃ α : Fin m → Fin n → ℕ, (∀ t, α t ∈ J t) ∧ γ = ∑ t, α t}

lemma minkowskiSumFin_def {n m : ℕ} (J : Fin m → Set (Fin n → ℕ)) :
    minkowskiSumFin J = {γ | ∃ α : Fin m → Fin n → ℕ, (∀ t, α t ∈ J t) ∧ γ = ∑ t, α t} :=
  by rfl

@[simp] lemma mem_minkowskiSumFin_iff {n m : ℕ} {J : Fin m → Set (Fin n → ℕ)} {γ : Fin n → ℕ} :
    γ ∈ minkowskiSumFin J ↔ ∃ α : Fin m → Fin n → ℕ, (∀ t, α t ∈ J t) ∧ γ = ∑ t, α t := Iff.rfl

lemma minkowskiSumFin_zero {n : ℕ} (J : Fin 0 → Set (Fin n → ℕ)) :
    minkowskiSumFin J = {0} := by
  ext γ
  simp only [mem_minkowskiSumFin_iff, Fin.sum_univ_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨Fin.elim0, fun t ↦ t.elim0, h⟩⟩

lemma minkowskiSumFin_succ {n m : ℕ} (J : Fin (m + 1) → Set (Fin n → ℕ)) :
    minkowskiSumFin J = minkowskiSum (J 0) (minkowskiSumFin fun t ↦ J t.succ) := by
  ext γ
  simp only [mem_minkowskiSumFin_iff, mem_minkowskiSum_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α 0, hα 0, ∑ t : Fin m, α t.succ, ⟨fun t ↦ α t.succ, fun t ↦ hα t.succ, rfl⟩,
      Fin.sum_univ_succ α⟩
  · rintro ⟨α₀, hα₀, _, ⟨αs, hαs, rfl⟩, rfl⟩
    exact ⟨Fin.cons α₀ αs, Fin.cases hα₀ hαs, (Fin.sum_univ_succ (Fin.cons α₀ αs)).symm⟩

/-- Every finite Minkowski sum `minkowskiSumFin J` of M-convex sets is M-convex. -/
theorem isMConvexSet_minkowskiSumFin {n m : ℕ} {J : Fin m → Set (Fin n → ℕ)}
    (hJ : ∀ t : Fin m, IsMConvexSet (J t)) :
    IsMConvexSet (minkowskiSumFin J) := by
  induction m with
  | zero =>
    rw [minkowskiSumFin_zero, isMConvexSet_def]
    refine ⟨⟨0, rfl⟩, ?_⟩
    rintro _ rfl _ rfl _ hlt
    exact (lt_irrefl _ hlt).elim
  | succ m ih =>
    rw [minkowskiSumFin_succ]
    exact isMConvexSet_minkowskiSum (hJ 0) (ih fun t ↦ hJ t.succ)

/-- Rank additivity for finite Minkowski sums:
`rankOfMConvex (minkowskiSumFin J) = ∑ t, rankOfMConvex (J t)`. -/
theorem rankOfMConvex_minkowskiSumFin {n m : ℕ} {J : Fin m → Set (Fin n → ℕ)}
    (hJ : ∀ t : Fin m, IsMConvexSet (J t)) :
    rankOfMConvex (minkowskiSumFin J) = ∑ t : Fin m, rankOfMConvex (J t) := by
  induction m with
  | zero =>
    funext A
    rw [Fin.sum_univ_zero, Pi.zero_apply]
    obtain ⟨γ, hγ, hγeq⟩ :=
      exists_mem_vecSum_eq_rankOfMConvex (isMConvexSet_minkowskiSumFin hJ) A
    rw [minkowskiSumFin_zero, mem_singleton_iff] at hγ
    subst hγ
    rw [← hγeq, vecSum_def]
    simp
  | succ m ih =>
    rw [minkowskiSumFin_succ, Fin.sum_univ_succ,
      rankOfMConvex_minkowskiSum (hJ 0) (isMConvexSet_minkowskiSumFin fun t ↦ hJ t.succ),
      ih fun t ↦ hJ t.succ]

/-- Pointwise rank additivity for finite Minkowski sums on any subset `A : Finset (Fin n)`. -/
theorem rankOfMConvex_minkowskiSumFin_apply {n m : ℕ} {J : Fin m → Set (Fin n → ℕ)}
    (hJ : ∀ t : Fin m, IsMConvexSet (J t)) (A : Finset (Fin n)) :
    rankOfMConvex (minkowskiSumFin J) A = ∑ t : Fin m, rankOfMConvex (J t) A := by
  rw [rankOfMConvex_minkowskiSumFin hJ, Finset.sum_apply]

/-- The $\kappa$-polymatroid union $J_1 \vee J_2 = \mathrm{Ret}_\kappa(J_1 + J_2)$. -/
def polymatroidUnion {n : ℕ} (κ : Fin n → ℕ) (J₁ J₂ : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  retract κ (minkowskiSum J₁ J₂)

lemma polymatroidUnion_def {n : ℕ} (κ : Fin n → ℕ) (J₁ J₂ : Set (Fin n → ℕ)) :
    polymatroidUnion κ J₁ J₂ = retract κ (minkowskiSum J₁ J₂) := by rfl

@[simp] lemma mem_polymatroidUnion_iff {n : ℕ} {κ : Fin n → ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    {x : Fin n → ℕ} :
    x ∈ polymatroidUnion κ J₁ J₂ ↔ Maximal (· ∈ kprojSet κ (minkowskiSum J₁ J₂)) x :=
  mem_retract_iff

/-- The $\kappa$-polymatroid union of two M-convex sets is M-convex. -/
theorem isMConvexSet_polymatroidUnion {n : ℕ} (κ : Fin n → ℕ) {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) :
    IsMConvexSet (polymatroidUnion κ J₁ J₂) :=
  isMConvexSet_retract (isMConvexSet_minkowskiSum hJ₁ hJ₂) κ

/-- Every $\kappa$-polymatroid union is $\kappa$-caged. -/
theorem isCaged_polymatroidUnion {n : ℕ} (κ : Fin n → ℕ) (J₁ J₂ : Set (Fin n → ℕ)) :
    IsCaged κ (polymatroidUnion κ J₁ J₂) :=
  isCaged_retract κ (minkowskiSum J₁ J₂)

/-- Rank function of the $\kappa$-polymatroid union:
`rankOfMConvex (polymatroidUnion κ J₁ J₂) = rankRetract κ (rankOfMConvex J₁ + rankOfMConvex J₂)`. -/
theorem rankOfMConvex_polymatroidUnion {n : ℕ} (κ : Fin n → ℕ) {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) :
    rankOfMConvex (polymatroidUnion κ J₁ J₂) =
      rankRetract κ (rankOfMConvex J₁ + rankOfMConvex J₂) := by
  rw [polymatroidUnion_def, rankOfMConvex_retract κ (isMConvexSet_minkowskiSum hJ₁ hJ₂),
    rankOfMConvex_minkowskiSum hJ₁ hJ₂]

/-- Explicit `Finset.inf'` rank formula for `polymatroidUnion κ J₁ J₂`:
$\min_{Y \subseteq X} (f_{J_1}(Y) + f_{J_2}(Y) + \kappa(X \setminus Y))$. -/
theorem rankOfMConvex_polymatroidUnion_eq {n : ℕ} (κ : Fin n → ℕ) {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) (X : Finset (Fin n)) :
    rankOfMConvex (polymatroidUnion κ J₁ J₂) X =
      X.powerset.inf' (Finset.powerset_nonempty X) fun Y ↦
        rankOfMConvex J₁ Y + rankOfMConvex J₂ Y + vecSum κ (X \ Y) := by
  rw [rankOfMConvex_polymatroidUnion κ hJ₁ hJ₂, rankRetract_def]
  simp only [Pi.add_apply]

/-- Set-infimum rank formula for `polymatroidUnion κ J₁ J₂`. -/
theorem rankOfMConvex_polymatroidUnion_sInf {n : ℕ} (κ : Fin n → ℕ) {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) (X : Finset (Fin n)) :
    rankOfMConvex (polymatroidUnion κ J₁ J₂) X =
      sInf ((fun Y ↦ rankOfMConvex J₁ Y + rankOfMConvex J₂ Y + vecSum κ (X \ Y)) ''
        {Y | Y ⊆ X}) := by
  rw [rankOfMConvex_polymatroidUnion κ hJ₁ hJ₂, rankRetract_eq_sInf]
  simp only [Pi.add_apply]

/-- Rank-function formulation of the polymatroid union theorem for two polymatroid rank functions
`f₁` and `f₂`. -/
theorem rankOfMConvex_polymatroidUnion_of_rank {n : ℕ} (κ : Fin n → ℕ)
    {f₁ f₂ : Finset (Fin n) → ℕ} (hf₁ : IsPolymatroidRank f₁) (hf₂ : IsPolymatroidRank f₂)
    (X : Finset (Fin n)) :
    rankOfMConvex (polymatroidUnion κ (mConvexOfRank f₁) (mConvexOfRank f₂)) X =
      X.powerset.inf' (Finset.powerset_nonempty X) fun Y ↦ f₁ Y + f₂ Y + vecSum κ (X \ Y) := by
  rw [rankOfMConvex_polymatroidUnion_eq κ (isMConvexSet_mConvexOfRank hf₁)
      (isMConvexSet_mConvexOfRank hf₂),
    rankOfMConvex_mConvexOfRank hf₁, rankOfMConvex_mConvexOfRank hf₂]

private lemma kproj_one_indicator_add {n : ℕ} (B₁ B₂ : Set (Fin n)) :
    kproj (1 : Fin n → ℕ) (Set.indicator B₁ 1 + Set.indicator B₂ 1) =
      Set.indicator (B₁ ∪ B₂) 1 := by
  classical
  ext i
  rw [kproj_apply, Pi.add_apply]
  by_cases h1 : i ∈ B₁ <;> by_cases h2 : i ∈ B₂ <;> simp [Set.indicator, h1, h2]

private lemma indicator_le_indicator_iff {n : ℕ} {S T : Set (Fin n)} :
    Set.indicator S (1 : Fin n → ℕ) ≤ Set.indicator T 1 ↔ S ⊆ T := by
  classical
  refine ⟨fun h i hiS ↦ by_contra fun hiT ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i; simp [Set.indicator, hiS, hiT] at hi
  · by_cases hiS : i ∈ S
    · simp [Set.indicator, hiS, h hiS]
    · simp [Set.indicator, hiS]

private lemma indicator_one_eq_iff {n : ℕ} {S T : Set (Fin n)} :
    Set.indicator S (1 : Fin n → ℕ) = Set.indicator T 1 ↔ S = T :=
  ⟨fun h ↦ Subset.antisymm (indicator_le_indicator_iff.mp h.le)
    (indicator_le_indicator_iff.mp h.symm.le), fun h ↦ h ▸ rfl⟩

private lemma mem_kprojSet_one_minkowskiSum_matroid_iff {n : ℕ} (M₁ M₂ : Matroid (Fin n))
    (y : Fin n → ℕ) :
    y ∈ kprojSet (1 : Fin n → ℕ) (minkowskiSum (matroidToMConvex M₁) (matroidToMConvex M₂)) ↔
      ∃ B₁ B₂ : Set (Fin n), M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ y = Set.indicator (B₁ ∪ B₂) 1 := by
  simp only [mem_kprojSet_iff, mem_minkowskiSum_iff, mem_matroidToMConvex_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨B₁, hB₁, rfl⟩, _, ⟨B₂, hB₂, rfl⟩, rfl⟩, rfl⟩
    exact ⟨B₁, B₂, hB₁, hB₂, kproj_one_indicator_add B₁ B₂⟩
  · rintro ⟨B₁, B₂, hB₁, hB₂, rfl⟩
    exact ⟨_, ⟨_, ⟨B₁, hB₁, rfl⟩, _, ⟨B₂, hB₂, rfl⟩, rfl⟩, kproj_one_indicator_add B₁ B₂⟩

private lemma matroidUnion_isBase_eq_union {n : ℕ} {M₁ M₂ : Matroid (Fin n)} {B : Set (Fin n)}
    (hB : (M₁.matroidUnion M₂).IsBase B) :
    ∃ B₁ B₂ : Set (Fin n), M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ B = B₁ ∪ B₂ := by
  obtain ⟨I₁, I₂, hI₁, hI₂, hBI⟩ := (M₁.matroidUnion_indep_iff M₂).mp hB.indep
  obtain ⟨B₁, hB₁, hI₁B₁⟩ := hI₁.exists_isBase_superset
  obtain ⟨B₂, hB₂, hI₂B₂⟩ := hI₂.exists_isBase_superset
  exact ⟨B₁, B₂, hB₁, hB₂, hB.eq_of_subset_indep
    ((M₁.matroidUnion_indep_iff M₂).mpr ⟨B₁, B₂, hB₁.indep, hB₂.indep, rfl⟩)
    (hBI ▸ union_subset_union hI₁B₁ hI₂B₂)⟩

/-- Identifying the $\mathbf{1}$-polymatroid union of two matroid base polytopes with the
classical matroid union `M₁.matroidUnion M₂`:
`matroidToMConvex (M₁.matroidUnion M₂)` equals
`polymatroidUnion 1 (matroidToMConvex M₁) (matroidToMConvex M₂)`. -/
theorem matroidToMConvex_matroidUnion {n : ℕ} (M₁ M₂ : Matroid (Fin n)) :
    matroidToMConvex (M₁.matroidUnion M₂) =
      polymatroidUnion 1 (matroidToMConvex M₁) (matroidToMConvex M₂) := by
  ext x
  rw [mem_matroidToMConvex_iff, mem_polymatroidUnion_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, hB_eq⟩ := matroidUnion_isBase_eq_union hB
    refine ⟨(mem_kprojSet_one_minkowskiSum_matroid_iff M₁ M₂ _).mpr
      ⟨B₁, B₂, hB₁, hB₂, hB_eq ▸ rfl⟩, fun y hy hle ↦ ?_⟩
    obtain ⟨B₁', B₂', hB₁', hB₂', rfl⟩ :=
      (mem_kprojSet_one_minkowskiSum_matroid_iff M₁ M₂ y).mp hy
    have h_ind' : (M₁.matroidUnion M₂).Indep (B₁' ∪ B₂') :=
      (M₁.matroidUnion_indep_iff M₂).mpr ⟨B₁', B₂', hB₁'.indep, hB₂'.indep, rfl⟩
    exact indicator_le_indicator_iff.mpr
      (hB.eq_of_subset_indep h_ind' (indicator_le_indicator_iff.mp hle)).symm.subset
  · rintro ⟨hx, hmax⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := (mem_kprojSet_one_minkowskiSum_matroid_iff M₁ M₂ x).mp hx
    obtain ⟨B, hB, hsub⟩ := ((M₁.matroidUnion_indep_iff M₂).mpr
      ⟨B₁, B₂, hB₁.indep, hB₂.indep, rfl⟩).exists_isBase_superset
    obtain ⟨B₁', B₂', hB₁', hB₂', hB_eq⟩ := matroidUnion_isBase_eq_union hB
    have hyB : Set.indicator B (1 : Fin n → ℕ) ∈
        kprojSet 1 (minkowskiSum (matroidToMConvex M₁) (matroidToMConvex M₂)) :=
      (mem_kprojSet_one_minkowskiSum_matroid_iff M₁ M₂ _).mpr ⟨B₁', B₂', hB₁', hB₂', hB_eq ▸ rfl⟩
    have hsub_rev : B ⊆ B₁ ∪ B₂ :=
      indicator_le_indicator_iff.mp (hmax hyB (indicator_le_indicator_iff.mpr hsub))
    exact ⟨B, hB, indicator_one_eq_iff.mpr (Subset.antisymm hsub hsub_rev)⟩

/-- Bases of the matroid union `M₁.matroidUnion M₂` are precisely the inclusion-maximal sets
of the form `B₁ ∪ B₂` with `M₁.IsBase B₁` and `M₂.IsBase B₂`. -/
theorem matroidUnion_isBase_iff_maximal {n : ℕ} (M₁ M₂ : Matroid (Fin n)) {B : Set (Fin n)} :
    (M₁.matroidUnion M₂).IsBase B ↔
      Maximal (· ∈ {S | ∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ S = B₁ ∪ B₂}) B := by
  have h1 : (M₁.matroidUnion M₂).IsBase B ↔
      Set.indicator B (1 : Fin n → ℕ) ∈ matroidToMConvex (M₁.matroidUnion M₂) := by
    rw [mem_matroidToMConvex_iff]
    exact ⟨fun hB ↦ ⟨B, hB, rfl⟩,
      fun ⟨B', hB', hEq⟩ ↦ (indicator_one_eq_iff.mp hEq) ▸ hB'⟩
  rw [h1, matroidToMConvex_matroidUnion, mem_polymatroidUnion_iff]
  constructor
  · rintro ⟨hmem, hmax⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, hEq⟩ :=
      (mem_kprojSet_one_minkowskiSum_matroid_iff M₁ M₂ _).mp hmem
    refine ⟨⟨B₁, B₂, hB₁, hB₂, indicator_one_eq_iff.mp hEq⟩,
      fun S ⟨B₁', B₂', hB₁', hB₂', hS⟩ hBS ↦ ?_⟩
    exact indicator_le_indicator_iff.mp (hmax
      ((mem_kprojSet_one_minkowskiSum_matroid_iff M₁ M₂ (Set.indicator S 1)).mpr
        ⟨B₁', B₂', hB₁', hB₂', hS ▸ rfl⟩)
      (indicator_le_indicator_iff.mpr hBS))
  · rintro ⟨⟨B₁, B₂, hB₁, hB₂, hBeq⟩, hmax⟩
    refine ⟨(mem_kprojSet_one_minkowskiSum_matroid_iff M₁ M₂ _).mpr
      ⟨B₁, B₂, hB₁, hB₂, hBeq ▸ rfl⟩, fun y hy hBy ↦ ?_⟩
    obtain ⟨B₁', B₂', hB₁', hB₂', rfl⟩ :=
      (mem_kprojSet_one_minkowskiSum_matroid_iff M₁ M₂ y).mp hy
    exact indicator_le_indicator_iff.mpr
      (hmax ⟨B₁', B₂', hB₁', hB₂', rfl⟩ (indicator_le_indicator_iff.mp hBy))

/-- Set-equality form of `matroidUnion_isBase_iff_maximal`. -/
theorem matroidUnion_bases_eq_maximal {n : ℕ} (M₁ M₂ : Matroid (Fin n)) :
    {B | (M₁.matroidUnion M₂).IsBase B} =
      {B | Maximal (· ∈ {S | ∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ S = B₁ ∪ B₂}) B} := by
  ext B; exact matroidUnion_isBase_iff_maximal M₁ M₂

/-- Classical `Finset.inf'` rank formula for `M₁.matroidUnion M₂` on `Fin n`:
$(M_1 \vee M_2).\mathrm{rk}(X) = \min_{Y \subseteq X} (M_1.\mathrm{rk}(Y) + M_2.\mathrm{rk}(Y) +
|X \setminus Y|)$. -/
theorem matroidUnion_rk_eq_inf' {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (X : Finset (Fin n)) :
    (M₁.matroidUnion M₂).rk (X : Set (Fin n)) =
      X.powerset.inf' (Finset.powerset_nonempty X) fun Y ↦
        M₁.rk (Y : Set (Fin n)) + M₂.rk (Y : Set (Fin n)) + (X \ Y).card := by
  rw [← rankOfMConvex_matroidToMConvex (M₁.matroidUnion M₂) X, matroidToMConvex_matroidUnion,
    rankOfMConvex_polymatroidUnion_eq 1 (isMConvexSet_matroidToMConvex M₁)
      (isMConvexSet_matroidToMConvex M₂) X]
  refine Finset.inf'_congr (Finset.powerset_nonempty X) rfl fun Y _ ↦ ?_
  rw [rankOfMConvex_matroidToMConvex M₁ Y, rankOfMConvex_matroidToMConvex M₂ Y, vecSum_one]

/-- Set-infimum rank formula for `M₁.matroidUnion M₂` over subsets `Y ⊆ X` of `Finset (Fin n)`. -/
theorem matroidUnion_rk_eq_sInf_finset {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (X : Finset (Fin n)) :
    (M₁.matroidUnion M₂).rk (X : Set (Fin n)) =
      sInf ((fun Y : Finset (Fin n) ↦
        M₁.rk (Y : Set (Fin n)) + M₂.rk (Y : Set (Fin n)) + (X \ Y).card) '' {Y | Y ⊆ X}) := by
  rw [← rankOfMConvex_matroidToMConvex (M₁.matroidUnion M₂) X, matroidToMConvex_matroidUnion,
    rankOfMConvex_polymatroidUnion_sInf 1 (isMConvexSet_matroidToMConvex M₁)
      (isMConvexSet_matroidToMConvex M₂) X]
  congr 1; ext k; simp [rankOfMConvex_matroidToMConvex]

/-- **Matroid Union Theorem**: for two matroids `M₁`, `M₂` on `Fin n`, the bases of
`M₁.matroidUnion M₂` are the inclusion-maximal unions `B₁ ∪ B₂` of bases of `M₁` and `M₂`, and the
rank of `X : Finset (Fin n)` is $\min_{Y \subseteq X}(M_1.\mathrm{rk}(Y) + M_2.\mathrm{rk}(Y) +
|X \setminus Y|)$. -/
theorem matroid_union {n : ℕ} (M₁ M₂ : Matroid (Fin n)) :
    {B | (M₁.matroidUnion M₂).IsBase B} =
        {B | Maximal (· ∈ {S | ∃ B₁ B₂, M₁.IsBase B₁ ∧ M₂.IsBase B₂ ∧ S = B₁ ∪ B₂}) B} ∧
      ∀ X : Finset (Fin n),
        (M₁.matroidUnion M₂).rk (X : Set (Fin n)) =
          X.powerset.inf' (Finset.powerset_nonempty X) fun Y ↦
            M₁.rk (Y : Set (Fin n)) + M₂.rk (Y : Set (Fin n)) + (X \ Y).card :=
  ⟨matroidUnion_bases_eq_maximal M₁ M₂, matroidUnion_rk_eq_inf' M₁ M₂⟩

/-- **Caged Disjoint Basis Theorem**: given M-convex sets `J : Fin m → Set (Fin n → ℕ)` and a cage
`κ : Fin n → ℕ`, there exist bases `α t ∈ J t` with `∑ t, α t ≤ κ` if and only if
$\sum_{t=1}^m (r_t([n]) - r_t(A)) \le \kappa([n] \setminus A)$ for every $A \subseteq [n]$. -/
theorem caged_disjoint_basis {n m : ℕ} (κ : Fin n → ℕ) {J : Fin m → Set (Fin n → ℕ)}
    (hJ : ∀ t : Fin m, IsMConvexSet (J t)) :
    (∃ α : Fin m → Fin n → ℕ, (∀ t, α t ∈ J t) ∧ ∑ t, α t ≤ κ) ↔
      ∀ A : Finset (Fin n),
        ∑ t : Fin m, (rankOfMConvex (J t) Finset.univ - rankOfMConvex (J t) A) ≤
          vecSum κ (Finset.univ \ A) := by
  constructor
  · rintro ⟨α, hα, hακ⟩ A
    have hsplit : ∀ t : Fin m,
        rankOfMConvex (J t) Finset.univ - rankOfMConvex (J t) A ≤
          vecSum (α t) (Finset.univ \ A) := fun t ↦ by
      obtain ⟨β, hβ, hβeq⟩ := exists_mem_vecSum_eq_rankOfMConvex (hJ t) Finset.univ
      have htot : vecSum (α t) Finset.univ = rankOfMConvex (J t) Finset.univ := by
        rw [← hβeq, vecSize_eq_vecSum_univ, vecSize_eq_vecSum_univ]
        exact (hJ t).vecSize_eq (hα t) hβ
      have hadd := vecSum_union_disjoint (α t) (S := A) (T := Finset.univ \ A)
        Finset.sdiff_disjoint.symm
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ A), htot] at hadd
      have hle := vecSum_le_rankOfMConvex (hJ t) (hα t) A
      omega
    calc
      ∑ t : Fin m, (rankOfMConvex (J t) Finset.univ - rankOfMConvex (J t) A)
          ≤ ∑ t : Fin m, vecSum (α t) (Finset.univ \ A) := Finset.sum_le_sum fun t _ ↦ hsplit t
      _ = vecSum (∑ t : Fin m, α t) (Finset.univ \ A) := by
        simp only [vecSum_def, Finset.sum_apply]; exact Finset.sum_comm
      _ ≤ vecSum κ (Finset.univ \ A) := vecSum_mono_vec hακ (Finset.univ \ A)
  · intro hall
    let Jsum := minkowskiSumFin J
    have hJsum : IsMConvexSet Jsum := isMConvexSet_minkowskiSumFin hJ
    have hmono : ∀ t : Fin m, ∀ A : Finset (Fin n),
        rankOfMConvex (J t) A ≤ rankOfMConvex (J t) Finset.univ := fun t A ↦
      ((isPolymatroidRank_def _).mp (isPolymatroidRank_rankOfMConvex (hJ t))).2.1
        (Finset.subset_univ A)
    have hrk_eq : rankOfMConvex (retract κ Jsum) Finset.univ = rankOfMConvex Jsum Finset.univ := by
      rw [rankOfMConvex_retract κ hJsum]
      refine le_antisymm (rankRetract_le_self κ _ Finset.univ) ((le_rankRetract_iff κ _).mpr ?_)
      intro A _
      rw [rankOfMConvex_minkowskiSumFin_apply hJ, rankOfMConvex_minkowskiSumFin_apply hJ]
      have hA := hall A
      have hsum_le : ∑ t : Fin m, rankOfMConvex (J t) Finset.univ ≤
          ∑ t : Fin m, (rankOfMConvex (J t) Finset.univ - rankOfMConvex (J t) A) +
            ∑ t : Fin m, rankOfMConvex (J t) A := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun t _ ↦ by have hm := hmono t A; omega
      omega
    obtain ⟨x, hx⟩ := retract_nonempty hJsum κ
    obtain ⟨γ, hγ, hproj⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx).prop
    have hsize_eq : vecSize x = vecSize γ := by
      have hRet := isMConvexSet_retract hJsum κ
      obtain ⟨x₀, hx₀, hx₀eq⟩ := exists_mem_vecSum_eq_rankOfMConvex hRet Finset.univ
      obtain ⟨γ₀, hγ₀, hγ₀eq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJsum Finset.univ
      rw [hRet.vecSize_eq hx hx₀, ← vecSize_eq_vecSum_univ, hx₀eq, hrk_eq, ← hγ₀eq,
        vecSize_eq_vecSum_univ, hJsum.vecSize_eq hγ hγ₀]
    have hγ_eq_x : γ = x := by
      by_contra hne
      have hsz_lt := vecSize_lt_of_lt (lt_of_le_of_ne (hproj ▸ kproj_le_left κ γ) (Ne.symm hne))
      omega
    obtain ⟨α, hα, rfl⟩ := hγ
    exact ⟨α, hα, hγ_eq_x ▸ (isCaged_def κ (retract κ Jsum)).mp (isCaged_retract κ Jsum) x hx⟩

/-- **Disjoint Basis Theorem**: a matroid `M` on `Set.univ : Set (Fin n)` has `m` pairwise
disjoint bases if and only if $m(M.\mathrm{rank} - M.\mathrm{rk}(A)) \le |[n] \setminus A|$
for every $A \subseteq [n]$. -/
theorem disjoint_basis_theorem {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (m : ℕ) :
    (∃ B : Fin m → Set (Fin n), (∀ t, M.IsBase (B t)) ∧ Pairwise (Disjoint on B)) ↔
      ∀ A : Finset (Fin n),
        m * (M.rank - M.rk (A : Set (Fin n))) ≤ (Finset.univ \ A).card := by
  classical
  let J : Fin m → Set (Fin n → ℕ) := fun _ ↦ matroidToMConvex M
  have hJ : ∀ t, IsMConvexSet (J t) := fun _ ↦ isMConvexSet_matroidToMConvex M
  have hrk_univ : rankOfMConvex (matroidToMConvex M) Finset.univ = M.rank := by
    rw [rankOfMConvex_matroidToMConvex, Finset.coe_univ, ← hE, M.rk_ground]
  have hiff := caged_disjoint_basis (1 : Fin n → ℕ) hJ
  have hrhs : (∀ A : Finset (Fin n),
      ∑ t : Fin m, (rankOfMConvex (J t) Finset.univ - rankOfMConvex (J t) A) ≤
        vecSum (1 : Fin n → ℕ) (Finset.univ \ A)) ↔
      ∀ A : Finset (Fin n), m * (M.rank - M.rk (A : Set (Fin n))) ≤ (Finset.univ \ A).card :=
    forall_congr' fun A ↦ by
      simp only [J, hrk_univ, rankOfMConvex_matroidToMConvex, vecSum_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hrhs] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨B, hB, hdisj⟩
    refine ⟨fun t ↦ Set.indicator (B t) 1, fun t ↦ mem_matroidToMConvex_iff.mpr ⟨B t, hB t, rfl⟩,
      fun i ↦ ?_⟩
    rw [Finset.sum_apply, Pi.one_apply]
    by_cases hex : ∃ t : Fin m, i ∈ B t
    · obtain ⟨t₀, ht₀⟩ := hex
      have huniq : ∀ t : Fin m, t ≠ t₀ → i ∉ B t := fun t ht hiB ↦
        disjoint_left.mp (hdisj ht) hiB ht₀
      rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ Set.indicator_of_notMem (huniq t ht) _)
        (fun h ↦ (h (Finset.mem_univ t₀)).elim), Set.indicator_of_mem ht₀, Pi.one_apply]
    · push Not at hex
      rw [Finset.sum_eq_zero fun t _ ↦ Set.indicator_of_notMem (hex t) _]; exact Nat.zero_le _
  · rintro ⟨α, hα, hle⟩
    choose B hBbase hBeq using fun t ↦ mem_matroidToMConvex_iff.mp (hα t)
    refine ⟨B, hBbase, fun t₁ t₂ ht ↦ disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_⟩
    have hsum := hle i
    rw [Finset.sum_apply, Pi.one_apply] at hsum
    have h2 : Set.indicator (B t₁) (1 : Fin n → ℕ) i + Set.indicator (B t₂) (1 : Fin n → ℕ) i ≤
        ∑ t : Fin m, α t i := by
      rw [← hBeq t₁, ← hBeq t₂, ← Finset.sum_pair (f := fun t ↦ α t i) ht]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Set.indicator_of_mem hi₁, Set.indicator_of_mem hi₂, Pi.one_apply] at h2
    have hcontra : 2 ≤ 1 := h2.trans hsum
    omega

end PolymatroidUnion

/-! ### 2. Induction Along a Bipartite Graph -/

section BipartiteInduction

/-- Left neighborhood $N_G(A) = \{i \in [n] \mid \exists j \in A,\, (i, j) \in E(G)\}$ of a
subset `A : Finset (Fin m)` along `G : Fin n → Fin m → Prop`. -/
noncomputable def bipartiteNbhd {n m : ℕ} (G : Fin n → Fin m → Prop)
    (A : Finset (Fin m)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ j ∈ A, G i j

@[simp] lemma mem_bipartiteNbhd_iff {n m : ℕ} {G : Fin n → Fin m → Prop} {A : Finset (Fin m)}
    {i : Fin n} : i ∈ bipartiteNbhd G A ↔ ∃ j ∈ A, G i j := by
  classical
  unfold bipartiteNbhd
  simp

@[simp] lemma bipartiteNbhd_empty {n m : ℕ} (G : Fin n → Fin m → Prop) :
    bipartiteNbhd G ∅ = ∅ := by
  ext i; simp

lemma bipartiteNbhd_mono {n m : ℕ} (G : Fin n → Fin m → Prop) {A B : Finset (Fin m)}
    (h : A ⊆ B) : bipartiteNbhd G A ⊆ bipartiteNbhd G B := fun i hi ↦ by
  obtain ⟨j, hj, hG⟩ := mem_bipartiteNbhd_iff.mp hi
  exact mem_bipartiteNbhd_iff.mpr ⟨j, h hj, hG⟩

/-- Predicate asserting that `w : Fin n → Fin m → ℕ` is supported on the edges of `G`:
`w i j = 0` whenever `¬ G i j`. -/
def IsBipartiteWeight {n m : ℕ} (G : Fin n → Fin m → Prop) (w : Fin n → Fin m → ℕ) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, ¬ G i j → w i j = 0

lemma isBipartiteWeight_def {n m : ℕ} (G : Fin n → Fin m → Prop) (w : Fin n → Fin m → ℕ) :
    IsBipartiteWeight G w ↔ ∀ i : Fin n, ∀ j : Fin m, ¬ G i j → w i j = 0 := Iff.rfl

/-- Left degree vector $d_L(w)_i = \sum_{j \in [m]} w_{ij}$. -/
def degL {n m : ℕ} (w : Fin n → Fin m → ℕ) (i : Fin n) : ℕ := ∑ j : Fin m, w i j

lemma degL_def {n m : ℕ} (w : Fin n → Fin m → ℕ) (i : Fin n) :
    degL w i = ∑ j : Fin m, w i j := by rfl

/-- Right degree vector $d_R(w)_j = \sum_{i \in [n]} w_{ij}$. -/
def degR {n m : ℕ} (w : Fin n → Fin m → ℕ) (j : Fin m) : ℕ := ∑ i : Fin n, w i j

lemma degR_def {n m : ℕ} (w : Fin n → Fin m → ℕ) (j : Fin m) :
    degR w j = ∑ i : Fin n, w i j := by rfl

/-- Polymatroid induction $\mathrm{Ind}_G(J) = \{d_R(w) \mid w \text{ supported on } G,\,
d_L(w) \in J\}$ along a bipartite graph `G : Fin n → Fin m → Prop`. -/
def bipartiteInd {n m : ℕ} (G : Fin n → Fin m → Prop) (J : Set (Fin n → ℕ)) :
    Set (Fin m → ℕ) :=
  {β | ∃ w : Fin n → Fin m → ℕ, IsBipartiteWeight G w ∧ degL w ∈ J ∧ β = degR w}

lemma bipartiteInd_def {n m : ℕ} (G : Fin n → Fin m → Prop) (J : Set (Fin n → ℕ)) :
    bipartiteInd G J =
      {β | ∃ w : Fin n → Fin m → ℕ, IsBipartiteWeight G w ∧ degL w ∈ J ∧ β = degR w} := by rfl

@[simp] lemma mem_bipartiteInd_iff {n m : ℕ} {G : Fin n → Fin m → Prop} {J : Set (Fin n → ℕ)}
    {β : Fin m → ℕ} :
    β ∈ bipartiteInd G J ↔
      ∃ w : Fin n → Fin m → ℕ, IsBipartiteWeight G w ∧ degL w ∈ J ∧ β = degR w := Iff.rfl

private lemma bipartiteInd_nonempty {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) : (bipartiteInd G J).Nonempty := by
  classical
  obtain ⟨α, hα⟩ := hJ.nonempty
  have hex_nbr : ∀ i : Fin n, ∃ j : Fin m, G i j := fun i ↦ by
    have hi : i ∈ bipartiteNbhd G Finset.univ := hcov ▸ Finset.mem_univ i
    obtain ⟨j, _, hG⟩ := mem_bipartiteNbhd_iff.mp hi
    exact ⟨j, hG⟩
  choose nbr hnbr using hex_nbr
  let w : Fin n → Fin m → ℕ := fun i j ↦ if j = nbr i then α i else 0
  refine ⟨degR w, w, fun i j hG ↦ ?_, ?_, rfl⟩
  · exact ite_eq_right_iff.mpr fun h ↦ (hG (h ▸ hnbr i)).elim
  · have hL : degL w = α := funext fun i ↦ by simp [degL_def, w]
    rwa [hL]

private noncomputable def bipartiteStep {n m : ℕ} (w : Fin n → Fin m → ℕ) (i i' : Fin n)
    (k l : Fin m) : Fin n → Fin m → ℕ := by
  classical
  exact fun a b ↦ if a = i ∧ b = k then w i k + 1
    else if a = i' ∧ b = l then w i' l - 1 else w a b

private lemma isBipartiteWeight_bipartiteStep {n m : ℕ} {G : Fin n → Fin m → Prop}
    {w : Fin n → Fin m → ℕ} (hwG : IsBipartiteWeight G w) {i i' : Fin n} {k l : Fin m}
    (hGik : G i k) : IsBipartiteWeight G (bipartiteStep w i i' k l) := fun a b hG ↦ by
  classical
  dsimp only [bipartiteStep]
  split_ifs with h1 h2
  · exact (hG (h1.1 ▸ h1.2 ▸ hGik)).elim
  · rw [h2.1, h2.2] at hG; rw [hwG i' l hG]
  · exact hwG a b hG

private lemma bipartiteStep_int {n m : ℕ} (w' : Fin n → Fin m → ℕ) {i i' : Fin n}
    {k l : Fin m} (hne : (i, k) ≠ (i', l)) (hw'l : 1 ≤ w' i' l) (a : Fin n) (b : Fin m) :
    (bipartiteStep w' i i' k l a b : ℤ) =
      (w' a b : ℤ) + (if a = i ∧ b = k then 1 else 0) -
        (if a = i' ∧ b = l then 1 else 0) := by
  classical
  dsimp only [bipartiteStep]
  by_cases h1 : a = i ∧ b = k <;> by_cases h2 : a = i' ∧ b = l
  · exact (hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))).elim
  · rcases h1 with ⟨rfl, rfl⟩; simp [h2]
  · rcases h2 with ⟨rfl, rfl⟩; simp [h1]; omega
  · simp [h1, h2]

private lemma l1Dist_bipartiteStep {n m : ℕ} {w' w₂ : Fin n → Fin m → ℕ}
    {i i' : Fin n} {k l : Fin m} (hik : w' i k < w₂ i k) (hi'l : w₂ i' l < w' i' l) :
    ∑ p : Fin n × Fin m,
        ((bipartiteStep w' i i' k l p.1 p.2 : ℤ) - (w₂ p.1 p.2 : ℤ)).natAbs + 2 =
      ∑ p : Fin n × Fin m, ((w' p.1 p.2 : ℤ) - (w₂ p.1 p.2 : ℤ)).natAbs := by
  classical
  let w'' := bipartiteStep w' i i' k l
  have hne : (i, k) ≠ (i', l) := fun h ↦ by
    have hi : i = i' := congrArg Prod.fst h
    have hk : k = l := congrArg Prod.snd h
    subst hi hk; omega
  have hmem : (i', l) ∈ Finset.univ.erase (i, k) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ
      (fun p : Fin n × Fin m ↦ ((w'' p.1 p.2 : ℤ) - (w₂ p.1 p.2 : ℤ)).natAbs)
      (Finset.mem_univ (i, k)),
    ← Finset.add_sum_erase (Finset.univ.erase (i, k))
      (fun p : Fin n × Fin m ↦ ((w'' p.1 p.2 : ℤ) - (w₂ p.1 p.2 : ℤ)).natAbs) hmem,
    ← Finset.add_sum_erase Finset.univ
      (fun p : Fin n × Fin m ↦ ((w' p.1 p.2 : ℤ) - (w₂ p.1 p.2 : ℤ)).natAbs)
      (Finset.mem_univ (i, k)),
    ← Finset.add_sum_erase (Finset.univ.erase (i, k))
      (fun p : Fin n × Fin m ↦ ((w' p.1 p.2 : ℤ) - (w₂ p.1 p.2 : ℤ)).natAbs) hmem]
  have hrest :
      ∑ p ∈ (Finset.univ.erase (i, k)).erase (i', l),
        ((w'' p.1 p.2 : ℤ) - (w₂ p.1 p.2 : ℤ)).natAbs =
      ∑ p ∈ (Finset.univ.erase (i, k)).erase (i', l),
        ((w' p.1 p.2 : ℤ) - (w₂ p.1 p.2 : ℤ)).natAbs :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hp2 : p ≠ (i', l) := (Finset.mem_erase.mp hp).1
      have hp1 : p ≠ (i, k) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hnot1 : ¬ (p.1 = i ∧ p.2 = k) := fun ⟨h1, h2⟩ ↦ hp1 (Prod.ext h1 h2)
      have hnot2 : ¬ (p.1 = i' ∧ p.2 = l) := fun ⟨h1, h2⟩ ↦ hp2 (Prod.ext h1 h2)
      simp [w'', bipartiteStep, hnot1, hnot2]
  have hvik : w'' i k = w' i k + 1 := by simp [w'', bipartiteStep]
  have hnot : ¬ (i' = i ∧ l = k) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
  have hvi'l : w'' i' l = w' i' l - 1 := by simp [w'', bipartiteStep, hnot]
  rw [hrest]; dsimp only; rw [hvik, hvi'l]; omega

private lemma degR_bipartiteStep {n m : ℕ} {w' : Fin n → Fin m → ℕ}
    {β_vec : Fin m → ℕ} {i i' : Fin n} {j₀ k l : Fin m}
    (hk_pos : k = j₀ ∨ 1 ≤ β_vec k) (hdegR : degR w' = elemExch β_vec j₀ k)
    (hne : (i, k) ≠ (i', l)) (hw'l : 1 ≤ w' i' l) :
    (l = j₀ ∨ 1 ≤ β_vec l) ∧ degR (bipartiteStep w' i i' k l) = elemExch β_vec j₀ l := by
  classical
  have hdegR_l : 1 ≤ degR w' l :=
    hw'l.trans (Finset.single_le_sum (fun a _ ↦ Nat.zero_le (w' a l)) (Finset.mem_univ i'))
  have hl_pos : l = j₀ ∨ 1 ≤ β_vec l := by
    by_cases hlj : l = j₀
    · exact Or.inl hlj
    · right
      have hl_int := congrArg (Nat.cast (R := ℤ)) (congrFun hdegR l)
      rw [elemExch_apply_int β_vec hk_pos l] at hl_int
      split_ifs at hl_int <;> omega
  refine ⟨hl_pos, funext fun b ↦ ?_⟩
  have hsum_int : (degR (bipartiteStep w' i i' k l) b : ℤ) =
      (degR w' b : ℤ) + (if b = k then 1 else 0) - (if b = l then 1 else 0) := by
    rw [degR_def, degR_def, Nat.cast_sum, Nat.cast_sum]
    have hrow : ∑ a : Fin n, (bipartiteStep w' i i' k l a b : ℤ) =
        ∑ a : Fin n, ((w' a b : ℤ) + (if a = i ∧ b = k then 1 else 0) -
          (if a = i' ∧ b = l then 1 else 0)) :=
      Finset.sum_congr rfl fun a _ ↦ bipartiteStep_int w' hne hw'l a b
    have hs1 : ∑ a : Fin n, (if a = i ∧ b = k then (1 : ℤ) else 0) =
        if b = k then 1 else 0 := by by_cases hbk : b = k <;> simp [hbk]
    have hs2 : ∑ a : Fin n, (if a = i' ∧ b = l then (1 : ℤ) else 0) =
        if b = l then 1 else 0 := by by_cases hbl : b = l <;> simp [hbl]
    rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2]
  rw [← Int.ofNat_inj]
  have h1 := elemExch_apply_int β_vec hk_pos b
  have h2 := elemExch_apply_int β_vec hl_pos b
  have hdegR_b : (degR w' b : ℤ) = (elemExch β_vec j₀ k b : ℤ) :=
    congrArg (Nat.cast (R := ℤ)) (congrFun hdegR b)
  omega

private lemma degL_bipartiteStep_of_ne {n m : ℕ} {w' : Fin n → Fin m → ℕ}
    {i i' : Fin n} {k l : Fin m} (hii' : i ≠ i') (hw'l : 1 ≤ w' i' l) :
    degL (bipartiteStep w' i i' k l) = elemExch (degL w') i i' := by
  classical
  funext a
  have hne : (i, k) ≠ (i', l) := fun h ↦ hii' (congrArg Prod.fst h)
  have h1 : 1 ≤ degL w' i' := by
    rw [degL_def]
    exact hw'l.trans (Finset.single_le_sum (fun b _ ↦ Nat.zero_le (w' i' b)) (Finset.mem_univ l))
  have h2 := elemExch_apply_int (degL w') (i := i) (Or.inr h1) a
  rw [← Int.ofNat_inj, degL_def, Nat.cast_sum]
  have hrow : ∑ b : Fin m, (bipartiteStep w' i i' k l a b : ℤ) =
      ∑ b : Fin m, ((w' a b : ℤ) + (if a = i ∧ b = k then 1 else 0) -
        (if a = i' ∧ b = l then 1 else 0)) :=
    Finset.sum_congr rfl fun b _ ↦ bipartiteStep_int w' hne hw'l a b
  have hs1 : ∑ x : Fin m, (if a = i ∧ x = k then (1 : ℤ) else 0) =
      if a = i then 1 else 0 := by by_cases ha : a = i <;> simp [ha]
  have hs2 : ∑ x : Fin m, (if a = i' ∧ x = l then (1 : ℤ) else 0) =
      if a = i' then 1 else 0 := by by_cases ha : a = i' <;> simp [ha]
  have hcw : ∑ b : Fin m, (w' a b : ℤ) = (degL w' a : ℤ) := by rw [degL_def, Nat.cast_sum]
  rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2, hcw]
  omega

private lemma degL_bipartiteStep_of_eq {n m : ℕ} {w' : Fin n → Fin m → ℕ}
    {i : Fin n} {k l : Fin m} (hkl : k ≠ l) (hw'l : 1 ≤ w' i l) :
    degL (bipartiteStep w' i i k l) = degL w' := by
  classical
  funext a
  rw [degL_def, degL_def]
  by_cases hai : a = i
  · subst hai
    have hmem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (Finset.univ.erase k) _ hmem,
      ← Finset.add_sum_erase Finset.univ (w' a) (Finset.mem_univ k),
      ← Finset.add_sum_erase (Finset.univ.erase k) (w' a) hmem]
    have hrest : ∑ b ∈ (Finset.univ.erase k).erase l, bipartiteStep w' a a k l a b =
        ∑ b ∈ (Finset.univ.erase k).erase l, w' a b :=
      Finset.sum_congr rfl fun b hb ↦ by
        simp [bipartiteStep, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1,
          (Finset.mem_erase.mp hb).1]
    have hvk : bipartiteStep w' a a k l a k = w' a k + 1 := by simp [bipartiteStep]
    have hvl : bipartiteStep w' a a k l a l = w' a l - 1 := by simp [bipartiteStep, hkl.symm]
    rw [hrest, hvk, hvl]; omega
  · exact Finset.sum_congr rfl fun b _ ↦ by simp [bipartiteStep, hai]

/-- Bipartite induction `bipartiteInd G J` of an M-convex set `J` along `G` is M-convex whenever
every left vertex has a neighbor (`bipartiteNbhd G Finset.univ = Finset.univ`). -/
theorem isMConvexSet_bipartiteInd {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) : IsMConvexSet (bipartiteInd G J) := by
  classical
  refine isMConvexSet_iff_weakExchange.mpr
    ⟨bipartiteInd_nonempty G hcov hJ, (weakExchangeAxiom_def _).mpr ?_⟩
  rintro β₁ ⟨w₁, hw₁G, hw₁J, rfl⟩ β₂ ⟨w₂, hw₂G, hw₂J, rfl⟩ j₀ hlt₀
  let R := mConvexRank J
  let Wset : Set (Fin n → Fin m → ℕ) := {w | ∀ a b, w a b ≤ R}
  let encode : Wset → (Fin n → Fin m → Fin (R + 1)) :=
    fun w a b ↦ ⟨w.1 a b, Nat.lt_succ_of_le (w.2 a b)⟩
  have hWfin : Wset.Finite := Set.finite_coe_iff.mp <|
    Finite.of_injective encode fun _ _ h ↦
      Subtype.ext <| funext₂ fun a b ↦ congrArg Fin.val (congrFun (congrFun h a) b)
  have mem_Wset : ∀ w : Fin n → Fin m → ℕ, degL w ∈ J → w ∈ Wset := fun w hw a b ↦ by
    have h1 : w a b ≤ degL w a :=
      Finset.single_le_sum (fun c _ ↦ Nat.zero_le (w a c)) (Finset.mem_univ b)
    have h2 : degL w a ≤ vecSize (degL w) := by
      rw [vecSize_def]
      exact Finset.single_le_sum (fun c _ ↦ Nat.zero_le (degL w c)) (Finset.mem_univ a)
    have h3 : vecSize (degL w) = R := hJ.vecSize_eq_mConvexRank hw
    omega
  have hpair_fin := hWfin.prod (Set.finite_univ : (Set.univ : Set (Fin m)).Finite)
  let Sfin : Finset ((Fin n → Fin m → ℕ) × Fin m) :=
    hpair_fin.toFinset.filter fun p ↦
      IsBipartiteWeight G p.1 ∧ degL p.1 ∈ J ∧
        (p.2 = j₀ ∨ 1 ≤ degR w₁ p.2) ∧ degR p.1 = elemExch (degR w₁) j₀ p.2
  have hSne : Sfin.Nonempty := ⟨(w₁, j₀), Finset.mem_filter.mpr
    ⟨hpair_fin.mem_toFinset.mpr ⟨mem_Wset w₁ hw₁J, Set.mem_univ j₀⟩,
      hw₁G, hw₁J, Or.inl rfl, by simp⟩⟩
  let dist : (Fin n → Fin m → ℕ) × Fin m → ℕ :=
    fun p ↦ ∑ q : Fin n × Fin m, ((p.1 q.1 q.2 : ℤ) - (w₂ q.1 q.2 : ℤ)).natAbs
  obtain ⟨⟨w', k⟩, hpS, hpmin⟩ := Sfin.exists_min_image dist hSne
  obtain ⟨_, hw'G, hw'J, hk_pos, hdegR⟩ := Finset.mem_filter.mp hpS
  dsimp only at hw'G hw'J hk_pos hdegR
  have hβk : degR w₂ k < degR w₁ k := by
    by_contra! hle
    have hlt_k : degR w' k < degR w₂ k := by
      rw [congrFun hdegR k]
      by_cases hkj : k = j₀
      · subst hkj; simpa using hlt₀
      · have h1 : 1 ≤ degR w₁ k := hk_pos.resolve_left hkj
        rw [elemExch_apply_right _ (Ne.symm hkj)]; omega
    rw [degR_def, degR_def] at hlt_k
    obtain ⟨i, _, hik⟩ := Finset.exists_lt_of_sum_lt hlt_k
    have hGik : G i k := by_contra fun hnot ↦ by have h0 := hw₂G i k hnot; omega
    have hstep_exists : ∃ i' : Fin n, ∃ l : Fin m, w₂ i' l < w' i' l ∧ (i, k) ≠ (i', l) ∧
        degL (bipartiteStep w' i i' k l) ∈ J := by
      by_cases hL_lt : degL w' i < degL w₂ i
      · obtain ⟨i', hi', hL'J, _⟩ := hJ.exchange hw'J hw₂J hL_lt
        have hii' : i ≠ i' := fun h ↦ by subst h; omega
        rw [degL_def, degL_def] at hi'
        obtain ⟨l, _, hi'l⟩ := Finset.exists_lt_of_sum_lt hi'
        refine ⟨i', l, hi'l, fun h ↦ hii' (congrArg Prod.fst h), ?_⟩
        rw [degL_bipartiteStep_of_ne hii' (by omega)]; exact hL'J
      · have hex_l : ∃ l : Fin m, w₂ i l < w' i l := by
          by_contra! hge
          have hsum_lt : degL w' i < degL w₂ i := by
            rw [degL_def, degL_def]
            exact Finset.sum_lt_sum (fun l _ ↦ hge l) ⟨k, Finset.mem_univ k, hik⟩
          omega
        obtain ⟨l, hi'l⟩ := hex_l
        have hkl : k ≠ l := fun h ↦ by subst h; omega
        refine ⟨i, l, hi'l, fun h ↦ hkl (congrArg Prod.snd h), ?_⟩
        rw [degL_bipartiteStep_of_eq hkl (by omega)]; exact hw'J
    obtain ⟨i', l, hi'l, hne, hw''J⟩ := hstep_exists
    have hw''G := isBipartiteWeight_bipartiteStep hw'G hGik (i' := i') (l := l)
    obtain ⟨hl_pos, hw''R⟩ := degR_bipartiteStep hk_pos hdegR hne (by omega)
    have hdec := l1Dist_bipartiteStep hik hi'l
    have hmin := hpmin (bipartiteStep w' i i' k l, l) <| Finset.mem_filter.mpr
      ⟨hpair_fin.mem_toFinset.mpr ⟨mem_Wset _ hw''J, Set.mem_univ l⟩,
        hw''G, hw''J, hl_pos, hw''R⟩
    simp only [dist] at hmin; omega
  exact ⟨k, hβk, w', hw'G, hw'J, hdegR.symm⟩

/-- Rank formula for bipartite induction:
`rankOfMConvex (bipartiteInd G J) A = rankOfMConvex J (bipartiteNbhd G A)`. -/
theorem rankOfMConvex_bipartiteInd {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) (A : Finset (Fin m)) :
    rankOfMConvex (bipartiteInd G J) A = rankOfMConvex J (bipartiteNbhd G A) := by
  classical
  have hInd := isMConvexSet_bipartiteInd G hcov hJ
  refine le_antisymm ?_ ?_
  · obtain ⟨β, ⟨w, hwG, hwJ, rfl⟩, hβeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hInd A
    rw [← hβeq, vecSum_def]; simp_rw [degR_def]; rw [Finset.sum_comm]
    have hsplit : ∑ i : Fin n, ∑ j ∈ A, w i j = ∑ i ∈ bipartiteNbhd G A, ∑ j ∈ A, w i j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      exact Finset.sum_eq_zero fun j hj ↦
        hwG i j fun hG ↦ hi (mem_bipartiteNbhd_iff.mpr ⟨j, hj, hG⟩)
    rw [hsplit]
    refine le_trans ?_ (vecSum_le_rankOfMConvex hJ hwJ (bipartiteNbhd G A))
    rw [vecSum_def]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ A)
  · obtain ⟨α, hα, hαeq⟩ := exists_mem_vecSum_eq_rankOfMConvex hJ (bipartiteNbhd G A)
    have hex_nbr : ∀ i : Fin n, ∃ j : Fin m, G i j ∧ (i ∈ bipartiteNbhd G A → j ∈ A) :=
      fun i ↦ by
        by_cases hi : i ∈ bipartiteNbhd G A
        · obtain ⟨j, hjA, hG⟩ := mem_bipartiteNbhd_iff.mp hi; exact ⟨j, hG, fun _ ↦ hjA⟩
        · obtain ⟨j, _, hG⟩ := mem_bipartiteNbhd_iff.mp (hcov ▸ Finset.mem_univ i)
          exact ⟨j, hG, fun h ↦ (hi h).elim⟩
    choose nbr hnbrG hnbrA using hex_nbr
    let w : Fin n → Fin m → ℕ := fun i j ↦ if j = nbr i then α i else 0
    have hwG : IsBipartiteWeight G w := fun i j hG ↦
      ite_eq_right_iff.mpr fun h ↦ (hG (h ▸ hnbrG i)).elim
    have hwL : degL w = α := funext fun i ↦ by simp [degL_def, w]
    have hmem : degR w ∈ bipartiteInd G J := ⟨w, hwG, hwL ▸ hα, rfl⟩
    have hsum_eq : vecSum (degR w) A = rankOfMConvex J (bipartiteNbhd G A) := by
      rw [← hαeq, vecSum_def, vecSum_def]; simp_rw [degR_def]; rw [Finset.sum_comm]
      have hterm : ∀ i : Fin n, ∑ j ∈ A, w i j = if i ∈ bipartiteNbhd G A then α i else 0 :=
        fun i ↦ by
          by_cases hi : i ∈ bipartiteNbhd G A
          · simp [w, hnbrA i hi, hi]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne : j ≠ nbr i := fun h ↦ hi (mem_bipartiteNbhd_iff.mpr ⟨j, hj, h ▸ hnbrG i⟩)
            simp [w, hne]
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hsum_eq ▸ vecSum_le_rankOfMConvex hInd hmem A

/-- **Proposition 4.19 (Bipartite Induction)**: `bipartiteInd G J` is M-convex with rank
function `A ↦ rankOfMConvex J (bipartiteNbhd G A)`. -/
theorem bipartite_induction_rank {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) {J : Set (Fin n → ℕ)}
    (hJ : IsMConvexSet J) :
    IsMConvexSet (bipartiteInd G J) ∧
      ∀ A : Finset (Fin m),
        rankOfMConvex (bipartiteInd G J) A = rankOfMConvex J (bipartiteNbhd G A) :=
  ⟨isMConvexSet_bipartiteInd G hcov hJ, rankOfMConvex_bipartiteInd G hcov hJ⟩

/-- Matching-independence predicate in `G` for a matroid `M : Matroid (Fin n)`:
`X : Set (Fin m)` can be matched injectively along `G` into an independent set of `M`. -/
def IsBipartiteMatchable {n m : ℕ} (G : Fin n → Fin m → Prop) (M : Matroid (Fin n))
    (X : Set (Fin m)) : Prop :=
  ∃ f : X → Fin n, Injective f ∧ (∀ x : X, G (f x) x.1) ∧ M.Indep (Set.range f)

lemma isBipartiteMatchable_def {n m : ℕ} (G : Fin n → Fin m → Prop) (M : Matroid (Fin n))
    (X : Set (Fin m)) :
    IsBipartiteMatchable G M X ↔
      ∃ f : X → Fin n, Injective f ∧ (∀ x : X, G (f x) x.1) ∧ M.Indep (Set.range f) := Iff.rfl

private lemma isBipartiteMatchable_iff_exists_retract_one {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) (M : Matroid (Fin n)) (X : Set (Fin m)) :
    IsBipartiteMatchable G M X ↔
      ∃ x ∈ retract (1 : Fin m → ℕ) (bipartiteInd G (matroidToMConvex M)),
        Set.indicator X 1 ≤ x := by
  classical
  have hInd := isMConvexSet_bipartiteInd G hcov (isMConvexSet_matroidToMConvex M)
  have hmid :
      (∃ x ∈ retract (1 : Fin m → ℕ) (bipartiteInd G (matroidToMConvex M)),
        Set.indicator X 1 ≤ x) ↔
      ∃ β ∈ bipartiteInd G (matroidToMConvex M), Set.indicator X 1 ≤ β := by
    constructor
    · rintro ⟨x, hx, hle⟩
      obtain ⟨β, hβ, rfl⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx).prop
      exact ⟨β, hβ, hle.trans (kproj_le_left 1 β)⟩
    · rintro ⟨β, hβ, hle⟩
      have h1 : Set.indicator X (1 : Fin m → ℕ) ≤ 1 := fun j ↦ by
        by_cases hj : j ∈ X <;> simp [Set.indicator, hj]
      have hproj : Set.indicator X (1 : Fin m → ℕ) ≤ kproj 1 β := by
        simpa [kproj_eq_self_of_le h1] using kproj_mono (1 : Fin m → ℕ) hle
      obtain ⟨x, hx, hkx⟩ := exists_retract_ge_kproj hInd 1 hβ
      exact ⟨x, hx, hproj.trans hkx⟩
  rw [hmid]
  constructor
  · rintro ⟨f, hfinj, hfG, hfInd⟩
    obtain ⟨B, hB, hrange⟩ := hfInd.exists_isBase_superset
    have h_tgt : ∀ i : Fin n, ∃ j : Fin m, G i j ∧ ∀ x : X, f x = i → x.1 = j := fun i ↦ by
      by_cases hi : i ∈ Set.range f
      · obtain ⟨x₀, hx₀⟩ := hi
        exact ⟨x₀.1, hx₀ ▸ hfG x₀, fun x hx ↦ congrArg Subtype.val (hfinj (hx.trans hx₀.symm))⟩
      · obtain ⟨j, _, hG⟩ := mem_bipartiteNbhd_iff.mp (hcov ▸ Finset.mem_univ i)
        exact ⟨j, hG, fun x hx ↦ (hi ⟨x, hx⟩).elim⟩
    choose tgt htgtG htgt_eq using h_tgt
    let w : Fin n → Fin m → ℕ := fun i j ↦ if i ∈ B ∧ j = tgt i then 1 else 0
    have hwG : IsBipartiteWeight G w := fun i j hG ↦ by
      dsimp only [w]; split_ifs with h
      · exact (hG (h.2 ▸ htgtG i)).elim
      · rfl
    have hwL : degL w = Set.indicator B 1 := funext fun i ↦ by
      rw [degL_def]; by_cases hi : i ∈ B <;> simp [w, Set.indicator, hi]
    refine ⟨degR w, ⟨w, hwG, hwL ▸ mem_matroidToMConvex_iff.mpr ⟨B, hB, rfl⟩, rfl⟩, fun j ↦ ?_⟩
    by_cases hj : j ∈ X
    · rw [Set.indicator_of_mem hj, Pi.one_apply, degR_def]
      let x : X := ⟨j, hj⟩
      have hw1 : w (f x) j = 1 := by simp [w, x, hrange ⟨x, rfl⟩, (htgt_eq (f x) x rfl).symm]
      exact hw1 ▸ Finset.single_le_sum (fun i _ ↦ Nat.zero_le (w i j)) (Finset.mem_univ (f x))
    · rw [Set.indicator_of_notMem hj]; exact Nat.zero_le _
  · rintro ⟨_, ⟨w, hwG, hwM, rfl⟩, hle⟩
    obtain ⟨B, hB, hwL⟩ := mem_matroidToMConvex_iff.mp hwM
    have hex : ∀ x : X, ∃ i : Fin n, 1 ≤ w i x.1 := fun x ↦ by
      have hx1 : 1 ≤ degR w x.1 := by simpa [Set.indicator_of_mem x.2] using hle x.1
      by_contra! hzero
      have hsum0 : degR w x.1 = 0 := by
        rw [degR_def]; exact Finset.sum_eq_zero fun i _ ↦ by have := hzero i; omega
      omega
    choose f hf using hex
    refine ⟨f, fun x₁ x₂ hfeq ↦ ?_, fun x ↦ ?_, hB.indep.subset ?_⟩
    · by_contra hne
      have hpair : w (f x₁) x₁.1 + w (f x₁) x₂.1 ≤ degL w (f x₁) := by
        rw [← Finset.sum_pair fun h ↦ hne (Subtype.ext h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hL1 : degL w (f x₁) ≤ 1 := by
        rw [hwL]; by_cases hmem : f x₁ ∈ B <;> simp [Set.indicator, hmem]
      have hf1 := hf x₁; have hf2 := hfeq ▸ hf x₂; omega
    · by_contra hG; have h0 := hwG (f x) x.1 hG; have h1 := hf x; omega
    · rintro i ⟨x, rfl⟩
      have hpos : 1 ≤ degL w (f x) := (hf x).trans <|
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (w (f x) j)) (Finset.mem_univ x.1)
      rw [hwL] at hpos; by_contra hiB; simp [Set.indicator, hiB] at hpos

private lemma exists_matroid_induced_of_cov {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) (M : Matroid (Fin n)) :
    ∃! N : Matroid (Fin m),
      N.E = Set.univ ∧
        matroidToMConvex N = retract 1 (bipartiteInd G (matroidToMConvex M)) ∧
        ∀ X : Set (Fin m), N.Indep X ↔ IsBipartiteMatchable G M X := by
  have hK : IsMConvexSet (retract (1 : Fin m → ℕ) (bipartiteInd G (matroidToMConvex M))) :=
    isMConvexSet_retract (isMConvexSet_bipartiteInd G hcov (isMConvexSet_matroidToMConvex M)) 1
  obtain ⟨N, ⟨hNE, hNK⟩, _⟩ :=
    exists_matroid_of_le_one hK ((isCaged_def 1 _).mp (isCaged_retract 1 _))
  have hN_ind : ∀ X : Set (Fin m), N.Indep X ↔ IsBipartiteMatchable G M X := fun X ↦ by
    rw [isBipartiteMatchable_iff_exists_retract_one G hcov M X, ← hNK]
    constructor
    · intro hX
      obtain ⟨B, hB, hXB⟩ := hX.exists_isBase_superset
      exact ⟨Set.indicator B 1, mem_matroidToMConvex_iff.mpr ⟨B, hB, rfl⟩,
        indicator_le_indicator_iff.mpr hXB⟩
    · rintro ⟨_, hx, hXB⟩
      obtain ⟨B, hB, rfl⟩ := mem_matroidToMConvex_iff.mp hx
      exact hB.indep.subset (indicator_le_indicator_iff.mp hXB)
  exact ⟨N, ⟨hNE, hNK, hN_ind⟩, fun N' ⟨hN'E, _, hN'_ind⟩ ↦
    Matroid.ext_indep (hN'E.trans hNE.symm) fun X _ ↦ (hN'_ind X).trans (hN_ind X).symm⟩

/-- The matroid $\mathrm{Ind}_G(M)$ on `Fin m` induced from `M : Matroid (Fin n)` along a
bipartite graph `G : Fin n → Fin m → Prop`: a subset `X ⊆ [m]` is independent iff it can be
matched in `G` to an independent set of `M`. -/
noncomputable def inducedMatroid {n m : ℕ} (G : Fin n → Fin m → Prop) (M : Matroid (Fin n)) :
    Matroid (Fin m) :=
  let G' : Fin n → Fin (m + 1) → Prop := fun i j ↦ if h : j.val < m then G i ⟨j.val, h⟩ else True
  have hcov' : bipartiteNbhd G' Finset.univ = Finset.univ := by
    ext i; simp only [mem_bipartiteNbhd_iff, Finset.mem_univ, true_and, iff_true]
    exact ⟨Fin.last m, by simp [G']⟩
  let N' := Classical.choose (exists_matroid_induced_of_cov G' hcov' M).exists
  have hN'_spec := Classical.choose_spec (exists_matroid_induced_of_cov G' hcov' M).exists
  have hiff : ∀ X : Set (Fin m), IsBipartiteMatchable G M X ↔
      IsBipartiteMatchable G' M (Fin.castSucc '' X) := fun X ↦ by
    have hG_cast : ∀ i : Fin n, ∀ j : Fin m, G' i (Fin.castSucc j) ↔ G i j := fun i j ↦ by
      simp [G', Fin.val_castSucc]
    constructor
    · rintro ⟨f, hfinj, hfG, hfInd⟩
      let e : Fin.castSucc '' X → X := fun y ↦
        ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      have he_eq : ∀ y : Fin.castSucc '' X, Fin.castSucc (e y).1 = y.1 := fun y ↦
        (Classical.choose_spec y.2).2
      have he_inj : Injective e := fun y₁ y₂ h ↦ Subtype.ext <| by
        rw [← he_eq y₁, ← he_eq y₂, congrArg Subtype.val h]
      refine ⟨f ∘ e, hfinj.comp he_inj, fun y ↦ ?_, hfInd.subset fun i ⟨y, hy⟩ ↦ ⟨e y, hy⟩⟩
      have hG := hfG (e y)
      rwa [← hG_cast (f (e y)) (e y).1, he_eq y] at hG
    · rintro ⟨f', hf'inj, hf'G, hf'Ind⟩
      let g : X → Fin.castSucc '' X := fun x ↦ ⟨Fin.castSucc x.1, x.1, x.2, rfl⟩
      have hg_inj : Injective g := fun _ _ h ↦
        Subtype.ext <| Fin.castSucc_injective _ (congrArg Subtype.val h)
      exact ⟨f' ∘ g, hf'inj.comp hg_inj, fun x ↦ (hG_cast (f' (g x)) x.1).mp (hf'G (g x)),
        hf'Ind.subset fun i ⟨x, hx⟩ ↦ ⟨g x, hx⟩⟩
  (IndepMatroid.ofFinite Set.finite_univ (IsBipartiteMatchable G M)
    ⟨fun x ↦ x.2.elim, fun x ↦ x.2.elim, fun x ↦ x.2.elim, by convert M.empty_indep; ext z; simp⟩
    (fun {I J} hJ hIJ ↦ by
      rw [hiff] at hJ ⊢
      exact (hN'_spec.2.2 _).mp (((hN'_spec.2.2 _).mpr hJ).subset (Set.image_mono hIJ)))
    (fun {I J} hI hJ hlt ↦ by
      rw [hiff] at hI hJ
      have hlt_enc : (Fin.castSucc '' I).encard < (Fin.castSucc '' J).encard := by
        rw [← (Set.toFinite (Fin.castSucc '' I)).cast_ncard_eq,
          ← (Set.toFinite (Fin.castSucc '' J)).cast_ncard_eq,
          (Fin.castSucc_injective _).injOn.ncard_image,
          (Fin.castSucc_injective _).injOn.ncard_image]
        exact Nat.cast_lt.mpr hlt
      obtain ⟨e', ⟨⟨e, heJ, rfl⟩, he'I⟩, hins⟩ :=
        ((hN'_spec.2.2 _).mpr hI).augment ((hN'_spec.2.2 _).mpr hJ) hlt_enc
      refine ⟨e, heJ, fun h ↦ he'I ⟨e, h, rfl⟩, (hiff _).mpr ((hN'_spec.2.2 _).mp ?_)⟩
      rwa [Set.image_insert_eq])
    (fun _ _ ↦ Set.subset_univ _)).matroid

@[simp] lemma inducedMatroid_ground {n m : ℕ} (G : Fin n → Fin m → Prop) (M : Matroid (Fin n)) :
    (inducedMatroid G M).E = Set.univ := by rfl

@[simp] lemma inducedMatroid_indep_iff {n m : ℕ} (G : Fin n → Fin m → Prop) (M : Matroid (Fin n))
    {X : Set (Fin m)} :
    (inducedMatroid G M).Indep X ↔ IsBipartiteMatchable G M X := Iff.rfl

/-- **Corollary 4.20 (Matroid Bipartite Induction)**: for any matroid `M : Matroid (Fin n)` and
bipartite graph `G : Fin n → Fin m → Prop` with `bipartiteNbhd G Finset.univ = Finset.univ`,
`matroidToMConvex (inducedMatroid G M) = retract 1 (bipartiteInd G (matroidToMConvex M))`. -/
theorem matroid_bipartite_induction {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) (M : Matroid (Fin n)) :
    matroidToMConvex (inducedMatroid G M) = retract 1 (bipartiteInd G (matroidToMConvex M)) := by
  obtain ⟨N, ⟨hNE, hNK, hN_ind⟩, _⟩ := exists_matroid_induced_of_cov G hcov M
  have hMeq : inducedMatroid G M = N :=
    Matroid.ext_indep hNE.symm fun X _ ↦ (inducedMatroid_indep_iff G M).trans (hN_ind X).symm
  rw [hMeq, hNK]

/-- Subset rank formula for the induced matroid `inducedMatroid G M`:
$\mathrm{rk}_{\mathrm{Ind}_G(M)}(A) =
\min_{B \subseteq A} (M.\mathrm{rk}(N_G(B)) + |A \setminus B|)$. -/
theorem inducedMatroid_rk_eq {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) (M : Matroid (Fin n))
    (A : Finset (Fin m)) :
    (inducedMatroid G M).rk (A : Set (Fin m)) =
      A.powerset.inf' (Finset.powerset_nonempty A) fun B ↦
        M.rk ((bipartiteNbhd G B : Finset (Fin n)) : Set (Fin n)) + (A \ B).card := by
  rw [← rankOfMConvex_matroidToMConvex (inducedMatroid G M) A,
    matroid_bipartite_induction G hcov M,
    rankOfMConvex_retract 1 (isMConvexSet_bipartiteInd G hcov (isMConvexSet_matroidToMConvex M)),
    rankRetract_def]
  refine Finset.inf'_congr (Finset.powerset_nonempty A) rfl fun B _ ↦ ?_
  rw [rankOfMConvex_bipartiteInd G hcov (isMConvexSet_matroidToMConvex M) B,
    rankOfMConvex_matroidToMConvex M (bipartiteNbhd G B), vecSum_one]

/-- The $\kappa$-caged induction $\mathrm{Ind}_G^\kappa(J) = \mathrm{Ret}_\kappa(\mathrm{Ind}_G(J))$
of `J` along a bipartite graph `G`. -/
def cagedBipartiteInd {n m : ℕ} (G : Fin n → Fin m → Prop) (κ : Fin m → ℕ)
    (J : Set (Fin n → ℕ)) : Set (Fin m → ℕ) :=
  retract κ (bipartiteInd G J)

lemma cagedBipartiteInd_def {n m : ℕ} (G : Fin n → Fin m → Prop) (κ : Fin m → ℕ)
    (J : Set (Fin n → ℕ)) :
    cagedBipartiteInd G κ J = retract κ (bipartiteInd G J) := by rfl

/-- Characterization of `cagedBipartiteInd G κ J` as the coordinatewise maximal elements among
`kproj κ (degR w)` for `G`-supported weights `w` with `degL w ∈ J`. -/
theorem mem_cagedBipartiteInd_iff {n m : ℕ} (G : Fin n → Fin m → Prop) (κ : Fin m → ℕ)
    (J : Set (Fin n → ℕ)) (x : Fin m → ℕ) :
    x ∈ cagedBipartiteInd G κ J ↔
      Maximal (· ∈ {y | ∃ w : Fin n → Fin m → ℕ, IsBipartiteWeight G w ∧
        degL w ∈ J ∧ y = kproj κ (degR w)}) x := by
  rw [cagedBipartiteInd_def, mem_retract_iff]
  have hset : kprojSet κ (bipartiteInd G J) =
      {y | ∃ w : Fin n → Fin m → ℕ, IsBipartiteWeight G w ∧ degL w ∈ J ∧
        y = kproj κ (degR w)} := by
    ext y
    simp only [mem_kprojSet_iff, mem_bipartiteInd_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, hwG, hwJ, rfl⟩, rfl⟩
      exact ⟨w, hwG, hwJ, rfl⟩
    · rintro ⟨w, hwG, hwJ, rfl⟩
      exact ⟨degR w, ⟨w, hwG, hwJ, rfl⟩, rfl⟩
  rw [hset]

/-- Every $\kappa$-caged bipartite induction of an M-convex set is M-convex (under full left
coverage). -/
theorem isMConvexSet_cagedBipartiteInd {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) (κ : Fin m → ℕ)
    {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) :
    IsMConvexSet (cagedBipartiteInd G κ J) :=
  isMConvexSet_retract (isMConvexSet_bipartiteInd G hcov hJ) κ

/-- Every $\kappa$-caged bipartite induction is $\kappa$-caged. -/
theorem isCaged_cagedBipartiteInd {n m : ℕ} (G : Fin n → Fin m → Prop) (κ : Fin m → ℕ)
    (J : Set (Fin n → ℕ)) :
    IsCaged κ (cagedBipartiteInd G κ J) :=
  isCaged_retract κ (bipartiteInd G J)

/-- Rank function of `cagedBipartiteInd G κ J`:
$\mathrm{rankOfMConvex}\,(\mathrm{cagedBipartiteInd}\,G\,\kappa\,J)\,A =
\mathrm{rankRetract}\,\kappa\,(\lambda B \mapsto \mathrm{rankOfMConvex}\,J\,(N_G(B)))\,A$. -/
theorem rankOfMConvex_cagedBipartiteInd {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) (κ : Fin m → ℕ)
    {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (A : Finset (Fin m)) :
    rankOfMConvex (cagedBipartiteInd G κ J) A =
      rankRetract κ (fun B ↦ rankOfMConvex J (bipartiteNbhd G B)) A := by
  rw [cagedBipartiteInd_def, rankOfMConvex_retract κ (isMConvexSet_bipartiteInd G hcov hJ)]
  congr 1; funext B; exact rankOfMConvex_bipartiteInd G hcov hJ B

/-- Explicit `Finset.inf'` rank formula for `cagedBipartiteInd G κ J`:
$\min_{B \subseteq A} (f_J(N_G(B)) + \kappa(A \setminus B))$. -/
theorem rankOfMConvex_cagedBipartiteInd_eq {n m : ℕ} (G : Fin n → Fin m → Prop)
    (hcov : bipartiteNbhd G Finset.univ = Finset.univ) (κ : Fin m → ℕ)
    {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (A : Finset (Fin m)) :
    rankOfMConvex (cagedBipartiteInd G κ J) A =
      A.powerset.inf' (Finset.powerset_nonempty A) fun B ↦
        rankOfMConvex J (bipartiteNbhd G B) + vecSum κ (A \ B) := by
  rw [rankOfMConvex_cagedBipartiteInd G hcov κ hJ A, rankRetract_def]

/-- Direct sum $J_1 \oplus J_2 = \{(\alpha_1, \alpha_2) \mid \alpha_1 \in J_1,\, \alpha_2 \in J_2\}$
on `Fin (n + n)`, representing two disjoint copies of `Fin n`. -/
def directSumMConvex {n : ℕ} (J₁ J₂ : Set (Fin n → ℕ)) : Set (Fin (n + n) → ℕ) :=
  {γ | ∃ α₁ ∈ J₁, ∃ α₂ ∈ J₂, γ = Fin.addCases α₁ α₂}

lemma directSumMConvex_def {n : ℕ} (J₁ J₂ : Set (Fin n → ℕ)) :
    directSumMConvex J₁ J₂ = {γ | ∃ α₁ ∈ J₁, ∃ α₂ ∈ J₂, γ = Fin.addCases α₁ α₂} := by rfl

@[simp] lemma mem_directSumMConvex_iff {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    {γ : Fin (n + n) → ℕ} :
    γ ∈ directSumMConvex J₁ J₂ ↔ ∃ α₁ ∈ J₁, ∃ α₂ ∈ J₂, γ = Fin.addCases α₁ α₂ := Iff.rfl

private lemma castAdd_ne_natAdd {n : ℕ} (a b : Fin n) :
    Fin.castAdd n a ≠ Fin.natAdd n b := by
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma elemExch_addCases_left {n : ℕ} (α₁ α₂ : Fin n → ℕ) (i j : Fin n) :
    elemExch (Fin.addCases α₁ α₂) (Fin.castAdd n i) (Fin.castAdd n j) =
      Fin.addCases (elemExch α₁ i j) α₂ := by
  refine funext (Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_))
  · rw [Fin.addCases_left, elemExch_apply, elemExch_apply, Fin.addCases_left]
    simp only [Fin.castAdd_inj]
  · rw [Fin.addCases_right, elemExch_apply, Fin.addCases_right]
    simp only [(castAdd_ne_natAdd i a).symm, (castAdd_ne_natAdd j a).symm, ↓reduceIte,
      add_zero, tsub_zero]

private lemma elemExch_addCases_right {n : ℕ} (α₁ α₂ : Fin n → ℕ) (i j : Fin n) :
    elemExch (Fin.addCases α₁ α₂) (Fin.natAdd n i) (Fin.natAdd n j) =
      Fin.addCases α₁ (elemExch α₂ i j) := by
  refine funext (Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_))
  · rw [Fin.addCases_left, elemExch_apply, Fin.addCases_left]
    simp only [castAdd_ne_natAdd a i, castAdd_ne_natAdd a j, ↓reduceIte, add_zero, tsub_zero]
  · rw [Fin.addCases_right, elemExch_apply, elemExch_apply, Fin.addCases_right]
    simp only [Fin.natAdd_inj]

/-- The direct sum `directSumMConvex J₁ J₂` of two M-convex sets is M-convex. -/
theorem isMConvexSet_directSumMConvex {n : ℕ} {J₁ J₂ : Set (Fin n → ℕ)}
    (hJ₁ : IsMConvexSet J₁) (hJ₂ : IsMConvexSet J₂) :
    IsMConvexSet (directSumMConvex J₁ J₂) := by
  rw [isMConvexSet_def]
  obtain ⟨α₀, hα₀⟩ := hJ₁.nonempty
  obtain ⟨β₀, hβ₀⟩ := hJ₂.nonempty
  refine ⟨⟨Fin.addCases α₀ β₀, α₀, hα₀, β₀, hβ₀, rfl⟩, ?_⟩
  rintro _ ⟨α₁, hα₁, α₂, hα₂, rfl⟩ _ ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩ k hk
  refine Fin.addCases (fun i hi ↦ ?_) (fun i hi ↦ ?_) k hk
  · dsimp only at hi; rw [Fin.addCases_left, Fin.addCases_left] at hi
    obtain ⟨j, hjlt, hα₁'J, hβ₁'J⟩ := hJ₁.exchange hα₁ hβ₁ hi
    exact ⟨Fin.castAdd n j, by dsimp only; rwa [Fin.addCases_left, Fin.addCases_left],
      ⟨elemExch α₁ i j, hα₁'J, α₂, hα₂, elemExch_addCases_left α₁ α₂ i j⟩,
      ⟨elemExch β₁ j i, hβ₁'J, β₂, hβ₂, elemExch_addCases_left β₁ β₂ j i⟩⟩
  · dsimp only at hi; rw [Fin.addCases_right, Fin.addCases_right] at hi
    obtain ⟨j, hjlt, hα₂'J, hβ₂'J⟩ := hJ₂.exchange hα₂ hβ₂ hi
    exact ⟨Fin.natAdd n j, by dsimp only; rwa [Fin.addCases_right, Fin.addCases_right],
      ⟨α₁, hα₁, elemExch α₂ i j, hα₂'J, elemExch_addCases_right α₁ α₂ i j⟩,
      ⟨β₁, hβ₁, elemExch β₂ j i, hβ₂'J, elemExch_addCases_right β₁ β₂ j i⟩⟩

/-- Bipartite graph `Fin (n + n) → Fin n → Prop` joining each coordinate `i` in either copy of
`Fin n` exclusively to `i : Fin n`. -/
def directSumGraph (n : ℕ) : Fin (n + n) → Fin n → Prop :=
  Fin.addCases (fun i j ↦ i = j) (fun i j ↦ i = j)

lemma directSumGraph_castAdd {n : ℕ} (i j : Fin n) :
    directSumGraph n (Fin.castAdd n i) j ↔ i = j := by rw [directSumGraph, Fin.addCases_left]

lemma directSumGraph_natAdd {n : ℕ} (i j : Fin n) :
    directSumGraph n (Fin.natAdd n i) j ↔ i = j := by rw [directSumGraph, Fin.addCases_right]

lemma bipartiteNbhd_directSumGraph_univ (n : ℕ) :
    bipartiteNbhd (directSumGraph n) Finset.univ = Finset.univ := by
  ext k; simp only [mem_bipartiteNbhd_iff, Finset.mem_univ, true_and, iff_true]
  exact Fin.addCases (fun i ↦ ⟨i, (directSumGraph_castAdd i i).mpr rfl⟩)
    (fun i ↦ ⟨i, (directSumGraph_natAdd i i).mpr rfl⟩) k

/-- Bipartite induction of `directSumMConvex J₁ J₂` along `directSumGraph n` coincides with the
Minkowski sum `minkowskiSum J₁ J₂`. -/
theorem bipartiteInd_directSum {n : ℕ} (J₁ J₂ : Set (Fin n → ℕ)) :
    bipartiteInd (directSumGraph n) (directSumMConvex J₁ J₂) = minkowskiSum J₁ J₂ := by
  ext β
  simp only [mem_bipartiteInd_iff, mem_directSumMConvex_iff, mem_minkowskiSum_iff]
  constructor
  · rintro ⟨w, hwG, ⟨α₁, hα₁, α₂, hα₂, hdegL⟩, rfl⟩
    refine ⟨α₁, hα₁, α₂, hα₂, funext fun j ↦ ?_⟩
    have hL₁ : w (Fin.castAdd n j) j = α₁ j := by
      have h := congrFun hdegL (Fin.castAdd n j)
      rw [degL_def, Fin.addCases_left] at h
      have hsum : ∑ c : Fin n, w (Fin.castAdd n j) c = w (Fin.castAdd n j) j :=
        Finset.sum_eq_single j
          (fun c _ hc ↦ hwG _ c fun hG ↦ hc ((directSumGraph_castAdd j c).mp hG).symm)
          (fun hc ↦ (hc (Finset.mem_univ j)).elim)
      omega
    have hL₂ : w (Fin.natAdd n j) j = α₂ j := by
      have h := congrFun hdegL (Fin.natAdd n j)
      rw [degL_def, Fin.addCases_right] at h
      have hsum : ∑ c : Fin n, w (Fin.natAdd n j) c = w (Fin.natAdd n j) j :=
        Finset.sum_eq_single j
          (fun c _ hc ↦ hwG _ c fun hG ↦ hc ((directSumGraph_natAdd j c).mp hG).symm)
          (fun hc ↦ (hc (Finset.mem_univ j)).elim)
      omega
    rw [degR_def, Fin.sum_univ_add, Pi.add_apply]
    have hs1 : ∑ i : Fin n, w (Fin.castAdd n i) j = w (Fin.castAdd n j) j :=
      Finset.sum_eq_single j
        (fun i _ hi ↦ hwG _ j fun hG ↦ hi ((directSumGraph_castAdd i j).mp hG))
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)
    have hs2 : ∑ i : Fin n, w (Fin.natAdd n i) j = w (Fin.natAdd n j) j :=
      Finset.sum_eq_single j
        (fun i _ hi ↦ hwG _ j fun hG ↦ hi ((directSumGraph_natAdd i j).mp hG))
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)
    rw [hs1, hs2, hL₁, hL₂]
  · rintro ⟨α₁, hα₁, α₂, hα₂, rfl⟩
    let w : Fin (n + n) → Fin n → ℕ :=
      Fin.addCases (fun i j ↦ if i = j then α₁ i else 0)
        (fun i j ↦ if i = j then α₂ i else 0)
    refine ⟨w, fun k j hG ↦ ?_, ⟨α₁, hα₁, α₂, hα₂, ?_⟩, ?_⟩
    · refine Fin.addCases (fun i hG' ↦ ?_) (fun i hG' ↦ ?_) k hG
      · rw [directSumGraph_castAdd] at hG'
        dsimp only [w]; rw [Fin.addCases_left, ite_eq_right_iff]; exact fun h ↦ (hG' h).elim
      · rw [directSumGraph_natAdd] at hG'
        dsimp only [w]; rw [Fin.addCases_right, ite_eq_right_iff]; exact fun h ↦ (hG' h).elim
    · refine funext (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_))
      · rw [degL_def, Fin.addCases_left]; dsimp only [w]; rw [Fin.addCases_left]; simp
      · rw [degL_def, Fin.addCases_right]; dsimp only [w]; rw [Fin.addCases_right]; simp
    · refine funext fun j ↦ ?_
      rw [degR_def, Fin.sum_univ_add, Pi.add_apply]
      have hs1 : ∑ i : Fin n, w (Fin.castAdd n i) j = α₁ j := by
        dsimp only [w]; simp_rw [Fin.addCases_left]; simp
      have hs2 : ∑ i : Fin n, w (Fin.natAdd n i) j = α₂ j := by
        dsimp only [w]; simp_rw [Fin.addCases_right]; simp
      rw [hs1, hs2]

/-- $\kappa$-caged bipartite induction of `directSumMConvex J₁ J₂` along `directSumGraph n`
coincides with the $\kappa$-polymatroid union `polymatroidUnion κ J₁ J₂`. -/
theorem cagedBipartiteInd_directSum {n : ℕ} (κ : Fin n → ℕ) (J₁ J₂ : Set (Fin n → ℕ)) :
    cagedBipartiteInd (directSumGraph n) κ (directSumMConvex J₁ J₂) =
      polymatroidUnion κ J₁ J₂ := by
  rw [cagedBipartiteInd_def, bipartiteInd_directSum, polymatroidUnion_def]

end BipartiteInduction

end

end Papers.arxiv_2608_17130

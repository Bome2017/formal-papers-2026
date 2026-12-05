module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes Harutyunyan,
   "Sparse Relaxed Broadcast Graphs", arXiv:2607.07260, https://arxiv.org/abs/2607.07260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_07260.BinomialTree
public import Papers.arxiv_2607_07260.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bound on 1-Relaxed Minimum Broadcast Graphs (Section 3)

Formalizes Section 3 (`sec:lwb`, `main.tex:494-609`) of Fraigniaud and Harutyunyan,
*Sparse Relaxed Broadcast Graphs* (`arXiv:2607.07260`):

- **Lemma 3.1** (`lem-number-leaves-subtree-BT`, `main.tex:508-511`): every `2^{k-1}`-node
  rooted subtree `T` of the `k`-dimensional Binomial tree `B_k` has at least `n / 4 = 2^{k-3}`
  leaves (proved via the sharp inductive invariant `2 |U| ≤ 4 |L(U)| + 2^{k-1}`, holding for
  rooted 0-child leaves for all `k ≥ 1` and for degree-1 leaves for all `k ≥ 2`).
- **Theorem 1.4** (`thm:lower-bound`, `main.tex:290-293`): for every `k ≥ 1` and `n = 2^k`,
  every `n`-node graph with broadcast time at most `k + 1` has at least `(9 / 8) n - O(1)` edges
  (explicitly `(9 / 8) n - 1` for all `k ≥ 5` and `(9 / 8) n - 3` for all `k ≥ 1`), yielding
  `h(2^k, 1) ≥ 2^k / 8 - O(1)`.

## Main definitions

- `rootedLeaves`: the finset of 0-child vertices in a finite rooted subtree of `B_k`.

## Main results

- `four_mul_card_rootedLeaves_add_pow_ge`
- `lemma_subtree_binomialTree_rootedLeaves`, `lemma_subtree_binomialTree_degOne_leaves`
- `lower_bound_one_relaxed_edges_explicit`, `lower_bound_one_relaxed_edges`
- `lower_bound_one_relaxed_overhead`
-/

public section

namespace Papers.arxiv_2607_07260

/-! ### Lemma 3.1: Minimum Number of Leaves in a `2^{k-1}`-Node Subtree of `B_k` -/

/-- The rooted leaves (vertices having no children in `U`) of a finite subset `U` of `B_k`. -/
def rootedLeaves {k : ℕ} (U : Finset (Finset (Fin k))) : Finset (Finset (Fin k)) :=
  U.filter (fun S ↦ ∀ T ∈ U, ¬ IsBinomialParent S T)

/-- Membership characterization for `rootedLeaves`. -/
theorem mem_rootedLeaves_iff {k : ℕ} {U : Finset (Finset (Fin k))} {S : Finset (Fin k)} :
    S ∈ rootedLeaves U ↔ S ∈ U ∧ ∀ T ∈ U, ¬ IsBinomialParent S T := by
  unfold rootedLeaves
  rw [Finset.mem_filter]

/-- Every nonempty finite subset of `B_k` has at least one rooted leaf (any max-card element). -/
theorem one_le_card_rootedLeaves {k : ℕ} {U : Finset (Finset (Fin k))} (hU : U.Nonempty) :
    1 ≤ (rootedLeaves U).card := by
  obtain ⟨S, hSU, hmax⟩ := U.exists_max_image Finset.card hU
  have hS_leaf : S ∈ rootedLeaves U := by
    rw [mem_rootedLeaves_iff]
    refine ⟨hSU, fun T hTU hp ↦ ?_⟩
    have hcard := hp.card_eq
    have hle := hmax T hTU
    omega
  exact Finset.one_le_card.mpr ⟨S, hS_leaf⟩

section BinomialSplit

private def embed0 {k : ℕ} (S : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  S.map Fin.castSuccEmb

private def embed1 {k : ℕ} (S : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  insert (Fin.last k) (S.map Fin.castSuccEmb)

private def projSplit {k : ℕ} (T : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ i.castSucc ∈ T)

private theorem last_notMem_embed0 {k : ℕ} (S : Finset (Fin k)) :
    Fin.last k ∉ embed0 S := by
  simp only [embed0, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro i _
  exact Fin.castSucc_ne_last i

private theorem last_mem_embed1 {k : ℕ} (S : Finset (Fin k)) :
    Fin.last k ∈ embed1 S :=
  Finset.mem_insert_self _ _

private theorem embed0_injective (k : ℕ) : Function.Injective (@embed0 k) :=
  fun _ _ h ↦ Finset.map_injective Fin.castSuccEmb h

private theorem embed1_injective (k : ℕ) : Function.Injective (@embed1 k) := by
  intro S₁ S₂ heq
  have h1 := congrArg (fun s ↦ s.erase (Fin.last k)) heq
  change (insert (Fin.last k) (embed0 S₁)).erase (Fin.last k) =
      (insert (Fin.last k) (embed0 S₂)).erase (Fin.last k) at h1
  rw [Finset.erase_insert (last_notMem_embed0 S₁),
    Finset.erase_insert (last_notMem_embed0 S₂)] at h1
  exact Finset.map_injective Fin.castSuccEmb h1

private theorem embed0_projSplit {k : ℕ} {T : Finset (Fin (k + 1))} (h : Fin.last k ∉ T) :
    embed0 (projSplit T) = T := by
  ext x
  cases x using Fin.lastCases with
  | last => simp [last_notMem_embed0, h]
  | cast i =>
    simp only [embed0, projSplit, Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hij⟩
      have := Fin.castSucc_injective k hij
      subst this
      exact hj
    · intro hi
      exact ⟨i, hi, rfl⟩

private theorem embed1_projSplit {k : ℕ} {T : Finset (Fin (k + 1))} (h : Fin.last k ∈ T) :
    embed1 (projSplit T) = T := by
  ext x
  cases x using Fin.lastCases with
  | last => simp [last_mem_embed1, h]
  | cast i =>
    simp only [embed1, projSplit, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_ne_last, false_or]
    constructor
    · rintro ⟨j, hj, hij⟩
      have := Fin.castSucc_injective k hij
      subst this
      exact hj
    · intro hi
      exact ⟨i, hi, rfl⟩

private theorem embed0_erase_min' {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) :
    let h0 : (embed0 S).Nonempty := Finset.Nonempty.map (f := Fin.castSuccEmb) hS
    (embed0 S).erase ((embed0 S).min' h0) = embed0 (S.erase (S.min' hS)) := by
  intro h0
  have hmin : (embed0 S).min' h0 = (S.min' hS).castSucc := by
    refine le_antisymm
      (Finset.min'_le _ _ (Finset.mem_map.mpr ⟨S.min' hS, Finset.min'_mem S hS, rfl⟩)) ?_
    rw [Finset.le_min'_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le S i hi)
  rw [hmin]
  ext x
  cases x using Fin.lastCases with
  | last => simp [last_notMem_embed0]
  | cast i =>
    simp only [embed0, Finset.mem_erase, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨hne, j, hj, hij⟩
      have := Fin.castSucc_injective k hij
      subst this
      exact ⟨j, ⟨fun h ↦ hne (congrArg Fin.castSucc h), hj⟩, rfl⟩
    · rintro ⟨j, ⟨hne, hj⟩, hij⟩
      have := Fin.castSucc_injective k hij
      subst this
      exact ⟨fun h ↦ hne (Fin.castSucc_injective k h), j, hj, rfl⟩

private theorem embed1_erase_min' {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) :
    let h1 : (embed1 S).Nonempty := ⟨Fin.last k, last_mem_embed1 S⟩
    (embed1 S).erase ((embed1 S).min' h1) = embed1 (S.erase (S.min' hS)) := by
  intro h1
  have hmin : (embed1 S).min' h1 = (S.min' hS).castSucc := by
    have hmem : (S.min' hS).castSucc ∈ embed1 S :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨S.min' hS, Finset.min'_mem S hS, rfl⟩)
    refine le_antisymm (Finset.min'_le _ _ hmem) ?_
    rw [Finset.le_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · exact (Fin.castSucc_lt_last _).le
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxm
      exact Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le S i hi)
  rw [hmin]
  ext x
  cases x using Fin.lastCases with
  | last =>
    simp only [embed1, Finset.mem_erase, Finset.mem_insert, true_or, and_true, iff_true]
    exact (Fin.castSucc_ne_last _).symm
  | cast i =>
    simp only [embed1, Finset.mem_erase, Finset.mem_insert, Fin.castSucc_ne_last, false_or,
      Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨hne, j, hj, hij⟩
      have := Fin.castSucc_injective k hij
      subst this
      exact ⟨j, ⟨fun h ↦ hne (congrArg Fin.castSucc h), hj⟩, rfl⟩
    · rintro ⟨j, ⟨hne, hj⟩, hij⟩
      have := Fin.castSucc_injective k hij
      subst this
      exact ⟨fun h ↦ hne (Fin.castSucc_injective k h), j, hj, rfl⟩

private theorem isBinomialParent_embed1_iff {k : ℕ} {S : Finset (Fin k)}
    {T : Finset (Fin (k + 1))} :
    IsBinomialParent (embed1 S) T ↔
      ∃ S' : Finset (Fin k), IsBinomialParent S S' ∧ T = embed1 S' := by
  rw [isBinomialParent_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    cases j using Fin.lastCases with
    | last => exact absurd (hj (Fin.last k) (last_mem_embed1 S)) (lt_irrefl _)
    | cast j₀ =>
      refine ⟨insert j₀ S, isBinomialParent_iff.mpr ⟨j₀, ?_, rfl⟩, ?_⟩
      · intro i hi
        have hlt := hj i.castSucc
          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
        exact Fin.castSucc_lt_castSucc_iff.mp hlt
      · simp [embed1, Finset.map_insert, Finset.insert_comm]
  · rintro ⟨S', hpar, rfl⟩
    obtain ⟨j₀, hj₀, rfl⟩ := isBinomialParent_iff.mp hpar
    refine ⟨j₀.castSucc, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxm
      · exact Fin.castSucc_lt_last j₀
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hxm
        exact Fin.castSucc_lt_castSucc_iff.mpr (hj₀ i hi)
    · simp [embed1, Finset.map_insert, Finset.insert_comm]

private theorem isBinomialParent_embed0_nonempty_iff {k : ℕ} {S : Finset (Fin k)}
    (hS : S.Nonempty) {T : Finset (Fin (k + 1))} :
    IsBinomialParent (embed0 S) T ↔
      ∃ S' : Finset (Fin k), IsBinomialParent S S' ∧ T = embed0 S' := by
  rw [isBinomialParent_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    cases j using Fin.lastCases with
    | last =>
      obtain ⟨i, hi⟩ := hS
      have hlt := hj i.castSucc (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      exact absurd hlt (not_lt_of_gt (Fin.castSucc_lt_last i))
    | cast j₀ =>
      refine ⟨insert j₀ S, isBinomialParent_iff.mpr ⟨j₀, ?_, rfl⟩, ?_⟩
      · intro i hi
        exact Fin.castSucc_lt_castSucc_iff.mp (hj i.castSucc (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
      · simp [embed0, Finset.map_insert]
  · rintro ⟨S', hpar, rfl⟩
    obtain ⟨j₀, hj₀, rfl⟩ := isBinomialParent_iff.mp hpar
    refine ⟨j₀.castSucc, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact Fin.castSucc_lt_castSucc_iff.mpr (hj₀ i hi)
    · simp [embed0, Finset.map_insert]

private theorem isBinomialParent_empty_succ_iff {k : ℕ} {T : Finset (Fin (k + 1))} :
    IsBinomialParent (∅ : Finset (Fin (k + 1))) T ↔
      T = embed1 ∅ ∨ ∃ S' : Finset (Fin k), IsBinomialParent ∅ S' ∧ T = embed0 S' := by
  rw [isBinomialParent_iff]
  constructor
  · rintro ⟨j, _, rfl⟩
    cases j using Fin.lastCases with
    | last =>
      left
      simp [embed1]
    | cast j₀ =>
      right
      refine ⟨{j₀}, isBinomialParent_iff.mpr ⟨j₀, fun _ h ↦ absurd h (Finset.notMem_empty _), rfl⟩,
        ?_⟩
      simp [embed0]
  · rintro (rfl | ⟨S', hpar, rfl⟩)
    · exact ⟨Fin.last k, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [embed1]⟩
    · obtain ⟨j₀, _, rfl⟩ := isBinomialParent_iff.mp hpar
      exact ⟨j₀.castSucc, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [embed0]⟩

/-- A rooted subtree set of size at least `2` contains at least one child of `∅`. -/
private theorem exists_child_empty_of_two_le_card {k : ℕ} {U : Finset (Finset (Fin k))}
    (hU : IsRootedSubtreeSet (U : Set (Finset (Fin k)))) (h2 : 2 ≤ U.card) :
    ∃ T ∈ U, IsBinomialParent ∅ T := by
  have hne : (U.erase ∅).Nonempty := by
    have hcard : 1 ≤ (U.erase ∅).card := by
      rw [Finset.card_erase_of_mem hU.empty_mem]
      omega
    exact Finset.card_pos.mp hcard
  obtain ⟨S, hSU_e, hmin⟩ := (U.erase ∅).exists_min_image Finset.card hne
  have hSU : S ∈ U := Finset.mem_of_mem_erase hSU_e
  have hSne : S ≠ ∅ := Finset.ne_of_mem_erase hSU_e
  have hS_nonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
  let P := S.erase (S.min' hS_nonempty)
  have hPU : P ∈ U := hU.erase_min'_mem S hSU hS_nonempty
  have hP_empty : P = ∅ := by
    by_contra hPne
    have hP_er : P ∈ U.erase ∅ := Finset.mem_erase.mpr ⟨hPne, hPU⟩
    have hle := hmin P hP_er
    have hcard := (isBinomialParent_erase_min' hS_nonempty).card_eq
    change S.card = P.card + 1 at hcard
    omega
  refine ⟨S, hSU, ?_⟩
  rw [← hP_empty]
  exact isBinomialParent_erase_min' hS_nonempty

end BinomialSplit

/-- Sharp inductive invariant for Lemma 3.1: for every `k ≥ 1` and every rooted subtree `U` of
`B_k`, `2 · |U| ≤ 4 · |rootedLeaves U| + 2^{k-1}`. -/
theorem four_mul_card_rootedLeaves_add_pow_ge {k : ℕ} (hk : 1 ≤ k)
    {U : Finset (Finset (Fin k))} (hU : IsRootedSubtreeSet (U : Set (Finset (Fin k)))) :
    2 * U.card ≤ 4 * (rootedLeaves U).card + 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hcard_le : U.card ≤ 2 := by
      calc U.card ≤ Fintype.card (Finset (Fin 1)) := Finset.card_le_univ U
        _ = 2 := by rw [card_binomialTree_vertices]; norm_num
    have hleaf_ge : 1 ≤ (rootedLeaves U).card :=
      one_le_card_rootedLeaves ⟨∅, hU.empty_mem⟩
    omega
  | succ k hk ih =>
    let U₀ : Finset (Finset (Fin k)) := Finset.univ.filter (fun S ↦ embed0 S ∈ U)
    let U₁ : Finset (Finset (Fin k)) := Finset.univ.filter (fun S ↦ embed1 S ∈ U)
    have hU_part : U = U₀.image embed0 ∪ U₁.image embed1 := by
      ext T
      simp only [Finset.mem_union, Finset.mem_image, U₀, U₁, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hT
        by_cases hlast : Fin.last k ∈ T
        · right
          exact ⟨projSplit T, by rwa [embed1_projSplit hlast], embed1_projSplit hlast⟩
        · left
          exact ⟨projSplit T, by rwa [embed0_projSplit hlast], embed0_projSplit hlast⟩
      · rintro (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩) <;> exact hS
    have hdisj : Disjoint (U₀.image embed0) (U₁.image embed1) := by
      rw [Finset.disjoint_left]
      intro T h0 h1
      obtain ⟨S₀, _, rfl⟩ := Finset.mem_image.mp h0
      obtain ⟨S₁, _, heq⟩ := Finset.mem_image.mp h1
      exact last_notMem_embed0 S₀ (heq ▸ last_mem_embed1 S₁)
    have hU_card : U.card = U₀.card + U₁.card := by
      rw [hU_part, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (embed0_injective k),
        Finset.card_image_of_injective _ (embed1_injective k)]
    have hU₀_tree : IsRootedSubtreeSet (U₀ : Set (Finset (Fin k))) :=
      { empty_mem := by
          change (∅ : Finset (Fin k)) ∈ U₀
          simp only [U₀, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [embed0] using hU.empty_mem
        erase_min'_mem := by
          intro S hS hne
          change S.erase (S.min' hne) ∈ U₀
          have hS' : embed0 S ∈ U := (Finset.mem_filter.mp hS).2
          have h0 : (embed0 S).Nonempty := Finset.Nonempty.map (f := Fin.castSuccEmb) hne
          have hpar := hU.erase_min'_mem (embed0 S) hS' h0
          rw [embed0_erase_min' hne] at hpar
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩ }
    have hleaf1_mem : ∀ S ∈ rootedLeaves U₁, embed1 S ∈ rootedLeaves U := by
      intro S hS
      obtain ⟨hSU₁, hno⟩ := mem_rootedLeaves_iff.mp hS
      rw [mem_rootedLeaves_iff]
      refine ⟨(Finset.mem_filter.mp hSU₁).2, fun T hTU hp ↦ ?_⟩
      obtain ⟨S', hp', rfl⟩ := isBinomialParent_embed1_iff.mp hp
      exact hno S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU⟩) hp'
    have hleaf0_ne_mem : ∀ S ∈ rootedLeaves U₀, S ≠ ∅ → embed0 S ∈ rootedLeaves U := by
      intro S hS hSne
      obtain ⟨hSU₀, hno⟩ := mem_rootedLeaves_iff.mp hS
      rw [mem_rootedLeaves_iff]
      refine ⟨(Finset.mem_filter.mp hSU₀).2, fun T hTU hp ↦ ?_⟩
      obtain ⟨S', hp', rfl⟩ :=
        (isBinomialParent_embed0_nonempty_iff (Finset.nonempty_iff_ne_empty.mpr hSne)).mp hp
      exact hno S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU⟩) hp'
    by_cases hU₁_empty : U₁ = ∅
    · -- Case 1: `U₁ = ∅`.
      have hU₁_card : U₁.card = 0 := by simp [hU₁_empty]
      have hleaf0_all : ∀ S ∈ rootedLeaves U₀, embed0 S ∈ rootedLeaves U := by
        intro S hS
        by_cases hSne : S = ∅
        · subst hSne
          obtain ⟨hSU₀, hno⟩ := mem_rootedLeaves_iff.mp hS
          rw [mem_rootedLeaves_iff]
          refine ⟨(Finset.mem_filter.mp hSU₀).2, fun T hTU hp ↦ ?_⟩
          have hemp : embed0 (∅ : Finset (Fin k)) = ∅ := by simp [embed0]
          rw [hemp] at hp
          rcases isBinomialParent_empty_succ_iff.mp hp with rfl | ⟨S', hp', rfl⟩
          · have hmem1 : (∅ : Finset (Fin k)) ∈ U₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU⟩
            rw [hU₁_empty] at hmem1
            exact Finset.notMem_empty _ hmem1
          · exact hno S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU⟩) hp'
        · exact hleaf0_ne_mem S hS hSne
      have hsub : (rootedLeaves U₀).image embed0 ⊆ rootedLeaves U := by
        intro T hT
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
        exact hleaf0_all S hS
      have hL_ge : (rootedLeaves U₀).card ≤ (rootedLeaves U).card := by
        rw [← Finset.card_image_of_injective (rootedLeaves U₀) (embed0_injective k)]
        exact Finset.card_le_card hsub
      have hih₀ := ih hU₀_tree
      have hpow : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1)
      have hsub_eq : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub_eq]
      omega
    · -- Case 2: `U₁` is nonempty, so `U₁` is also a rooted subtree set of `B_k`.
      have hU₁_ne : U₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU₁_empty
      have hU₁_tree : IsRootedSubtreeSet (U₁ : Set (Finset (Fin k))) := by
        have hclose : ∀ S ∈ U₁, ∀ hS : S.Nonempty, S.erase (S.min' hS) ∈ U₁ := by
          intro S hS hne
          have hS' : embed1 S ∈ U := (Finset.mem_filter.mp hS).2
          have h1 : (embed1 S).Nonempty := ⟨Fin.last k, last_mem_embed1 S⟩
          have hpar := hU.erase_min'_mem (embed1 S) hS' h1
          rw [embed1_erase_min' hne] at hpar
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩
        have hemp1 : (∅ : Finset (Fin k)) ∈ U₁ := by
          obtain ⟨S, hS⟩ := hU₁_ne
          induction hc : S.card generalizing S with
          | zero => rwa [Finset.card_eq_zero.mp hc] at hS
          | succ n ihn =>
            have hne : S.Nonempty := Finset.card_pos.mp (by omega)
            have hcard' : (S.erase (S.min' hne)).card = n := by
              have := (isBinomialParent_erase_min' hne).card_eq
              omega
            exact ihn (S.erase (S.min' hne)) (hclose S hS hne) hcard'
        exact { empty_mem := hemp1, erase_min'_mem := hclose }
      have hih₁ := ih hU₁_tree
      have hpow_double : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        conv_lhs => rw [hk']
        rw [pow_succ]; ring
      have hsub_eq : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub_eq]
      by_cases hU₀_two : 2 ≤ U₀.card
      · -- Subcase 2a: `2 ≤ U₀.card`, so `∅ ∉ rootedLeaves U₀`.
        have hemp_not_leaf : (∅ : Finset (Fin k)) ∉ rootedLeaves U₀ := by
          intro hmem
          obtain ⟨T, hTU₀, hp⟩ := exists_child_empty_of_two_le_card hU₀_tree hU₀_two
          exact (mem_rootedLeaves_iff.mp hmem).2 T hTU₀ hp
        have hsub : (rootedLeaves U₀).image embed0 ∪ (rootedLeaves U₁).image embed1 ⊆
            rootedLeaves U := by
          intro T hT
          rcases Finset.mem_union.mp hT with h0 | h1
          · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h0
            exact hleaf0_ne_mem S hS (fun h ↦ hemp_not_leaf (h ▸ hS))
          · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h1
            exact hleaf1_mem S hS
        have hdisj_L :
            Disjoint ((rootedLeaves U₀).image embed0) ((rootedLeaves U₁).image embed1) := by
          rw [Finset.disjoint_left]
          intro T h0 h1
          obtain ⟨S₀, _, rfl⟩ := Finset.mem_image.mp h0
          obtain ⟨S₁, _, heq⟩ := Finset.mem_image.mp h1
          exact last_notMem_embed0 S₀ (heq ▸ last_mem_embed1 S₁)
        have hL_ge : (rootedLeaves U₀).card + (rootedLeaves U₁).card ≤ (rootedLeaves U).card := by
          calc (rootedLeaves U₀).card + (rootedLeaves U₁).card
              = ((rootedLeaves U₀).image embed0).card + ((rootedLeaves U₁).image embed1).card := by
                rw [Finset.card_image_of_injective _ (embed0_injective k),
                  Finset.card_image_of_injective _ (embed1_injective k)]
            _ = ((rootedLeaves U₀).image embed0 ∪ (rootedLeaves U₁).image embed1).card :=
                (Finset.card_union_of_disjoint hdisj_L).symm
            _ ≤ (rootedLeaves U).card := Finset.card_le_card hsub
        have hih₀ := ih hU₀_tree
        omega
      · -- Subcase 2b: `U₀.card = 1`.
        have hU₀_one : U₀.card = 1 := by
          have hge1 : 1 ≤ U₀.card := Finset.one_le_card.mpr ⟨∅, hU₀_tree.empty_mem⟩
          omega
        have hL_ge : (rootedLeaves U₁).card ≤ (rootedLeaves U).card := by
          rw [← Finset.card_image_of_injective (rootedLeaves U₁) (embed1_injective k)]
          refine Finset.card_le_card fun T hT ↦ ?_
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
          exact hleaf1_mem S hS
        by_cases hk2 : 2 ≤ k
        · have hpow_ge2 : 2 ≤ 2 ^ (k - 1) := by
            have : 1 ≤ k - 1 := by omega
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) this
          omega
        · have hk1 : k = 1 := by omega
          subst hk1
          have hU₁_le : U₁.card ≤ 2 := by
            calc U₁.card ≤ Fintype.card (Finset (Fin 1)) := Finset.card_le_univ U₁
              _ = 2 := by rw [card_binomialTree_vertices]; norm_num
          have hL₁_ge : 1 ≤ (rootedLeaves U₁).card := one_le_card_rootedLeaves hU₁_ne
          omega

/-- **Lemma 3.1** (`lem-number-leaves-subtree-BT`, `main.tex:508-511`), rooted-leaf form (valid for
all `k ≥ 1`): every `2^{k-1}`-node rooted subtree of `B_k` has at least `2^{k-1} / 4` rooted
(0-child) leaves. -/
theorem lemma_subtree_binomialTree_rootedLeaves {k : ℕ} (hk : 1 ≤ k)
    {U : Finset (Finset (Fin k))} (hU : IsRootedSubtreeSet (U : Set (Finset (Fin k))))
    (hcard : U.card = 2 ^ (k - 1)) :
    2 ^ (k - 1) ≤ 4 * (rootedLeaves U).card := by
  have h := four_mul_card_rootedLeaves_add_pow_ge hk hU
  rw [hcard] at h
  omega

/-- **Lemma 3.1** (`lem-number-leaves-subtree-BT`, `main.tex:508-511`), degree-1 leaf form (valid
for all `k ≥ 2`): every `2^{k-1}`-node rooted subtree `T` of `B_k` has at least `2^{k-1} / 4`
vertices of degree `1` in `T`. -/
theorem lemma_subtree_binomialTree_degOne_leaves {k : ℕ} (hk : 2 ≤ k)
    {U : Finset (Finset (Fin k))} (hU : IsRootedSubtreeSet (U : Set (Finset (Fin k))))
    (hcard : U.card = 2 ^ (k - 1)) :
    2 ^ (k - 1) ≤ 4 * ((Finset.univ : Finset (U : Set (Finset (Fin k)))).filter
      (fun x ↦ ((binomialTree k).induce (U : Set (Finset (Fin k)))).degree x = 1)).card := by
  classical
  have hU_ge2 : 2 ≤ U.card := by
    rw [hcard]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hemp_not_leaf : (∅ : Finset (Fin k)) ∉ rootedLeaves U := by
    intro hmem
    obtain ⟨T, hTU, hp⟩ := exists_child_empty_of_two_le_card hU hU_ge2
    exact (mem_rootedLeaves_iff.mp hmem).2 T hTU hp
  have hleaf_deg : ∀ S (hS : S ∈ rootedLeaves U),
      ((binomialTree k).induce (U : Set (Finset (Fin k)))).degree
        ⟨S, (mem_rootedLeaves_iff.mp hS).1⟩ = 1 := by
    intro S hS
    obtain ⟨hSU, hno⟩ := mem_rootedLeaves_iff.mp hS
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h ↦ hemp_not_leaf (h ▸ hS))
    let P := S.erase (S.min' hSne)
    have hPU : P ∈ U := hU.erase_min'_mem S hSU hSne
    have hnb : ((binomialTree k).induce (U : Set (Finset (Fin k)))).neighborFinset ⟨S, hSU⟩ =
        {⟨P, hPU⟩} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, binomialTree_adj_iff,
        Finset.mem_singleton]
      constructor
      · rintro (hp | hp)
        · exact absurd hp (hno y.1 y.2)
        · obtain ⟨_, heq⟩ := isBinomialParent_iff_erase_min'.mp hp
          exact Subtype.ext heq
      · rintro rfl
        exact Or.inr (isBinomialParent_erase_min' hSne)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  let deg1Set := (Finset.univ : Finset (U : Set (Finset (Fin k)))).filter
    (fun x ↦ ((binomialTree k).induce (U : Set (Finset (Fin k)))).degree x = 1)
  let f : rootedLeaves U → deg1Set := fun x ↦
    ⟨⟨x.1, (mem_rootedLeaves_iff.mp x.2).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleaf_deg x.1 x.2⟩⟩
  have hfinj : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun z ↦ z.1.1) hab)
  have hle : (rootedLeaves U).card ≤ deg1Set.card := by
    have := Fintype.card_le_of_injective f hfinj
    simpa only [Fintype.card_coe] using this
  have hroot := lemma_subtree_binomialTree_rootedLeaves (by omega) hU hcard
  change 2 ^ (k - 1) ≤ 4 * deg1Set.card
  omega

/-! ### Degree-Sum Excess and Degree-1 Neighbor Constraint -/

/-- Excess edge count above any spanning tree `T ≤ G`:
`∑_{v ∈ S} (deg_G(v) - deg_T(v)) ≤ 2 (|E(G)| - (|V| - 1))`. -/
private theorem sum_degree_sub_le_twice_excess {V : Type*} [Fintype V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) (S : Finset V) :
    ∑ v ∈ S, (G.degree v - T.degree v) ≤ 2 * (G.edgeFinset.card - (Fintype.card V - 1)) := by
  classical
  have hdeg_le : ∀ v : V, T.degree v ≤ G.degree v := fun v ↦
    SimpleGraph.degree_le_of_le hTG
  have hsum_G := G.sum_degrees_eq_twice_card_edges
  have hsum_T := T.sum_degrees_eq_twice_card_edges
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hG_ge : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hTG)
  have hsum_add : (∑ v : V, (G.degree v - T.degree v)) + (∑ v : V, T.degree v) =
      ∑ v : V, G.degree v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg_le v)
  have hsub : ∑ v ∈ S, (G.degree v - T.degree v) ≤ ∑ v : V, (G.degree v - T.degree v) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  omega

/-- If a `2^k`-node graph (`k ≥ 2`) broadcasts from a degree-1 vertex `ℓ` in `k + 1` rounds,
then the unique neighbor `w` of `ℓ` has degree at least `k` in `G` (`main.tex:559`). -/
theorem degree_ge_of_adj_degOne_canBroadcast {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card V = 2 ^ k) {ℓ w : V}
    (hdeg1 : G.degree ℓ = 1) (hadj : G.Adj ℓ w) (hb : CanBroadcastFromIn G ℓ (k + 1)) :
    k ≤ G.degree w := by
  classical
  obtain ⟨P, hP⟩ := canBroadcastFromIn_iff.mp hb
  have hP' : ∀ v : V, v ∈ P.informed (k + 1) := (P.completesIn_iff).mp hP
  -- `w` is the unique neighbor of `ℓ` in `G`.
  have huniq_nb : ∀ x : V, G.Adj ℓ x → x = w := by
    intro x hx
    have hnb_eq : G.neighborFinset ℓ = {w} := by
      have hw_mem : w ∈ G.neighborFinset ℓ := (G.mem_neighborFinset ℓ w).mpr hadj
      have hcard1 : (G.neighborFinset ℓ).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1]
      exact (Finset.card_eq_one.mp hcard1).elim fun a ha ↦ by
        have : w = a := Finset.mem_singleton.mp (ha ▸ hw_mem)
        rw [ha, this]
    exact Finset.mem_singleton.mp (hnb_eq ▸ (G.mem_neighborFinset ℓ x).mpr hx)
  -- At round `1`, only `ℓ` and `w` can be informed.
  have hinf1 : P.informed 1 ⊆ {ℓ, w} := by
    intro x hx
    rw [P.mem_informed_succ_iff, P.mem_informed_zero_iff] at hx
    rcases hx with hx0 | ⟨u, hu, hux⟩
    · rw [hx0]; exact Set.mem_insert ℓ {w}
    · rw [P.mem_informed_zero_iff] at hu
      rw [hu] at hux
      exact Set.mem_insert_of_mem ℓ
        (Set.mem_singleton_iff.mpr (huniq_nb x (P.adj_of_call 0 ℓ x hux)))
  -- Track `S r = (P.informed (r + 1)).toFinset \ {ℓ, w}` for `0 ≤ r ≤ k`.
  let S : ℕ → Finset V := fun r ↦
    (Finset.univ.filter (fun x ↦ x ∈ P.informed (r + 1))) \ {ℓ, w}
  have hS0 : (S 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_filter] at hx
    have h1 := hinf1 hx.1.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with rfl | rfl <;> simp at hx
  -- Indicator `a r = 1` iff `w` is informed and calls a brand-new vertex outside `{ℓ, w}`.
  let wHits : ℕ → Prop := fun r ↦
    w ∈ P.informed (r + 1) ∧
    ∃ v : V, P.call (r + 1) w = some v ∧ v ∉ P.informed (r + 1) ∧ v ≠ ℓ ∧ v ≠ w
  let a : ℕ → ℕ := fun r ↦ if wHits r then 1 else 0
  have ha_le1 : ∀ r, a r ≤ 1 := fun r ↦ by unfold a; split_ifs <;> omega
  -- Step bound: `(S (r + 1)).card ≤ 2 * (S r).card + a r`.
  have hS_step : ∀ r : ℕ, (S (r + 1)).card ≤ 2 * (S r).card + a r := by
    intro r
    let newByS : Finset V := (S r).biUnion fun u ↦
      match P.call (r + 1) u with
      | none => ∅
      | some v => {v}
    have hcard_newByS : newByS.card ≤ (S r).card := by
      calc newByS.card
          ≤ ∑ u ∈ S r,
              (match P.call (r + 1) u with | none => (∅ : Finset V) | some v => {v}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ S r, 1 := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            cases P.call (r + 1) u <;> simp
        _ = (S r).card := by simp
    let newByW : Finset V :=
      if h : wHits r then
        match P.call (r + 1) w with
        | none => ∅
        | some v => {v}
      else ∅
    have hcard_newByW : newByW.card ≤ a r := by
      unfold newByW a
      split_ifs with hw
      · cases P.call (r + 1) w <;> simp
      · simp
    have hsub : S (r + 1) ⊆ S r ∪ newByS ∪ newByW := by
      intro v hv
      rw [Finset.mem_sdiff, Finset.mem_filter] at hv
      have hvn : v ≠ ℓ ∧ v ≠ w := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hv.2
      have hv_mem := (P.mem_informed_succ_iff).mp hv.1.2
      rcases hv_mem with hprev | ⟨u, hu, huv⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩, hv.2⟩))
      · by_cases hu_lw : u ∈ ({ℓ, w} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_lw
          rcases hu_lw with rfl | rfl
          · exact absurd (huniq_nb v (P.adj_of_call (r + 1) u v huv)) hvn.2
          · by_cases hv_prev : v ∈ P.informed (r + 1)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_prev⟩, hv.2⟩))
            · have hw : wHits r := ⟨hu, v, huv, hv_prev, hvn.1, hvn.2⟩
              refine Finset.mem_union_right _ ?_
              simp only [newByW, hw, ↓reduceDIte, huv, Finset.mem_singleton]
        · have huS : u ∈ S r :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hu_lw⟩
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_biUnion.mpr ⟨u, huS, by simp [huv]⟩
    calc (S (r + 1)).card
        ≤ (S r ∪ newByS ∪ newByW).card := Finset.card_le_card hsub
      _ ≤ (S r ∪ newByS).card + newByW.card := Finset.card_union_le _ _
      _ ≤ (S r).card + newByS.card + newByW.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (S r).card + (S r).card + a r :=
          Nat.add_le_add (Nat.add_le_add_left hcard_newByS _) hcard_newByW
      _ = 2 * (S r).card + a r := by ring
  -- Induction gives `(S r).card ≤ ∑ j ∈ range r, a j * 2 ^ (r - 1 - j)`.
  have hS_bound : ∀ r : ℕ, (S r).card ≤ ∑ j ∈ Finset.range r, a j * 2 ^ (r - 1 - j) := by
    intro r
    induction r with
    | zero => simp [hS0]
    | succ r ih =>
      calc (S (r + 1)).card
          ≤ 2 * (S r).card + a r := hS_step r
        _ ≤ 2 * (∑ j ∈ Finset.range r, a j * 2 ^ (r - 1 - j)) + a r :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 ih) _
        _ = (∑ j ∈ Finset.range r, a j * 2 ^ (r - j)) + a r * 2 ^ (r - r) := by
            rw [Finset.mul_sum, Nat.sub_self, pow_zero, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hlt : j < r := Finset.mem_range.mp hj
            have hexp : r - j = (r - 1 - j) + 1 := by omega
            rw [hexp, pow_succ]
            ring
        _ = ∑ j ∈ Finset.range (r + 1), a j * 2 ^ (r + 1 - 1 - j) := by
            rw [Finset.sum_range_succ]
            simp only [Nat.add_sub_cancel]
  -- Count active rounds: `∑ j ∈ range k, a j ≤ G.degree w - 1`.
  let active := (Finset.range k).filter (fun r ↦ wHits r)
  have hsum_a : ∑ j ∈ Finset.range k, a j = active.card := by
    have hrew : ∑ j ∈ Finset.range k, a j = ∑ j ∈ Finset.range k, if wHits j then 1 else 0 := rfl
    rw [hrew, Finset.sum_boole, Nat.cast_id]
  have hactive_le : active.card ≤ G.degree w - 1 := by
    let target := (G.neighborFinset w).erase ℓ
    have htarget_card : target.card = G.degree w - 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w ℓ).mpr hadj.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    rw [← htarget_card]
    let g : active → target := fun r ↦
      have hr : wHits r.1 := (Finset.mem_filter.mp r.2).2
      let v := Classical.choose hr.2
      have hv := Classical.choose_spec hr.2
      ⟨v, Finset.mem_erase.mpr ⟨hv.2.2.1,
        (G.mem_neighborFinset w v).mpr (P.adj_of_call (r.1 + 1) w v hv.1)⟩⟩
    have hginj : Function.Injective g := by
      intro r₁ r₂ heq
      have hr₁ : wHits r₁.1 := (Finset.mem_filter.mp r₁.2).2
      have hr₂ : wHits r₂.1 := (Finset.mem_filter.mp r₂.2).2
      have h1 := Classical.choose_spec hr₁.2
      have h2 := Classical.choose_spec hr₂.2
      have hv_eq : Classical.choose hr₁.2 = Classical.choose hr₂.2 := congrArg Subtype.val heq
      by_contra hne
      have hval_ne : r₁.1 ≠ r₂.1 := fun h ↦ hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hmem_r1 : Classical.choose hr₁.2 ∈ P.informed (r₁.1 + 2) :=
          (P.mem_informed_succ_iff).mpr (Or.inr ⟨w, hr₁.1, h1.1⟩)
        exact h2.2.1 (hv_eq ▸ P.informed_mono (by omega) hmem_r1)
      · have hmem_r2 : Classical.choose hr₂.2 ∈ P.informed (r₂.1 + 2) :=
          (P.mem_informed_succ_iff).mpr (Or.inr ⟨w, hr₂.1, h2.1⟩)
        exact h1.2.1 (hv_eq.symm ▸ P.informed_mono (by omega) hmem_r2)
    have := Fintype.card_le_of_injective g hginj
    simpa only [Fintype.card_coe] using this
  -- Conclude `k ≤ G.degree w` by contradiction if `G.degree w ≤ k - 1`.
  by_contra hlt
  have hact_le : active.card ≤ k - 2 := by omega
  let inactive := (Finset.range k).filter (fun r ↦ ¬ wHits r)
  have hinact_ge : 2 ≤ inactive.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.range k) (p := wHits)
    rw [Finset.card_range] at hadd
    change active.card + inactive.card = k at hadd
    omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < inactive.card)
  have hj₁_lt : j₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
  have hj₂_lt : j₂ < k := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
  have ha₁ : a j₁ = 0 := by simp [a, (Finset.mem_filter.mp hj₁).2]
  have ha₂ : a j₂ = 0 := by simp [a, (Finset.mem_filter.mp hj₂).2]
  have hsum_all : ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) = 2 ^ k - 1 := by
    have hrev := Finset.sum_range_reflect (fun i ↦ 2 ^ i) k
    have hpow2 : ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
      have := Nat.geomSum_eq (by decide : 2 ≤ 2) k
      simpa using this
    rw [← hpow2, ← hrev]
  have hsum_split :
      (∑ j ∈ Finset.range k, a j * 2 ^ (k - 1 - j)) +
        (∑ j ∈ Finset.range k, (1 - a j) * 2 ^ (k - 1 - j)) =
      ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle1 := ha_le1 j
    have : a j + (1 - a j) = 1 := by omega
    calc a j * 2 ^ (k - 1 - j) + (1 - a j) * 2 ^ (k - 1 - j)
        = (a j + (1 - a j)) * 2 ^ (k - 1 - j) := by ring
      _ = 2 ^ (k - 1 - j) := by rw [this, one_mul]
  have hmiss_ge : 3 ≤ ∑ j ∈ Finset.range k, (1 - a j) * 2 ^ (k - 1 - j) := by
    have hpair_sub : ({j₁, j₂} : Finset ℕ) ⊆ Finset.range k := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_range.mpr hj₁_lt
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_range.mpr hj₂_lt
    have hsum_pair :
        ∑ j ∈ ({j₁, j₂} : Finset ℕ), (1 - a j) * 2 ^ (k - 1 - j) ≤
        ∑ j ∈ Finset.range k, (1 - a j) * 2 ^ (k - 1 - j) :=
      Finset.sum_le_sum_of_subset hpair_sub
    rw [Finset.sum_pair hjne, ha₁, ha₂] at hsum_pair
    simp only [Nat.sub_zero, one_mul] at hsum_pair
    have h3 : 3 ≤ 2 ^ (k - 1 - j₁) + 2 ^ (k - 1 - j₂) := by
      rcases lt_or_gt_of_ne hjne with h12 | h21
      · have hp1 : 2 ≤ 2 ^ (k - 1 - j₁) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k - 1 - j₁) := Nat.pow_le_pow_right (by decide) (by omega)
        have hp2 : 1 ≤ 2 ^ (k - 1 - j₂) := Nat.one_le_two_pow
        omega
      · have hp2 : 2 ≤ 2 ^ (k - 1 - j₂) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k - 1 - j₂) := Nat.pow_le_pow_right (by decide) (by omega)
        have hp1 : 1 ≤ 2 ^ (k - 1 - j₁) := Nat.one_le_two_pow
        omega
    omega
  have hSk_le : (S k).card ≤ 2 ^ k - 4 := by
    have h1 := hS_bound k
    have hpow4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hSk_ge : 2 ^ k - 2 ≤ (S k).card := by
    have hall : Finset.univ.filter (fun x : V ↦ x ∈ P.informed (k + 1)) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hP' x
    have hS_eq : S k = Finset.univ \ ({ℓ, w} : Finset V) := by
      simp only [S, hall]
    rw [hS_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
    have hpair_le : ({ℓ, w} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  have hpow4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- Exact identity `∑_{r=0}^{m} r * 2^(m - r) = 2^(m + 1) - m - 2` (for `m : ℕ`). -/
private theorem sum_mul_two_pow_sub (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), r * 2 ^ (m - r)) + m + 2 = 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ r ∈ Finset.range (m + 1), r * 2 ^ (m + 1 - r) =
        2 * ∑ r ∈ Finset.range (m + 1), r * 2 ^ (m - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hexp : m + 1 - r = (m - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hcongr]
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    omega

/-! ### Theorem 1.4: Linear Lower Bound for 1-Relaxed Broadcast Graphs -/

/-- Explicit version of **Theorem 1.4** (`thm:lower-bound`, `main.tex:290-293`):
for every `k ≥ 5`, every `2^k`-node graph with broadcast time at most `k + 1` has at least
`(9 / 8) · 2^k - 1` edges (equivalently `9 · 2^k ≤ 8 · |E(G)| + 8`). -/
theorem lower_bound_one_relaxed_edges_explicit {k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin (2 ^ k))) [DecidableRel G.Adj]
    (hb : broadcastTime G ≤ ((k + 1 : ℕ) : ℕ∞)) :
    9 * 2 ^ k ≤ 8 * G.edgeFinset.card + 8 := by
  classical
  have hcan : CanBroadcastIn G (k + 1) := broadcastTime_le_coe_iff.mp hb
  have hn_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  -- Case 1: minimum degree `δ(G) ≥ 2`.
  by_cases hmin2 : ∀ v : Fin (2 ^ k), 2 ≤ G.degree v
  · let v₀ : Fin (2 ^ k) := ⟨0, hn_pos⟩
    obtain ⟨T, hTG, hT_tree, hT_bc⟩ :=
      exists_spanningTree_canBroadcastFromIn (canBroadcastIn_iff.mp hcan v₀)
    obtain ⟨f, _, hrange, _⟩ :=
      exists_rooted_embedding_binomialTree_of_canBroadcastFromIn hT_tree hT_bc
    let U : Finset (Finset (Fin (k + 1))) := Finset.univ.image f
    have hU_set : (U : Set (Finset (Fin (k + 1)))) = Set.range f := by
      ext S; simp [U]
    have hU_tree : IsRootedSubtreeSet (U : Set (Finset (Fin (k + 1)))) := by
      rw [hU_set]; exact hrange
    have hU_card : U.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    have hleaves := lemma_subtree_binomialTree_degOne_leaves (k := k + 1) (by omega) hU_tree
      (by simpa only [Nat.add_sub_cancel] using hU_card)
    simp only [Nat.add_sub_cancel] at hleaves
    -- Transport degree-1 leaves of `(binomialTree (k + 1)).induce U` back to `T`.
    let eIso : T ≃g (binomialTree (k + 1)).induce (U : Set (Finset (Fin (k + 1)))) :=
      { toFun := fun v ↦ ⟨f v, by rw [hU_set]; exact ⟨v, rfl⟩⟩
        invFun := fun x ↦ Classical.choose ((Set.ext_iff.mp hU_set x.1).mp x.2)
        left_inv := fun v ↦
          f.injective (Classical.choose_spec (show ∃ u, f u = f v from ⟨v, rfl⟩))
        right_inv := fun x ↦
          Subtype.ext (Classical.choose_spec ((Set.ext_iff.mp hU_set x.1).mp x.2))
        map_rel_iff' := fun {a b} ↦ f.map_rel_iff }
    let leafVerts : Finset (Fin (2 ^ k)) := Finset.univ.filter (fun v ↦ T.degree v = 1)
    have hleaf_card :
        ((Finset.univ : Finset (U : Set (Finset (Fin (k + 1))))).filter (fun x ↦
          ((binomialTree (k + 1)).induce (U : Set (Finset (Fin (k + 1))))).degree x = 1)).card =
        leafVerts.card := by
      refine Finset.card_bij (fun x _ ↦ eIso.symm x) ?_ ?_ ?_
      · intro x hx
        have hx1 : ((binomialTree (k + 1)).induce (U : Set (Finset (Fin (k + 1))))).degree x = 1 :=
          (Finset.mem_filter.mp hx).2
        have hdeg_eq : T.degree (eIso.symm x) =
            ((binomialTree (k + 1)).induce (U : Set (Finset (Fin (k + 1))))).degree x := by
          have h := eIso.degree_eq (eIso.symm x)
          rw [eIso.apply_symm_apply] at h
          exact h.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg_eq.trans hx1⟩
      · intro x₁ _ x₂ _ h
        exact eIso.symm.injective h
      · intro v hv
        have hv1 : T.degree v = 1 := (Finset.mem_filter.mp hv).2
        refine ⟨eIso v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eIso.symm_apply_apply v⟩
        rw [eIso.degree_eq v, hv1]
    have hexcess := sum_degree_sub_le_twice_excess hTG hT_tree leafVerts
    have hsum_ge : leafVerts.card ≤ ∑ v ∈ leafVerts, (G.degree v - T.degree v) := by
      calc leafVerts.card = ∑ _v ∈ leafVerts, 1 := by simp
        _ ≤ ∑ v ∈ leafVerts, (G.degree v - T.degree v) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hT1 : T.degree v = 1 := (Finset.mem_filter.mp hv).2
            have hG2 := hmin2 v
            omega
    rw [Fintype.card_fin] at hexcess
    have hG_ge : 2 ^ k - 1 ≤ G.edgeFinset.card := by
      have hTe : T.edgeFinset.card + 1 = 2 ^ k := by
        simpa only [Fintype.card_fin] using hT_tree.card_edgeFinset
      have := Finset.card_le_card (SimpleGraph.edgeFinset_mono hTG)
      omega
    omega
  -- Case 2: there exists a vertex `u` with `G.degree u = 1`.
  · push Not at hmin2
    obtain ⟨u, hu_lt2⟩ := hmin2
    have hconn : G.Connected :=
      SimpleGraph.Connected.of_canBroadcastFromIn (canBroadcastIn_iff.mp hcan u)
    have hdeg_pos : 1 ≤ G.degree u := by
      have hne_exists : ∃ w : Fin (2 ^ k), w ≠ u := by
        have h2lt : 1 < Fintype.card (Fin (2 ^ k)) := by
          rw [Fintype.card_fin]
          calc 1 < 2 ^ 5 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h2lt
        by_cases hau : a = u
        · exact ⟨b, hau ▸ hab.symm⟩
        · exact ⟨a, hau⟩
      obtain ⟨w, hwu⟩ := hne_exists
      obtain ⟨p⟩ := hconn u w
      have hnotnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hwu.symm
      have hadj := p.adj_snd hnotnil
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨p.snd, (G.mem_neighborFinset u _).mpr hadj⟩
    have hu_deg1 : G.degree u = 1 := by omega
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega :
        0 < (G.neighborFinset u).card)
    have huv_adj : G.Adj u v := (G.mem_neighborFinset u v).mp hv_mem
    have huniq_u : ∀ x : Fin (2 ^ k), G.Adj u x → x = v := by
      intro x hx
      have hnb_eq : G.neighborFinset u = {v} := by
        have hcard1 : (G.neighborFinset u).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hu_deg1]
        exact (Finset.card_eq_one.mp hcard1).elim fun a ha ↦ by
          have : v = a := Finset.mem_singleton.mp (ha ▸ hv_mem)
          rw [ha, this]
      exact Finset.mem_singleton.mp (hnb_eq ▸ (G.mem_neighborFinset u x).mpr hx)
    -- Extract broadcast tree `T_u` from `u` in `k + 1` rounds.
    obtain ⟨Tu, hTuG, hTu_tree, hTu_bc⟩ :=
      exists_spanningTree_canBroadcastFromIn (canBroadcastIn_iff.mp hcan u)
    -- Remove `u` to get a tree `Tv` on `{x // x ≠ u}` with `CanBroadcastFromIn Tv ⟨v, _⟩ k`.
    let V' : Set (Fin (2 ^ k)) := {x | x ≠ u}
    let Tv : SimpleGraph V' := Tu.induce V'
    have hvu : v ≠ u := huv_adj.ne.symm
    have hTv_bc : CanBroadcastFromIn Tv ⟨v, hvu⟩ k := by
      obtain ⟨P, hP⟩ := canBroadcastFromIn_iff.mp hTu_bc
      have hP' : ∀ x, x ∈ P.informed (k + 1) := (P.completesIn_iff).mp hP
      have hinf1 : P.informed 1 ⊆ {u, v} := by
        intro x hx
        rw [P.mem_informed_succ_iff, P.mem_informed_zero_iff] at hx
        rcases hx with hx0 | ⟨w, hw, hwx⟩
        · rw [hx0]; exact Set.mem_insert u {v}
        · rw [P.mem_informed_zero_iff] at hw
          rw [hw] at hwx
          exact Set.mem_insert_of_mem u
            (Set.mem_singleton_iff.mpr (huniq_u x (hTuG (P.adj_of_call 0 u x hwx))))
      let callV : ℕ → V' → Option V' := fun r x ↦
        match P.call (r + 1) x.1 with
        | none => none
        | some y => if hy : y ≠ u then some ⟨y, hy⟩ else none
      let Pv : BroadcastProtocol Tv ⟨v, hvu⟩ :=
        { call := callV
          adj_of_call := fun r x y h ↦ by
            simp only [callV] at h
            cases hc : P.call (r + 1) x.1 with
            | none => simp [hc] at h
            | some z =>
              simp only [hc] at h
              split_ifs at h with hz
              cases h
              exact P.adj_of_call (r + 1) x.1 z hc }
      have hsub_inf : ∀ r : ℕ, ∀ x : V', x.1 ∈ P.informed (r + 1) → x ∈ Pv.informed r := by
        intro r
        induction r with
        | zero =>
          intro x hx
          have h1 := hinf1 hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
          rcases h1 with hxu | hxv
          · exact absurd hxu x.2
          · exact (Pv.mem_informed_zero_iff).mpr (Subtype.ext hxv)
        | succ r ih =>
          intro x hx
          rw [Pv.mem_informed_succ_iff]
          rcases (P.mem_informed_succ_iff).mp hx with hprev | ⟨w, hw, hwx⟩
          · exact Or.inl (ih x hprev)
          · by_cases hwu : w = u
            · subst hwu
              have hxv : x.1 = v := huniq_u x.1 (hTuG (P.adj_of_call (r + 1) w x.1 hwx))
              have hx_eq : x = ⟨v, hvu⟩ := Subtype.ext hxv
              subst hx_eq
              exact Or.inl (Pv.self_mem_informed r)
            · refine Or.inr ⟨⟨w, hwu⟩, ih ⟨w, hwu⟩ hw, ?_⟩
              change (match P.call (r + 1) w with
                | none => none
                | some y => if hy : y ≠ u then some ⟨y, hy⟩ else none) = some x
              rw [hwx]
              dsimp only
              split_ifs with hy
              · rfl
              · exact absurd x.2 hy
      exact canBroadcastFromIn_iff.mpr
        ⟨Pv, (Pv.completesIn_iff).mpr fun x ↦ hsub_inf k x (hP' x.1)⟩
    have hTv_tree : Tv.IsTree := by
      refine ⟨SimpleGraph.Connected.of_canBroadcastFromIn hTv_bc, ?_⟩
      intro a c hc
      exact hTu_tree.isAcyclic (c.map (SimpleGraph.Embedding.induce (G := Tu) V').toHom)
        (hc.map (SimpleGraph.Embedding.induce (G := Tu) V').injective)
    -- Embed `Tv` into `binomialTree k` with `2^k - 1` vertices; one leaf `z` of `B_k` is missing.
    obtain ⟨f, hfv, hrange, _⟩ :=
      exists_rooted_embedding_binomialTree_of_canBroadcastFromIn hTv_tree hTv_bc
    let U : Finset (Finset (Fin k)) := Finset.univ.image f
    have hU_set : (U : Set (Finset (Fin k))) = Set.range f := by ext S; simp [U]
    have hU_tree : IsRootedSubtreeSet (U : Set (Finset (Fin k))) := by rw [hU_set]; exact hrange
    have hV'_card : Fintype.card V' = 2 ^ k - 1 := by
      change Fintype.card {x : Fin (2 ^ k) // ¬ x = u} = 2 ^ k - 1
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hU_card : U.card = 2 ^ k - 1 := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, hV'_card]
    have hcompl_card : (Finset.univ \ U).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_binomialTree_vertices,
        hU_card]
      omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hz_notU : z ∉ U := by
      have hz_mem : z ∈ Finset.univ \ U := hz_eq ▸ Finset.mem_singleton_self z
      exact (Finset.mem_sdiff.mp hz_mem).2
    have hmemU_iff : ∀ S : Finset (Fin k), S ∈ U ↔ S ≠ z := by
      intro S
      constructor
      · intro hS hEq; subst hEq; exact hz_notU hS
      · intro hne
        by_contra hnot
        have : S ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ S, hnot⟩
        rw [hz_eq, Finset.mem_singleton] at this
        exact hne this
    -- Inverse map from `S ≠ z` to `V'`, and its lift to `Fin (2 ^ k)`.
    let invV' : ∀ S : Finset (Fin k), S ≠ z → V' := fun S hS ↦
      Classical.choose ((Set.ext_iff.mp hU_set S).mp ((hmemU_iff S).mpr hS))
    have hinvV'_spec : ∀ S (hS : S ≠ z), f (invV' S hS) = S := fun S hS ↦
      Classical.choose_spec ((Set.ext_iff.mp hU_set S).mp ((hmemU_iff S).mpr hS))
    have hinv_inj : ∀ S₁ h₁ S₂ h₂, (invV' S₁ h₁).1 = (invV' S₂ h₂).1 → S₁ = S₂ := by
      intro S₁ h₁ S₂ h₂ heq
      have hsub : invV' S₁ h₁ = invV' S₂ h₂ := Subtype.ext heq
      rw [← hinvV'_spec S₁ h₁, ← hinvV'_spec S₂ h₂, hsub]
    -- The `0` coordinate of `Fin k`.
    let zeroFin : Fin k := ⟨0, by omega⟩
    -- Every `S ≠ z` with `S ≠ ∅` has `Tu.degree (invV' S) ≤ (binomialTree k).degree S`.
    have hdeg_Tu_le : ∀ S (hS : S ≠ z), S ≠ ∅ →
        Tu.degree (invV' S hS).1 ≤ (binomialTree k).degree S := by
      intro S hS hSne
      have hnotv : (invV' S hS).1 ≠ v := by
        intro heq
        have hsub : invV' S hS = ⟨v, hvu⟩ := Subtype.ext heq
        have := hinvV'_spec S hS
        rw [hsub, hfv] at this
        exact hSne this.symm
      let g : Tu.neighborFinset (invV' S hS).1 → (binomialTree k).neighborFinset S := fun y ↦
        have hadj_Tu : Tu.Adj (invV' S hS).1 y.1 := (Tu.mem_neighborFinset _ _).mp y.2
        have hy_ne_u : y.1 ≠ u := by
          intro hyu
          have h1 : G.Adj u (invV' S hS).1 := hTuG (hyu ▸ hadj_Tu.symm)
          exact hnotv (huniq_u _ h1)
        ⟨f ⟨y.1, hy_ne_u⟩, by
          rw [SimpleGraph.mem_neighborFinset]
          have hTv_adj : Tv.Adj (invV' S hS) ⟨y.1, hy_ne_u⟩ := hadj_Tu
          have hB_adj := f.map_rel_iff.mpr hTv_adj
          rwa [hinvV'_spec S hS] at hB_adj⟩
      have hginj : Function.Injective g := by
        intro y₁ y₂ heq
        have hf_eq := f.injective (congrArg Subtype.val heq)
        exact Subtype.ext (congrArg (fun a : V' ↦ a.1) hf_eq)
      have := Fintype.card_le_of_injective g hginj
      simpa only [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree] using this
    -- Count leaves `L' = {S | zeroFin ∈ S ∧ S ≠ z}` of `B_k` present in `U`.
    have hz_has0 : zeroFin ∈ z := by
      by_contra h0not
      let z' := insert zeroFin z
      have hz'_ne : z' ≠ z := fun h ↦ h0not (h ▸ Finset.mem_insert_self zeroFin z)
      have hz'_U : z' ∈ U := (hmemU_iff z').mpr hz'_ne
      have hz'_nonempty : z'.Nonempty := ⟨zeroFin, Finset.mem_insert_self _ _⟩
      have hmin : z'.min' hz'_nonempty = zeroFin := by
        refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) ?_
        rw [Finset.le_min'_iff]
        intro i _
        exact Fin.mk_le_mk.mpr (Nat.zero_le i.val)
      have her : z'.erase (z'.min' hz'_nonempty) = z := by
        rw [hmin]
        exact Finset.erase_insert h0not
      exact hz_notU (her ▸ hU_tree.erase_min'_mem z' hz'_U hz'_nonempty)
    let L0 : Finset (Finset (Fin k)) := Finset.univ.filter (fun S ↦ zeroFin ∈ S)
    have hL0_card : L0.card = 2 ^ (k - 1) := by
      have h1 := binomialTree_card_degree_eq (k := k) (j := 1) le_rfl (by omega)
      rw [← h1]
      congr 1
      ext S
      simp only [L0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h0
        have hne : S.Nonempty := ⟨zeroFin, h0⟩
        have hmin : S.min' hne = zeroFin := by
          refine le_antisymm (Finset.min'_le _ _ h0) ?_
          rw [Finset.le_min'_iff]
          intro i _
          exact Fin.mk_le_mk.mpr (Nat.zero_le i.val)
        rw [binomialTree_degree_nonempty hne, hmin]
      · intro hdeg
        by_cases hS : S = ∅
        · subst hS; rw [binomialTree_degree_empty] at hdeg; omega
        · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
          rw [binomialTree_degree_nonempty hne] at hdeg
          have hmin : S.min' hne = zeroFin := Fin.ext (by change (S.min' hne).val = 0; omega)
          exact hmin ▸ Finset.min'_mem S hne
    let L' : Finset (Finset (Fin k)) := L0.erase z
    have hL'_card : L'.card = 2 ^ (k - 1) - 1 := by
      have hzL0 : z ∈ L0 := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_has0⟩
      rw [Finset.card_erase_of_mem hzL0, hL0_card]
    -- Every `S ∈ L'` has `Tu.degree (invV' S) = 1`.
    have hL'_Tu_deg1 : ∀ S (hS : S ∈ L'),
        Tu.degree (invV' S (Finset.ne_of_mem_erase hS)).1 = 1 := by
      intro S hS
      have h0 : zeroFin ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hS)).2
      have hne : S.Nonempty := ⟨zeroFin, h0⟩
      have hmin : S.min' hne = zeroFin := by
        refine le_antisymm (Finset.min'_le _ _ h0) ?_
        rw [Finset.le_min'_iff]
        intro i _; exact Fin.mk_le_mk.mpr (Nat.zero_le i.val)
      have hBdeg : (binomialTree k).degree S = 1 := by
        rw [binomialTree_degree_nonempty hne, hmin]
      have hle1 := hdeg_Tu_le S (Finset.ne_of_mem_erase hS) hne.ne_empty
      rw [hBdeg] at hle1
      have hge1 : 1 ≤ Tu.degree (invV' S (Finset.ne_of_mem_erase hS)).1 := by
        have hne_u : (invV' S (Finset.ne_of_mem_erase hS)).1 ≠ u :=
          (invV' S (Finset.ne_of_mem_erase hS)).2
        obtain ⟨p⟩ := hTu_tree.connected (invV' S (Finset.ne_of_mem_erase hS)).1 u
        have hnotnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne_u
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨p.snd, (Tu.mem_neighborFinset _ _).mpr (p.adj_snd hnotnil)⟩
      omega
    -- Partition `L'` by whether `2 ≤ G.degree (invV' S)`.
    let Lge2 : Finset (Finset (Fin k)) :=
      L'.attach.filter (fun S ↦ 2 ≤ G.degree (invV' S.1 (Finset.ne_of_mem_erase S.2)).1) |>.image
        Subtype.val
    let Leq1 : Finset (Finset (Fin k)) :=
      L'.attach.filter (fun S ↦ G.degree (invV' S.1 (Finset.ne_of_mem_erase S.2)).1 = 1) |>.image
        Subtype.val
    have hL'_split : L'.card = Lge2.card + Leq1.card := by
      have hpart : L'.attach =
          L'.attach.filter (fun S ↦ 2 ≤ G.degree (invV' S.1 (Finset.ne_of_mem_erase S.2)).1) ∪
          L'.attach.filter (fun S ↦ G.degree (invV' S.1 (Finset.ne_of_mem_erase S.2)).1 = 1) := by
        ext S
        simp only [Finset.mem_attach, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        have hge1 : 1 ≤ G.degree (invV' S.1 (Finset.ne_of_mem_erase S.2)).1 := by
          have := SimpleGraph.degree_le_of_le (G := Tu) (H := G) hTuG
            (v := (invV' S.1 (Finset.ne_of_mem_erase S.2)).1)
          rw [hL'_Tu_deg1 S.1 S.2] at this
          exact this
        omega
      have hdisj : Disjoint
          (L'.attach.filter (fun S ↦ 2 ≤ G.degree (invV' S.1 (Finset.ne_of_mem_erase S.2)).1))
          (L'.attach.filter (fun S ↦ G.degree (invV' S.1 (Finset.ne_of_mem_erase S.2)).1 = 1)) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      rw [← Finset.card_attach (s := L'), hpart, Finset.card_union_of_disjoint hdisj]
      simp only [Lge2, Leq1, Finset.card_image_of_injective _ Subtype.val_injective]
    have hG_ge_tree : 2 ^ k - 1 ≤ G.edgeFinset.card := by
      have hTe : Tu.edgeFinset.card + 1 = 2 ^ k := by
        simpa only [Fintype.card_fin] using hTu_tree.card_edgeFinset
      have := Finset.card_le_card (SimpleGraph.edgeFinset_mono hTuG)
      omega
    have hpow_split : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have hk2 : k = (k - 2) + 2 := by omega
      conv_lhs => rw [hk2]
      rw [pow_add]; ring
    have hpow_half : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [hk1]
      rw [pow_succ]; ring
    -- Subcase 2a: `2 ^ (k - 2) ≤ Lge2.card`.
    by_cases hx_big : 2 ^ (k - 2) ≤ Lge2.card
    · let vertSet : Finset (Fin (2 ^ k)) :=
        Lge2.attach.image fun (S : {x // x ∈ Lge2}) ↦
          have hmem : S.1 ∈ L' := by
            obtain ⟨T, hT, heq⟩ := Finset.mem_image.mp S.2
            exact heq ▸ T.2
          (invV' S.1 (Finset.ne_of_mem_erase hmem)).1
      have hvert_card : vertSet.card = Lge2.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b hab
          dsimp only at hab
          have ha : a.1 ∈ L' := by
            obtain ⟨T, _, heq⟩ := Finset.mem_image.mp a.2
            exact heq ▸ T.2
          have hb : b.1 ∈ L' := by
            obtain ⟨T, _, heq⟩ := Finset.mem_image.mp b.2
            exact heq ▸ T.2
          exact Subtype.ext
            (hinv_inj a.1 (Finset.ne_of_mem_erase ha) b.1 (Finset.ne_of_mem_erase hb) hab)
      have hexcess := sum_degree_sub_le_twice_excess hTuG hTu_tree vertSet
      rw [Fintype.card_fin] at hexcess
      have hsum_ge : vertSet.card ≤ ∑ w ∈ vertSet, (G.degree w - Tu.degree w) := by
        calc vertSet.card = ∑ _w ∈ vertSet, 1 := by simp
          _ ≤ ∑ w ∈ vertSet, (G.degree w - Tu.degree w) := by
              refine Finset.sum_le_sum fun w hw ↦ ?_
              obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hw
              obtain ⟨T, hTf, hTS⟩ := Finset.mem_image.mp S.2
              have hT_deg2 : 2 ≤ G.degree (invV' T.1 (Finset.ne_of_mem_erase T.2)).1 :=
                (Finset.mem_filter.mp hTf).2
              have hT_Tu1 := hL'_Tu_deg1 T.1 T.2
              have hS_mem : S.1 ∈ L' := by
                obtain ⟨T', _, heq⟩ := Finset.mem_image.mp S.2
                exact heq ▸ T'.2
              have hval_eq :
                  (invV' S.1 (Finset.ne_of_mem_erase hS_mem)).1 =
                  (invV' T.1 (Finset.ne_of_mem_erase T.2)).1 := by
                have hsub : invV' S.1 (Finset.ne_of_mem_erase hS_mem) =
                    invV' T.1 (Finset.ne_of_mem_erase T.2) :=
                  f.injective ((hinvV'_spec S.1 (Finset.ne_of_mem_erase hS_mem)).trans
                    (hTS.symm.trans (hinvV'_spec T.1 (Finset.ne_of_mem_erase T.2)).symm))
                exact congrArg Subtype.val hsub
              dsimp only
              rw [hval_eq]
              omega
      omega
    -- Subcase 2b: `Lge2.card < 2 ^ (k - 2)`, so `2 ^ (k - 2) ≤ Leq1.card`.
    · have hLeq1_ge : 2 ^ (k - 2) ≤ Leq1.card := by omega
      -- Map each `S ∈ Leq1` to its parent `w = S.erase zeroFin` in `B_k`.
      let W : Finset (Finset (Fin k)) := Leq1.image (fun S ↦ S.erase zeroFin)
      have hW_card : W.card = Leq1.card := by
        refine Finset.card_image_of_injOn fun S₁ hS₁ S₂ hS₂ heq ↦ ?_
        have h01 : zeroFin ∈ S₁ := by
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₁
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase T.2)).2
        have h02 : zeroFin ∈ S₂ := by
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase T.2)).2
        rw [← Finset.insert_erase h01, ← Finset.insert_erase h02, heq]
      have hW_props : ∀ w ∈ W, zeroFin ∉ w ∧ w ≠ z ∧
          ∃ hne : w ≠ z, k ≤ G.degree (invV' w hne).1 := by
        intro w hw
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨T, hTf, hTS⟩ := Finset.mem_image.mp hS
        have hS_mem : S ∈ L' := hTS ▸ T.2
        have h0S : zeroFin ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hS_mem)).2
        have hSne : S.Nonempty := ⟨zeroFin, h0S⟩
        have hminS : S.min' hSne = zeroFin := by
          refine le_antisymm (Finset.min'_le _ _ h0S) ?_
          rw [Finset.le_min'_iff]; intro i _; exact Fin.mk_le_mk.mpr (Nat.zero_le i.val)
        have hnot0 : zeroFin ∉ S.erase zeroFin := Finset.notMem_erase _ _
        have hw_nez : S.erase zeroFin ≠ z := fun heq ↦ hnot0 (heq ▸ hz_has0)
        refine ⟨hnot0, hw_nez, hw_nez, ?_⟩
        have hS_nez : S ≠ z := Finset.ne_of_mem_erase hS_mem
        have hS_deg1 : G.degree (invV' S hS_nez).1 = 1 := by
          have hT1 := (Finset.mem_filter.mp hTf).2
          have : S = T.1 := hTS.symm
          subst this
          exact hT1
        have hadj_B : (binomialTree k).Adj S (S.erase zeroFin) := by
          rw [binomialTree_adj_iff]
          exact Or.inr (hminS ▸ isBinomialParent_erase_min' hSne)
        have hadj_Tv : Tv.Adj (invV' S hS_nez) (invV' (S.erase zeroFin) hw_nez) := by
          rw [← f.map_rel_iff, hinvV'_spec S hS_nez, hinvV'_spec (S.erase zeroFin) hw_nez]
          exact hadj_B
        have hadj_G : G.Adj (invV' S hS_nez).1 (invV' (S.erase zeroFin) hw_nez).1 := hTuG hadj_Tv
        exact degree_ge_of_adj_degOne_canBroadcast (k := k) (by omega) (Fintype.card_fin _)
          hS_deg1 hadj_G (canBroadcastIn_iff.mp hcan _)
      -- Exclude the (at most 2) degree-`k` vertices `{∅, {lastFin}}` from `W`.
      let Wmid : Finset (Finset (Fin k)) := W.filter (fun w ↦ (binomialTree k).degree w < k)
      have hWmid_card : 2 ^ (k - 2) - 2 ≤ Wmid.card := by
        have htop_sub : W.filter (fun w ↦ ¬ (binomialTree k).degree w < k) ⊆
            (Finset.univ : Finset (Finset (Fin k))).filter
              (fun w ↦ (binomialTree k).degree w = k) := by
          intro w hw
          have hge : k ≤ (binomialTree k).degree w := by
            have := (Finset.mem_filter.mp hw).2; omega
          have hle : (binomialTree k).degree w ≤ k := by
            by_cases hwe : w = ∅
            · subst hwe; rw [binomialTree_degree_empty]
            · have hne := Finset.nonempty_iff_ne_empty.mpr hwe
              rw [binomialTree_degree_nonempty hne]
              exact (w.min' hne).isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hle hge⟩
        have htop_le : (W.filter (fun w ↦ ¬ (binomialTree k).degree w < k)).card ≤ 2 := by
          calc _ ≤ ((Finset.univ : Finset (Finset (Fin k))).filter
                (fun w ↦ (binomialTree k).degree w = k)).card := Finset.card_le_card htop_sub
            _ = 2 := binomialTree_card_degree_top (by omega)
        have hadd := Finset.card_filter_add_card_filter_not
          (s := W) (p := fun w ↦ (binomialTree k).degree w < k)
        change Wmid.card +
          (W.filter (fun w ↦ ¬ (binomialTree k).degree w < k)).card = W.card at hadd
        omega
      -- Every `w ∈ Wmid` has `2 ≤ (binomialTree k).degree w < k`, `w ≠ ∅`, `w ≠ z`.
      have hWmid_deg : ∀ w ∈ Wmid, 2 ≤ (binomialTree k).degree w ∧ (binomialTree k).degree w < k ∧
          w ≠ ∅ := by
        intro w hw
        have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
        have hlt : (binomialTree k).degree w < k := (Finset.mem_filter.mp hw).2
        have hne_empty : w ≠ ∅ := by
          intro he; subst he; rw [binomialTree_degree_empty] at hlt; omega
        have hne : w.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_empty
        have hnot0 := (hW_props w hwW).1
        have hmin_pos : 0 < (w.min' hne).val := by
          by_contra h0
          have hmin0 : w.min' hne = zeroFin := Fin.ext (by change (w.min' hne).val = 0; omega)
          exact hnot0 (hmin0 ▸ Finset.min'_mem w hne)
        rw [binomialTree_degree_nonempty hne]
        exact ⟨by omega, by rwa [← binomialTree_degree_nonempty hne], hne_empty⟩
      -- Map `Wmid` injectively into `Fin (2^k)` and sum degree excess.
      let vertMid : Finset (Fin (2 ^ k)) :=
        Wmid.attach.image fun w ↦ (invV' w.1 (hW_props w.1 (Finset.mem_filter.mp w.2).1).2.1).1
      have hsum_excess :
          ∑ w ∈ Wmid, (k - (binomialTree k).degree w) ≤
          ∑ x ∈ vertMid, (G.degree x - Tu.degree x) := by
        have hbij : ∑ x ∈ vertMid, (G.degree x - Tu.degree x) =
            ∑ w ∈ Wmid.attach,
              (G.degree (invV' w.1 (hW_props w.1 (Finset.mem_filter.mp w.2).1).2.1).1 -
                Tu.degree (invV' w.1 (hW_props w.1 (Finset.mem_filter.mp w.2).1).2.1).1) := by
          refine Finset.sum_image fun a _ b _ hab ↦ Subtype.ext
            (hinv_inj a.1 (hW_props a.1 (Finset.mem_filter.mp a.2).1).2.1
              b.1 (hW_props b.1 (Finset.mem_filter.mp b.2).1).2.1 hab)
        rw [hbij, ← Finset.sum_attach (s := Wmid) (f := fun w ↦ k - (binomialTree k).degree w)]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        have hwW := (Finset.mem_filter.mp w.2).1
        have hne_z := (hW_props w.1 hwW).2.1
        obtain ⟨_, hGk⟩ := (hW_props w.1 hwW).2.2
        have hTu_le := hdeg_Tu_le w.1 hne_z (hWmid_deg w.1 w.2).2.2
        omega
      -- Group `Wmid` by degree `i ∈ {2, ..., k - 1}` and apply the closed-form sum identity.
      let xDeg : ℕ → ℕ := fun i ↦ (Wmid.filter (fun w ↦ (binomialTree k).degree w = i)).card
      have hxDeg_le : ∀ i, 2 ≤ i → i < k → xDeg i ≤ 2 ^ (k - i) := by
        intro i hi2 hik
        calc xDeg i ≤ ((Finset.univ : Finset (Finset (Fin k))).filter
              (fun w ↦ (binomialTree k).degree w = i)).card :=
              Finset.card_le_card fun w hw ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
          _ = 2 ^ (k - i) := binomialTree_card_degree_eq (by omega) hik
      have hpart : Wmid = (Finset.Ico 2 k).biUnion
          (fun i ↦ Wmid.filter (fun w ↦ (binomialTree k).degree w = i)) := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
        exact ⟨fun hw ↦ let ⟨h2, hlt, _⟩ := hWmid_deg w hw
          ⟨(binomialTree k).degree w, ⟨h2, hlt⟩, hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
      have hpart_disj : Set.PairwiseDisjoint (Finset.Ico 2 k : Set ℕ)
          (fun i ↦ Wmid.filter (fun w ↦ (binomialTree k).degree w = i)) := by
        intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsum_xDeg : ∑ i ∈ Finset.Ico 2 k, xDeg i = Wmid.card := by
        conv_rhs => rw [hpart]
        rw [Finset.card_biUnion hpart_disj]
      have hsum_grouped :
          ∑ w ∈ Wmid, (k - (binomialTree k).degree w) =
          ∑ i ∈ Finset.Ico 2 k, xDeg i * (k - i) := by
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion hpart_disj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hconst : ∀ w ∈ Wmid.filter (fun w ↦ (binomialTree k).degree w = i),
            k - (binomialTree k).degree w = k - i := fun w hw ↦ by
          rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hsum_balance :
          (∑ i ∈ Finset.Ico 2 k, xDeg i * (k - i)) + (∑ i ∈ Finset.Ico 2 k, xDeg i * (i - 2)) =
          (k - 2) * Wmid.card := by
        rw [← Finset.sum_add_distrib, ← hsum_xDeg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hi2, hik⟩ := Finset.mem_Ico.mp hi
        have hsum_k : (k - i) + (i - 2) = k - 2 := by omega
        calc xDeg i * (k - i) + xDeg i * (i - 2)
            = xDeg i * ((k - i) + (i - 2)) := by ring
          _ = (k - 2) * xDeg i := by rw [hsum_k, mul_comm]
      have hpenalty_le :
          ∑ i ∈ Finset.Ico 2 k, xDeg i * (i - 2) ≤ 2 ^ (k - 1) - 2 * (k - 1) := by
        have h1 : ∑ i ∈ Finset.Ico 2 k, xDeg i * (i - 2) ≤
            ∑ i ∈ Finset.Ico 2 k, 2 ^ (k - i) * (i - 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hi2, hik⟩ := Finset.mem_Ico.mp hi
          exact Nat.mul_le_mul_right _ (hxDeg_le i hi2 hik)
        have h2 : ∑ i ∈ Finset.Ico 2 k, 2 ^ (k - i) * (i - 2) =
            2 * ∑ r ∈ Finset.range (k - 2), r * 2 ^ (k - 3 - r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun i _ ↦ i - 2) ?_ ?_ ?_ ?_
          · intro i hi
            obtain ⟨hi2, hik⟩ := Finset.mem_Ico.mp hi
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_Ico.mp hi₁).1
            have h2 := (Finset.mem_Ico.mp hi₂).1
            omega
          · intro r hr
            have hrl := Finset.mem_range.mp hr
            exact ⟨r + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i hi
            obtain ⟨hi2, hik⟩ := Finset.mem_Ico.mp hi
            have hexp : k - i = (k - 3 - (i - 2)) + 1 := by omega
            rw [hexp, pow_succ]
            ring
        have h3 := sum_mul_two_pow_sub (k - 3)
        have hkm : k - 3 + 1 = k - 2 := by omega
        rw [hkm] at h3
        have hpow_k1 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := hpow_half.symm
        omega
      have hexcess := sum_degree_sub_le_twice_excess hTuG hTu_tree vertMid
      rw [Fintype.card_fin] at hexcess
      have hlower_alg : (k - 2) * (2 ^ (k - 2) - 2) ≤ (k - 2) * Wmid.card :=
        Nat.mul_le_mul_left _ hWmid_card
      have hpow_ge8 : 8 ≤ 2 ^ (k - 2) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hfinal_step : 2 ^ (k - 2) ≤ ∑ i ∈ Finset.Ico 2 k, xDeg i * (k - i) := by
        have h1 : (k - 2) * (2 ^ (k - 2) - 2) = (k - 2) * 2 ^ (k - 2) - 2 * (k - 2) := by
          rw [Nat.mul_sub_left_distrib]
          ring_nf
        have h2 : 2 ^ (k - 1) + 2 ^ (k - 2) = 3 * 2 ^ (k - 2) := by omega
        have h3 : 3 * 2 ^ (k - 2) ≤ (k - 2) * 2 ^ (k - 2) :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 : 2 * (k - 2) ≤ 2 * (k - 1) := by omega
        have h5 : 2 * (k - 1) ≤ 2 ^ (k - 1) := by
          have := sum_mul_two_pow_sub (k - 3)
          have hkm : k - 3 + 1 = k - 2 := by omega
          rw [hkm] at this
          omega
        omega
      omega

/-- **Theorem 1.4** (`thm:lower-bound`, `main.tex:290-293`):
for every `k ≥ 1` and `n = 2^k`, every `n`-node graph with broadcast time at most `k + 1` has at
least `(9 / 8) · n - O(1)` edges (with explicit constant `C = 3`). -/
theorem lower_bound_one_relaxed_edges :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ (G : SimpleGraph (Fin (2 ^ k))),
      broadcastTime G ≤ ((k + 1 : ℕ) : ℕ∞) →
      (9 / 8 : ℝ) * (2 ^ k : ℝ) - C ≤ (G.edgeSet.ncard : ℝ) := by
  classical
  refine ⟨3, fun k hk G hb ↦ ?_⟩
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [hncard]
  by_cases hk5 : 5 ≤ k
  · have hnat := lower_bound_one_relaxed_edges_explicit hk5 G hb
    have hcast : (9 : ℝ) * (2 ^ k : ℝ) ≤ 8 * (G.edgeFinset.card : ℝ) + 8 := by exact_mod_cast hnat
    linarith
  · have hcan : CanBroadcastIn G (k + 1) := broadcastTime_le_coe_iff.mp hb
    have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
    have hconn := card_sub_one_le_ncard_edgeSet_of_canBroadcastIn hcan
    rw [Fintype.card_fin, hncard] at hconn
    have hpow_le : 2 ^ k ≤ 16 := by
      calc 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 16 := by norm_num
    have hcast1 : (2 ^ k : ℝ) - 1 ≤ (G.edgeFinset.card : ℝ) := by
      have : (2 ^ k - 1 : ℕ) ≤ G.edgeFinset.card := hconn
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hcast' : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast'
      exact hcast'
    have hcast2 : (2 ^ k : ℝ) ≤ 16 := by exact_mod_cast hpow_le
    linarith

/-- Consequence of **Theorem 1.4** (`main.tex:295`): the 1-relaxed overhead at `n = 2^k` satisfies
`h(2^k, 1) ≥ 2^k / 8 - O(1)` (in fact `h(2^k, 1) ≥ 2^(k - 3)` for all `k ≥ 5`). -/
theorem lower_bound_one_relaxed_overhead :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (2 ^ k : ℝ) / 8 - C ≤ (broadcastOverhead (2 ^ k) 1 : ℝ) := by
  classical
  refine ⟨2, fun k hk ↦ ?_⟩
  by_cases hk5 : 5 ≤ k
  · have hpow : 2 ^ k = 8 * 2 ^ (k - 3) := by
      have hk3 : k = (k - 3) + 3 := by omega
      conv_lhs => rw [hk3]
      rw [pow_add]; ring
    have hmin_ge : 9 * 2 ^ (k - 3) - 1 ≤ minBroadcastEdges (2 ^ k) 1 := by
      refine le_minBroadcastEdges fun G hGb ↦ ?_
      have hclog : Nat.clog 2 (2 ^ k) = k := Nat.clog_pow 2 k (by decide)
      rw [hclog] at hGb
      have hnat := lower_bound_one_relaxed_edges_explicit hk5 G hGb
      have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      rw [hncard]
      omega
    have hdecomp := minBroadcastEdges_eq_add_overhead (Nat.one_le_two_pow (n := k)) 1
    have hov : 2 ^ (k - 3) ≤ broadcastOverhead (2 ^ k) 1 := by omega
    have hcast1 : (2 ^ (k - 3) : ℝ) ≤ (broadcastOverhead (2 ^ k) 1 : ℝ) := by exact_mod_cast hov
    have hcast2 : (2 ^ k : ℝ) = 8 * (2 ^ (k - 3) : ℝ) := by exact_mod_cast hpow
    linarith
  · have hpow_le : 2 ^ k ≤ 16 := by
      calc 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 16 := by norm_num
    have hcast : (2 ^ k : ℝ) ≤ 16 := by exact_mod_cast hpow_le
    have hnn : (0 : ℝ) ≤ (broadcastOverhead (2 ^ k) 1 : ℝ) := Nat.cast_nonneg _
    linarith

end Papers.arxiv_2607_07260

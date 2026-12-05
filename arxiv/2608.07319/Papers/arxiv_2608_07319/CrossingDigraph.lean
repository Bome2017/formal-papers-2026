module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Eulerian
public import Papers.arxiv_2608_07319.ArcStateDigraph

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Chen, Jinbo Geng, Zerui Wu,
   "Reachability under arc crossing changes", arXiv:2608.07319,
   https://arxiv.org/abs/2608.07319v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Coordinate Shifts, Hamming Layers, and the Crossing Digraph $D_\delta$

This module formalizes the Hamming-layer preliminaries and the crossing digraph $D_\delta$ from
Subsection 3.3 of Bo Chen, Jinbo Geng, and Zerui Wu,
*Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`):
coordinate shifts $\delta_S$, difference supports, Hamming layers $L_k$ relative to a reference
state $\delta$, selected undercrossings $\mathrm{Sel}(\delta_S)$, and the crossing digraph
$D_\delta$ with looplessness, exact indegree and outdegree $2$, degree balance, connected
underlying simple graph, and strong connectivity on R1-reduced shadows.

## Main declarations

* `Papers.arxiv_2608_07319.deltaShift`,
  `Papers.arxiv_2608_07319.diffSupport`,
  `Papers.arxiv_2608_07319.hammingLayer`,
  `Papers.arxiv_2608_07319.hammingLayerFinset`,
  `Papers.arxiv_2608_07319.deltaShift_insert_erase`,
  `Papers.arxiv_2608_07319.deltaShift_union_pair`,
  `Papers.arxiv_2608_07319.deltaShift_union_triple_to_singleton`,
  `Papers.arxiv_2608_07319.KnotShadow.mem_selectedSet_deltaShift_iff`.
* `Papers.arxiv_2608_07319.KnotShadow.crossingDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.isLoopless_crossingDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.crossingDigraph_adj_iff_outNeighbors`,
  `Papers.arxiv_2608_07319.KnotShadow.crossingDigraph_adj_iff_inNeighbors`,
  `Papers.arxiv_2608_07319.KnotShadow.outNeighborSet_crossingDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.inNeighborSet_crossingDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.outDegree_crossingDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.inDegree_crossingDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.isBalanced_crossingDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.connected_toSimpleGraphInclusive_crossingDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.isStronglyConnected_crossingDigraph`.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (`\label{sec:non-source-scc}`, lines 594–632 and 671–690):
  * Hamming layers $\delta_S$ and $L_k$ (lines 597–608): `deltaShift`, `diffSupport`,
    `hammingLayer`, `hammingLayerFinset`, `hammingLayer_zero`, `hammingLayer_self`,
    `KnotShadow.mem_selectedSet_deltaShift_iff`.
  * Crossing digraph $D_\delta$ and `\label{eq:crossing-digraph-degrees}` (lines 619–632 and
    671–690): `KnotShadow.crossingDigraph`, `KnotShadow.isLoopless_crossingDigraph`,
    `KnotShadow.crossingDigraph_adj_iff_outNeighbors`,
    `KnotShadow.crossingDigraph_adj_iff_inNeighbors`,
    `KnotShadow.outNeighborSet_crossingDigraph`, `KnotShadow.inNeighborSet_crossingDigraph`,
    `KnotShadow.outDegree_crossingDigraph`, `KnotShadow.inDegree_crossingDigraph`,
    `KnotShadow.isBalanced_crossingDigraph`,
    `KnotShadow.connected_toSimpleGraphInclusive_crossingDigraph`,
    `KnotShadow.isStronglyConnected_crossingDigraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-! ### Part 1: Coordinate Shifts `δ_S`, Difference Supports, and Hamming Layers `L_k` -/

section HammingLayers
variable {s : ℕ}

/-- Binary state $\delta_S = \delta + \sum_{i \in S} e_i \in (\mathbb{Z}/2\mathbb{Z})^s$ obtained
from a reference state $\delta$ by switching the crossing coordinates in $S$. -/
def deltaShift (δ : Fin s → ZMod 2) (S : Finset (Fin s)) : Fin s → ZMod 2 :=
  δ + ∑ i ∈ S, Pi.single i 1
theorem deltaShift_def (δ : Fin s → ZMod 2) (S : Finset (Fin s)) :
    deltaShift δ S = δ + ∑ i ∈ S, Pi.single i 1 := by rfl
@[simp, grind =] theorem deltaShift_apply (δ : Fin s → ZMod 2) (S : Finset (Fin s)) (i : Fin s) :
    deltaShift δ S i = δ i + if i ∈ S then 1 else 0 := by
  rw [deltaShift_def, Pi.add_apply, Finset.sum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq]
@[simp] theorem deltaShift_empty (δ : Fin s → ZMod 2) : deltaShift δ ∅ = δ := by ext i; simp
@[simp] theorem deltaShift_univ (δ : Fin s → ZMod 2) :
    deltaShift δ Finset.univ = δ + allOnesState s := by ext i; simp

/-- Shifting $\delta$ by a singleton $\{i\}$ adds the $i$-th standard basis vector. -/
theorem deltaShift_singleton (δ : Fin s → ZMod 2) (i : Fin s) :
    deltaShift δ {i} = δ + Pi.single i 1 := by ext j; simp [Pi.single_apply]

/-- Set of crossing coordinates $\{i \in \mathrm{Fin}\, s \mid \alpha_i \ne \delta_i\}$ on
which a binary state $\alpha$ differs from a reference state $\delta$. -/
def diffSupport (δ α : Fin s → ZMod 2) : Finset (Fin s) :=
  Finset.univ.filter fun i ↦ α i ≠ δ i
theorem diffSupport_def (δ α : Fin s → ZMod 2) :
    diffSupport δ α = Finset.univ.filter fun i ↦ α i ≠ δ i := by rfl
@[simp, grind =] theorem mem_diffSupport_iff {δ α : Fin s → ZMod 2} {i : Fin s} :
    i ∈ diffSupport δ α ↔ α i ≠ δ i := by simp [diffSupport_def]
@[simp] theorem diffSupport_self (δ : Fin s → ZMod 2) : diffSupport δ δ = ∅ := by ext i; simp

/-- Symmetry of the coordinate difference support `diffSupport`. -/
theorem diffSupport_comm (δ α : Fin s → ZMod 2) : diffSupport δ α = diffSupport α δ := by
  ext i; simp [ne_comm]

@[simp] theorem diffSupport_add_allOnesState (δ : Fin s → ZMod 2) :
    diffSupport δ (δ + allOnesState s) = Finset.univ := by
  ext i
  simp only [mem_diffSupport_iff, Pi.add_apply, allOnesState_apply, Finset.mem_univ, iff_true]
  rcases zmod2_eq_zero_or_one (δ i) with h | h <;> rw [h] <;> decide

/-- Shifting $\delta$ by `diffSupport δ α` recovers $\alpha$. -/
@[simp] theorem deltaShift_diffSupport (δ α : Fin s → ZMod 2) :
    deltaShift δ (diffSupport δ α) = α := by
  ext i; simp only [deltaShift_apply, mem_diffSupport_iff]
  rcases zmod2_eq_zero_or_one (δ i) with hδ | hδ <;>
    rcases zmod2_eq_zero_or_one (α i) with hα | hα <;> simp [hδ, hα, zmod2_one_add_one]

/-- The difference support of `deltaShift δ S` relative to $\delta$ is $S$. -/
@[simp] theorem diffSupport_deltaShift (δ : Fin s → ZMod 2) (S : Finset (Fin s)) :
    diffSupport δ (deltaShift δ S) = S := by
  ext i; rw [mem_diffSupport_iff, deltaShift_apply]
  by_cases hi : i ∈ S <;> rcases zmod2_eq_zero_or_one (δ i) with hδ | hδ <;>
    simp [hi, hδ, zmod2_one_add_one]

/-- For every reference state $\delta$, `deltaShift δ` is injective on `Finset (Fin s)`. -/
theorem deltaShift_injective (δ : Fin s → ZMod 2) : Function.Injective (deltaShift δ) :=
  fun _ _ h ↦ by simpa using congrArg (diffSupport δ) h
@[simp] theorem deltaShift_inj {δ : Fin s → ZMod 2} {S T : Finset (Fin s)} :
    deltaShift δ S = deltaShift δ T ↔ S = T := (deltaShift_injective δ).eq_iff

/-- Coordinate-sum formula for `deltaShift δ S` in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem sum_deltaShift (δ : Fin s → ZMod 2) (S : Finset (Fin s)) :
    (∑ i : Fin s, deltaShift δ S i) = (∑ i : Fin s, δ i) + (S.card : ZMod 2) := by
  simp_rw [deltaShift_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Replacing $i \in S$ by $j \notin S$ in $\delta_S$ performs
`arcChangeState (deltaShift δ S) i j`. -/
theorem deltaShift_insert_erase {δ : Fin s → ZMod 2} {S : Finset (Fin s)} {i j : Fin s}
    (hi : i ∈ S) (hj : j ∉ S) :
    deltaShift δ (insert j (S.erase i)) = arcChangeState (deltaShift δ S) i j := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  ext x
  simp only [deltaShift_apply, arcChangeState_apply, Finset.mem_insert, Finset.mem_erase]
  by_cases hxi : x = i
  · subst hxi; simp [hi, hij, add_assoc, zmod2_one_add_one]
  · by_cases hxj : x = j
    · subst hxj; simp [hj, hij.symm]
    · simp [hxi, hxj]

/-- Adjoining two distinct elements $a, c \notin S$ to $\delta_S$ performs
`arcChangeState (deltaShift δ S) a c`. -/
theorem deltaShift_union_pair {δ : Fin s → ZMod 2} {S : Finset (Fin s)} {a c : Fin s}
    (ha : a ∉ S) (hc : c ∉ S) (hac : a ≠ c) :
    deltaShift δ (S ∪ {a, c}) = arcChangeState (deltaShift δ S) a c := by
  ext x
  simp only [deltaShift_apply, arcChangeState_apply, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hxa : x = a
  · subst hxa; simp [ha, hac]
  · by_cases hxc : x = c
    · subst hxc; simp [hc, hac.symm]
    · simp [hxa, hxc]

/-- Switching $a$ and $c$ in $\delta_{T \cup \{a, b, c\}}$ for distinct $a, b, c$ with
$a, c \notin T$ yields $\delta_{T \cup \{b\}}$. -/
theorem deltaShift_union_triple_to_singleton {δ : Fin s → ZMod 2} {T : Finset (Fin s)}
    {a b c : Fin s} (ha : a ∉ T) (hc : c ∉ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    arcChangeState (deltaShift δ (T ∪ {a, b, c})) a c = deltaShift δ (T ∪ {b}) := by
  ext x
  rw [arcChangeState_apply, deltaShift_apply, deltaShift_apply]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxa : x = a
  · subst hxa; simp [ha, hab, hac, add_assoc, zmod2_one_add_one]
  · by_cases hxc : x = c
    · subst hxc; simp [hc, hac.symm, hbc.symm, add_assoc, zmod2_one_add_one]
    · simp [hxa, hxc]

/-- Difference support relative to the complementary state $\delta + \mathbf{1}$. -/
theorem diffSupport_add_allOnesState_left (δ α : Fin s → ZMod 2) :
    diffSupport (δ + allOnesState s) α = (diffSupport δ α)ᶜ := by
  ext i
  rw [Finset.mem_compl, mem_diffSupport_iff, mem_diffSupport_iff, Pi.add_apply, allOnesState_apply]
  rcases zmod2_eq_zero_or_one (δ i) with hδ | hδ <;>
    rcases zmod2_eq_zero_or_one (α i) with hα | hα <;>
    simp [hδ, hα, zmod2_one_add_one]

/-- The $k$-th Hamming layer $L_k = \{\alpha \in (\mathbb{Z}/2\mathbb{Z})^s \mid
|\{i \mid \alpha_i \ne \delta_i\}| = k\}$ relative to a reference state $\delta$. -/
def hammingLayer (δ : Fin s → ZMod 2) (k : ℕ) : Set (Fin s → ZMod 2) :=
  {α | (diffSupport δ α).card = k}
theorem hammingLayer_def (δ : Fin s → ZMod 2) (k : ℕ) :
    hammingLayer δ k = {α | (diffSupport δ α).card = k} := by rfl
@[simp, grind =] theorem mem_hammingLayer_iff {δ α : Fin s → ZMod 2} {k : ℕ} :
    α ∈ hammingLayer δ k ↔ (diffSupport δ α).card = k := .rfl

/-- Finite-set form of the $k$-th Hamming layer $L_k$ relative to $\delta$. -/
def hammingLayerFinset (δ : Fin s → ZMod 2) (k : ℕ) : Finset (Fin s → ZMod 2) :=
  Finset.univ.filter fun α ↦ (diffSupport δ α).card = k
theorem hammingLayerFinset_def (δ : Fin s → ZMod 2) (k : ℕ) :
    hammingLayerFinset δ k = Finset.univ.filter fun α ↦ (diffSupport δ α).card = k := by rfl
@[simp, grind =] theorem mem_hammingLayerFinset_iff {δ α : Fin s → ZMod 2} {k : ℕ} :
    α ∈ hammingLayerFinset δ k ↔ (diffSupport δ α).card = k := by simp [hammingLayerFinset_def]
@[simp] theorem coe_hammingLayerFinset (δ : Fin s → ZMod 2) (k : ℕ) :
    (hammingLayerFinset δ k : Set (Fin s → ZMod 2)) = hammingLayer δ k := by ext α; simp

/-- A binary state $\alpha$ lies in `hammingLayer δ k` iff $\alpha = \delta_S$ for some
$k$-element subset $S \subseteq \mathrm{Fin}\, s$. -/
theorem mem_hammingLayer_iff_exists_finset {δ α : Fin s → ZMod 2} {k : ℕ} :
    α ∈ hammingLayer δ k ↔ ∃ S : Finset (Fin s), S.card = k ∧ α = deltaShift δ S := by
  refine ⟨fun h ↦ ⟨diffSupport δ α, h, (deltaShift_diffSupport δ α).symm⟩, ?_⟩
  rintro ⟨S, hS, rfl⟩
  rw [mem_hammingLayer_iff, diffSupport_deltaShift, hS]

/-- The shifted state $\delta_S$ lies in `hammingLayer δ k` iff $|S| = k$. -/
theorem deltaShift_mem_hammingLayer_iff {δ : Fin s → ZMod 2} {S : Finset (Fin s)} {k : ℕ} :
    deltaShift δ S ∈ hammingLayer δ k ↔ S.card = k := by
  rw [mem_hammingLayer_iff, diffSupport_deltaShift]

@[simp]
theorem hammingLayer_zero (δ : Fin s → ZMod 2) : hammingLayer δ 0 = {δ} := by
  ext α
  rw [mem_hammingLayer_iff_exists_finset, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨∅, Finset.card_empty, by rw [h, deltaShift_empty]⟩⟩
  rintro ⟨S, hS, rfl⟩
  rw [Finset.card_eq_zero.mp hS, deltaShift_empty]

@[simp] theorem hammingLayer_self (δ : Fin s → ZMod 2) :
    hammingLayer δ s = {δ + allOnesState s} := by
  ext α; rw [mem_hammingLayer_iff_exists_finset, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨Finset.univ, Finset.card_fin s, by rw [h, deltaShift_univ]⟩⟩
  rintro ⟨S, hS, rfl⟩
  rw [Finset.eq_univ_of_card S (by simpa using hS), deltaShift_univ]

/-- Whenever $k \le s$, the $k$-th Hamming layer `hammingLayer δ k` is nonempty. -/
theorem hammingLayer_nonempty_of_le (δ : Fin s → ZMod 2) {k : ℕ} (hk : k ≤ s) :
    (hammingLayer δ k).Nonempty := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin s)))
    (by simpa using hk)
  exact ⟨deltaShift δ S, deltaShift_mem_hammingLayer_iff.mpr hS⟩

/-- Every state in `hammingLayer δ k` has coordinate sum `(∑ i, δ i) + k` in
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem sum_eq_of_mem_hammingLayer {δ α : Fin s → ZMod 2} {k : ℕ} (hα : α ∈ hammingLayer δ k) :
    (∑ i : Fin s, α i) = (∑ i : Fin s, δ i) + (k : ZMod 2) := by
  obtain ⟨S, rfl, rfl⟩ := mem_hammingLayer_iff_exists_finset.mp hα; exact sum_deltaShift δ S

/-- Switching two distinct crossings $i \ne j$ in $\delta$ produces a state in `hammingLayer δ 2`.
-/
theorem arcChangeState_mem_hammingLayer_two (δ : Fin s → ZMod 2) {i j : Fin s} (hij : i ≠ j) :
    arcChangeState δ i j ∈ hammingLayer δ 2 := by
  have hsh : arcChangeState δ i j = deltaShift δ {i, j} := by
    simpa using (deltaShift_union_pair (δ := δ) (S := ∅) (Finset.notMem_empty i)
      (Finset.notMem_empty j) hij).symm
  rw [hsh, deltaShift_mem_hammingLayer_iff, Finset.card_pair hij]

/-- Layer duality between $\delta$ and $\delta + \mathbf{1}$: for $k \le s$, `hammingLayer`
indices reflect via $k \mapsto s - k$. -/
theorem mem_hammingLayer_add_allOnesState_iff {δ α : Fin s → ZMod 2} {k : ℕ} (hk : k ≤ s) :
    α ∈ hammingLayer (δ + allOnesState s) k ↔ α ∈ hammingLayer δ (s - k) := by
  rw [mem_hammingLayer_iff, mem_hammingLayer_iff, diffSupport_add_allOnesState_left,
    Finset.card_compl, Fintype.card_fin]
  have hle : (diffSupport δ α).card ≤ s := by simpa using (diffSupport δ α).card_le_univ
  omega

end HammingLayers

namespace KnotShadow
section SelectedSetDeltaShift
variable {s : ℕ} (G : KnotShadow s)

private lemma underOcc_deltaShift_of_mem (δ : Fin s → ZMod 2) {S : Finset (Fin s)} {i : Fin s}
    (hi : i ∈ S) : G.underOcc (deltaShift δ S) i = G.overOcc δ i := by
  rw [underOcc_def, overOcc_def, deltaShift_apply]; simp only [hi, ↓reduceIte]
  rcases zmod2_eq_zero_or_one (δ i) with h | h <;> simp [h, zmod2_one_add_one]

private lemma underOcc_deltaShift_of_notMem (δ : Fin s → ZMod 2) {S : Finset (Fin s)} {i : Fin s}
    (hi : i ∉ S) : G.underOcc (deltaShift δ S) i = G.underOcc δ i := by
  rw [underOcc_def, underOcc_def, deltaShift_apply]; simp only [hi, ↓reduceIte, add_zero]

/-- Characterization of selected undercrossing positions in a shifted state $\delta_S$:
position $r$ lies in $\mathrm{Sel}(\delta_S)$ iff membership of $w_r$ in $S$ is opposite to
membership of $r$ in $\mathrm{Sel}(\delta)$. -/
theorem mem_selectedSet_deltaShift_iff (δ : Fin s → ZMod 2) (S : Finset (Fin s))
    (r : Fin (2 * s)) :
    r ∈ G.selectedSet (deltaShift δ S) ↔ (G.word r ∈ S ↔ r ∉ G.selectedSet δ) := by
  set i := G.word r
  rw [G.mem_selectedSet_iff, G.mem_selectedSet_iff]
  by_cases hi : i ∈ S
  · rw [G.underOcc_deltaShift_of_mem δ hi]
    simp only [hi, true_iff]
    rcases (G.word_eq_iff_eq_underOcc_or_overOcc δ r i).mp rfl with hr | hr
    · simp [hr, G.underOcc_ne_overOcc δ i]
    · simp [hr, (G.underOcc_ne_overOcc δ i).symm]
  · rw [G.underOcc_deltaShift_of_notMem δ hi]
    simp only [i, hi, false_iff, not_not]

end SelectedSetDeltaShift

/-! ### Part 2: Crossing Digraph `D_δ`, Degree Balance, and Strong Connectivity -/

section CrossingDigraph
variable {s : ℕ}

private lemma cyclicForwardDist_finRotate_self {m : ℕ} (hm : 2 ≤ m) (r : Fin m) :
    cyclicForwardDist r (finRotate m r) = 1 := by
  have hr := r.isLt
  rw [cyclicForwardDist_eq_ite]
  have hrot := Fin.coe_finRotate_eq_ite r
  split_ifs with hle <;> rw [Fin.le_def, hrot] at hle <;> rw [hrot] <;>
    split_ifs at hle ⊢ <;> omega

private lemma cyclicForwardDist_finRotate_two {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    cyclicForwardDist r (finRotate m (finRotate m r)) = 2 := by
  set r₁ := finRotate m r
  set r₂ := finRotate m r₁
  have hr := r.isLt
  have hr₁ := Fin.coe_finRotate_eq_ite r
  have hr₂ := Fin.coe_finRotate_eq_ite r₁
  rw [cyclicForwardDist_eq_ite]
  split_ifs with hle <;> rw [Fin.le_def] at hle <;> rw [hr₂] at hle ⊢ <;>
    rw [hr₁] at hle ⊢ <;> split_ifs at hle ⊢ <;> omega

private lemma finRotate_finRotate_ne_self {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    finRotate m (finRotate m r) ≠ r := by
  intro h
  have hd := cyclicForwardDist_finRotate_two hm r
  rw [h, cyclicForwardDist_self] at hd
  omega

private lemma finRotate_ne_finRotate_symm {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    finRotate m r ≠ (finRotate m).symm r := by
  intro h
  have h' := congrArg (finRotate m) h
  rw [Equiv.apply_symm_apply] at h'
  exact finRotate_finRotate_ne_self hm r h'

private lemma markedWord_eq_O_iff_eq_overOcc (G : KnotShadow s) (δ : Fin s → ZMod 2)
    (r : Fin (2 * s)) (i : Fin s) :
    G.markedWord δ r = (.O, i) ↔ r = G.overOcc δ i := by
  rw [G.markedWord_eq_O_iff]
  refine ⟨fun ⟨hr, hw⟩ ↦ ?_,
    fun h ↦ ⟨h ▸ G.overOcc_notMem_selectedSet δ i, h ▸ G.word_overOcc δ i⟩⟩
  rcases (G.word_eq_iff_eq_underOcc_or_overOcc δ r i).mp hw with hu | ho
  · exact (hr (hu ▸ G.underOcc_mem_selectedSet δ i)).elim
  · exact ho

private lemma markedWord_eq_U_iff_eq_underOcc (G : KnotShadow s) (δ : Fin s → ZMod 2)
    (r : Fin (2 * s)) (j : Fin s) :
    G.markedWord δ r = (.U, j) ↔ r = G.underOcc δ j := by
  rw [G.markedWord_eq_U_iff]
  refine ⟨fun ⟨hr, hw⟩ ↦ ?_,
    fun h ↦ ⟨h ▸ G.underOcc_mem_selectedSet δ j, h ▸ G.word_underOcc δ j⟩⟩
  rw [G.mem_selectedSet_iff δ r, hw] at hr
  exact hr

private lemma notMem_selectedSet_iff_eq_overOcc_word (G : KnotShadow s) (δ : Fin s → ZMod 2)
    (r : Fin (2 * s)) :
    r ∉ G.selectedSet δ ↔ r = G.overOcc δ (G.word r) := by
  have h := G.mem_selectedSet_iff (δ + allOnesState s) r
  rwa [G.selectedSet_add_allOnesState, Finset.mem_compl, G.underOcc_add_allOnesState] at h

/-- The **crossing digraph** $D_\delta$ of a knot shadow $G$ relative to a binary state
$\delta$, with vertex set $\mathrm{Fin}\, s$ and a directed arc $i \to j$ whenever
$\mathrm{O}_i$ and $\mathrm{U}_j$ are cyclically adjacent in the marked occurrence word
$W_\delta$. -/
def crossingDigraph (G : KnotShadow s) (δ : Fin s → ZMod 2) : Digraph (Fin s) where
  Adj i j := ∃ r : Fin (2 * s),
    (G.markedWord δ r = (.O, i) ∧ G.markedWord δ (finRotate (2 * s) r) = (.U, j)) ∨
    (G.markedWord δ (finRotate (2 * s) r) = (.O, i) ∧ G.markedWord δ r = (.U, j))
theorem crossingDigraph_def (G : KnotShadow s) (δ : Fin s → ZMod 2) :
    G.crossingDigraph δ = ⟨fun i j ↦ ∃ r : Fin (2 * s),
      (G.markedWord δ r = (.O, i) ∧ G.markedWord δ (finRotate (2 * s) r) = (.U, j)) ∨
      (G.markedWord δ (finRotate (2 * s) r) = (.O, i) ∧ G.markedWord δ r = (.U, j))⟩ := by rfl
@[simp, grind =] theorem crossingDigraph_adj (G : KnotShadow s) (δ : Fin s → ZMod 2)
    (i j : Fin s) :
    (G.crossingDigraph δ).Adj i j ↔ ∃ r : Fin (2 * s),
      (G.markedWord δ r = (.O, i) ∧ G.markedWord δ (finRotate (2 * s) r) = (.U, j)) ∨
      (G.markedWord δ (finRotate (2 * s) r) = (.O, i) ∧ G.markedWord δ r = (.U, j)) := .rfl

/-- Computable decidability of adjacency in `G.crossingDigraph δ`. -/
instance instDecidableRelCrossingDigraphAdj (G : KnotShadow s) (δ : Fin s → ZMod 2) :
    DecidableRel (G.crossingDigraph δ).Adj := fun i j ↦
  decidable_of_iff
    (∃ r : Fin (2 * s),
      (((G.diagram δ).over r = true ∧ G.word r = i) ∧
        ((G.diagram δ).over (finRotate (2 * s) r) = false ∧ G.word (finRotate (2 * s) r) = j)) ∨
      (((G.diagram δ).over (finRotate (2 * s) r) = true ∧ G.word (finRotate (2 * s) r) = i) ∧
        ((G.diagram δ).over r = false ∧ G.word r = j)))
    (by
      rw [crossingDigraph_adj]; refine exists_congr fun r ↦ ?_
      simp only [markedWord_eq_O_iff, markedWord_eq_U_iff, mem_selectedSet_iff_over_eq_false,
        Bool.not_eq_false])

/-- On an R1-reduced knot shadow $G$, the crossing digraph `G.crossingDigraph δ` is loopless. -/
theorem isLoopless_crossingDigraph {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    (δ : Fin s → ZMod 2) : (G.crossingDigraph δ).IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro i hadj
  rcases (G.crossingDigraph_adj δ i i).mp hadj with ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact hR1.word_ne_finRotate r
      (((G.markedWord_eq_O_iff δ r i).mp h1).2.trans
        ((G.markedWord_eq_U_iff δ (finRotate (2 * s) r) i).mp h2).2.symm)
  · exact hR1.word_ne_finRotate r
      (((G.markedWord_eq_U_iff δ r i).mp h2).2.trans
        ((G.markedWord_eq_O_iff δ (finRotate (2 * s) r) i).mp h1).2.symm)

private lemma overOcc_neighbors_mem_selectedSet {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (i : Fin s) :
    finRotate (2 * s) (G.overOcc δ i) ∈ G.selectedSet δ ∧
      (finRotate (2 * s)).symm (G.overOcc δ i) ∈ G.selectedSet δ := by
  have halt := (G.isAlternatingState_iff_selectedSet δ).mp hδ
  have ho_not : G.overOcc δ i ∉ G.selectedSet δ := G.overOcc_notMem_selectedSet δ i
  refine ⟨(halt (G.overOcc δ i)).mpr ho_not, ?_⟩
  by_contra hnot
  have hc := halt ((finRotate (2 * s)).symm (G.overOcc δ i))
  rw [Equiv.apply_symm_apply] at hc
  exact ho_not (hc.mpr hnot)

private lemma underOcc_neighbors_notMem_selectedSet {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (j : Fin s) :
    finRotate (2 * s) (G.underOcc δ j) ∉ G.selectedSet δ ∧
      (finRotate (2 * s)).symm (G.underOcc δ j) ∉ G.selectedSet δ := by
  have halt := (G.isAlternatingState_iff_selectedSet δ).mp hδ
  have hu_mem : G.underOcc δ j ∈ G.selectedSet δ := G.underOcc_mem_selectedSet δ j
  refine ⟨fun h ↦ ((halt (G.underOcc δ j)).mp h) hu_mem, fun h ↦ ?_⟩
  have hc := halt ((finRotate (2 * s)).symm (G.underOcc δ j))
  rw [Equiv.apply_symm_apply] at hc
  exact (hc.mp hu_mem) h

/-- When $\delta$ is an alternating state, the out-neighbors of crossing $i$ in $D_\delta$ are
precisely the crossing labels immediately following and preceding `G.overOcc δ i`. -/
theorem crossingDigraph_adj_iff_outNeighbors {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (i j : Fin s) :
    (G.crossingDigraph δ).Adj i j ↔
      j = G.word (finRotate (2 * s) (G.overOcc δ i)) ∨
      j = G.word ((finRotate (2 * s)).symm (G.overOcc δ i)) := by
  obtain ⟨hsucc_mem, hpred_mem⟩ := overOcc_neighbors_mem_selectedSet hδ i
  rw [crossingDigraph_adj]
  simp only [markedWord_eq_O_iff_eq_overOcc, markedWord_eq_U_iff_eq_underOcc]
  constructor
  · rintro ⟨r, ⟨rfl, h2⟩ | ⟨h1, h2⟩⟩
    · left; rw [h2, G.word_underOcc]
    · right
      have hr : r = (finRotate (2 * s)).symm (G.overOcc δ i) :=
        (Equiv.eq_symm_apply (finRotate (2 * s))).mpr h1
      rw [← hr, h2, G.word_underOcc]
  · rintro (rfl | rfl)
    · exact ⟨G.overOcc δ i, Or.inl ⟨rfl, (G.mem_selectedSet_iff δ _).mp hsucc_mem⟩⟩
    · exact ⟨(finRotate (2 * s)).symm (G.overOcc δ i),
        Or.inr ⟨Equiv.apply_symm_apply _ _, (G.mem_selectedSet_iff δ _).mp hpred_mem⟩⟩

/-- When $\delta$ is an alternating state, the in-neighbors of crossing $j$ in $D_\delta$ are
precisely the crossing labels immediately following and preceding `G.underOcc δ j`. -/
theorem crossingDigraph_adj_iff_inNeighbors {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (i j : Fin s) :
    (G.crossingDigraph δ).Adj i j ↔
      i = G.word (finRotate (2 * s) (G.underOcc δ j)) ∨
      i = G.word ((finRotate (2 * s)).symm (G.underOcc δ j)) := by
  obtain ⟨hsucc_not, hpred_not⟩ := underOcc_neighbors_notMem_selectedSet hδ j
  rw [crossingDigraph_adj]
  simp only [markedWord_eq_O_iff_eq_overOcc, markedWord_eq_U_iff_eq_underOcc]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩ | ⟨h1, rfl⟩⟩
    · right
      have hr : r = (finRotate (2 * s)).symm (G.underOcc δ j) :=
        (Equiv.eq_symm_apply (finRotate (2 * s))).mpr h2
      rw [← hr, h1, G.word_overOcc]
    · left; rw [h1, G.word_overOcc]
  · rintro (rfl | rfl)
    · exact ⟨G.underOcc δ j, Or.inr ⟨(G.notMem_selectedSet_iff_eq_overOcc_word δ _).mp hsucc_not,
        rfl⟩⟩
    · exact ⟨(finRotate (2 * s)).symm (G.underOcc δ j),
        Or.inl ⟨(G.notMem_selectedSet_iff_eq_overOcc_word δ _).mp hpred_not,
          Equiv.apply_symm_apply _ _⟩⟩

/-- Explicit out-neighborhood of crossing $i$ in `G.crossingDigraph δ` for alternating $\delta$. -/
theorem outNeighborSet_crossingDigraph {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (i : Fin s) :
    (G.crossingDigraph δ).outNeighborSet i =
      {G.word (finRotate (2 * s) (G.overOcc δ i)),
       G.word ((finRotate (2 * s)).symm (G.overOcc δ i))} := by
  ext j
  rw [Digraph.mem_outNeighborSet_iff, G.crossingDigraph_adj_iff_outNeighbors hδ i j,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Explicit in-neighborhood of crossing $j$ in `G.crossingDigraph δ` for alternating $\delta$. -/
theorem inNeighborSet_crossingDigraph {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (j : Fin s) :
    (G.crossingDigraph δ).inNeighborSet j =
      {G.word (finRotate (2 * s) (G.underOcc δ j)),
       G.word ((finRotate (2 * s)).symm (G.underOcc δ j))} := by
  ext i
  rw [Digraph.mem_inNeighborSet_iff, G.crossingDigraph_adj_iff_inNeighbors hδ i j,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- When $2 \le s$ and $\delta$ is alternating, every vertex in `G.crossingDigraph δ` has
outdegree $2$. -/
theorem outDegree_crossingDigraph {G : KnotShadow s} (hs : 2 ≤ s) {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (i : Fin s) :
    (G.crossingDigraph δ).outDegree i = 2 := by
  obtain ⟨hsucc_mem, hpred_mem⟩ := overOcc_neighbors_mem_selectedSet hδ i
  have hne_pos := finRotate_ne_finRotate_symm (by omega) (G.overOcc δ i)
  have hne_word := fun h ↦ hne_pos (G.word_injOn_selectedSet δ hsucc_mem hpred_mem h)
  rw [Digraph.outDegree_eq_ncard, G.outNeighborSet_crossingDigraph hδ i, Set.ncard_pair hne_word]

/-- When $2 \le s$ and $\delta$ is alternating, every vertex in `G.crossingDigraph δ` has
indegree $2$. -/
theorem inDegree_crossingDigraph {G : KnotShadow s} (hs : 2 ≤ s) {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (i : Fin s) :
    (G.crossingDigraph δ).inDegree i = 2 := by
  obtain ⟨hsucc_not, hpred_not⟩ := underOcc_neighbors_notMem_selectedSet hδ i
  have hsucc_c : finRotate (2 * s) (G.underOcc δ i) ∈ G.selectedSet (δ + allOnesState s) := by
    rwa [G.selectedSet_add_allOnesState, Finset.mem_compl]
  have hpred_c :
      (finRotate (2 * s)).symm (G.underOcc δ i) ∈ G.selectedSet (δ + allOnesState s) := by
    rwa [G.selectedSet_add_allOnesState, Finset.mem_compl]
  have hne_pos := finRotate_ne_finRotate_symm (by omega) (G.underOcc δ i)
  have hne_word :=
    fun h ↦ hne_pos (G.word_injOn_selectedSet (δ + allOnesState s) hsucc_c hpred_c h)
  rw [Digraph.inDegree_eq_ncard, G.inNeighborSet_crossingDigraph hδ i, Set.ncard_pair hne_word]

/-- When $2 \le s$ and $\delta$ is alternating, `G.crossingDigraph δ` is degree-balanced. -/
theorem isBalanced_crossingDigraph {G : KnotShadow s} (hs : 2 ≤ s) {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) :
    (G.crossingDigraph δ).IsBalanced := by
  rw [Digraph.isBalanced_iff]
  intro i
  rw [G.inDegree_crossingDigraph hs hδ i, G.outDegree_crossingDigraph hs hδ i]

/-- On an R1-reduced shadow $G$ with $0 < s$ crossings and alternating state $\delta$, the
underlying undirected simple graph of `G.crossingDigraph δ` is connected. -/
theorem connected_toSimpleGraphInclusive_crossingDigraph {G : KnotShadow s} (hs : 0 < s)
    (hR1 : G.IsR1Reduced) {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) :
    (G.crossingDigraph δ).toSimpleGraphInclusive.Connected := by
  have hstep : ∀ r : Fin (2 * s),
      (G.crossingDigraph δ).toSimpleGraphInclusive.Adj
        (G.word r) (G.word (finRotate (2 * s) r)) := by
    intro r
    refine ⟨hR1.word_ne_finRotate r, ?_⟩
    have halt := (G.isAlternatingState_iff_selectedSet δ).mp hδ r
    by_cases hr : r ∈ G.selectedSet δ
    · have hr' : finRotate (2 * s) r ∉ G.selectedSet δ := fun h ↦ (halt.mp h) hr
      exact Or.inr ⟨r, Or.inr ⟨(G.markedWord_eq_O_iff _ _ _).mpr ⟨hr', rfl⟩,
        (G.markedWord_eq_U_iff _ _ _).mpr ⟨hr, rfl⟩⟩⟩
    · have hr' : finRotate (2 * s) r ∈ G.selectedSet δ := halt.mpr hr
      exact Or.inl ⟨r, Or.inl ⟨(G.markedWord_eq_O_iff _ _ _).mpr ⟨hr, rfl⟩,
        (G.markedWord_eq_U_iff _ _ _).mpr ⟨hr', rfl⟩⟩⟩
  let r₀ : Fin (2 * s) := ⟨0, by omega⟩
  have hiter_reach : ∀ n : ℕ,
      (G.crossingDigraph δ).toSimpleGraphInclusive.Reachable
        (G.word r₀) (G.word ((finRotate (2 * s))^[n] r₀)) := by
    intro n
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (SimpleGraph.Adj.reachable (hstep ((finRotate (2 * s))^[n] r₀)))
  have hiter_val : ∀ n : ℕ, n < 2 * s → ((finRotate (2 * s))^[n] r₀).val = n := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Fin.coe_finRotate_of_add_one_lt (by omega), ih (by omega)]
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  refine SimpleGraph.Connected.mk fun i j ↦ ?_
  obtain ⟨ri, rfl⟩ := G.word_surjective i; obtain ⟨rj, rfl⟩ := G.word_surjective j
  have hri : (finRotate (2 * s))^[ri.val] r₀ = ri := Fin.ext (hiter_val ri.val ri.isLt)
  have hrj : (finRotate (2 * s))^[rj.val] r₀ = rj := Fin.ext (hiter_val rj.val rj.isLt)
  exact (hri ▸ hiter_reach ri.val).symm.trans (hrj ▸ hiter_reach rj.val)

/-- On an R1-reduced shadow $G$ with $2 \le s$ crossings and alternating state $\delta$, the
crossing digraph `G.crossingDigraph δ` is strongly connected. -/
theorem isStronglyConnected_crossingDigraph {G : KnotShadow s} (hs : 2 ≤ s)
    (hR1 : G.IsR1Reduced) {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) :
    (G.crossingDigraph δ).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro u v
  rw [(G.isBalanced_crossingDigraph hs hδ).reflTransGen_iff_reachable]
  exact (G.connected_toSimpleGraphInclusive_crossingDigraph (by omega) hR1 hδ).preconnected u v

end CrossingDigraph
end KnotShadow
end Papers.arxiv_2608_07319

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew I. Jones, Zachary Winkeler,
   "Counting Strict Gridlock on Graphs", arXiv:2603.18289, https://arxiv.org/abs/2603.18289v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Locally-Optimal Colorings, Strict Gridlock, and Non-Voting Graphs

This module introduces the core definitions for locally-optimal $k$-colorings, strict gridlock
colorings, consensus colorings, locally-optimal vertex partitions, the locally-optimal and
strict-gridlock polynomials, and graphs equipped with auxiliary non-voting equality constraints.

## Main declarations

* `Papers.arxiv_2603_18289.colorCount`: number of neighbors of a vertex receiving a given color.
* `Papers.arxiv_2603_18289.IsLocallyOptimal`: predicate stating that every vertex shares a
  color with a strict plurality of its neighbors.
* `Papers.arxiv_2603_18289.IsStrictGridlock`,
  `Papers.arxiv_2603_18289.IsConsensusColoring`: strict gridlock ($\ge 2$ colors) and
  consensus ($\le 1$ color) locally-optimal colorings.
* `Papers.arxiv_2603_18289.loSet`, `Papers.arxiv_2603_18289.sgSet`,
  `Papers.arxiv_2603_18289.loCount`, `Papers.arxiv_2603_18289.sgCount`: finite sets and
  counts of locally-optimal and strict-gridlock $k$-colorings.
* `Papers.arxiv_2603_18289.IsLocallyOptimalPartition`,
  `Papers.arxiv_2603_18289.loPartitions`, `Papers.arxiv_2603_18289.loPoly`: locally-optimal
  partitions and the locally-optimal polynomial in $\mathbb{Z}[X]$.
* `Papers.arxiv_2603_18289.NVGraph`, `Papers.arxiv_2603_18289.IsLocallyOptimalNV`,
  `Papers.arxiv_2603_18289.loSetNV`, `Papers.arxiv_2603_18289.sgSetNV`,
  `Papers.arxiv_2603_18289.loCountNV`, `Papers.arxiv_2603_18289.sgCountNV`,
  `Papers.arxiv_2603_18289.loPartitionsNV`, `Papers.arxiv_2603_18289.loPolyNV`: graphs with
  non-voting equality-forcing edges and their locally-optimal counts and polynomials.
* `Papers.arxiv_2603_18289.twin_color_eq`: twin vertices (having identical neighborhoods outside
  `{u, v}`) receive the same color in any locally-optimal coloring.

## Source correspondence

Corresponds to Section 2 (`main.tex:106-126`), Section 3.2 non-voting edges (`main.tex:337`),
Section 3.3 locally-optimal partitions (`main.tex:471-488`), and the twin-vertex observation in
Appendix A (`main.tex:571`) of `arXiv:2603.18289v1`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_18289

open SimpleGraph Finset

public section

section ColoringDefs

variable {V : Type*} [Fintype V]

/-- Number of neighbors of `v` in `G` that receive color `γ` under `c`. -/
def colorCount (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) (v : V) (γ : α) : ℕ :=
  ((G.neighborFinset v).filter fun w ↦ c w = γ).card

/-- Definitional expansion of `colorCount`. -/
lemma colorCount_def (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) (v : V) (γ : α) :
    colorCount G c v γ = ((G.neighborFinset v).filter fun w ↦ c w = γ).card := by
  unfold colorCount
  rfl

/-- Characterization of `colorCount` as a filtered cardinality over `univ`. -/
lemma colorCount_eq_card_univ_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) (v : V) (γ : α) :
    colorCount G c v γ = (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ c w = γ).card := by
  rw [colorCount_def]
  congr 1
  ext w
  simp [mem_neighborFinset]

@[simp]
lemma colorCount_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) (v : V) (γ : α) :
    colorCount G c v γ ≤ G.degree v := by
  rw [colorCount_def, ← G.card_neighborFinset_eq_degree]
  exact card_filter_le _ _

@[simp]
lemma colorCount_const (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (a : α) (v : V) :
    colorCount G (fun _ ↦ a) v a = G.degree v := by
  rw [colorCount_def, filter_true_of_mem (fun _ _ ↦ rfl), G.card_neighborFinset_eq_degree]

lemma colorCount_const_ne (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    {a γ : α} (h : a ≠ γ) (v : V) :
    colorCount G (fun _ ↦ a) v γ = 0 := by
  rw [colorCount_def, filter_false_of_mem (fun _ _ ↦ h), card_empty]

lemma colorCount_add_colorCount_ne_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) (v : V) {γ₁ γ₂ : α} (hne : γ₁ ≠ γ₂) :
    colorCount G c v γ₁ + colorCount G c v γ₂ ≤ G.degree v := by
  classical
  rw [colorCount_def, colorCount_def, ← G.card_neighborFinset_eq_degree, ← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.symm.trans hw₂.2)

lemma colorCount_lt_of_two_mul_gt_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) (v : V)
    (hmaj : G.degree v < 2 * colorCount G c v (c v)) {γ : α} (hγ : γ ≠ c v) :
    colorCount G c v γ < colorCount G c v (c v) := by
  have hle := colorCount_add_colorCount_ne_le_degree G c v hγ
  omega

lemma colorCount_pos_of_two_mul_gt_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) (v : V)
    (hmaj : G.degree v < 2 * colorCount G c v (c v)) :
    0 < colorCount G c v (c v) := by
  omega

/-- A coloring `c : V → α` is *locally optimal* on `G` if at every vertex `v`, `c v` appears
at least once among the neighbors of `v` and strictly more times than any other color `γ ≠ c v`. -/
def IsLocallyOptimal (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) : Prop :=
  ∀ v : V, 0 < colorCount G c v (c v) ∧
    ∀ γ : α, γ ≠ c v → colorCount G c v γ < colorCount G c v (c v)

/-- Definitional expansion of `IsLocallyOptimal`. -/
lemma isLocallyOptimal_def (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) :
    IsLocallyOptimal G c =
      (∀ v : V, 0 < colorCount G c v (c v) ∧
        ∀ γ : α, γ ≠ c v → colorCount G c v γ < colorCount G c v (c v)) := by
  unfold IsLocallyOptimal
  rfl

@[simp]
lemma isLocallyOptimal_iff (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) :
    IsLocallyOptimal G c ↔
      ∀ v : V, 0 < colorCount G c v (c v) ∧
        ∀ γ : α, γ ≠ c v → colorCount G c v γ < colorCount G c v (c v) := by
  rw [isLocallyOptimal_def]

/-- Equivalent characterization of `IsLocallyOptimal` using only colors realized by neighbors. -/
lemma isLocallyOptimal_iff_forall_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimal G c ↔
      ∀ v : V, 0 < colorCount G c v (c v) ∧
        ∀ u ∈ G.neighborFinset v, c u ≠ c v →
          colorCount G c v (c u) < colorCount G c v (c v) := by
  rw [isLocallyOptimal_iff]
  constructor
  · intro h v
    exact ⟨(h v).1, fun u _ hu ↦ (h v).2 (c u) hu⟩
  · intro h v
    refine ⟨(h v).1, fun γ hγ ↦ ?_⟩
    by_cases hmem : ∃ u ∈ G.neighborFinset v, c u = γ
    · rcases hmem with ⟨u, hu, rfl⟩
      exact (h v).2 u hu hγ
    · push Not at hmem
      have hzero : colorCount G c v γ = 0 := by
        rw [colorCount_def, filter_false_of_mem (fun u hu ↦ hmem u hu), card_empty]
      rw [hzero]
      exact (h v).1

instance instDecidableIsLocallyOptimal (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) : Decidable (IsLocallyOptimal G c) :=
  decidable_of_iff _ (isLocallyOptimal_iff_forall_neighbor G c).symm

lemma IsLocallyOptimal.degree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimal G c) (v : V) :
    0 < G.degree v :=
  lt_of_lt_of_le (hc v).1 (colorCount_le_degree G c v (c v))

lemma IsLocallyOptimal.of_majority {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] {c : V → α}
    (hmaj : ∀ v : V, G.degree v < 2 * colorCount G c v (c v)) :
    IsLocallyOptimal G c := by
  rw [isLocallyOptimal_iff]
  exact fun v ↦ ⟨colorCount_pos_of_two_mul_gt_degree G c v (hmaj v),
    fun _ hγ ↦ colorCount_lt_of_two_mul_gt_degree G c v (hmaj v) hγ⟩

lemma isLocallyOptimal_const {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (hdeg : ∀ v : V, 0 < G.degree v) (a : α) :
    IsLocallyOptimal G (fun _ ↦ a) := by
  rw [isLocallyOptimal_iff]
  intro v
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · simpa [colorCount_const] using hdeg v
  · rw [colorCount_const_ne G hγ.symm v, colorCount_const]
    exact hdeg v

lemma isLocallyOptimal_postcomp_inj {G : SimpleGraph V} [DecidableRel G.Adj]
    {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {c : V → α} (hc : IsLocallyOptimal G c) :
    IsLocallyOptimal G (f ∘ c) := by
  rw [isLocallyOptimal_iff_forall_neighbor] at hc ⊢
  intro v
  have hcount : ∀ γ : α, colorCount G (f ∘ c) v (f γ) = colorCount G c v γ := by
    intro γ
    simp only [colorCount_def, Function.comp_apply]
    congr 1
    ext w
    simp [hf.eq_iff]
  refine ⟨?_, fun u hu hne ↦ ?_⟩
  · simpa [Function.comp_apply, hcount] using (hc v).1
  · have hne' : c u ≠ c v := fun h ↦ hne (congrArg f h)
    simpa [Function.comp_apply, hcount] using (hc v).2 u hu hne'

/-- Twin vertices (sharing identical neighborhoods outside `{u, v}`, whether adjacent or
non-adjacent) must have the same color in any locally-optimal coloring. -/
lemma twin_color_eq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimal G c) {u v : V}
    (htwin : (G.neighborFinset u).erase v = (G.neighborFinset v).erase u) :
    c u = c v := by
  by_contra hne
  have hne' : c v ≠ c u := Ne.symm hne
  have hsplit : ∀ (x y : V) (γ : α),
      colorCount G c x γ =
        (((G.neighborFinset x).erase y).filter fun w ↦ c w = γ).card +
          if G.Adj x y ∧ c y = γ then 1 else 0 := by
    intro x y γ
    rw [colorCount_def]
    by_cases hadj : G.Adj x y
    · have hy : y ∈ G.neighborFinset x := by simpa [mem_neighborFinset] using hadj
      conv_lhs => rw [← insert_erase hy, filter_insert]
      by_cases hcy : c y = γ
      · have hnot : y ∉ ((G.neighborFinset x).erase y).filter (fun w ↦ c w = γ) := by simp
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcy), card_insert_of_notMem hnot,
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hadj, hcy⟩)]
      · have hcond : ¬ (G.Adj x y ∧ c y = γ) := fun h ↦ hcy h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcy),
          ite_eq_right_of_eq_false _ _ (eq_false hcond), add_zero]
    · have hnot : y ∉ G.neighborFinset x := by simpa [mem_neighborFinset] using hadj
      have hcond : ¬ (G.Adj x y ∧ c y = γ) := fun h ↦ hadj h.1
      rw [erase_eq_of_notMem hnot, ite_eq_right_of_eq_false _ _ (eq_false hcond), add_zero]
  have hshared : ∀ γ : α,
      (((G.neighborFinset u).erase v).filter fun w ↦ c w = γ).card =
        (((G.neighborFinset v).erase u).filter fun w ↦ c w = γ).card := by
    intro γ; rw [htwin]
  have hu := (isLocallyOptimal_iff G c |>.mp hc u).2 (c v) hne'
  have hv := (isLocallyOptimal_iff G c |>.mp hc v).2 (c u) hne
  rw [hsplit u v (c v), hsplit u v (c u), hshared (c v), hshared (c u)] at hu
  rw [hsplit v u (c u), hsplit v u (c v)] at hv
  have hi1 : ∀ {P : Prop} [Decidable P], P → (if P then (1 : ℕ) else 0) = 1 :=
    fun hp ↦ ite_eq_left_of_eq_true _ _ (eq_true hp)
  have hi0 : ∀ {P : Prop} [Decidable P], ¬ P → (if P then (1 : ℕ) else 0) = 0 :=
    fun hp ↦ ite_eq_right_of_eq_false _ _ (eq_false hp)
  by_cases hadj : G.Adj u v
  · rw [hi1 ⟨hadj, rfl⟩, hi0 (fun h ↦ hne' h.2)] at hu
    rw [hi1 ⟨hadj.symm, rfl⟩, hi0 (fun h ↦ hne h.2)] at hv
    omega
  · rw [hi0 (fun h ↦ hadj h.1), hi0 (fun h ↦ hadj h.1)] at hu
    rw [hi0 (fun h ↦ hadj h.1.symm), hi0 (fun h ↦ hadj h.1.symm)] at hv
    omega

lemma IsLocallyOptimal.map_iso {W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimal G c) :
    IsLocallyOptimal H (c ∘ e.symm) := by
  rw [isLocallyOptimal_iff] at hc ⊢
  intro w
  have hcnt : ∀ γ : α, colorCount H (c ∘ e.symm) w γ = colorCount G c (e.symm w) γ := by
    intro γ
    rw [colorCount_def, colorCount_def]
    refine card_bij (fun x _ ↦ e.symm x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_neighborFinset, Function.comp_apply] at hx ⊢
      refine ⟨?_, hx.2⟩
      have h1 : H.Adj (e (e.symm w)) (e (e.symm x)) := by
        simpa [e.apply_symm_apply] using hx.1
      exact (e.map_adj_iff).mp h1
    · intro x₁ _ x₂ _ h
      exact e.symm.injective h
    · intro y hy
      simp only [mem_filter, mem_neighborFinset, Function.comp_apply] at hy ⊢
      refine ⟨e y, ⟨?_, ?_⟩, e.symm_apply_apply y⟩
      · rw [← e.apply_symm_apply w, e.map_adj_iff]
        exact hy.1
      · simpa using hy.2
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · simpa [Function.comp_apply, hcnt] using (hc (e.symm w)).1
  · simpa [Function.comp_apply, hcnt] using (hc (e.symm w)).2 γ hγ

/-- A locally-optimal coloring is a *strict gridlock coloring* if at least two distinct colors
are assigned to vertices. -/
def IsStrictGridlock (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) : Prop :=
  IsLocallyOptimal G c ∧ ∃ u v : V, c u ≠ c v

/-- Definitional expansion of `IsStrictGridlock`. -/
lemma isStrictGridlock_def (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) :
    IsStrictGridlock G c = (IsLocallyOptimal G c ∧ ∃ u v : V, c u ≠ c v) := by
  unfold IsStrictGridlock
  rfl

@[simp]
lemma isStrictGridlock_iff (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) :
    IsStrictGridlock G c ↔ IsLocallyOptimal G c ∧ ∃ u v : V, c u ≠ c v := by
  rw [isStrictGridlock_def]

instance instDecidableIsStrictGridlock (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) : Decidable (IsStrictGridlock G c) :=
  decidable_of_iff _ (isStrictGridlock_iff G c).symm

/-- A locally-optimal coloring is a *consensus coloring* if all vertices receive the same
color. -/
def IsConsensusColoring (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : V → α) : Prop :=
  IsLocallyOptimal G c ∧ ∀ u v : V, c u = c v

/-- Definitional expansion of `IsConsensusColoring`. -/
lemma isConsensusColoring_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsConsensusColoring G c = (IsLocallyOptimal G c ∧ ∀ u v : V, c u = c v) := by
  unfold IsConsensusColoring
  rfl

@[simp]
lemma isConsensusColoring_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsConsensusColoring G c ↔ IsLocallyOptimal G c ∧ ∀ u v : V, c u = c v := by
  rw [isConsensusColoring_def]

instance instDecidableIsConsensusColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) : Decidable (IsConsensusColoring G c) :=
  decidable_of_iff _ (isConsensusColoring_iff G c).symm

/-- The finite set of locally-optimal `k`-colorings of `G`. -/
def loSet [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Finset (V → Fin k) :=
  Finset.univ.filter fun c ↦ IsLocallyOptimal G c

lemma loSet_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    loSet G k = Finset.univ.filter fun c ↦ IsLocallyOptimal G c := by
  unfold loSet
  rfl

@[simp]
lemma mem_loSet [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {c : V → Fin k} :
    c ∈ loSet G k ↔ IsLocallyOptimal G c := by
  simp [loSet_def]

/-- The number of locally-optimal `k`-colorings of `G`. -/
def loCount [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (loSet G k).card

lemma loCount_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    loCount G k = (loSet G k).card := by
  unfold loCount
  rfl

/-- The finite set of strict-gridlock `k`-colorings of `G`. -/
def sgSet [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Finset (V → Fin k) :=
  Finset.univ.filter fun c ↦ IsStrictGridlock G c

lemma sgSet_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    sgSet G k = Finset.univ.filter fun c ↦ IsStrictGridlock G c := by
  unfold sgSet
  rfl

@[simp]
lemma mem_sgSet [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {c : V → Fin k} :
    c ∈ sgSet G k ↔ IsStrictGridlock G c := by
  simp [sgSet_def]

/-- The number of strict-gridlock `k`-colorings of `G`. -/
def sgCount [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (sgSet G k).card

lemma sgCount_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    sgCount G k = (sgSet G k).card := by
  unfold sgCount
  rfl

lemma loCount_iso [DecidableEq V] {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    loCount G k = loCount H k := by
  rw [loCount_def, loCount_def]
  refine card_bij (fun c _ ↦ c ∘ e.symm) ?_ ?_ ?_
  · intro c hc
    simpa [mem_loSet] using (mem_loSet.mp hc).map_iso e
  · intro c₁ _ c₂ _ h
    funext v
    simpa using congrFun h (e v)
  · intro d hd
    refine ⟨d ∘ e, mem_loSet.mpr ?_, ?_⟩
    · simpa [Function.comp_assoc] using (mem_loSet.mp hd).map_iso e.symm
    · funext w
      simp

lemma sgCount_iso [DecidableEq V] {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    sgCount G k = sgCount H k := by
  rw [sgCount_def, sgCount_def]
  refine card_bij (fun c _ ↦ c ∘ e.symm) ?_ ?_ ?_
  · intro c hc
    rw [mem_sgSet, isStrictGridlock_iff] at hc ⊢
    rcases hc with ⟨hlo, u, v, huv⟩
    exact ⟨hlo.map_iso e, e u, e v, by simpa using huv⟩
  · intro c₁ _ c₂ _ h
    funext v
    simpa using congrFun h (e v)
  · intro d hd
    rw [mem_sgSet, isStrictGridlock_iff] at hd
    rcases hd with ⟨hlo, u, v, huv⟩
    refine ⟨d ∘ e, mem_sgSet.mpr ⟨?_, e.symm u, e.symm v, by simpa using huv⟩, ?_⟩
    · simpa [Function.comp_assoc] using hlo.map_iso e.symm
    · funext w
      simp

end ColoringDefs

section PartitionDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite vertex partition `π` of `V` is *locally optimal* for `G` if each vertex `v` has at
least one neighbor in its own part `π.part v` and strictly more neighbors in `π.part v` than in
any other part `P ∈ π.parts`. -/
def IsLocallyOptimalPartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ v : V, 0 < ((G.neighborFinset v) ∩ π.part v).card ∧
    ∀ P ∈ π.parts, P ≠ π.part v →
      ((G.neighborFinset v) ∩ P).card < ((G.neighborFinset v) ∩ π.part v).card

lemma isLocallyOptimalPartition_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) :
    IsLocallyOptimalPartition G π =
      (∀ v : V, 0 < ((G.neighborFinset v) ∩ π.part v).card ∧
        ∀ P ∈ π.parts, P ≠ π.part v →
          ((G.neighborFinset v) ∩ P).card < ((G.neighborFinset v) ∩ π.part v).card) := by
  unfold IsLocallyOptimalPartition
  rfl

@[simp]
lemma isLocallyOptimalPartition_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) :
    IsLocallyOptimalPartition G π ↔
      ∀ v : V, 0 < ((G.neighborFinset v) ∩ π.part v).card ∧
        ∀ P ∈ π.parts, P ≠ π.part v →
          ((G.neighborFinset v) ∩ P).card < ((G.neighborFinset v) ∩ π.part v).card := by
  rw [isLocallyOptimalPartition_def]

instance instDecidableIsLocallyOptimalPartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) : Decidable (IsLocallyOptimalPartition G π) :=
  decidable_of_iff _ (isLocallyOptimalPartition_iff G π).symm

/-- The finite set of locally-optimal partitions of `G`. -/
def loPartitions (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finpartition (Finset.univ : Finset V)) :=
  Finset.univ.filter fun π ↦ IsLocallyOptimalPartition G π

lemma loPartitions_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    loPartitions G = Finset.univ.filter fun π ↦ IsLocallyOptimalPartition G π := by
  unfold loPartitions
  rfl

@[simp]
lemma mem_loPartitions {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : Finpartition (Finset.univ : Finset V)} :
    π ∈ loPartitions G ↔ IsLocallyOptimalPartition G π := by
  simp [loPartitions_def]

/-- The LO-polynomial of `G` in `ℤ[X]`, defined as the sum of descending factorials over
locally-optimal partitions of `G`. -/
noncomputable def loPoly (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℤ :=
  ∑ π ∈ loPartitions G, descPochhammer ℤ π.parts.card

lemma loPoly_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    loPoly G = ∑ π ∈ loPartitions G, descPochhammer ℤ π.parts.card := by
  unfold loPoly
  rfl

end PartitionDefs

end

section NVGraphSection

/-- A graph equipped with auxiliary *non-voting edges*: `voting` determines neighbor counts and
vertex degrees for local optimality, while `nonVoting` imposes color equality between endpoints
without contributing to plurality counts. -/
@[ext]
public structure NVGraph (V : Type*) where
  /-- The underlying voting graph whose edges count toward color pluralities and degrees. -/
  voting : SimpleGraph V
  /-- Auxiliary non-voting edges forcing their endpoints to share a color. -/
  nonVoting : SimpleGraph V

/-- Canonical embedding of a `SimpleGraph` as an `NVGraph` with no non-voting edges. -/
public abbrev NVGraph.ofSimpleGraph {V : Type*} (G : SimpleGraph V) : NVGraph V :=
  ⟨G, ⊥⟩

public section

@[simp]
lemma NVGraph.ofSimpleGraph_voting {V : Type*} (G : SimpleGraph V) :
    (NVGraph.ofSimpleGraph G).voting = G := rfl

@[simp]
lemma NVGraph.ofSimpleGraph_nonVoting {V : Type*} (G : SimpleGraph V) :
    (NVGraph.ofSimpleGraph G).nonVoting = ⊥ := rfl

variable {V : Type*} [Fintype V]

/-- A coloring `c : V → α` is locally optimal for an `NVGraph` `G` if it is locally optimal for
`G.voting` and agrees across every non-voting edge of `G.nonVoting`. -/
def IsLocallyOptimalNV (G : NVGraph V) [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) : Prop :=
  IsLocallyOptimal G.voting c ∧ ∀ u v : V, G.nonVoting.Adj u v → c u = c v

lemma isLocallyOptimalNV_def (G : NVGraph V) [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimalNV G c =
      (IsLocallyOptimal G.voting c ∧ ∀ u v : V, G.nonVoting.Adj u v → c u = c v) := by
  unfold IsLocallyOptimalNV
  rfl

@[simp]
lemma isLocallyOptimalNV_iff (G : NVGraph V) [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimalNV G c ↔
      IsLocallyOptimal G.voting c ∧ ∀ u v : V, G.nonVoting.Adj u v → c u = c v := by
  rw [isLocallyOptimalNV_def]

lemma isLocallyOptimalNV_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimalNV (NVGraph.ofSimpleGraph G) c ↔ IsLocallyOptimal G c := by
  simp [isLocallyOptimalNV_iff]

/-- The finite set of locally-optimal `k`-colorings of an `NVGraph`. -/
noncomputable def loSetNV [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    Finset (V → Fin k) :=
  by
    classical
    exact Finset.univ.filter fun c ↦ IsLocallyOptimalNV G c

lemma loSetNV_def [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    loSetNV G k = @Finset.filter (V → Fin k) (fun c ↦ IsLocallyOptimalNV G c)
      (Classical.decPred _) Finset.univ := by
  unfold loSetNV
  rfl

@[simp]
lemma mem_loSetNV [DecidableEq V] {G : NVGraph V} [DecidableRel G.voting.Adj] {k : ℕ}
    {c : V → Fin k} :
    c ∈ loSetNV G k ↔ IsLocallyOptimalNV G c := by
  classical
  simp [loSetNV_def]

@[simp]
lemma loSetNV_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    loSetNV (NVGraph.ofSimpleGraph G) k = loSet G k := by
  ext c
  simp

/-- The number of locally-optimal `k`-colorings of an `NVGraph`. -/
noncomputable def loCountNV [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    ℕ :=
  (loSetNV G k).card

lemma loCountNV_def [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    loCountNV G k = (loSetNV G k).card := by
  unfold loCountNV
  rfl

@[simp]
lemma loCountNV_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    loCountNV (NVGraph.ofSimpleGraph G) k = loCount G k := by
  rw [loCountNV_def, loSetNV_ofSimpleGraph, loCount_def]

/-- A locally-optimal coloring `c` of an `NVGraph` is a strict gridlock if at least two distinct
colors appear. -/
def IsStrictGridlockNV (G : NVGraph V) [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) : Prop :=
  IsLocallyOptimalNV G c ∧ ∃ u v : V, c u ≠ c v

lemma isStrictGridlockNV_def (G : NVGraph V) [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsStrictGridlockNV G c = (IsLocallyOptimalNV G c ∧ ∃ u v : V, c u ≠ c v) := by
  unfold IsStrictGridlockNV
  rfl

@[simp]
lemma isStrictGridlockNV_iff (G : NVGraph V) [DecidableRel G.voting.Adj]
    {α : Type*} [DecidableEq α] (c : V → α) :
    IsStrictGridlockNV G c ↔ IsLocallyOptimalNV G c ∧ ∃ u v : V, c u ≠ c v := by
  rw [isStrictGridlockNV_def]

/-- The finite set of strict-gridlock `k`-colorings of an `NVGraph`. -/
noncomputable def sgSetNV [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    Finset (V → Fin k) :=
  by
    classical
    exact Finset.univ.filter fun c ↦ IsStrictGridlockNV G c

lemma sgSetNV_def [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    sgSetNV G k = @Finset.filter (V → Fin k) (fun c ↦ IsStrictGridlockNV G c)
      (Classical.decPred _) Finset.univ := by
  unfold sgSetNV
  rfl

@[simp]
lemma mem_sgSetNV [DecidableEq V] {G : NVGraph V} [DecidableRel G.voting.Adj] {k : ℕ}
    {c : V → Fin k} :
    c ∈ sgSetNV G k ↔ IsStrictGridlockNV G c := by
  classical
  simp [sgSetNV_def]

/-- The number of strict-gridlock `k`-colorings of an `NVGraph`. -/
noncomputable def sgCountNV [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    ℕ :=
  (sgSetNV G k).card

lemma sgCountNV_def [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] (k : ℕ) :
    sgCountNV G k = (sgSetNV G k).card := by
  unfold sgCountNV
  rfl

@[simp]
lemma sgCountNV_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    sgCountNV (NVGraph.ofSimpleGraph G) k = sgCount G k := by
  rw [sgCountNV_def, sgCount_def]
  congr 1
  ext c
  simp

/-- A partition `π` is locally optimal for an `NVGraph` `G` if it is locally optimal for
`G.voting` and keeps the endpoints of every non-voting edge in the same part. -/
def IsLocallyOptimalPartitionNV [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj]
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  IsLocallyOptimalPartition G.voting π ∧ ∀ u v : V, G.nonVoting.Adj u v → π.part u = π.part v

lemma isLocallyOptimalPartitionNV_def [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj]
    (π : Finpartition (Finset.univ : Finset V)) :
    IsLocallyOptimalPartitionNV G π =
      (IsLocallyOptimalPartition G.voting π ∧
        ∀ u v : V, G.nonVoting.Adj u v → π.part u = π.part v) := by
  unfold IsLocallyOptimalPartitionNV
  rfl

@[simp]
lemma isLocallyOptimalPartitionNV_iff [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj]
    (π : Finpartition (Finset.univ : Finset V)) :
    IsLocallyOptimalPartitionNV G π ↔
      IsLocallyOptimalPartition G.voting π ∧
        ∀ u v : V, G.nonVoting.Adj u v → π.part u = π.part v := by
  rw [isLocallyOptimalPartitionNV_def]

lemma isLocallyOptimalPartitionNV_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    IsLocallyOptimalPartitionNV (NVGraph.ofSimpleGraph G) π ↔
      IsLocallyOptimalPartition G π := by
  simp [isLocallyOptimalPartitionNV_iff]

/-- The finite set of locally-optimal partitions of an `NVGraph`. -/
noncomputable def loPartitionsNV [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] :
    Finset (Finpartition (Finset.univ : Finset V)) :=
  by
    classical
    exact Finset.univ.filter fun π ↦ IsLocallyOptimalPartitionNV G π

lemma loPartitionsNV_def [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] :
    loPartitionsNV G = @Finset.filter (Finpartition (Finset.univ : Finset V))
      (fun π ↦ IsLocallyOptimalPartitionNV G π) (Classical.decPred _) Finset.univ := by
  unfold loPartitionsNV
  rfl

@[simp]
lemma mem_loPartitionsNV [DecidableEq V] {G : NVGraph V} [DecidableRel G.voting.Adj]
    {π : Finpartition (Finset.univ : Finset V)} :
    π ∈ loPartitionsNV G ↔ IsLocallyOptimalPartitionNV G π := by
  classical
  simp [loPartitionsNV_def]

@[simp]
lemma loPartitionsNV_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    loPartitionsNV (NVGraph.ofSimpleGraph G) = loPartitions G := by
  ext π
  simp

/-- The LO-polynomial of an `NVGraph` in `ℤ[X]`. -/
noncomputable def loPolyNV [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] :
    Polynomial ℤ :=
  ∑ π ∈ loPartitionsNV G, descPochhammer ℤ π.parts.card

lemma loPolyNV_def [DecidableEq V] (G : NVGraph V) [DecidableRel G.voting.Adj] :
    loPolyNV G = ∑ π ∈ loPartitionsNV G, descPochhammer ℤ π.parts.card := by
  unfold loPolyNV
  rfl

@[simp]
lemma loPolyNV_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    loPolyNV (NVGraph.ofSimpleGraph G) = loPoly G := by
  rw [loPolyNV_def, loPartitionsNV_ofSimpleGraph, loPoly_def]

end

end NVGraphSection

end Papers.arxiv_2603_18289

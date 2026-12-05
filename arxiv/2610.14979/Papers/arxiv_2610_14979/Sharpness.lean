module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junran Yu, Gregory Gutin, Hong-Jian Lai,
   Xiaoyan Zhang, "Sharp bounds and extremal structure of minimally strongly $k$-connected
   digraphs", arXiv:2610.14979, https://arxiv.org/abs/2610.14979v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Fragment

/-!
# Extremal Constructions and Sharpness Thresholds

This module formalizes the sharpness constructions $J_{k,\ell} = \overrightarrow{C}_\ell \vee
\overline{K}_{k-1}$ and the complete bidirected bipartite digraphs $\overleftrightarrow{K}_{k,m}$
from Yu, Gutin, Lai, and Zhang (`arXiv:2610.14979v1`), establishing:

1. **The join family $J_{k,\ell}$**: `sharpDigraph`, its looplessness, exact outdegrees and
   indegrees, arc count $(2k - 1)\ell$, $k$-vertex-strong connectivity for $k \ge 2$ and
   $\ell \ge 2k - 1$, minimal $k$-vertex-strong connectivity, and exact excess formulas at
   orders $3k - 2$ and $3k - 1$.
2. **Complete bidirected bipartite digraphs $\overleftrightarrow{K}_{a,b}$**: looplessness,
   exact outdegrees and indegrees, arc count $2ab$, and minimal $k$-vertex-strong connectivity
   for $1 \le k \le m$.
3. **Sharpness of the uniqueness order threshold $3k$**: non-isomorphism between
   $J_{k,2k}$ and $\overleftrightarrow{K}_{k,2k-1}$ for every $k \ge 2$ via outdegree sequences.

## Main declarations

- `sharpDigraph`, `sharpDigraph_def`, `sharpDigraph_adj_inl_inl`, `sharpDigraph_adj_inl_inr`,
  `sharpDigraph_adj_inr_inl`, `not_sharpDigraph_adj_inr_inr`, `isLoopless_sharpDigraph`
- `outDegree_sharpDigraph_inl`, `outDegree_sharpDigraph_inr`, `inDegree_sharpDigraph_inl`,
  `inDegree_sharpDigraph_inr`, `arcCount_sharpDigraph`
- `isVertexStrong_sharpDigraph`, `isMinimallyStrong_sharpDigraph`,
  `arcCount_sharpDigraph_threshold_sub_one`, `arcCount_sharpDigraph_threshold`
- `isLoopless_completeBipartiteGraph`, `outDegree_completeBipartiteGraph_inl`,
  `outDegree_completeBipartiteGraph_inr`, `inDegree_completeBipartiteGraph_inl`,
  `inDegree_completeBipartiteGraph_inr`, `arcCount_completeBipartiteGraph`
- `isVertexStrong_completeBipartiteGraph`, `isMinimallyStrong_completeBipartiteGraph`,
  `isEmpty_iso_sharpDigraph_completeBipartiteGraph`

## Source correspondence

- `mader_revise.tex`: extremal join construction $J_{k,\ell}$,
  proof of minimal $k$-vertex-strong connectivity and arc count for $\ell \ge 2k - 1$, and
  non-isomorphism of $J_{k,2k}$ with $\overleftrightarrow{K}_{k,2k-1}$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_14979

open Finset Function Relation

section SharpDigraph

/-- The join digraph `J_{k, l}` formed from a directed cycle of length `l` on `Fin l` (when
`1 < l`) and an independent set of `k - 1` vertices on `Fin (k - 1)`, with arcs in both directions
between every cycle vertex and every independent-set vertex. -/
def sharpDigraph (k l : ℕ) : Digraph (Fin l ⊕ Fin (k - 1)) where
  Adj
    | .inl i, .inl j =>
      let _ : NeZero l := ⟨Nat.ne_of_gt i.pos⟩
      1 < l ∧ j = i + 1
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr _, .inr _ => False

/-- Definitional unfolding of `sharpDigraph`. -/
lemma sharpDigraph_def (k l : ℕ) :
    sharpDigraph k l =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inl j =>
            let _ : NeZero l := ⟨Nat.ne_of_gt i.pos⟩
            1 < l ∧ j = i + 1
          | .inl _, .inr _ => True
          | .inr _, .inl _ => True
          | .inr _, .inr _ => False } := rfl

/-- Adjacency between two cycle vertices in `sharpDigraph k l`. -/
@[simp, grind =] theorem sharpDigraph_adj_inl_inl (k l : ℕ) [NeZero l] (i j : Fin l) :
    (sharpDigraph k l).Adj (.inl i) (.inl j) ↔ 1 < l ∧ j = i + 1 := .rfl

/-- Every cycle vertex has an arc to every independent-set vertex in `sharpDigraph k l`. -/
@[simp] theorem sharpDigraph_adj_inl_inr (k l : ℕ) (i : Fin l) (p : Fin (k - 1)) :
    (sharpDigraph k l).Adj (.inl i) (.inr p) := trivial

/-- Equational characterization of adjacency from a cycle vertex to an independent-set vertex. -/
@[grind =] theorem sharpDigraph_adj_inl_inr_iff (k l : ℕ) (i : Fin l) (p : Fin (k - 1)) :
    (sharpDigraph k l).Adj (.inl i) (.inr p) ↔ True := iff_true_intro trivial

/-- Every independent-set vertex has an arc to every cycle vertex in `sharpDigraph k l`. -/
@[simp] theorem sharpDigraph_adj_inr_inl (k l : ℕ) (p : Fin (k - 1)) (j : Fin l) :
    (sharpDigraph k l).Adj (.inr p) (.inl j) := trivial

/-- Equational characterization of adjacency from an independent-set vertex to a cycle vertex. -/
@[grind =] theorem sharpDigraph_adj_inr_inl_iff (k l : ℕ) (p : Fin (k - 1)) (j : Fin l) :
    (sharpDigraph k l).Adj (.inr p) (.inl j) ↔ True := iff_true_intro trivial

/-- There are no arcs between independent-set vertices in `sharpDigraph k l`. -/
@[simp] theorem not_sharpDigraph_adj_inr_inr (k l : ℕ) (p q : Fin (k - 1)) :
    ¬ (sharpDigraph k l).Adj (.inr p) (.inr q) := id

/-- Equational characterization of non-adjacency between independent-set vertices. -/
@[grind =] theorem sharpDigraph_adj_inr_inr_iff (k l : ℕ) (p q : Fin (k - 1)) :
    (sharpDigraph k l).Adj (.inr p) (.inr q) ↔ False := iff_false_intro id

/-- The join digraph `sharpDigraph k l` is loopless for all `k` and `l`. -/
theorem isLoopless_sharpDigraph (k l : ℕ) : (sharpDigraph k l).IsLoopless := by
  rintro (i | p) h
  · have : NeZero l := ⟨Nat.ne_of_gt i.pos⟩
    rcases (sharpDigraph_adj_inl_inl k l i i).mp h with ⟨hl, hi⟩
    have hval := congrArg Fin.val hi
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hl] at hval
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [Nat.succ_eq_add_one] at heq; rw [heq, Nat.mod_self] at hval; omega
  · exact h

private lemma outNeighborSet_sharpDigraph_inl {k l : ℕ} (hl : 2 ≤ l) (i : Fin l) :
    have : NeZero l := ⟨by omega⟩
    (sharpDigraph k l).outNeighborSet (.inl i) = insert (.inl (i + 1)) (Set.range Sum.inr) := by
  have : NeZero l := ⟨by omega⟩
  ext (j | p)
  · simp only [Digraph.mem_outNeighborSet_iff, sharpDigraph_adj_inl_inl, Set.mem_insert_iff,
      Sum.inl.injEq, Set.mem_range, reduceCtorEq, exists_false, or_false]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  · simp

private lemma outNeighborSet_sharpDigraph_inr (k l : ℕ) (p : Fin (k - 1)) :
    (sharpDigraph k l).outNeighborSet (.inr p) = Set.range Sum.inl := by
  ext (j | q) <;> simp

private lemma inNeighborSet_sharpDigraph_inl {k l : ℕ} (hl : 2 ≤ l) (j : Fin l) :
    have : NeZero l := ⟨by omega⟩
    (sharpDigraph k l).inNeighborSet (.inl j) = insert (.inl (j - 1)) (Set.range Sum.inr) := by
  have : NeZero l := ⟨by omega⟩
  ext (i | p)
  · simp only [Digraph.mem_inNeighborSet_iff, sharpDigraph_adj_inl_inl, Set.mem_insert_iff,
      Sum.inl.injEq, Set.mem_range, reduceCtorEq, exists_false, or_false]
    exact ⟨fun h ↦ eq_sub_of_add_eq h.2.symm, fun h ↦ ⟨by omega, (eq_sub_iff_add_eq.mp h).symm⟩⟩
  · simp

private lemma inNeighborSet_sharpDigraph_inr (k l : ℕ) (p : Fin (k - 1)) :
    (sharpDigraph k l).inNeighborSet (.inr p) = Set.range Sum.inl := by
  ext (i | q) <;> simp

/-- For `1 ≤ k` and `2 ≤ l`, every cycle vertex `.inl i` of `sharpDigraph k l` has outdegree `k`.
-/
theorem outDegree_sharpDigraph_inl {k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (i : Fin l) :
    (sharpDigraph k l).outDegree (.inl i) = k := by
  have : NeZero l := ⟨by omega⟩
  rw [Digraph.outDegree_def, outNeighborSet_sharpDigraph_inl hl i,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_range_of_injective Sum.inr_injective,
    Nat.card_fin]
  omega

/-- Every independent-set vertex `.inr p` of `sharpDigraph k l` has outdegree `l`. -/
theorem outDegree_sharpDigraph_inr {k l : ℕ} (p : Fin (k - 1)) :
    (sharpDigraph k l).outDegree (.inr p) = l := by
  rw [Digraph.outDegree_def, outNeighborSet_sharpDigraph_inr,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- For `1 ≤ k` and `2 ≤ l`, every cycle vertex `.inl j` of `sharpDigraph k l` has indegree `k`.
-/
theorem inDegree_sharpDigraph_inl {k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (j : Fin l) :
    (sharpDigraph k l).inDegree (.inl j) = k := by
  have : NeZero l := ⟨by omega⟩
  rw [Digraph.inDegree_def, inNeighborSet_sharpDigraph_inl hl j,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_range_of_injective Sum.inr_injective,
    Nat.card_fin]
  omega

/-- Every independent-set vertex `.inr p` of `sharpDigraph k l` has indegree `l`. -/
theorem inDegree_sharpDigraph_inr {k l : ℕ} (p : Fin (k - 1)) :
    (sharpDigraph k l).inDegree (.inr p) = l := by
  rw [Digraph.inDegree_def, inNeighborSet_sharpDigraph_inr,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- For `1 ≤ k` and `2 ≤ l`, the total arc count of `sharpDigraph k l` is `(2 * k - 1) * l`. -/
theorem arcCount_sharpDigraph {k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) :
    (sharpDigraph k l).arcCount = (2 * k - 1) * l := by
  rw [← Digraph.sum_outDegree_eq_arcCount, Fintype.sum_sum_type]
  simp only [outDegree_sharpDigraph_inl hk hl, outDegree_sharpDigraph_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  have h1 : 1 + m - 1 = m := by omega
  have h2 : 2 * (1 + m) - 1 = 2 * m + 1 := by omega
  rw [h1, h2]
  ring

private lemma exists_inl_notMem_of_ncard_lt {k l : ℕ} (hk : 2 ≤ k) (hl : 2 * k - 1 ≤ l)
    {S : Set (Fin l ⊕ Fin (k - 1))} (hS : S.ncard < k) :
    ∃ i₀ : Fin l, Sum.inl i₀ ∈ Sᶜ := by
  by_contra! hall
  have hsub : Set.range (Sum.inl : Fin l → Fin l ⊕ Fin (k - 1)) ⊆ S := by
    rintro _ ⟨i, rfl⟩; exact Set.notMem_compl_iff.mp (hall i)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at hle
  omega

private lemma reflTransGen_sharpDigraph_cycle_add {k l : ℕ} (hl : 1 < l) [NeZero l]
    {S : Set (Fin l ⊕ Fin (k - 1))} (hcycle : ∀ i : Fin l, Sum.inl i ∈ Sᶜ)
    (i : Fin l) (n : ℕ) :
    ReflTransGen ((sharpDigraph k l).induce Sᶜ).Adj
      ⟨.inl i, hcycle i⟩ ⟨.inl (i + Fin.ofNat l n), hcycle _⟩ := by
  induction n with
  | zero => simp only [Fin.ofNat_eq_cast, Fin.natCast_zero, add_zero]; exact .refl
  | succ n ih =>
    have hof : Fin.ofNat l (n + 1) = Fin.ofNat l n + 1 := by
      ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
    have heq : (⟨.inl (i + Fin.ofNat l (n + 1)), hcycle _⟩ : ↑Sᶜ) =
        ⟨.inl ((i + Fin.ofNat l n) + 1), hcycle _⟩ := by
      rw [hof, add_assoc]
    rw [heq]
    exact ih.tail (Digraph.induce_adj.mpr ((sharpDigraph_adj_inl_inl k l _ _).mpr ⟨hl, rfl⟩))

/-- For `2 ≤ k` and `2 * k - 1 ≤ l`, `sharpDigraph k l` is `k`-vertex-strong. -/
theorem isVertexStrong_sharpDigraph {k l : ℕ} (hk : 2 ≤ k) (hl : 2 * k - 1 ≤ l) :
    TauCeti.IsVertexStrong (sharpDigraph k l).AdjHom k := by
  rw [Digraph.isVertexStrong_iff_card_and_induce_compl]
  refine ⟨by simp; omega, fun S hS ↦ ?_⟩
  let D := sharpDigraph k l
  have : NeZero l := ⟨by omega⟩
  by_cases hP : ∃ p₀ : Fin (k - 1), Sum.inr p₀ ∈ Sᶜ
  · obtain ⟨p₀, hp₀⟩ := hP
    obtain ⟨i₀, hi₀⟩ := exists_inl_notMem_of_ncard_lt hk hl hS
    have hto : ∀ x : ↑Sᶜ, ReflTransGen (D.induce Sᶜ).Adj x ⟨.inr p₀, hp₀⟩ := by
      rintro ⟨i | p, hx⟩
      · exact .single (by simp [D])
      · exact (ReflTransGen.single (b := ⟨.inl i₀, hi₀⟩) (by simp [D])).tail (by simp [D])
    have hfrom : ∀ y : ↑Sᶜ, ReflTransGen (D.induce Sᶜ).Adj ⟨.inr p₀, hp₀⟩ y := by
      rintro ⟨i | p, hy⟩
      · exact .single (by simp [D])
      · exact (ReflTransGen.single (b := ⟨.inl i₀, hi₀⟩) (by simp [D])).tail (by simp [D])
    exact fun x y ↦ (hto x).trans (hfrom y)
  · push Not at hP
    have hsub : Set.range (Sum.inr : Fin (k - 1) → Fin l ⊕ Fin (k - 1)) ⊆ S := by
      rintro _ ⟨p, rfl⟩; exact Set.notMem_compl_iff.mp (hP p)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hle
    have heqS : Set.range (Sum.inr : Fin (k - 1) → Fin l ⊕ Fin (k - 1)) = S :=
      Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]; omega) (Set.toFinite _)
    have hcycle : ∀ i : Fin l, Sum.inl i ∈ Sᶜ := fun i hi ↦ by
      rw [← heqS] at hi; rcases hi with ⟨_, h⟩; cases h
    rintro ⟨i | p, hx⟩ ⟨j | q, hy⟩
    · have hwalk := reflTransGen_sharpDigraph_cycle_add (k := k) (by omega) hcycle i (j - i).val
      have hend : (⟨.inl (i + Fin.ofNat l (j - i).val), hcycle _⟩ : ↑Sᶜ) = ⟨.inl j, hy⟩ := by
        ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (j - i).isLt]
      rwa [hend] at hwalk
    · exfalso; exact hy (heqS ▸ ⟨q, rfl⟩)
    · exfalso; exact hx (heqS ▸ ⟨p, rfl⟩)
    · exfalso; exact hx (heqS ▸ ⟨p, rfl⟩)

/-- For `2 ≤ k` and `2 * k - 1 ≤ l`, `sharpDigraph k l` is minimally `k`-vertex-strong. -/
theorem isMinimallyStrong_sharpDigraph {k l : ℕ} (hk : 2 ≤ k) (hl : 2 * k - 1 ≤ l) :
    (sharpDigraph k l).IsMinimallyStrong k := by
  refine ⟨isVertexStrong_sharpDigraph hk hl, fun u v huv ↦ ?_⟩
  have hloop := isLoopless_sharpDigraph k l
  rcases u with i | p
  · exact (hloop.isCriticalArc_of_outDegree_eq huv
      (outDegree_sharpDigraph_inl (by omega) (by omega) i)).2
  · rcases v with j | q
    · exact (hloop.isCriticalArc_of_inDegree_eq huv
        (inDegree_sharpDigraph_inl (by omega) (by omega) j)).2
    · exact huv.elim

/-- At `l = 2 * k - 1`, `sharpDigraph k (2 * k - 1)` has order `3 * k - 2` and exceeds the bound
`2 * k * (n - k)` by exactly `1`. -/
theorem arcCount_sharpDigraph_threshold_sub_one {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (Fin (2 * k - 1) ⊕ Fin (k - 1)) = 3 * k - 2 ∧
      (sharpDigraph k (2 * k - 1)).arcCount =
        2 * k * (Fintype.card (Fin (2 * k - 1) ⊕ Fin (k - 1)) - k) + 1 := by
  refine ⟨by simp; omega, ?_⟩
  rw [arcCount_sharpDigraph (by omega) (by omega)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  have h1 : 2 * (2 + m) - 1 = 2 * m + 3 := by omega
  have h2 : 2 + m - 1 = m + 1 := by omega
  rw [h1, h2]
  have h3 : 2 * m + 3 + (m + 1) - (2 + m) = 2 * m + 2 := by omega
  rw [h3]
  ring

/-- At `l = 2 * k`, `sharpDigraph k (2 * k)` has order `3 * k - 1` and attains the arc bound
`2 * k * (n - k)`. -/
theorem arcCount_sharpDigraph_threshold {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (Fin (2 * k) ⊕ Fin (k - 1)) = 3 * k - 1 ∧
      (sharpDigraph k (2 * k)).arcCount =
        2 * k * (Fintype.card (Fin (2 * k) ⊕ Fin (k - 1)) - k) := by
  refine ⟨by simp; omega, ?_⟩
  rw [arcCount_sharpDigraph (by omega) (by omega)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  have h1 : 2 * (2 + m) - 1 = 2 * m + 3 := by omega
  have h2 : 2 + m - 1 = m + 1 := by omega
  rw [h1, h2]
  have h3 : 2 * (2 + m) + (m + 1) - (2 + m) = 2 * m + 3 := by omega
  rw [h3]
  ring

end SharpDigraph

section CompleteBipartiteDigraph

/-- The complete bidirected bipartite digraph on `Fin a ⊕ Fin b` is loopless. -/
theorem isLoopless_completeBipartiteGraph (a b : ℕ) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).IsLoopless := by
  rintro (i | j) h <;> simp at h

private lemma outNeighborSet_completeBipartiteGraph_inl (a b : ℕ) (i : Fin a) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).outNeighborSet (.inl i) =
      Set.range Sum.inr := by
  ext (i' | j) <;> simp

private lemma outNeighborSet_completeBipartiteGraph_inr (a b : ℕ) (j : Fin b) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).outNeighborSet (.inr j) =
      Set.range Sum.inl := by
  ext (i | j') <;> simp

private lemma inNeighborSet_completeBipartiteGraph_inl (a b : ℕ) (i : Fin a) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).inNeighborSet (.inl i) =
      Set.range Sum.inr := by
  ext (i' | j) <;> simp

private lemma inNeighborSet_completeBipartiteGraph_inr (a b : ℕ) (j : Fin b) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).inNeighborSet (.inr j) =
      Set.range Sum.inl := by
  ext (i | j') <;> simp

/-- Every left vertex `.inl i` of `Digraph.completeBipartiteGraph (Fin a) (Fin b)` has outdegree
`b`. -/
theorem outDegree_completeBipartiteGraph_inl (a b : ℕ) (i : Fin a) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).outDegree (.inl i) = b := by
  rw [Digraph.outDegree_def, outNeighborSet_completeBipartiteGraph_inl,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

/-- Every right vertex `.inr j` of `Digraph.completeBipartiteGraph (Fin a) (Fin b)` has outdegree
`a`. -/
theorem outDegree_completeBipartiteGraph_inr (a b : ℕ) (j : Fin b) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).outDegree (.inr j) = a := by
  rw [Digraph.outDegree_def, outNeighborSet_completeBipartiteGraph_inr,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- Every left vertex `.inl i` of `Digraph.completeBipartiteGraph (Fin a) (Fin b)` has indegree
`b`. -/
theorem inDegree_completeBipartiteGraph_inl (a b : ℕ) (i : Fin a) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).inDegree (.inl i) = b := by
  rw [Digraph.inDegree_def, inNeighborSet_completeBipartiteGraph_inl,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

/-- Every right vertex `.inr j` of `Digraph.completeBipartiteGraph (Fin a) (Fin b)` has indegree
`a`. -/
theorem inDegree_completeBipartiteGraph_inr (a b : ℕ) (j : Fin b) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).inDegree (.inr j) = a := by
  rw [Digraph.inDegree_def, inNeighborSet_completeBipartiteGraph_inr,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- The total arc count of `Digraph.completeBipartiteGraph (Fin a) (Fin b)` is `2 * a * b`. -/
theorem arcCount_completeBipartiteGraph (a b : ℕ) :
    (Digraph.completeBipartiteGraph (Fin a) (Fin b)).arcCount = 2 * a * b := by
  rw [← Digraph.sum_outDegree_eq_arcCount, Fintype.sum_sum_type]
  simp only [outDegree_completeBipartiteGraph_inl, outDegree_completeBipartiteGraph_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- For `1 ≤ k` and `k ≤ m`, `Digraph.completeBipartiteGraph (Fin k) (Fin m)` is
`k`-vertex-strong. -/
theorem isVertexStrong_completeBipartiteGraph {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) :
    TauCeti.IsVertexStrong (Digraph.completeBipartiteGraph (Fin k) (Fin m)).AdjHom k := by
  rw [Digraph.isVertexStrong_iff_card_and_induce_compl]
  refine ⟨by simp; omega, fun S hS ↦ ?_⟩
  let K := Digraph.completeBipartiteGraph (Fin k) (Fin m)
  have hL : ∃ a₀ : Fin k, Sum.inl a₀ ∈ Sᶜ := by
    by_contra! hall
    have hsub : Set.range (Sum.inl : Fin k → Fin k ⊕ Fin m) ⊆ S := by
      rintro _ ⟨a, rfl⟩; exact Set.notMem_compl_iff.mp (hall a)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at hle
    omega
  have hR : ∃ b₀ : Fin m, Sum.inr b₀ ∈ Sᶜ := by
    by_contra! hall
    have hsub : Set.range (Sum.inr : Fin m → Fin k ⊕ Fin m) ⊆ S := by
      rintro _ ⟨b, rfl⟩; exact Set.notMem_compl_iff.mp (hall b)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hle
    omega
  obtain ⟨a₀, ha₀⟩ := hL
  obtain ⟨b₀, hb₀⟩ := hR
  have hto : ∀ x : ↑Sᶜ, ReflTransGen (K.induce Sᶜ).Adj x ⟨.inr b₀, hb₀⟩ := by
    rintro ⟨a | b, hx⟩
    · exact .single (by simp [K])
    · exact (ReflTransGen.single (b := ⟨.inl a₀, ha₀⟩) (by simp [K])).tail (by simp [K])
  have hfrom : ∀ y : ↑Sᶜ, ReflTransGen (K.induce Sᶜ).Adj ⟨.inr b₀, hb₀⟩ y := by
    rintro ⟨a | b, hy⟩
    · exact .single (by simp [K])
    · exact (ReflTransGen.single (b := ⟨.inl a₀, ha₀⟩) (by simp [K])).tail (by simp [K])
  exact fun x y ↦ (hto x).trans (hfrom y)

/-- For `1 ≤ k` and `k ≤ m`, `Digraph.completeBipartiteGraph (Fin k) (Fin m)` is minimally
`k`-vertex-strong. -/
theorem isMinimallyStrong_completeBipartiteGraph {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) :
    (Digraph.completeBipartiteGraph (Fin k) (Fin m)).IsMinimallyStrong k := by
  refine ⟨isVertexStrong_completeBipartiteGraph hk hm, fun u v huv ↦ ?_⟩
  have hloop := isLoopless_completeBipartiteGraph k m
  rcases u with i | i <;> rcases v with j | j
  · simp at huv
  · exact (hloop.isCriticalArc_of_inDegree_eq huv
      (inDegree_completeBipartiteGraph_inr k m j)).2
  · exact (hloop.isCriticalArc_of_outDegree_eq huv
      (outDegree_completeBipartiteGraph_inr k m i)).2
  · simp at huv

/-- For every `k ≥ 2`, the sharpness digraph `sharpDigraph k (2 * k)` of order `3 * k - 1` is not
isomorphic to `Digraph.completeBipartiteGraph (Fin k) (Fin (2 * k - 1))`. -/
theorem isEmpty_iso_sharpDigraph_completeBipartiteGraph {k : ℕ} (hk : 2 ≤ k) :
    IsEmpty ((sharpDigraph k (2 * k)).Iso
      (Digraph.completeBipartiteGraph (Fin k) (Fin (2 * k - 1)))) := by
  refine ⟨fun φ ↦ ?_⟩
  let p₀ : Fin (k - 1) := ⟨0, by omega⟩
  have hout := φ.outDegree_eq (.inr p₀)
  rw [outDegree_sharpDigraph_inr p₀] at hout
  rcases hφ : φ (.inr p₀) with i | j
  · rw [hφ, outDegree_completeBipartiteGraph_inl] at hout
    omega
  · rw [hφ, outDegree_completeBipartiteGraph_inr] at hout
    omega

end CompleteBipartiteDigraph

end Papers.arxiv_2610_14979

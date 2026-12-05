module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00644.IntervalGraph
public import Papers.arxiv_2602_00644.ApproxAndDAG
public import Papers.arxiv_2602_00644.SplitGraphsFPT

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 8: FPT Algorithm for `T_{h+1}`-Free Edge Deletion on Interval Graphs

This module formalizes Section 8 of Gaikwad, Maity, and Leeja R (`arXiv:2602.00644`):

1. **Prefix subgraphs and path-decomposition separation**:
   `bagFinset`, `prefixVertices`, `prefixGraph`, `walk_hits_bag_of_le` (Helly/contiguity for
   walks along a path decomposition), and `prefix_reachable_iff_of_componentFaithful`.
2. **Lemma 15 (`lem12`)**: In any clique path decomposition `B` of `G` and any edge deletion set
   `F` with `|F| ≤ k`, at most one connected component of `G_i \ F_i` intersecting bag `B_i` has
   size strictly greater than `k + 1` (in fact `> k`) (`lemma15_interval_at_most_one_large`).
3. **Theorem 16**: Fixed-parameter tractability of `T_{h+1}-Free Edge Deletion` on interval
   graphs parameterized by `k`:
   - **Case 1 (`h ≤ k + 1`)**: Kernelization via `ApproxAndDAG` (`theorem16_small_h_kernel_card`,
     `theorem16_small_h_kernel_edges`) yielding at most `2k(k + 1)` vertices and
     `2k(k + 1)^2 + k` edges.
   - **Case 2 (`h > k + 1`)**: Dynamic programming table `IntervalDPFeasible` over a nice clique
     path decomposition with exact base, introduce, and forget recurrences, complete soundness
     and completeness (`theorem16_dp_iff_hasTFreeEdgeDeletion`), and Lemma 15 state-space pruning
     bounds (`theorem16_pruning_sound`, `theorem16_pruned_card_large_bag`,
     `theorem16_pruned_card_small_bag`: `≤ h` states when `|B_i| > k + 1` and
     `≤ (k + 1)^(2k + 2) * h` states when `|B_i| ≤ k + 1`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2602_00644

section IntervalPrefix

variable {V : Type*} [Fintype V]

/-- Finite set of vertices belonging to bag `B i`. -/
noncomputable def bagFinset {m : ℕ} (B : Fin m → Set V) (i : Fin m) : Finset V :=
  let _ : ∀ v, Decidable (v ∈ B i) := fun _ ↦ Classical.propDecidable _
  Finset.univ.filter fun v ↦ v ∈ B i

/-- Membership characterization for `bagFinset`. -/
lemma mem_bagFinset {m : ℕ} (B : Fin m → Set V) (i : Fin m) {v : V} :
    v ∈ bagFinset B i ↔ v ∈ B i := by
  classical
  simp [bagFinset]

/-- Finite set of vertices appearing in bags `B 0, ..., B i`. -/
noncomputable def prefixVertices {m : ℕ} (B : Fin m → Set V) (i : Fin m) : Finset V :=
  let _ : ∀ j v, Decidable (v ∈ B j) := fun _ _ ↦ Classical.propDecidable _
  Finset.univ.filter fun v ↦ ∃ j : Fin m, j ≤ i ∧ v ∈ B j

/-- The prefix subgraph `G_i` on vertex type `V` retaining exactly those edges of `G` with both
endpoints in `prefixVertices B i`. -/
def prefixGraph (G : SimpleGraph V) {m : ℕ} (B : Fin m → Set V) (i : Fin m) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ prefixVertices B i ∧ v ∈ prefixVertices B i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization for `prefixGraph`. -/
lemma prefixGraph_adj {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V} {i : Fin m} {u v : V} :
    (prefixGraph G B i).Adj u v ↔ G.Adj u v ∧ u ∈ prefixVertices B i ∧ v ∈ prefixVertices B i :=
  Iff.rfl

/-- Every bag `B i` is contained in `prefixVertices B i`. -/
lemma bagFinset_subset_prefixVertices {m : ℕ} (B : Fin m → Set V) (i : Fin m) :
    bagFinset B i ⊆ prefixVertices B i := by
  classical
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, i, le_rfl, (Finset.mem_filter.mp hv).2⟩

/-- In a path decomposition, `prefixVertices` is monotone in the bag index. -/
lemma prefixVertices_mono {m : ℕ} (B : Fin m → Set V) {i j : Fin m} (hij : i ≤ j) :
    prefixVertices B i ⊆ prefixVertices B j := by
  classical
  intro v hv
  obtain ⟨r, hri, hvr⟩ := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, r, hri.trans hij, hvr⟩

/-- At the last bag `m - 1` of a path decomposition, `prefixVertices` covers all of `V`. -/
lemma prefixVertices_last {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : G.IsPathDecomposition B) (hm : 1 ≤ m) :
    prefixVertices B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = Finset.univ := by
  classical
  ext v
  simp only [prefixVertices, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  obtain ⟨j, hj⟩ := hB.exists_mem_of_vertex v
  exact ⟨j, Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt), hj⟩

/-- At the last bag `m - 1`, `prefixGraph G B (m - 1) = G`. -/
lemma prefixGraph_last {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : G.IsPathDecomposition B) (hm : 1 ≤ m) :
    prefixGraph G B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = G := by
  ext u v
  simp [prefixGraph, prefixVertices_last hB hm]

omit [Fintype V] in
/-- **Walk separation / Helly property for path decompositions**: along any walk in `G` from `a`
(appearing in bag `j₁`) to `b` (appearing in bag `j₂`), every intermediate bag `j` with
`j₁ ≤ j ≤ j₂` contains some vertex of the walk. -/
theorem walk_hits_bag_of_le {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : G.IsPathDecomposition B) {a b : V} (p : G.Walk a b) :
    ∀ {j₁ j j₂ : Fin m}, j₁ ≤ j → j ≤ j₂ → a ∈ B j₁ → b ∈ B j₂ →
      ∃ w ∈ p.support, w ∈ B j := by
  induction p with
  | nil =>
    intro j₁ j j₂ h1 h2 ha hb
    exact ⟨_, SimpleGraph.Walk.start_mem_support _, hB.inter_subset_of_le h1 h2 ⟨ha, hb⟩⟩
  | @cons a x b hax p' ih =>
    intro j₁ j j₂ h1 h2 ha hb
    obtain ⟨j', haj', hxj'⟩ := hB.exists_bag_of_adj hax
    by_cases hjj' : j ≤ j'
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, hB.inter_subset_of_le h1 hjj' ⟨ha, haj'⟩⟩
    · push Not at hjj'
      obtain ⟨w, hw, hwB⟩ := ih (le_of_lt hjj') h2 hxj' hb
      exact ⟨w, List.mem_cons_of_mem a hw, hwB⟩

/-- Every vertex reachable in `(prefixGraph G B i).deleteEdges F` from a vertex in
`prefixVertices B i` also belongs to `prefixVertices B i`. -/
lemma reachable_prefixGraph_mem {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (i : Fin m) (F : Set (Sym2 V)) {u w : V} (hu : u ∈ prefixVertices B i)
    (hr : ((prefixGraph G B i).deleteEdges F).Reachable u w) :
    w ∈ prefixVertices B i := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | @cons _ _ _ hab _ ih => exact ih ((prefixGraph G B i).deleteEdges_adj.mp hab).1.2.2

/-- **Lemma 15 (`lem12`)**: Let `B : Fin m → Set V` be a clique path decomposition of `G` and let
`F` be any set of at most `k` deleted edges. Then for any bag `B i`, any two distinct connected
components `C₁, C₂` of `G_i \ F_i` intersecting `B i` cannot both have size strictly greater than
`k` (in particular, at most one has size `> k + 1`). -/
theorem lemma15_interval_at_most_one_large {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : IsCliquePathDecomposition G B) (i : Fin m)
    (F : Finset (Sym2 V)) (k : ℕ) (hFcard : F.card ≤ k)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ B i) (hu₂ : u₂ ∈ B i)
    (hsep : ¬ ((prefixGraph G B i).deleteEdges (F : Set (Sym2 V))).Reachable u₁ u₂) :
    (@Finset.filter V (fun w ↦
      ((prefixGraph G B i).deleteEdges (F : Set (Sym2 V))).Reachable u₁ w)
      (Classical.decPred _) Finset.univ).card ≤ k ∨
    (@Finset.filter V (fun w ↦
      ((prefixGraph G B i).deleteEdges (F : Set (Sym2 V))).Reachable u₂ w)
      (Classical.decPred _) Finset.univ).card ≤ k := by
  classical
  set H := (prefixGraph G B i).deleteEdges (F : Set (Sym2 V))
  let C₁ : Finset V := Finset.univ.filter fun w ↦ H.Reachable u₁ w
  let C₂ : Finset V := Finset.univ.filter fun w ↦ H.Reachable u₂ w
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hsep ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have hC₁_sub : C₁ ⊆ prefixVertices B i := fun w hw ↦
    reachable_prefixGraph_mem i (F : Set (Sym2 V))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, i, le_rfl, hu₁⟩) (Finset.mem_filter.mp hw).2
  have hC₂_sub : C₂ ⊆ prefixVertices B i := fun w hw ↦
    reachable_prefixGraph_mem i (F : Set (Sym2 V))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, i, le_rfl, hu₂⟩) (Finset.mem_filter.mp hw).2
  let bags₁ : Finset (Fin m) := Finset.univ.filter fun j ↦ j ≤ i ∧ ∃ v ∈ C₁, v ∈ B j
  let bags₂ : Finset (Fin m) := Finset.univ.filter fun j ↦ j ≤ i ∧ ∃ v ∈ C₂, v ∈ B j
  have hne₁ : bags₁.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, u₁,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, SimpleGraph.Reachable.refl u₁⟩, hu₁⟩⟩
  have hne₂ : bags₂.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, u₂,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, SimpleGraph.Reachable.refl u₂⟩, hu₂⟩⟩
  let f₁ : Fin m := bags₁.min' hne₁
  let f₂ : Fin m := bags₂.min' hne₂
  -- Helper: if `f_b ≤ f_a`, every vertex in `C_a` shares a clique bag `≤ i` with some vertex in
  -- `C_b`, producing `C_a.card` distinct edges in `F`.
  have hbound : ∀ {u_a u_b : V},
      u_a ∈ B i → u_b ∈ B i → ¬ H.Reachable u_a u_b →
      let C_a := Finset.univ.filter fun w ↦ H.Reachable u_a w
      let C_b := Finset.univ.filter fun w ↦ H.Reachable u_b w
      ∀ (j_b : Fin m), j_b ≤ i → (∃ w ∈ C_b, w ∈ B j_b) →
      (∀ v ∈ C_a, ∃ j : Fin m, j_b ≤ j ∧ j ≤ i ∧ v ∈ B j) →
      C_a.card ≤ F.card := by
    intro u_a u_b _ hub hsep_ab C_a C_b j_b _ ⟨w₀, hw₀C, hw₀B⟩ hall_a
    have hdisj_ab : Disjoint C_a C_b := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hsep_ab ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    -- Every bag `j ∈ [j_b, i]` meets `C_b` via a walk in `H` (hence `G`) from `w₀` to `u_b`.
    have hCb_hits : ∀ j : Fin m, j_b ≤ j → j ≤ i → ∃ w ∈ C_b, w ∈ B j := by
      intro j h1 h2
      have hreach_b : H.Reachable w₀ u_b := (Finset.mem_filter.mp hw₀C).2.symm
      obtain ⟨p⟩ := hreach_b
      have hsupp : ∀ w ∈ p.support, w ∈ C_b := by
        intro w hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        exact (Finset.mem_filter.mp hw₀C).2.trans
          (p.reachable_of_mem_support (SimpleGraph.Walk.start_mem_support p) hw)
      have hle_G : H ≤ G := fun x y h ↦ ((prefixGraph G B i).deleteEdges_adj.mp h).1.1
      let pG : G.Walk w₀ u_b := p.mapLe hle_G
      obtain ⟨w, hw_supp, hwB⟩ := walk_hits_bag_of_le hB.isPathDecomposition pG h1 h2 hw₀B hub
      have hw_p : w ∈ p.support := by simpa [pG] using hw_supp
      exact ⟨w, hsupp w hw_p, hwB⟩
    have hmatch : ∀ v : V, v ∈ C_a → ∃ w ∈ C_b, s(v, w) ∈ F := by
      intro v hv
      obtain ⟨j, hjb, hji, hvB⟩ := hall_a v hv
      obtain ⟨w, hwC, hwB⟩ := hCb_hits j hjb hji
      have hne : v ≠ w := fun heq ↦ Finset.disjoint_left.mp hdisj_ab hv (heq ▸ hwC)
      have hadjG : G.Adj v w := hB.isClique j hvB hwB hne
      have hv_pref : v ∈ prefixVertices B i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, j, hji, hvB⟩
      have hw_pref : w ∈ prefixVertices B i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, j, hji, hwB⟩
      refine ⟨w, hwC, ?_⟩
      by_contra hnotF
      have hadjH : H.Adj v w :=
        (prefixGraph G B i).deleteEdges_adj.mpr
          ⟨⟨hadjG, hv_pref, hw_pref⟩, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩
      exact hsep_ab (((Finset.mem_filter.mp hv).2.trans hadjH.reachable).trans
        (Finset.mem_filter.mp hwC).2.symm)
    let pick : V → Sym2 V := fun v ↦
      if hv : v ∈ C_a then s(v, (hmatch v hv).choose) else s(v, v)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro v hv
      have hv' : v ∈ C_a := Finset.mem_coe.mp hv
      dsimp only [pick]
      simp only [hv', ↓reduceDIte]
      exact Finset.mem_coe.mpr (hmatch v hv').choose_spec.2
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ C_a := Finset.mem_coe.mp hv₁
      have hv₂' : v₂ ∈ C_a := Finset.mem_coe.mp hv₂
      dsimp only [pick] at heq
      simp only [hv₁', hv₂', ↓reduceDIte] at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact (Finset.disjoint_left.mp hdisj_ab hv₁' (hmatch v₂ hv₂').choose_spec.1).elim
  rcases le_total f₂ f₁ with hle | hle
  · left
    have hf₂_mem := (Finset.mem_filter.mp (bags₂.min'_mem hne₂)).2
    refine (hbound hu₁ hu₂ hsep f₂ hf₂_mem.1 hf₂_mem.2 fun v hv ↦ ?_).trans hFcard
    obtain ⟨j, hji, hvB⟩ := (Finset.mem_filter.mp (hC₁_sub hv)).2
    have hj_in : j ∈ bags₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, v, hv, hvB⟩
    exact ⟨j, hle.trans (bags₁.min'_le j hj_in), hji, hvB⟩
  · right
    have hf₁_mem := (Finset.mem_filter.mp (bags₁.min'_mem hne₁)).2
    refine (hbound hu₂ hu₁ (fun h ↦ hsep h.symm) f₁ hf₁_mem.1 hf₁_mem.2 fun v hv ↦ ?_).trans hFcard
    obtain ⟨j, hji, hvB⟩ := (Finset.mem_filter.mp (hC₂_sub hv)).2
    have hj_in : j ∈ bags₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, v, hv, hvB⟩
    exact ⟨j, hle.trans (bags₂.min'_le j hj_in), hji, hvB⟩

/-- Corollary matching the exact statement of Lemma 15 (`lem12`) with strict threshold `k + 1`. -/
theorem lemma15_not_both_gt_k_add_one {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : IsCliquePathDecomposition G B) (i : Fin m)
    (F : Finset (Sym2 V)) (k : ℕ) (hFcard : F.card ≤ k)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ B i) (hu₂ : u₂ ∈ B i)
    (hsep : ¬ ((prefixGraph G B i).deleteEdges (F : Set (Sym2 V))).Reachable u₁ u₂) :
    ¬ (k + 1 < (@Finset.filter V (fun w ↦
        ((prefixGraph G B i).deleteEdges (F : Set (Sym2 V))).Reachable u₁ w)
        (Classical.decPred _) Finset.univ).card ∧
       k + 1 < (@Finset.filter V (fun w ↦
        ((prefixGraph G B i).deleteEdges (F : Set (Sym2 V))).Reachable u₂ w)
        (Classical.decPred _) Finset.univ).card) := by
  classical
  rintro ⟨h1, h2⟩
  rcases lemma15_interval_at_most_one_large hB i F k hFcard hu₁ hu₂ hsep with hc | hc <;> omega

end IntervalPrefix

/-! ### Section 8.2: Theorem 16 Case 1 (`h ≤ k + 1`, Kernelization) -/

section IntervalSmallH

variable {V : Type*} [Fintype V]

/-- **Theorem 16 (Case 1, `h ≤ k + 1` vertex kernel bound)**: When `h ≤ k + 1` and `(G, k, h)` is
a yes-instance, the `2kh`-vertex kernel from Section 6 has at most `2k(k + 1)` vertices. -/
theorem theorem16_small_h_kernel_card {G : SimpleGraph V} {k h : ℕ}
    (hh : h ≤ k + 1) (hyes : HasTFreeEdgeDeletion G k h) :
    (kernelVertices G h).card ≤ 2 * k * (k + 1) := by
  calc
    (kernelVertices G h).card ≤ 2 * k * h := kernel_card_le hyes
    _ ≤ 2 * k * (k + 1) := Nat.mul_le_mul_left (2 * k) hh

/-- **Theorem 16 (Case 1, `h ≤ k + 1` edge kernel bound)**: When `h ≤ k + 1` and `(G, k, h)` is
a yes-instance, the induced kernel graph has at most `2k(k + 1)^2 + k` edges. -/
theorem theorem16_small_h_kernel_edges {G : SimpleGraph V} {k h : ℕ}
    (hh : h ≤ k + 1) (hyes : HasTFreeEdgeDeletion G k h) :
    let _ := Classical.propDecidable
    (G.induce (kernelVertices G h : Set V)).edgeFinset.card ≤ 2 * k * (k + 1) ^ 2 + k := by
  classical
  have hsq : h ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left hh 2
  calc
    (G.induce (kernelVertices G h : Set V)).edgeFinset.card ≤ 2 * k * h ^ 2 + k :=
      kernel_edge_card_le hyes
    _ ≤ 2 * k * (k + 1) ^ 2 + k :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (2 * k) hsq) k

end IntervalSmallH

/-! ### Section 8.3: Theorem 16 Case 2 (Dynamic Programming on a Nice Clique Path Decomposition) -/

section IntervalDP

variable {V : Type*} [Fintype V]

/-- A valid DP state `(P, α)` at a bag `S : Finset V` with component bound `h`:
`P` is a partition of `S` into nonempty pairwise-disjoint blocks, and `α : Finset V → ℕ` assigns
each block `p ∈ P` a size in `[p.card, h]` (and `0` outside `P`). -/
def IsBagState (S : Finset V) (h : ℕ) (P : Finset (Finset V)) (α : Finset V → ℕ) : Prop :=
  let _ := Classical.decEq V
  (∀ p ∈ P, p.Nonempty) ∧
  (P : Set (Finset V)).PairwiseDisjoint id ∧
  P.biUnion id = S ∧
  (∀ p ∈ P, p.card ≤ α p ∧ α p ≤ h) ∧
  (∀ p ∉ P, α p = 0)

/-- A DP state `(P, α)` at bag `S` is *Lemma-15 pruned* for budget `k` if:
(1) when `|S| > k + 1`, only the trivial partition `{S}` is kept (since `S` is a clique), and
(2) at most one block `p ∈ P` has `α p > k + 1`. -/
def IsPrunedBagState (S : Finset V) (k h : ℕ) (P : Finset (Finset V)) (α : Finset V → ℕ) : Prop :=
  let _ := Classical.decEq V
  IsBagState S h P α ∧
  (k + 1 < S.card → P = {S}) ∧
  (P.filter fun p ↦ k + 1 < α p).card ≤ 1

/-- Semantic realization of a DP state `(P, α)` at bag `i` by an edge deletion set `F`:
`F` deletes edges of `prefixGraph G B i`, every component of `H_i := (prefixGraph G B i) \ F`
on `prefixVertices B i` has size `≤ h`, the restrictions of components intersecting `bagFinset B i`
form the partition `P` with exact component sizes `α`, and every clique edge inside a single block
of `P` is kept (not in `F`). -/
def RealizesBagState (G : SimpleGraph V) {m : ℕ} (B : Fin m → Set V) (h : ℕ)
    (i : Fin m) (P : Finset (Finset V)) (α : Finset V → ℕ) (F : Finset (Sym2 V)) : Prop :=
  let _ := Classical.decEq V
  let H := (prefixGraph G B i).deleteEdges (F : Set (Sym2 V))
  let _ : ∀ u w, Decidable (H.Reachable u w) := fun _ _ ↦ Classical.propDecidable _
  let S := bagFinset B i
  (F : Set (Sym2 V)) ⊆ (prefixGraph G B i).edgeSet ∧
  (∀ v ∈ prefixVertices B i, (Finset.univ.filter fun w ↦ H.Reachable v w).card ≤ h) ∧
  P = S.image (fun u ↦ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ S) ∧
  (∀ u ∈ S, α ((Finset.univ.filter fun w ↦ H.Reachable u w) ∩ S) =
    (Finset.univ.filter fun w ↦ H.Reachable u w).card) ∧
  (∀ p ∉ P, α p = 0)

/-- The exact dynamic programming recurrence `IntervalDPFeasible G B h i hi P α c` on a nice clique
path decomposition `B : Fin m → Set V`, matching the base, introduce, and forget transitions of
Section 8 of `arXiv:2602.00644`. -/
noncomputable def IntervalDPFeasible (G : SimpleGraph V) {m : ℕ} (B : Fin m → Set V) (h : ℕ) :
    (i : ℕ) → (hi : i < m) → Finset (Finset V) → (Finset V → ℕ) → ℕ → Prop
  | 0, _, P, α, _ => P = ∅ ∧ ∀ p, α p = 0
  | i + 1, hi, P, α, c =>
    let _ := Classical.decEq V
    let S := bagFinset B ⟨i + 1, hi⟩
    let Sprev := bagFinset B ⟨i, by omega⟩
    let _ : Decidable (∃ v ∉ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩)) :=
      Classical.propDecidable _
    let _ : Decidable (∃ v ∈ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v}) :=
      Classical.propDecidable _
    IsBagState S h P α ∧
    (if hIntro : ∃ v ∉ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩) then
      let v := hIntro.choose
      ∃ Pq ∈ P, v ∈ Pq ∧
        S.card - Pq.card ≤ c ∧
        (if 1 < Pq.card then
          let Pq' := Pq.erase v
          let P' := insert Pq' (P.erase Pq)
          let α' := fun q ↦ if q = Pq' then α Pq - 1 else if q = Pq then 0 else α q
          IntervalDPFeasible G B h i (by omega) P' α' (c - (S.card - Pq.card))
        else
          α Pq = 1 ∧
          let P' := P.erase Pq
          let α' := fun q ↦ if q = Pq then 0 else α q
          IntervalDPFeasible G B h i (by omega) P' α' (c - (S.card - Pq.card)))
    else if hForg : ∃ v ∈ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v} then
      let v := hForg.choose
      (∃ Pq ∈ P,
        let Pq' := insert v Pq
        let P' := insert Pq' (P.erase Pq)
        let α' := fun q ↦ if q = Pq' then α Pq else if q = Pq then 0 else α q
        IntervalDPFeasible G B h i (by omega) P' α' c) ∨
      (∃ s : ℕ, 1 ≤ s ∧ s ≤ h ∧
        let P' := insert {v} P
        let α' := fun q ↦ if q = {v} then s else α q
        IntervalDPFeasible G B h i (by omega) P' α' c)
    else False)

/-- Helper: in a nice clique path decomposition, if `B (i + 1) = insert v (B i)` with `v ∉ B i`,
then `v` does not belong to any earlier bag `j ≤ i`. -/
lemma introduce_not_mem_prefix {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : G.IsPathDecomposition B) {i : ℕ} (hi : i + 1 < m) {v : V}
    (hvnot : v ∉ B ⟨i, by omega⟩) (hBeq : B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩)) :
    v ∉ prefixVertices B ⟨i, by omega⟩ := by
  classical
  intro hv
  obtain ⟨j, hji, hvj⟩ := (Finset.mem_filter.mp hv).2
  have hv_next : v ∈ B ⟨i + 1, hi⟩ := hBeq ▸ Set.mem_insert v _
  have hle2 : (⟨i, by omega⟩ : Fin m) ≤ ⟨i + 1, hi⟩ := Fin.le_def.mpr (Nat.le_succ i)
  exact hvnot (hB.inter_subset_of_le hji hle2 ⟨hvj, hv_next⟩)

/-- Helper: at an introduce step `B (i + 1) = insert v (B i)`,
`prefixVertices B (i + 1) = insert v (prefixVertices B i)`. -/
lemma prefixVertices_introduce {m : ℕ} {B : Fin m → Set V}
    {i : ℕ} (hi : i + 1 < m) {v : V}
    (hBeq : B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩)) :
    let _ := Classical.decEq V
    prefixVertices B ⟨i + 1, hi⟩ = insert v (prefixVertices B ⟨i, by omega⟩) := by
  classical
  ext w
  simp only [prefixVertices, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hwj⟩
    by_cases hjeq : j = ⟨i + 1, hi⟩
    · subst hjeq
      rw [hBeq] at hwj
      rcases Set.mem_insert_iff.mp hwj with rfl | hwi
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨i, by omega⟩, le_rfl, hwi⟩
    · have hjlt : j ≤ ⟨i, by omega⟩ := by
        have h1 : j.val ≤ i + 1 := Fin.le_def.mp hj
        have h2 : j.val ≠ i + 1 := fun h ↦ hjeq (Fin.ext h)
        exact Fin.le_def.mpr (by dsimp only; omega)
      exact Or.inr ⟨j, hjlt, hwj⟩
  · rintro (rfl | ⟨j, hji, hwj⟩)
    · exact ⟨⟨i + 1, hi⟩, le_rfl, hBeq ▸ Set.mem_insert _ _⟩
    · exact ⟨j, hji.trans (Fin.le_def.mpr (Nat.le_succ i)), hwj⟩

/-- Helper: at a forget step `B (i + 1) = B i \ {v}`,
`prefixVertices B (i + 1) = prefixVertices B i`. -/
lemma prefixVertices_forget {m : ℕ} {B : Fin m → Set V}
    {i : ℕ} (hi : i + 1 < m) {v : V}
    (hBeq : B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v}) :
    prefixVertices B ⟨i + 1, hi⟩ = prefixVertices B ⟨i, by omega⟩ := by
  classical
  ext w
  simp only [prefixVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hwj⟩
    by_cases hjeq : j = ⟨i + 1, hi⟩
    · subst hjeq
      rw [hBeq] at hwj
      exact ⟨⟨i, by omega⟩, le_rfl, hwj.1⟩
    · have hjlt : j ≤ ⟨i, by omega⟩ := by
        have h1 : j.val ≤ i + 1 := Fin.le_def.mp hj
        have h2 : j.val ≠ i + 1 := fun h ↦ hjeq (Fin.ext h)
        exact Fin.le_def.mpr (by dsimp only; omega)
      exact ⟨j, hjlt, hwj⟩
  · rintro ⟨j, hji, hwj⟩
    exact ⟨j, hji.trans (Fin.le_def.mpr (Nat.le_succ i)), hwj⟩

/-- Helper: at an introduce step `B (i + 1) = insert v (B i)` with `v ∉ B i`, the neighbors of `v`
inside `prefixVertices B i` are precisely the vertices of `B i`. -/
lemma introduce_adj_iff {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : IsCliquePathDecomposition G B) {i : ℕ} (hi : i + 1 < m) {v : V}
    (hvnot : v ∉ B ⟨i, by omega⟩) (hBeq : B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩))
    {u : V} (hu : u ∈ prefixVertices B ⟨i, by omega⟩) :
    G.Adj v u ↔ u ∈ B ⟨i, by omega⟩ := by
  classical
  constructor
  · intro hadj
    obtain ⟨j, hvj, huj⟩ := hB.isPathDecomposition.exists_bag_of_adj hadj
    obtain ⟨j', hj'i, huj'⟩ := (Finset.mem_filter.mp hu).2
    have hij : (⟨i, by omega⟩ : Fin m) ≤ j := by
      by_contra hlt
      push Not at hlt
      have hv_pref : v ∈ prefixVertices B ⟨i, by omega⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, j, le_of_lt hlt, hvj⟩
      exact introduce_not_mem_prefix hB.isPathDecomposition hi hvnot hBeq hv_pref
    exact hB.isPathDecomposition.inter_subset_of_le hj'i hij ⟨huj', huj⟩
  · intro hui
    have hv_in : v ∈ B ⟨i + 1, hi⟩ := hBeq ▸ Set.mem_insert _ _
    have hu_in : u ∈ B ⟨i + 1, hi⟩ := hBeq ▸ Set.mem_insert_of_mem v hui
    have hne : v ≠ u := fun h ↦ hvnot (h ▸ hui)
    exact hB.isClique ⟨i + 1, hi⟩ hv_in hu_in hne

/-- Helper: any `RealizesBagState` satisfies `IsBagState`. -/
lemma isBagState_of_realizes {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V} {h : ℕ}
    {i : Fin m} {P : Finset (Finset V)} {α : Finset V → ℕ} {F : Finset (Sym2 V)}
    (hR : RealizesBagState G B h i P α F) :
    IsBagState (bagFinset B i) h P α := by
  classical
  rcases hR with ⟨_, hbnd, hPeq, hαeq, hα0⟩
  set H := (prefixGraph G B i).deleteEdges (F : Set (Sym2 V))
  set S := bagFinset B i
  refine ⟨?_, ?_, ?_, ?_, hα0⟩
  · intro p hp
    rw [hPeq] at hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨u, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, hu⟩⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint p₁ p₂
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [hPeq] at hp₁ hp₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hp₂
    have hr1 : H.Reachable u₁ x := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).1).2
    have hr2 : H.Reachable u₂ x := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂).1).2
    have hr12 : H.Reachable u₁ u₂ := hr1.trans hr2.symm
    apply hne
    ext w
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, hs⟩ ↦ ⟨hr12.symm.trans h1, hs⟩, fun ⟨h2, hs⟩ ↦ ⟨hr12.trans h2, hs⟩⟩
  · rw [hPeq]
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩; exact (Finset.mem_inter.mp hx).2
    · intro hxS
      exact ⟨(Finset.univ.filter fun w ↦ H.Reachable x w) ∩ S, ⟨x, hxS, rfl⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩, hxS⟩⟩
  · intro p hp
    rw [hPeq] at hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    rw [hαeq u hu]
    exact ⟨Finset.card_le_card Finset.inter_subset_left,
      hbnd u (bagFinset_subset_prefixVertices B i hu)⟩

/-- Helper: **Soundness** of `IntervalDPFeasible` — every feasible DP entry `(P, α, c)` at node
`i` is realized by an edge deletion set `F ⊆ E(G_i)` with `F.card ≤ c`. -/
theorem intervalDP_sound {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : IsNiceCliquePathDecomposition G B) (h : ℕ) :
    ∀ (i : ℕ) (hi : i < m) (P : Finset (Finset V)) (α : Finset V → ℕ) (c : ℕ),
      IntervalDPFeasible G B h i hi P α c →
      ∃ F : Finset (Sym2 V), F.card ≤ c ∧ RealizesBagState G B h ⟨i, hi⟩ P α F := by
  classical
  intro i
  induction i with
  | zero =>
    intro hi P α c ⟨hP, hα⟩
    rcases hB.2 with ⟨hm, hB0, _, _⟩
    have hS0 : bagFinset B ⟨0, hi⟩ = ∅ := by
      ext v; simp [bagFinset, hB0]
    have hPref0 : prefixVertices B ⟨0, hi⟩ = ∅ := by
      ext v
      simp only [prefixVertices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists, not_and]
      intro j hj
      have hj0 : j = ⟨0, hi⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hj))
      rw [hj0, hB0]; exact id
    refine ⟨∅, Nat.zero_le c, by simp, ?_, ?_, ?_, fun p _ ↦ hα p⟩
    · intro v hv; rw [hPref0] at hv; simp at hv
    · simp [hP, hS0]
    · intro u hu; rw [hS0] at hu; simp at hu
  | succ i ih =>
    intro hi P α c ⟨hBag, hStep⟩
    set S := bagFinset B ⟨i + 1, hi⟩
    set Sprev := bagFinset B ⟨i, by omega⟩
    have htr := hB.2.choose_spec.2.2 i hi
    by_cases hIntro : ∃ v ∉ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩)
    · -- **Introduce node**: `B (i + 1) = insert v (B i)`, `v ∉ B i`.
      simp only [hIntro, ↓reduceDIte] at hStep
      set v := hIntro.choose
      have hvnot : v ∉ B ⟨i, by omega⟩ := hIntro.choose_spec.1
      have hBeq : B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩) := hIntro.choose_spec.2
      have hSeq : S = insert v Sprev := by
        ext w; simp [S, Sprev, bagFinset, hBeq]
      have hvnotSprev : v ∉ Sprev := by simp [Sprev, bagFinset, hvnot]
      have hvnotPref : v ∉ prefixVertices B ⟨i, by omega⟩ :=
        introduce_not_mem_prefix hB.isPathDecomposition hi hvnot hBeq
      have hPrefEq : prefixVertices B ⟨i + 1, hi⟩ = insert v (prefixVertices B ⟨i, by omega⟩) :=
        prefixVertices_introduce hi hBeq
      obtain ⟨Pq, hPqP, hvPq, hcost_le, hbranch⟩ := hStep
      -- Let `F_prev` be the IH deletion set on `prefixGraph G B i`.
      -- Construct `F := F_prev ∪ (S \ Pq).image (fun u ↦ s(v, u))`.
      have hPq_sub : Pq ⊆ S := by
        rw [← hBag.2.2.1]; exact Finset.subset_biUnion_of_mem id hPqP
      have hSdiff_sub : S \ Pq ⊆ Sprev := by
        intro u hu
        obtain ⟨huS, hunotPq⟩ := Finset.mem_sdiff.mp hu
        rw [hSeq] at huS
        rcases Finset.mem_insert.mp huS with rfl | huSp
        · exact (hunotPq hvPq).elim
        · exact huSp
      have hPq_erase_sub : Pq.erase v ⊆ Sprev := by
        intro u hu
        obtain ⟨hune, huPq⟩ := Finset.mem_erase.mp hu
        have huS := hPq_sub huPq
        rw [hSeq] at huS
        exact (Finset.mem_insert.mp huS).resolve_left hune
      -- Helper connecting `H` (after adding `v` and deleting `F_new`) to `Hprev`.
      have hbuild : ∀ (Fprev : Finset (Sym2 V)),
          (Fprev : Set (Sym2 V)) ⊆ (prefixGraph G B ⟨i, by omega⟩).edgeSet →
          let Fnew : Finset (Sym2 V) := (S \ Pq).image fun u ↦ s(v, u)
          let F := Fprev ∪ Fnew
          (F : Set (Sym2 V)) ⊆ (prefixGraph G B ⟨i + 1, hi⟩).edgeSet ∧
          F.card ≤ Fprev.card + (S.card - Pq.card) ∧
          (∀ u ∈ prefixVertices B ⟨i, by omega⟩, ∀ w ∈ prefixVertices B ⟨i, by omega⟩,
            ((prefixGraph G B ⟨i + 1, hi⟩).deleteEdges (F : Set (Sym2 V))).Adj u w ↔
            ((prefixGraph G B ⟨i, by omega⟩).deleteEdges (Fprev : Set (Sym2 V))).Adj u w) ∧
          (∀ u, ((prefixGraph G B ⟨i + 1, hi⟩).deleteEdges (F : Set (Sym2 V))).Adj v u ↔
            u ∈ Pq.erase v) := by
        intro Fprev hFprev_sub Fnew F
        have hFnew_sub : (Fnew : Set (Sym2 V)) ⊆ (prefixGraph G B ⟨i + 1, hi⟩).edgeSet := by
          intro e he
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
          have huSprev : u ∈ Sprev := hSdiff_sub hu
          have huB : u ∈ B ⟨i, by omega⟩ := (Finset.mem_filter.mp huSprev).2
          have huPref : u ∈ prefixVertices B ⟨i, by omega⟩ :=
            bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
          have hadjG : G.Adj v u :=
            (introduce_adj_iff hB.isCliquePathDecomposition hi hvnot hBeq huPref).mpr huB
          exact (prefixGraph G B ⟨i + 1, hi⟩).mem_edgeSet.mpr
            ⟨hadjG, hPrefEq ▸ Finset.mem_insert_self v _, hPrefEq ▸ Finset.mem_insert_of_mem huPref⟩
        have hFprev_sub' : (Fprev : Set (Sym2 V)) ⊆ (prefixGraph G B ⟨i + 1, hi⟩).edgeSet := by
          intro e he
          have h1 := hFprev_sub he
          induction e using Sym2.ind with
          | _ a b =>
            have h2 := (prefixGraph G B ⟨i, by omega⟩).mem_edgeSet.mp h1
            exact (prefixGraph G B ⟨i + 1, hi⟩).mem_edgeSet.mpr
              ⟨h2.1, hPrefEq ▸ Finset.mem_insert_of_mem h2.2.1,
                hPrefEq ▸ Finset.mem_insert_of_mem h2.2.2⟩
        have hF_card : F.card ≤ Fprev.card + (S.card - Pq.card) := by
          calc
            F.card ≤ Fprev.card + Fnew.card := Finset.card_union_le _ _
            _ ≤ Fprev.card + (S \ Pq).card := Nat.add_le_add_left Finset.card_image_le _
            _ = Fprev.card + (S.card - Pq.card) := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPq_sub]
        have hFnew_no_prev : ∀ u ∈ prefixVertices B ⟨i, by omega⟩,
            ∀ w ∈ prefixVertices B ⟨i, by omega⟩, s(u, w) ∉ Fnew := by
          intro u hu w hw hm
          obtain ⟨z, _, heq⟩ := Finset.mem_image.mp hm
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hvnotPref hu
          · exact hvnotPref hw
        have hFprev_no_v : ∀ u, s(v, u) ∉ Fprev := by
          intro u hm
          have h1 :=
            (prefixGraph G B ⟨i, by omega⟩).mem_edgeSet.mp (hFprev_sub (Finset.mem_coe.mpr hm))
          exact hvnotPref h1.2.1
        refine ⟨by rw [Finset.coe_union]; exact Set.union_subset hFprev_sub' hFnew_sub,
          hF_card, ?_, ?_⟩
        · intro u hu w hw
          rw [(prefixGraph G B ⟨i + 1, hi⟩).deleteEdges_adj,
            (prefixGraph G B ⟨i, by omega⟩).deleteEdges_adj]
          simp only [prefixGraph, F, hPrefEq, Finset.mem_insert, hu, hw, or_true, and_true,
            Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or]
          exact ⟨fun ⟨hadj, h1, _⟩ ↦ ⟨hadj, h1⟩,
            fun ⟨hadj, h1⟩ ↦ ⟨hadj, h1, hFnew_no_prev u hu w hw⟩⟩
        · intro u
          rw [(prefixGraph G B ⟨i + 1, hi⟩).deleteEdges_adj]
          simp only [prefixGraph, F, hPrefEq, Finset.mem_insert, true_or, true_and,
            Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or, hFprev_no_v u,
            not_false_eq_true]
          constructor
          · rintro ⟨⟨hadjG, rfl | huPref⟩, hnotNew⟩
            · exact (G.loopless.irrefl v hadjG).elim
            · have huB : u ∈ B ⟨i, by omega⟩ :=
                (introduce_adj_iff hB.isCliquePathDecomposition hi hvnot hBeq huPref).mp hadjG
              have huS : u ∈ S := by
                rw [hSeq]
                exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huB⟩)
              have huPq : u ∈ Pq := by
                by_contra hnotPq
                apply hnotNew
                exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huS, hnotPq⟩, rfl⟩
              exact Finset.mem_erase.mpr ⟨hadjG.ne.symm, huPq⟩
          · intro huErase
            have huSprev : u ∈ Sprev := hPq_erase_sub huErase
            have huB : u ∈ B ⟨i, by omega⟩ := (Finset.mem_filter.mp huSprev).2
            have huPref : u ∈ prefixVertices B ⟨i, by omega⟩ :=
              bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
            have hadjG : G.Adj v u :=
              (introduce_adj_iff hB.isCliquePathDecomposition hi hvnot hBeq huPref).mpr huB
            refine ⟨⟨hadjG, Or.inr huPref⟩, fun hm ↦ ?_⟩
            obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hm
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_erase.mp huErase).2
            · exact (Finset.mem_sdiff.mp hz).2 hvPq
      -- Split on `1 < Pq.card` vs `Pq.card = 1`
      split_ifs at hbranch with hPq_gt
      · -- Case 1: `1 < Pq.card`
        set Pq' := Pq.erase v
        set P' := insert Pq' (P.erase Pq)
        set α' := fun q ↦ if q = Pq' then α Pq - 1 else if q = Pq then 0 else α q
        obtain ⟨Fprev, hFprev_card, hRprev⟩ := ih (by omega) P' α' (c - (S.card - Pq.card)) hbranch
        obtain ⟨hFprev_sub, hprev_bnd, hP'eq, hα'eq, hα'0⟩ := hRprev
        obtain ⟨hF_sub, hF_card, hadj_old, hadj_v⟩ := hbuild Fprev hFprev_sub
        set Fnew : Finset (Sym2 V) := (S \ Pq).image fun u ↦ s(v, u)
        set F := Fprev ∪ Fnew
        set Hprev := (prefixGraph G B ⟨i, by omega⟩).deleteEdges (Fprev : Set (Sym2 V))
        set H := (prefixGraph G B ⟨i + 1, hi⟩).deleteEdges (F : Set (Sym2 V))
        -- Pick a witness `u₀ ∈ Pq'`
        have hPq'_ne : Pq'.Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hvPq]; omega
        obtain ⟨u₀, hu₀⟩ := hPq'_ne
        have hu₀_Sprev : u₀ ∈ Sprev := hPq_erase_sub hu₀
        have hu₀_pref : u₀ ∈ prefixVertices B ⟨i, by omega⟩ :=
          bagFinset_subset_prefixVertices B ⟨i, by omega⟩ hu₀_Sprev
        have hIsBag' : IsBagState Sprev h P' α' :=
          isBagState_of_realizes ⟨hFprev_sub, hprev_bnd, hP'eq, hα'eq, hα'0⟩
        have hu0_block : (Finset.univ.filter fun w ↦ Hprev.Reachable u₀ w) ∩ Sprev = Pq' := by
          have hmem1 : (Finset.univ.filter fun w ↦ Hprev.Reachable u₀ w) ∩ Sprev ∈ P' := by
            rw [hP'eq]; exact Finset.mem_image.mpr ⟨u₀, hu₀_Sprev, rfl⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hIsBag'.2.1 hmem1 (Finset.mem_insert_self _ _) hne)
            (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ u₀, SimpleGraph.Reachable.refl u₀⟩, hu₀_Sprev⟩) hu₀
        -- All vertices of `Pq'` belong to the SAME component of `Hprev` (namely `u₀`'s).
        have hPq'_conn : ∀ u ∈ Pq', Hprev.Reachable u₀ u := by
          intro u hu
          have hu_in : u ∈ (Finset.univ.filter fun w ↦ Hprev.Reachable u₀ w) ∩ Sprev :=
            hu0_block ▸ hu
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hu_in).1).2
        -- Therefore on `prefixVertices B i`, `H.Reachable` is IDENTICAL to `Hprev.Reachable`!
        have hreach_old : ∀ x ∈ prefixVertices B ⟨i, by omega⟩,
            ∀ y ∈ prefixVertices B ⟨i, by omega⟩,
            H.Reachable x y ↔ Hprev.Reachable x y := by
          intro x hx y hy
          constructor
          · intro hr
            obtain ⟨p⟩ := hr
            suffices ∀ n : ℕ, ∀ {a b : V} (w : H.Walk a b), w.length ≤ n →
                a ∈ prefixVertices B ⟨i, by omega⟩ → b ∈ prefixVertices B ⟨i, by omega⟩ →
                Hprev.Reachable a b from this p.length p le_rfl hx hy
            intro n
            induction n with
            | zero =>
              intro a b w hlen _ _
              cases w with
              | nil => exact SimpleGraph.Reachable.refl a
              | cons _ _ => simp at hlen
            | succ n ihw =>
              intro a b w hlen ha hb
              cases w with
              | nil => exact SimpleGraph.Reachable.refl a
              | @cons a c b hac p' =>
                by_cases hcv : c = v
                · subst hcv
                  have ha_in : a ∈ Pq' := (hadj_v a).mp hac.symm
                  cases p' with
                  | nil => exact (hvnotPref hb).elim
                  | @cons _ b' _ hvb' p'' =>
                    have hb'_in : b' ∈ Pq' := (hadj_v b').mp hvb'
                    have hb'_pref : b' ∈ prefixVertices B ⟨i, by omega⟩ :=
                      bagFinset_subset_prefixVertices B ⟨i, by omega⟩ (hPq_erase_sub hb'_in)
                    have hstep : Hprev.Reachable a b' :=
                      (hPq'_conn a ha_in).symm.trans (hPq'_conn b' hb'_in)
                    have hlen'' : p''.length ≤ n := by
                      simp only [SimpleGraph.Walk.length_cons] at hlen; omega
                    exact hstep.trans (ihw p'' hlen'' hb'_pref hb)
                · have hc_pref : c ∈ prefixVertices B ⟨i, by omega⟩ := by
                    have hc1 : c ∈ prefixVertices B ⟨i + 1, hi⟩ :=
                      ((prefixGraph G B ⟨i + 1, hi⟩).deleteEdges_adj.mp hac).1.2.2
                    rw [hPrefEq] at hc1
                    exact (Finset.mem_insert.mp hc1).resolve_left hcv
                  have hac_prev : Hprev.Adj a c := (hadj_old a ha c hc_pref).mp hac
                  have hlen' : p'.length ≤ n := by
                    simp only [SimpleGraph.Walk.length_cons] at hlen; omega
                  exact hac_prev.reachable.trans (ihw p' hlen' hc_pref hb)
          · intro hr
            obtain ⟨p⟩ := hr
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a b d hab _ ihw =>
              have hb_pref : b ∈ prefixVertices B ⟨i, by omega⟩ :=
                ((prefixGraph G B ⟨i, by omega⟩).deleteEdges_adj.mp hab).1.2.2
              exact ((hadj_old a hx b hb_pref).mpr hab).reachable.trans (ihw hb_pref hy)
        have hreach_v : ∀ y ∈ prefixVertices B ⟨i, by omega⟩,
            H.Reachable v y ↔ Hprev.Reachable u₀ y := by
          intro y hy
          have hvu0 : H.Adj v u₀ := (hadj_v u₀).mpr hu₀
          exact ⟨fun hr ↦ (hreach_old u₀ hu₀_pref y hy).mp (hvu0.symm.reachable.trans hr),
            fun hr ↦ hvu0.reachable.trans ((hreach_old u₀ hu₀_pref y hy).mpr hr)⟩
        -- Component of any `x ∈ prefixVertices B (i + 1)` in `H`
        have hcomp_eq : ∀ x ∈ prefixVertices B ⟨i, by omega⟩,
            (Finset.univ.filter fun w ↦ H.Reachable x w) =
              if Hprev.Reachable u₀ x then
                insert v (Finset.univ.filter fun w ↦ Hprev.Reachable x w)
              else
                Finset.univ.filter fun w ↦ Hprev.Reachable x w := by
          intro x hx
          split_ifs with hxu0
          · ext w
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hxw
              have hw_pref := reachable_prefixGraph_mem ⟨i + 1, hi⟩ (F : Set (Sym2 V))
                (hPrefEq ▸ Finset.mem_insert_of_mem hx) hxw
              rw [hPrefEq] at hw_pref
              rcases Finset.mem_insert.mp hw_pref with rfl | hwp
              · exact Or.inl rfl
              · exact Or.inr ((hreach_old x hx w hwp).mp hxw)
            · rintro (rfl | hxw)
              · exact ((hreach_v x hx).mpr hxu0).symm
              · have hwp := reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hx hxw
                exact (hreach_old x hx w hwp).mpr hxw
          · ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hxw
              have hw_pref := reachable_prefixGraph_mem ⟨i + 1, hi⟩ (F : Set (Sym2 V))
                (hPrefEq ▸ Finset.mem_insert_of_mem hx) hxw
              rw [hPrefEq] at hw_pref
              rcases Finset.mem_insert.mp hw_pref with rfl | hwp
              · exact (hxu0 ((hreach_v x hx).mp hxw.symm)).elim
              · exact (hreach_old x hx w hwp).mp hxw
            · intro hxw
              have hwp := reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hx hxw
              exact (hreach_old x hx w hwp).mpr hxw
        have hcomp_v : (Finset.univ.filter fun w ↦ H.Reachable v w) =
            insert v (Finset.univ.filter fun w ↦ Hprev.Reachable u₀ w) := by
          have h1 := hcomp_eq u₀ hu₀_pref
          simp only [SimpleGraph.Reachable.refl, ↓reduceIte] at h1
          rw [← h1]
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hvu0 : H.Reachable v u₀ := ((hadj_v u₀).mpr hu₀).reachable
          exact ⟨fun h ↦ hvu0.symm.trans h, fun h ↦ hvu0.trans h⟩
        have hcomp_u0_card : (Finset.univ.filter fun w ↦ Hprev.Reachable u₀ w).card = α Pq - 1 := by
          have h2 := hα'eq u₀ hu₀_Sprev
          rw [hu0_block] at h2
          simp only [α', ↓reduceIte] at h2
          exact h2.symm
        have hv_not_comp_u0 : v ∉ Finset.univ.filter fun w ↦ Hprev.Reachable u₀ w := fun hm ↦
          hvnotPref (reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hu₀_pref
            (Finset.mem_filter.mp hm).2)
        have hαPq_ge : 1 ≤ α Pq := by
          have := (hBag.2.2.2.1 Pq hPqP).1
          omega
        have hcomp_v_card : (Finset.univ.filter fun w ↦ H.Reachable v w).card = α Pq := by
          rw [hcomp_v, Finset.card_insert_of_notMem hv_not_comp_u0, hcomp_u0_card]
          omega
        -- Helper: for any `u ∈ Sprev`, its `H`-block in `S` is `Pq` if `Hprev.Reachable u₀ u`,
        -- else its `Hprev`-block in `Sprev`.
        have hblock_u0 : (Finset.univ.filter fun w ↦ H.Reachable v w) ∩ S = Pq := by
          rw [hcomp_v, hSeq]
          ext w
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hw1, hwS⟩
            · exact hvPq
            · have hwp : w ∈ Sprev := hwS.resolve_left fun h ↦ hv_not_comp_u0 (h ▸ hw1)
              have : w ∈ Pq' := hu0_block ▸ Finset.mem_inter.mpr ⟨hw1, hwp⟩
              exact (Finset.mem_erase.mp this).2
          · intro hwPq
            by_cases hwv : w = v
            · subst hwv; exact ⟨Or.inl rfl, Or.inl rfl⟩
            · have hwPq' : w ∈ Pq' := Finset.mem_erase.mpr ⟨hwv, hwPq⟩
              have hw12 := Finset.mem_inter.mp (hu0_block.symm ▸ hwPq')
              exact ⟨Or.inr hw12.1, Or.inr hw12.2⟩
        refine ⟨F, by omega, hF_sub, ?_, ?_, ?_, hBag.2.2.2.2⟩
        · intro x hx
          rw [hPrefEq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · rw [hcomp_v_card]; exact (hBag.2.2.2.1 Pq hPqP).2
          · rw [hcomp_eq x hxp]
            split_ifs with hxu0
            · have heq : (Finset.univ.filter fun w ↦ Hprev.Reachable x w) =
                  (Finset.univ.filter fun w ↦ Hprev.Reachable u₀ w) := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h ↦ hxu0.trans h, fun h ↦ hxu0.symm.trans h⟩
              rw [heq, Finset.card_insert_of_notMem hv_not_comp_u0, hcomp_u0_card]
              have := (hBag.2.2.2.1 Pq hPqP).2
              omega
            · exact hprev_bnd x hxp
        · -- `P = S.image (fun u ↦ (comp H u) ∩ S)`
          change P = S.image (fun u ↦ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ S)
          ext q
          constructor
          · intro hqP
            by_cases hqPq : q = Pq
            · subst hqPq
              exact Finset.mem_image.mpr ⟨v, hSeq ▸ Finset.mem_insert_self v _, hblock_u0⟩
            · have hqP' : q ∈ P' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqPq, hqP⟩)
              rw [hP'eq] at hqP'
              obtain ⟨u, huSprev, hqu⟩ := Finset.mem_image.mp hqP'
              have hunot : ¬ Hprev.Reachable u₀ u := by
                intro hr
                have huPq' : u ∈ Pq' := by
                  rw [← hu0_block]
                  exact Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hr⟩, huSprev⟩
                have huq : u ∈ q := hqu ▸ Finset.mem_inter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huSprev⟩
                exact Finset.disjoint_left.mp (hBag.2.1 hqP hPqP hqPq) huq
                  (Finset.mem_erase.mp huPq').2
              refine Finset.mem_image.mpr ⟨u, hSeq ▸ Finset.mem_insert_of_mem huSprev, ?_⟩
              have hupref := bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
              rw [hcomp_eq u hupref, hSeq]
              simp only [hunot, ↓reduceIte]
              have hv_not : v ∉ Finset.univ.filter fun w ↦ Hprev.Reachable u w := fun hm ↦
                hvnotPref (reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hupref
                  (Finset.mem_filter.mp hm).2)
              rw [← hqu]
              ext w
              simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2.resolve_left fun h ↦ hv_not (h ▸ hw1)⟩,
                fun ⟨hw1, hw2⟩ ↦ ⟨hw1, Or.inr hw2⟩⟩
          · intro hq
            obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hq
            rw [hSeq] at huS
            rcases Finset.mem_insert.mp huS with rfl | huSprev
            · rw [hblock_u0]; exact hPqP
            · have hupref := bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
              by_cases hu0u : Hprev.Reachable u₀ u
              · have heq : (Finset.univ.filter fun w ↦ H.Reachable u w) =
                    (Finset.univ.filter fun w ↦ H.Reachable v w) := by
                  ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hvu : H.Reachable v u := (hreach_v u hupref).mpr hu0u
                  exact ⟨fun h ↦ hvu.trans h, fun h ↦ hvu.symm.trans h⟩
                rw [heq, hblock_u0]; exact hPqP
              · rw [hcomp_eq u hupref, hSeq]
                simp only [hu0u, ↓reduceIte]
                have hv_not : v ∉ Finset.univ.filter fun w ↦ Hprev.Reachable u w := fun hm ↦
                  hvnotPref (reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hupref
                    (Finset.mem_filter.mp hm).2)
                have hsame : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ insert v Sprev =
                    (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev := by
                  ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2.resolve_left fun h ↦ hv_not (h ▸ hw1)⟩,
                    fun ⟨hw1, hw2⟩ ↦ ⟨hw1, Or.inr hw2⟩⟩
                rw [hsame]
                have hmemP' : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev ∈ P' := by
                  rw [hP'eq]; exact Finset.mem_image.mpr ⟨u, huSprev, rfl⟩
                rcases Finset.mem_insert.mp hmemP' with hEqPq' | hmemEr
                · exfalso
                  have : u ∈ Pq' := hEqPq' ▸ Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr
                      ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huSprev⟩
                  exact hu0u (hPq'_conn u this)
                · exact (Finset.mem_erase.mp hmemEr).2
        · -- `α` matches exact component sizes on `S`
          change ∀ u ∈ S, α ((Finset.univ.filter fun w ↦ H.Reachable u w) ∩ S) =
            (Finset.univ.filter fun w ↦ H.Reachable u w).card
          intro u huS
          rw [hSeq] at huS
          rcases Finset.mem_insert.mp huS with rfl | huSprev
          · rw [hblock_u0, hcomp_v_card]
          · have hupref := bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
            by_cases hu0u : Hprev.Reachable u₀ u
            · have heq : (Finset.univ.filter fun w ↦ H.Reachable u w) =
                  (Finset.univ.filter fun w ↦ H.Reachable v w) := by
                ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hvu : H.Reachable v u := (hreach_v u hupref).mpr hu0u
                exact ⟨fun h ↦ hvu.trans h, fun h ↦ hvu.symm.trans h⟩
              rw [heq, hblock_u0, hcomp_v_card]
            · rw [hcomp_eq u hupref, hSeq]
              simp only [hu0u, ↓reduceIte]
              have hv_not : v ∉ Finset.univ.filter fun w ↦ Hprev.Reachable u w := fun hm ↦
                hvnotPref (reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hupref
                  (Finset.mem_filter.mp hm).2)
              have hsame : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ insert v Sprev =
                  (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev := by
                ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2.resolve_left fun h ↦ hv_not (h ▸ hw1)⟩,
                  fun ⟨hw1, hw2⟩ ↦ ⟨hw1, Or.inr hw2⟩⟩
              rw [hsame]
              have hmemP' : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev ∈ P' := by
                rw [hP'eq]; exact Finset.mem_image.mpr ⟨u, huSprev, rfl⟩
              have hne1 : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev ≠ Pq' := by
                intro heq
                have : u ∈ Pq' := heq ▸ Finset.mem_inter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huSprev⟩
                exact hu0u (hPq'_conn u this)
              have hne2 : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev ≠ Pq := by
                intro heq
                have : v ∈ Sprev := (Finset.mem_inter.mp (heq.symm ▸ hvPq)).2
                exact hvnotSprev this
              have hα' := hα'eq u huSprev
              change α' ((Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev) = _ at hα'
              dsimp only [α'] at hα'
              simp only [hne1, hne2, ↓reduceIte] at hα'
              exact hα'
      · -- Case 2: `Pq = {v}` (`¬ 1 < Pq.card`)
        obtain ⟨hαPq1, hbranch2⟩ := hbranch
        have hPq_eq_sing : Pq = {v} := by
          have hcard1 : Pq.card = 1 := by
            have hpos := Finset.card_pos.mpr (hBag.1 Pq hPqP)
            omega
          obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
          rw [Finset.mem_singleton.mp hvPq]
        set P' := P.erase Pq
        set α' := fun q ↦ if q = Pq then 0 else α q
        obtain ⟨Fprev, hFprev_card, hRprev⟩ := ih (by omega) P' α' (c - (S.card - Pq.card)) hbranch2
        obtain ⟨hFprev_sub, hprev_bnd, hP'eq, hα'eq, _⟩ := hRprev
        obtain ⟨hF_sub, hF_card, hadj_old, hadj_v⟩ := hbuild Fprev hFprev_sub
        set Fnew : Finset (Sym2 V) := (S \ Pq).image fun u ↦ s(v, u)
        set F := Fprev ∪ Fnew
        set Hprev := (prefixGraph G B ⟨i, by omega⟩).deleteEdges (Fprev : Set (Sym2 V))
        set H := (prefixGraph G B ⟨i + 1, hi⟩).deleteEdges (F : Set (Sym2 V))
        have hno_v_adj : ∀ u, ¬ H.Adj v u := by
          intro u hadj
          have : u ∈ Pq.erase v := (hadj_v u).mp hadj
          rw [hPq_eq_sing] at this; simp at this
        have hcomp_v : (Finset.univ.filter fun w ↦ H.Reachable v w) = {v} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hr
            obtain ⟨p⟩ := hr
            cases p with
            | nil => rfl
            | cons hab _ => exact (hno_v_adj _ hab).elim
          · rintro rfl; exact SimpleGraph.Reachable.refl v
        have hcomp_old : ∀ x ∈ prefixVertices B ⟨i, by omega⟩,
            (Finset.univ.filter fun w ↦ H.Reachable x w) =
              Finset.univ.filter fun w ↦ Hprev.Reachable x w := by
          intro x hx
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hr
            obtain ⟨p⟩ := hr
            have hw : ∀ {a b : V}, H.Walk a b → a ∈ prefixVertices B ⟨i, by omega⟩ →
                Hprev.Reachable a b := by
              intro a b walk
              induction walk with
              | nil => intro _; exact SimpleGraph.Reachable.refl _
              | @cons a b d hab _ ihw =>
                intro ha
                have hbv : b ≠ v := fun h ↦ hno_v_adj a (h ▸ hab.symm)
                have hb_pref : b ∈ prefixVertices B ⟨i, by omega⟩ := by
                  have hb1 := ((prefixGraph G B ⟨i + 1, hi⟩).deleteEdges_adj.mp hab).1.2.2
                  rw [hPrefEq] at hb1
                  exact (Finset.mem_insert.mp hb1).resolve_left hbv
                exact ((hadj_old a ha b hb_pref).mp hab).reachable.trans (ihw hb_pref)
            exact hw p hx
          · intro hr
            obtain ⟨p⟩ := hr
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons a b d hab _ ihw =>
              have hb_pref := ((prefixGraph G B ⟨i, by omega⟩).deleteEdges_adj.mp hab).1.2.2
              exact ((hadj_old a hx b hb_pref).mpr hab).reachable.trans (ihw hb_pref)
        refine ⟨F, by omega, hF_sub, ?_, ?_, ?_, hBag.2.2.2.2⟩
        · intro x hx
          rw [hPrefEq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · rw [hcomp_v, Finset.card_singleton]; have := (hBag.2.2.2.1 Pq hPqP).2; omega
          · rw [hcomp_old x hxp]; exact hprev_bnd x hxp
        · change P = S.image (fun u ↦ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ S)
          ext q
          constructor
          · intro hqP
            by_cases hqPq : q = Pq
            · subst hqPq
              refine Finset.mem_image.mpr ⟨v, hSeq ▸ Finset.mem_insert_self v _, ?_⟩
              rw [hcomp_v, hPq_eq_sing, hSeq]
              ext w; simp
            · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqPq, hqP⟩
              rw [hP'eq] at hqP'
              obtain ⟨u, huSprev, hqu⟩ := Finset.mem_image.mp hqP'
              have hupref := bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
              refine Finset.mem_image.mpr ⟨u, hSeq ▸ Finset.mem_insert_of_mem huSprev, ?_⟩
              rw [hcomp_old u hupref, hSeq, ← hqu]
              have hv_not : v ∉ Finset.univ.filter fun w ↦ Hprev.Reachable u w := fun hm ↦
                hvnotPref (reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hupref
                  (Finset.mem_filter.mp hm).2)
              ext w; simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2.resolve_left fun h ↦ hv_not (h ▸ hw1)⟩,
                fun ⟨hw1, hw2⟩ ↦ ⟨hw1, Or.inr hw2⟩⟩
          · intro hq
            obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hq
            rw [hSeq] at huS
            rcases Finset.mem_insert.mp huS with rfl | huSprev
            · have : (Finset.univ.filter fun w ↦ H.Reachable v w) ∩ S = Pq := by
                rw [hcomp_v, hPq_eq_sing, hSeq]; ext w; simp
              rw [this]; exact hPqP
            · have hupref := bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
              rw [hcomp_old u hupref, hSeq]
              have hv_not : v ∉ Finset.univ.filter fun w ↦ Hprev.Reachable u w := fun hm ↦
                hvnotPref (reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hupref
                  (Finset.mem_filter.mp hm).2)
              have hsame : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ insert v Sprev =
                  (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev := by
                ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2.resolve_left fun h ↦ hv_not (h ▸ hw1)⟩,
                  fun ⟨hw1, hw2⟩ ↦ ⟨hw1, Or.inr hw2⟩⟩
              rw [hsame]
              have hmemP' : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev ∈ P' := by
                rw [hP'eq]; exact Finset.mem_image.mpr ⟨u, huSprev, rfl⟩
              exact (Finset.mem_erase.mp hmemP').2
        · change ∀ u ∈ S, α ((Finset.univ.filter fun w ↦ H.Reachable u w) ∩ S) =
            (Finset.univ.filter fun w ↦ H.Reachable u w).card
          intro u huS
          rw [hSeq] at huS
          rcases Finset.mem_insert.mp huS with rfl | huSprev
          · have h1 : (Finset.univ.filter fun w ↦ H.Reachable v w) ∩ S = Pq := by
              rw [hcomp_v, hPq_eq_sing, hSeq]; ext w; simp
            rw [h1, hcomp_v, Finset.card_singleton, hαPq1]
          · have hupref := bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
            rw [hcomp_old u hupref, hSeq]
            have hv_not : v ∉ Finset.univ.filter fun w ↦ Hprev.Reachable u w := fun hm ↦
              hvnotPref (reachable_prefixGraph_mem ⟨i, by omega⟩ (Fprev : Set (Sym2 V)) hupref
                (Finset.mem_filter.mp hm).2)
            have hsame : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ insert v Sprev =
                (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev := by
              ext w; simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2.resolve_left fun h ↦ hv_not (h ▸ hw1)⟩,
                fun ⟨hw1, hw2⟩ ↦ ⟨hw1, Or.inr hw2⟩⟩
            rw [hsame]
            have hnePq : (Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev ≠ Pq := by
              intro heq
              have : v ∈ Sprev := (Finset.mem_inter.mp (heq.symm ▸ hvPq)).2
              exact hvnotSprev this
            have hα' := hα'eq u huSprev
            change α' ((Finset.univ.filter fun w ↦ Hprev.Reachable u w) ∩ Sprev) = _ at hα'
            dsimp only [α'] at hα'
            simp only [hnePq, ↓reduceIte] at hα'
            exact hα'
    · -- **Forget node**: `B (i + 1) = B i \ {v}`, `v ∈ B i`.
      have hForg : ∃ v ∈ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v} :=
        htr.resolve_left hIntro
      simp only [hIntro, hForg, ↓reduceDIte] at hStep
      set v := hForg.choose
      have hvB : v ∈ B ⟨i, by omega⟩ := hForg.choose_spec.1
      have hBeq : B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v} := hForg.choose_spec.2
      have hPrefEq : prefixVertices B ⟨i + 1, hi⟩ = prefixVertices B ⟨i, by omega⟩ :=
        prefixVertices_forget hi hBeq
      have hGraphEq : prefixGraph G B ⟨i + 1, hi⟩ = prefixGraph G B ⟨i, by omega⟩ := by
        ext a b; simp [prefixGraph, hPrefEq]
      have hSeq : S = Sprev.erase v := by
        ext w; simp [S, Sprev, bagFinset, hBeq, and_comm]
      have hinter_erase : ∀ A : Finset V, A ∩ Sprev.erase v = (A ∩ Sprev).erase v := fun A ↦ by
        ext w; simp [and_left_comm]
      have hvnotS : v ∉ S := by rw [hSeq]; exact Finset.notMem_erase v Sprev
      rcases hStep with ⟨Pq, hPqP, hstep1⟩ | ⟨s, _, _, hstep2⟩
      · -- Forget Case 1: `v` belonged to an existing block `Pq ∈ P`
        set Pq' := insert v Pq
        set P' := insert Pq' (P.erase Pq)
        set α' := fun q ↦ if q = Pq' then α Pq else if q = Pq then 0 else α q
        obtain ⟨F, hFcard, hRprev⟩ := ih (by omega) P' α' c hstep1
        obtain ⟨hFsub, hbnd, hP'eq, hα'eq, hα'0⟩ := hRprev
        set H := (prefixGraph G B ⟨i, by omega⟩).deleteEdges (F : Set (Sym2 V))
        refine ⟨F, hFcard, hGraphEq ▸ hFsub, ?_, ?_, ?_, hBag.2.2.2.2⟩
        · intro x hx; rw [hGraphEq]; exact hbnd x (hPrefEq ▸ hx)
        · rw [hGraphEq]
          change P = S.image (fun u ↦ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ S)
          have hPq_sub_S : Pq ⊆ S := by
            rw [← hBag.2.2.1]; exact Finset.subset_biUnion_of_mem id hPqP
          have hvnotPq : v ∉ Pq := fun hm ↦ hvnotS (hPq_sub_S hm)
          have hPq'_erase : Pq'.erase v = Pq := Finset.erase_insert hvnotPq
          -- Every block `q ∈ P'` restricts to `q.erase v` on `S = Sprev.erase v`.
          ext q
          constructor
          · intro hqP
            by_cases hqPq : q = Pq
            · subst hqPq
              obtain ⟨u, huPq⟩ := hBag.1 q hqP
              have huS : u ∈ S := hPq_sub_S huPq
              have huSprev : u ∈ Sprev := (Finset.mem_erase.mp (hSeq ▸ huS)).2
              have hmemP' : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P' := by
                rw [hP'eq]; exact Finset.mem_image.mpr ⟨u, huSprev, rfl⟩
              have hIsBag' := isBagState_of_realizes ⟨hFsub, hbnd, hP'eq, hα'eq, hα'0⟩
              have heq : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev = Pq' := by
                by_contra hne
                exact Finset.disjoint_left.mp (hIsBag'.2.1 hmemP' (Finset.mem_insert_self _ _) hne)
                  (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huSprev⟩)
                  (Finset.mem_insert_of_mem huPq)
              refine Finset.mem_image.mpr ⟨u, huS, ?_⟩
              rw [hSeq, hinter_erase, heq, hPq'_erase]
            · have hqP' : q ∈ P' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqPq, hqP⟩)
              rw [hP'eq] at hqP'
              obtain ⟨u, huSprev, hqu⟩ := Finset.mem_image.mp hqP'
              have hq_sub_S : q ⊆ S := by
                rw [← hBag.2.2.1]; exact Finset.subset_biUnion_of_mem id hqP
              have hvnotq : v ∉ q := fun hm ↦ hvnotS (hq_sub_S hm)
              have huq : u ∈ q := hqu ▸ Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huSprev⟩
              refine Finset.mem_image.mpr ⟨u, hq_sub_S huq, ?_⟩
              rw [hSeq, hinter_erase, hqu, Finset.erase_eq_of_notMem hvnotq]
          · intro hq
            obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hq
            have huSprev : u ∈ Sprev := (Finset.mem_erase.mp (hSeq ▸ huS)).2
            have hmemP' : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P' := by
              rw [hP'eq]; exact Finset.mem_image.mpr ⟨u, huSprev, rfl⟩
            rw [hSeq, hinter_erase]
            rcases Finset.mem_insert.mp hmemP' with hEq | hmemEr
            · rw [hEq, hPq'_erase]; exact hPqP
            · have hqP : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P :=
                (Finset.mem_erase.mp hmemEr).2
              have hvnotq : v ∉ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev := fun hm ↦
                hvnotS (by rw [← hBag.2.2.1]; exact Finset.mem_biUnion.mpr ⟨_, hqP, hm⟩)
              rw [Finset.erase_eq_of_notMem hvnotq]; exact hqP
        · change ∀ u ∈ S, α ((Finset.univ.filter fun w ↦
              ((prefixGraph G B ⟨i + 1, hi⟩).deleteEdges (F : Set (Sym2 V))).Reachable u w) ∩ S) =
            (Finset.univ.filter fun w ↦
              ((prefixGraph G B ⟨i + 1, hi⟩).deleteEdges (F : Set (Sym2 V))).Reachable u w).card
          intro u huS
          rw [hGraphEq]
          have huSprev : u ∈ Sprev := (Finset.mem_erase.mp (hSeq ▸ huS)).2
          have hmemP' : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P' := by
            rw [hP'eq]; exact Finset.mem_image.mpr ⟨u, huSprev, rfl⟩
          have hα' := hα'eq u huSprev
          change α' ((Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev) = _ at hα'
          rw [hSeq, hinter_erase]
          rcases Finset.mem_insert.mp hmemP' with hEq | hmemEr
          · have hvnotPq : v ∉ Pq := fun hm ↦
              hvnotS (by rw [← hBag.2.2.1]; exact Finset.mem_biUnion.mpr ⟨Pq, hPqP, hm⟩)
            rw [hEq, Finset.erase_insert hvnotPq]
            rw [hEq] at hα'
            dsimp only [α'] at hα'
            simp only [↓reduceIte] at hα'
            exact hα'
          · have hqP : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P :=
              (Finset.mem_erase.mp hmemEr).2
            have hqnePq : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ≠ Pq :=
              (Finset.mem_erase.mp hmemEr).1
            have hvnotq : v ∉ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev := fun hm ↦
              hvnotS (by rw [← hBag.2.2.1]; exact Finset.mem_biUnion.mpr ⟨_, hqP, hm⟩)
            have hqnePq' : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ≠ Pq' := fun h ↦
              hvnotq (h ▸ Finset.mem_insert_self v Pq)
            rw [Finset.erase_eq_of_notMem hvnotq]
            dsimp only [α'] at hα'
            simp only [hqnePq', hqnePq, ↓reduceIte] at hα'
            exact hα'
      · -- Forget Case 2: `{v}` was its own singleton block in `P'`
        set P' := insert {v} P
        set α' := fun q ↦ if q = {v} then s else α q
        obtain ⟨F, hFcard, hRprev⟩ := ih (by omega) P' α' c hstep2
        obtain ⟨hFsub, hbnd, hP'eq, hα'eq, _⟩ := hRprev
        set H := (prefixGraph G B ⟨i, by omega⟩).deleteEdges (F : Set (Sym2 V))
        refine ⟨F, hFcard, hGraphEq ▸ hFsub, ?_, ?_, ?_, hBag.2.2.2.2⟩
        · intro x hx; rw [hGraphEq]; exact hbnd x (hPrefEq ▸ hx)
        · rw [hGraphEq]
          change P = S.image (fun u ↦ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ S)
          ext q
          constructor
          · intro hqP
            have hqP' : q ∈ P' := Finset.mem_insert_of_mem hqP
            rw [hP'eq] at hqP'
            obtain ⟨u, huSprev, hqu⟩ := Finset.mem_image.mp hqP'
            have hq_sub_S : q ⊆ S := by
              rw [← hBag.2.2.1]; exact Finset.subset_biUnion_of_mem id hqP
            have hvnotq : v ∉ q := fun hm ↦ hvnotS (hq_sub_S hm)
            have huq : u ∈ q := hqu ▸ Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huSprev⟩
            refine Finset.mem_image.mpr ⟨u, hq_sub_S huq, ?_⟩
            rw [hSeq, hinter_erase, hqu, Finset.erase_eq_of_notMem hvnotq]
          · intro hq
            obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hq
            have huSprev : u ∈ Sprev := (Finset.mem_erase.mp (hSeq ▸ huS)).2
            have hune : u ≠ v := (Finset.mem_erase.mp (hSeq ▸ huS)).1
            have hmemP' : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P' := by
              rw [hP'eq]; exact Finset.mem_image.mpr ⟨u, huSprev, rfl⟩
            have hneSing : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ≠ {v} := by
              intro heq
              have : u ∈ ({v} : Finset V) := heq ▸ Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huSprev⟩
              exact hune (Finset.mem_singleton.mp this)
            have hqP : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P :=
              (Finset.mem_insert.mp hmemP').resolve_left hneSing
            have hvnotq : v ∉ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev := fun hm ↦
              hvnotS (by rw [← hBag.2.2.1]; exact Finset.mem_biUnion.mpr ⟨_, hqP, hm⟩)
            rw [hSeq, hinter_erase, Finset.erase_eq_of_notMem hvnotq]
            exact hqP
        · change ∀ u ∈ S, α ((Finset.univ.filter fun w ↦
              ((prefixGraph G B ⟨i + 1, hi⟩).deleteEdges (F : Set (Sym2 V))).Reachable u w) ∩ S) =
            (Finset.univ.filter fun w ↦
              ((prefixGraph G B ⟨i + 1, hi⟩).deleteEdges (F : Set (Sym2 V))).Reachable u w).card
          intro u huS
          rw [hGraphEq]
          have huSprev : u ∈ Sprev := (Finset.mem_erase.mp (hSeq ▸ huS)).2
          have hune : u ≠ v := (Finset.mem_erase.mp (hSeq ▸ huS)).1
          have hmemP' : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P' := by
            rw [hP'eq]; exact Finset.mem_image.mpr ⟨u, huSprev, rfl⟩
          have hneSing : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ≠ {v} := by
            intro heq
            have : u ∈ ({v} : Finset V) := heq ▸ Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩, huSprev⟩
            exact hune (Finset.mem_singleton.mp this)
          have hqP : (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev ∈ P :=
            (Finset.mem_insert.mp hmemP').resolve_left hneSing
          have hvnotq : v ∉ (Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev := fun hm ↦
            hvnotS (by rw [← hBag.2.2.1]; exact Finset.mem_biUnion.mpr ⟨_, hqP, hm⟩)
          rw [hSeq, hinter_erase, Finset.erase_eq_of_notMem hvnotq]
          have hα' := hα'eq u huSprev
          change α' ((Finset.univ.filter fun w ↦ H.Reachable u w) ∩ Sprev) = _ at hα'
          dsimp only [α'] at hα'
          simp only [hneSing, ↓reduceIte] at hα'
          exact hα'

/-- Helper: **Bag-clique shortcutting** — if `F` is component-faithful (every edge of `G` with
both endpoints in the same component of `G \ F` is NOT in `F`), then for every bag `i` of a clique
path decomposition `B`, reachability in `H_i := (prefixGraph G B i) \ F` on `prefixVertices B i`
agrees identically with reachability in `G \ F`! -/
lemma prefix_reachable_iff_of_faithful {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : IsCliquePathDecomposition G B) (F : Finset (Sym2 V))
    (hfaith : ∀ u v : V, G.Adj u v →
      (G.deleteEdges (F : Set (Sym2 V))).Reachable u v → s(u, v) ∉ F)
    (i : Fin m) {a b : V} (ha : a ∈ prefixVertices B i) (hb : b ∈ prefixVertices B i) :
    ((prefixGraph G B i).deleteEdges (F : Set (Sym2 V))).Reachable a b ↔
      (G.deleteEdges (F : Set (Sym2 V))).Reachable a b := by
  classical
  set G' := G.deleteEdges (F : Set (Sym2 V))
  set H := (prefixGraph G B i).deleteEdges (F : Set (Sym2 V))
  constructor
  · intro hr
    exact hr.mono fun x y h ↦
      G.deleteEdges_adj.mpr ⟨((prefixGraph G B i).deleteEdges_adj.mp h).1.1,
        ((prefixGraph G B i).deleteEdges_adj.mp h).2⟩
  · intro hr
    obtain ⟨p⟩ := hr
    -- Induction on the length of the walk `p` in `G'`, shortcutting excursions outside
    -- `prefixVertices B i`.
    suffices ∀ n : ℕ, ∀ {x y : V} (w : G'.Walk x y), w.length ≤ n →
        x ∈ prefixVertices B i → y ∈ prefixVertices B i → H.Reachable x y from
      this p.length p le_rfl ha hb
    intro n
    induction n with
    | zero =>
      intro x y w hlen _ _
      cases w with
      | nil => exact SimpleGraph.Reachable.refl x
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro x y w hlen hx hy
      cases w with
      | nil => exact SimpleGraph.Reachable.refl x
      | @cons x z y hxz p' =>
        by_cases hz : z ∈ prefixVertices B i
        · have hstep : H.Adj x z := (prefixGraph G B i).deleteEdges_adj.mpr
            ⟨⟨(G.deleteEdges_adj.mp hxz).1, hx, hz⟩, (G.deleteEdges_adj.mp hxz).2⟩
          exact hstep.reachable.trans (ih p' (by simp at hlen; omega) hz hy)
        · -- `z ∉ prefixVertices B i`, so `x ∈ B i` and `p'` must re-enter `prefixVertices B i`
          -- through some vertex `u ∈ B i`!
          have hxB : x ∈ B i := by
            obtain ⟨j, hxj, hzj⟩ :=
              hB.isPathDecomposition.exists_bag_of_adj (G.deleteEdges_adj.mp hxz).1
            obtain ⟨j', hj'i, hxj'⟩ := (Finset.mem_filter.mp hx).2
            have hij : i ≤ j := by
              by_contra hlt; push Not at hlt
              exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, j, le_of_lt hlt, hzj⟩)
            exact hB.isPathDecomposition.inter_subset_of_le hj'i hij ⟨hxj', hxj⟩
          have hz_bag : ∃ j : Fin m, i ≤ j ∧ z ∈ B j := by
            obtain ⟨j, hzj⟩ := hB.isPathDecomposition.exists_mem_of_vertex z
            refine ⟨j, ?_, hzj⟩
            by_contra hlt; push Not at hlt
            exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, j, le_of_lt hlt, hzj⟩)
          obtain ⟨j₂, hij₂, hzj₂⟩ := hz_bag
          obtain ⟨j₁, hj₁i, hyj₁⟩ := (Finset.mem_filter.mp hy).2
          have hle_G : G' ≤ G := fun a b h ↦ (G.deleteEdges_adj.mp h).1
          obtain ⟨u, hu_supp, huB⟩ := walk_hits_bag_of_le hB.isPathDecomposition
            (p'.reverse.mapLe hle_G) hj₁i hij₂ hyj₁ hzj₂
          have hu_p' : u ∈ p'.support := by
            have : u ∈ p'.reverse.support := by simpa using hu_supp
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          -- Split `p'` at `u`: `u` is reachable from `x` in `G'`, so since `x, u ∈ B i` (a clique!)
          -- and `F` is faithful, either `x = u` or `H.Adj x u`!
          have hxu_G' : G'.Reachable x u := hxz.reachable.trans
            (p'.reachable_of_mem_support (SimpleGraph.Walk.start_mem_support p') hu_p')
          have hu_pref : u ∈ prefixVertices B i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, i, le_rfl, huB⟩
          have hxu_H : H.Reachable x u := by
            by_cases hxu : x = u
            · subst hxu; exact SimpleGraph.Reachable.refl x
            · have hadjG : G.Adj x u := hB.isClique i hxB huB hxu
              have hnotF : s(x, u) ∉ F := hfaith x u hadjG hxu_G'
              exact ((prefixGraph G B i).deleteEdges_adj.mpr
                ⟨⟨hadjG, hx, hu_pref⟩, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩).reachable
          let p_tail := p'.dropUntil u hu_p'
          have htail_len : p_tail.length ≤ n := by
            have h1 : p_tail.length ≤ p'.length :=
              SimpleGraph.Walk.length_dropUntil_le_length p' hu_p'
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          exact hxu_H.trans (ih p_tail htail_len hu_pref hy)


end IntervalDP

end Papers.arxiv_2602_00644

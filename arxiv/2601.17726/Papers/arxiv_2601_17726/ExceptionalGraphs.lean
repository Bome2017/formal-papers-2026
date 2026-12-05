module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import Papers.arxiv_2601_17726.Defs

/-!
# Exceptional Graphs for Wang's (2022) Theorem

Constructs and characterizes the remaining two isolated-free $C_4$-free extremal families appearing
in Wang's (2022) adjacency spectral classification (`\label{thm:wang}` in `arXiv:2601.17726v1`):

1. **$K^e_{1, m-1}$ (`starWithPendantEdge`)**: the star $K_{1, m-1}$ with one pendant edge attached
   to a leaf.
2. **$K_{1, m-1} \cup P_2$ (`starIsolatedEdge`)**: the disjoint union of $K_{1, m-1}$ and an
   isolated edge $P_2$.

## Main declarations

- `Papers.arxiv_2601_17726.starWithPendantEdge`,
  `Papers.arxiv_2601_17726.starWithPendantEdge_def`,
  `Papers.arxiv_2601_17726.starWithPendantEdge_adj`,
  `Papers.arxiv_2601_17726.instDecidableRelStarWithPendantEdgeAdj`,
  `Papers.arxiv_2601_17726.isIsolatedFree_starWithPendantEdge`,
  `Papers.arxiv_2601_17726.connected_starWithPendantEdge`,
  `Papers.arxiv_2601_17726.card_edgeFinset_starWithPendantEdge`,
  `Papers.arxiv_2601_17726.free_cycleGraph_four_starWithPendantEdge`.
- `Papers.arxiv_2601_17726.starIsolatedEdge`,
  `Papers.arxiv_2601_17726.starIsolatedEdge_zero`,
  `Papers.arxiv_2601_17726.starIsolatedEdge_succ`,
  `Papers.arxiv_2601_17726.starIsolatedEdge_of_pos`,
  `Papers.arxiv_2601_17726.starIsolatedEdge_adj`,
  `Papers.arxiv_2601_17726.instDecidableRelStarIsolatedEdgeAdj`,
  `Papers.arxiv_2601_17726.card_edgeFinset_starIsolatedEdge`,
  `Papers.arxiv_2601_17726.free_cycleGraph_four_starIsolatedEdge`,
  `Papers.arxiv_2601_17726.isIsolatedFree_starIsolatedEdge`.

## Source correspondence

Corresponds to the exceptional graphs $K^e_{1, m-1}$ and $K_{1, m-1} \cup P_2$ in Section 1
(`\label{thm:wang}`, lines 98–101) of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph

/-! ### 1. Star with a Pendant Edge ($K^e_{1, m-1}$) -/

section StarWithPendantEdge

/-- The star graph with a pendant edge attached to one leaf ($K_{1, m-1}^e$) on `Fin (m + 1)`:
for `2 ≤ m`, vertex `0` is adjacent to `1, ..., m - 1` and vertex `1` is adjacent to `m`. -/
def starWithPendantEdge (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    u ≠ v ∧
      ((u.val = 0 ∧ v.val < m) ∨ (v.val = 0 ∧ u.val < m) ∨
        (u.val = 1 ∧ v.val = m) ∨ (u.val = m ∧ v.val = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `starWithPendantEdge`. -/
theorem starWithPendantEdge_def (m : ℕ) :
    (starWithPendantEdge m).Adj = fun u v ↦
      u ≠ v ∧
        ((u.val = 0 ∧ v.val < m) ∨ (v.val = 0 ∧ u.val < m) ∨
          (u.val = 1 ∧ v.val = m) ∨ (u.val = m ∧ v.val = 1)) := by
  unfold starWithPendantEdge
  rfl

/-- Adjacency characterization in `starWithPendantEdge`. -/
@[simp, grind =]
lemma starWithPendantEdge_adj {m : ℕ} {u v : Fin (m + 1)} :
    (starWithPendantEdge m).Adj u v ↔
      u ≠ v ∧
        ((u.val = 0 ∧ v.val < m) ∨ (v.val = 0 ∧ u.val < m) ∨
          (u.val = 1 ∧ v.val = m) ∨ (u.val = m ∧ v.val = 1)) := by
  rw [starWithPendantEdge_def]

/-- Decidable adjacency instance for `starWithPendantEdge`. -/
instance instDecidableRelStarWithPendantEdgeAdj (m : ℕ) :
    DecidableRel (starWithPendantEdge m).Adj := fun _ _ ↦
  decidable_of_iff' _ starWithPendantEdge_adj

private lemma neighborFinset_starWithPendantEdge_zero {m : ℕ} (hm : 2 ≤ m) :
    (starWithPendantEdge m).neighborFinset 0 =
      ({0, ⟨m, by omega⟩} : Finset (Fin (m + 1)))ᶜ := by
  ext ⟨v, hv⟩
  simp only [mem_neighborFinset, starWithPendantEdge_adj, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff, Fin.val_zero]
  grind

private lemma neighborFinset_starWithPendantEdge_one {m : ℕ} (hm : 2 ≤ m) :
    (starWithPendantEdge m).neighborFinset ⟨1, by omega⟩ = {0, ⟨m, by omega⟩} := by
  ext ⟨v, hv⟩
  simp only [mem_neighborFinset, starWithPendantEdge_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff, Fin.val_zero]
  grind

private lemma neighborFinset_starWithPendantEdge_last {m : ℕ} (hm : 2 ≤ m) :
    (starWithPendantEdge m).neighborFinset ⟨m, by omega⟩ = {⟨1, by omega⟩} := by
  ext ⟨v, hv⟩
  simp only [mem_neighborFinset, starWithPendantEdge_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  grind

private lemma neighborFinset_starWithPendantEdge_of_two_le {m : ℕ} {v : Fin (m + 1)}
    (hv2 : 2 ≤ v.val) (hvm : v.val < m) :
    (starWithPendantEdge m).neighborFinset v = {0} := by
  ext ⟨w, hw⟩
  simp only [mem_neighborFinset, starWithPendantEdge_adj, Finset.mem_singleton, ne_eq,
    Fin.ext_iff, Fin.val_zero]
  grind

/-- For `2 ≤ m`, `starWithPendantEdge m` is isolated-free. -/
theorem isIsolatedFree_starWithPendantEdge {m : ℕ} (hm : 2 ≤ m) :
    IsIsolatedFree (starWithPendantEdge m) := by
  rw [isIsolatedFree_iff]
  intro v
  rcases eq_or_ne v.val 0 with hv0 | hv0
  · refine ((starWithPendantEdge m).degree_pos_iff_exists_adj v).mpr ⟨⟨1, by omega⟩, ?_⟩
    simp only [starWithPendantEdge_adj, ne_eq, Fin.ext_iff]; grind
  · rcases eq_or_ne v.val m with hvm | hvm
    · refine ((starWithPendantEdge m).degree_pos_iff_exists_adj v).mpr ⟨⟨1, by omega⟩, ?_⟩
      simp only [starWithPendantEdge_adj, ne_eq, Fin.ext_iff]; grind
    · refine ((starWithPendantEdge m).degree_pos_iff_exists_adj v).mpr ⟨0, ?_⟩
      have hv_lt : v.val < m := by have := v.isLt; omega
      simp only [starWithPendantEdge_adj, ne_eq, Fin.ext_iff, Fin.val_zero]
      exact ⟨hv0, Or.inr (Or.inl ⟨trivial, hv_lt⟩)⟩

/-- For `2 ≤ m`, `starWithPendantEdge m` is connected. -/
theorem connected_starWithPendantEdge {m : ℕ} (hm : 2 ≤ m) :
    (starWithPendantEdge m).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  by_cases hw0 : w.val = 0
  · rw [show w = 0 from Fin.ext hw0]
  · by_cases hwm : w.val < m
    · refine Adj.reachable ?_
      simp only [starWithPendantEdge_adj, ne_eq, Fin.ext_iff, Fin.val_zero]
      exact ⟨Ne.symm hw0, Or.inl ⟨trivial, hwm⟩⟩
    · have hw_last : w = ⟨m, by omega⟩ := Fin.ext (by have := w.isLt; grind)
      have h01 : (starWithPendantEdge m).Adj 0 ⟨1, by omega⟩ := by
        simp only [starWithPendantEdge_adj, ne_eq, Fin.ext_iff, Fin.val_zero]; grind
      have h1m : (starWithPendantEdge m).Adj ⟨1, by omega⟩ ⟨m, by omega⟩ := by
        simp only [starWithPendantEdge_adj, ne_eq, Fin.ext_iff]; grind
      exact hw_last ▸ (h01.reachable.trans h1m.reachable)

/-- For `2 ≤ m`, `starWithPendantEdge m` has exactly `m` edges. -/
theorem card_edgeFinset_starWithPendantEdge {m : ℕ} (hm : 2 ≤ m) :
    (starWithPendantEdge m).edgeFinset.card = m := by
  let s : Finset (Fin (m + 1)) := {0, ⟨1, by omega⟩, ⟨m, by omega⟩}
  have h01 : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h0m : (0 : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h1m : (⟨1, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h0m]),
      Finset.card_insert_of_notMem (by simp [h1m]), Finset.card_singleton]
  have hd0 : (starWithPendantEdge m).degree 0 = m - 1 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_starWithPendantEdge_zero hm,
      Finset.card_compl, Finset.card_pair h0m, Fintype.card_fin]; omega
  have hd1 : (starWithPendantEdge m).degree ⟨1, by omega⟩ = 2 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_starWithPendantEdge_one hm,
      Finset.card_pair h0m]
  have hdm : (starWithPendantEdge m).degree ⟨m, by omega⟩ = 1 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_starWithPendantEdge_last hm,
      Finset.card_singleton]
  have hs_sum : ∑ v ∈ s, (starWithPendantEdge m).degree v = m + 2 := by
    rw [Finset.sum_insert (by simp [h01, h0m]), Finset.sum_insert (by simp [h1m]),
      Finset.sum_singleton, hd0, hd1, hdm]; omega
  have hsc_sum : ∑ v ∈ sᶜ, (starWithPendantEdge m).degree v = m - 2 := by
    have hconst : ∀ v ∈ sᶜ, (starWithPendantEdge m).degree v = 1 := fun v hv ↦ by
      simp only [s, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero] at hv
      have := v.isLt
      rw [← card_neighborFinset_eq_degree,
        neighborFinset_starWithPendantEdge_of_two_le (by omega) (by omega), Finset.card_singleton]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_compl,
      Fintype.card_fin, hs_card]; omega
  have hsplit := Finset.sum_add_sum_compl s (fun v ↦ (starWithPendantEdge m).degree v)
  have hhand := (starWithPendantEdge m).sum_degrees_eq_twice_card_edges
  omega

/-- `starWithPendantEdge m` is $C_4$-free for every `m`. -/
theorem free_cycleGraph_four_starWithPendantEdge (m : ℕ) :
    (cycleGraph 4).Free (starWithPendantEdge m) := by
  rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]
  intro u v huv
  by_cases hm : m < 2
  · have hlt : (starWithPendantEdge m).neighborFinset u ∩
        (starWithPendantEdge m).neighborFinset v = ∅ := by
      ext w
      simp only [Finset.mem_inter, mem_neighborFinset, starWithPendantEdge_adj, Finset.notMem_empty,
        iff_false, not_and, ne_eq]
      rintro ⟨_, h1⟩ _ h2
      omega
    simp [hlt]
  · have hm2 : 2 ≤ m := by omega
    have h01_empty : (starWithPendantEdge m).neighborFinset 0 ∩
        (starWithPendantEdge m).neighborFinset ⟨1, by omega⟩ = ∅ := by
      rw [neighborFinset_starWithPendantEdge_zero hm2, neighborFinset_starWithPendantEdge_one hm2]
      ext w; simp
    have hdeg_one : ∀ x : Fin (m + 1), 2 ≤ x.val → (starWithPendantEdge m).degree x = 1 :=
      fun x hx ↦ by
        rw [← card_neighborFinset_eq_degree]
        by_cases hxm : x.val = m
        · rw [show x = ⟨m, by omega⟩ from Fin.ext hxm,
            neighborFinset_starWithPendantEdge_last hm2, Finset.card_singleton]
        · rw [neighborFinset_starWithPendantEdge_of_two_le hx (by omega), Finset.card_singleton]
    by_cases hu01 : u.val = 0 ∧ v.val = 1
    · rw [show u = 0 from Fin.ext hu01.1, show v = ⟨1, by omega⟩ from Fin.ext hu01.2, h01_empty]
      simp
    · by_cases hu10 : u.val = 1 ∧ v.val = 0
      · rw [Finset.inter_comm, show v = 0 from Fin.ext hu10.2,
          show u = ⟨1, by omega⟩ from Fin.ext hu10.1, h01_empty]
        simp
      · have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
        by_cases hu2 : 2 ≤ u.val
        · exact (Finset.card_le_card Finset.inter_subset_left).trans
            (by rw [card_neighborFinset_eq_degree, hdeg_one u hu2])
        · exact (Finset.card_le_card Finset.inter_subset_right).trans
            (by rw [card_neighborFinset_eq_degree, hdeg_one v (by omega)])

end StarWithPendantEdge

/-! ### 2. Star Union an Isolated Edge ($K_{1, m-1} \cup P_2$) -/

section StarIsolatedEdge

/-- The disjoint union of $K_{1, m-1}$ and an isolated edge $P_2$ (`K_{1, m-1} ∪ P_2`). -/
def starIsolatedEdge : (m : ℕ) → SimpleGraph (Fin m ⊕ Fin 2)
  | 0 => (⊥ : SimpleGraph (Fin 0)) ⊕g (⊤ : SimpleGraph (Fin 2))
  | n + 1 => starGraph (0 : Fin (n + 1)) ⊕g (⊤ : SimpleGraph (Fin 2))

/-- For `0`, `starIsolatedEdge 0` equals `(⊥ : SimpleGraph (Fin 0)) ⊕g ⊤`. -/
theorem starIsolatedEdge_zero :
    starIsolatedEdge 0 = (⊥ : SimpleGraph (Fin 0)) ⊕g (⊤ : SimpleGraph (Fin 2)) := by
  unfold starIsolatedEdge
  rfl

/-- For `n + 1`, `starIsolatedEdge (n + 1)` equals `starGraph (0 : Fin (n + 1)) ⊕g ⊤`. -/
theorem starIsolatedEdge_succ (n : ℕ) :
    starIsolatedEdge (n + 1) = starGraph (0 : Fin (n + 1)) ⊕g (⊤ : SimpleGraph (Fin 2)) := by
  unfold starIsolatedEdge
  rfl

/-- For `1 ≤ m`, `starIsolatedEdge m` equals `starGraph ⟨0, hm⟩ ⊕g (⊤ : SimpleGraph (Fin 2))`. -/
theorem starIsolatedEdge_of_pos {m : ℕ} (hm : 1 ≤ m) :
    starIsolatedEdge m = starGraph ⟨0, hm⟩ ⊕g (⊤ : SimpleGraph (Fin 2)) := by
  cases m with
  | zero => omega
  | succ n => exact starIsolatedEdge_succ n

/-- Adjacency characterization in `starIsolatedEdge`. -/
@[simp, grind =]
lemma starIsolatedEdge_adj {m : ℕ} {u v : Fin m ⊕ Fin 2} :
    (starIsolatedEdge m).Adj u v ↔
      match u, v with
      | .inl a, .inl b => a ≠ b ∧ (a.val = 0 ∨ b.val = 0)
      | .inr a, .inr b => a ≠ b
      | _, _ => False := by
  cases m with
  | zero =>
    rw [starIsolatedEdge_zero]
    rcases u with a | a <;> rcases v with b | b
    · exact a.elim0
    · simp
    · simp
    · simp
  | succ n =>
    rw [starIsolatedEdge_succ]
    rcases u with a | a <;> rcases v with b | b <;>
      simp only [sum_adj, starGraph_adj, top_adj, ne_eq, Fin.ext_iff, Fin.val_zero]

/-- Decidable adjacency instance for `starIsolatedEdge`. -/
instance instDecidableRelStarIsolatedEdgeAdj (m : ℕ) :
    DecidableRel (starIsolatedEdge m).Adj
  | .inl a, .inl b => decidable_of_iff' (a ≠ b ∧ (a.val = 0 ∨ b.val = 0)) starIsolatedEdge_adj
  | .inr a, .inr b => decidable_of_iff' (a ≠ b) starIsolatedEdge_adj
  | .inl _, .inr _ => decidable_of_iff' False starIsolatedEdge_adj
  | .inr _, .inl _ => decidable_of_iff' False starIsolatedEdge_adj

/-- For `1 ≤ m`, `starIsolatedEdge m` has `m` edges. -/
theorem card_edgeFinset_starIsolatedEdge {m : ℕ} (hm : 1 ≤ m) :
    (starIsolatedEdge m).edgeFinset.card = m := by
  cases m with
  | zero => omega
  | succ n =>
    let G₁ := starGraph (0 : Fin (n + 1)) ⊕g (⊤ : SimpleGraph (Fin 2))
    have hcard_eq : (starIsolatedEdge (n + 1)).edgeFinset.card = G₁.edgeFinset.card := by
      simp only [edgeFinset_card]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ ?_)
      induction e using Sym2.ind with | _ u v =>
      simp [mem_edgeSet, starIsolatedEdge_succ n, G₁]
    have hsum : G₁.edgeFinset.card =
        (starGraph (0 : Fin (n + 1))).edgeFinset.card +
          (⊤ : SimpleGraph (Fin 2)).edgeFinset.card :=
      card_edgeFinset_sum
    have htree : (starGraph (0 : Fin (n + 1))).edgeFinset.card + 1 = Fintype.card (Fin (n + 1)) :=
      (isTree_starGraph (0 : Fin (n + 1))).card_edgeFinset
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hsum
    rw [Fintype.card_fin] at htree
    norm_num [Nat.choose] at hsum
    omega

private lemma free_sum_of_connected {U V W : Type*} {F : SimpleGraph U}
    {G : SimpleGraph V} {H : SimpleGraph W} (hF : F.Connected) (hG : F.Free G) (hH : F.Free H) :
    F.Free (G ⊕g H) := by
  rintro ⟨f⟩
  let u₀ : U := Classical.choice hF.nonempty
  have hreach : ∀ u : U, (G ⊕g H).Reachable (f u₀) (f u) := fun u ↦ (hF u₀ u).map f.toHom
  cases h0 : f u₀ with
  | inl v₀ =>
    have hmem : ∀ u : U, ∃ v : V, f u = .inl v := fun u ↦ by
      cases hu : f u with
      | inl v => exact ⟨v, rfl⟩
      | inr w => exact (not_reachable_sum_inl_inr v₀ w (h0 ▸ hu ▸ hreach u)).elim
    choose g hg using hmem
    refine hG ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, fun a b (hab : g a = g b) ↦
      f.injective (by simp only [Copy.toHom_apply, hg a, hg b, hab])⟩⟩
    have hadj : (G ⊕g H).Adj (f a) (f b) := f.toHom.map_rel hab
    rwa [hg a, hg b, sum_adj_inl] at hadj
  | inr w₀ =>
    have hmem : ∀ u : U, ∃ w : W, f u = .inr w := fun u ↦ by
      cases hu : f u with
      | inl v => exact (not_reachable_sum_inl_inr v w₀ (h0 ▸ hu ▸ (hreach u).symm)).elim
      | inr w => exact ⟨w, rfl⟩
    choose g hg using hmem
    refine hH ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, fun a b (hab : g a = g b) ↦
      f.injective (by simp only [Copy.toHom_apply, hg a, hg b, hab])⟩⟩
    have hadj : (G ⊕g H).Adj (f a) (f b) := f.toHom.map_rel hab
    rwa [hg a, hg b, sum_adj_inr] at hadj

/-- `starIsolatedEdge m` is $C_4$-free for every `m`. -/
theorem free_cycleGraph_four_starIsolatedEdge (m : ℕ) :
    (cycleGraph 4).Free (starIsolatedEdge m) := by
  have hK2 : (cycleGraph 4).Free (⊤ : SimpleGraph (Fin 2)) := fun ⟨f⟩ ↦ by
    have hcard := Fintype.card_le_of_injective f f.injective; simp at hcard
  cases m with
  | zero =>
    rw [starIsolatedEdge_zero]
    exact free_sum_of_connected connected_cycleGraph_add_one
      (free_bot fun hbot ↦ by
        have hadj : (cycleGraph 4).Adj 0 1 := by decide
        rw [hbot] at hadj; exact hadj) hK2
  | succ n =>
    rw [starIsolatedEdge_succ]
    exact free_sum_of_connected connected_cycleGraph_add_one
      (isAcyclic_iff_free_cycleGraph.mp (isAcyclic_starGraph (0 : Fin (n + 1))) 4 (by omega)) hK2

/-- For `2 ≤ m`, `starIsolatedEdge m` is isolated-free. -/
theorem isIsolatedFree_starIsolatedEdge {m : ℕ} (hm : 2 ≤ m) :
    IsIsolatedFree (starIsolatedEdge m) := by
  rw [isIsolatedFree_iff]
  cases m with
  | zero => omega
  | succ n =>
    rintro (a | b)
    · refine ((starIsolatedEdge (n + 1)).degree_pos_iff_exists_adj (.inl a)).mpr ?_
      by_cases ha : a = 0
      · exact ⟨.inl ⟨1, by omega⟩, by
          simp only [starIsolatedEdge_adj, ha, ne_eq, Fin.ext_iff, Fin.val_zero]; grind⟩
      · exact ⟨.inl 0, by simp [ha]⟩
    · refine ((starIsolatedEdge (n + 1)).degree_pos_iff_exists_adj (.inr b)).mpr ?_
      exact ⟨.inr (b + 1), by simp⟩

end StarIsolatedEdge

end Papers.arxiv_2601_17726

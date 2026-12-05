module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_2606_27120.BasicClasses
public import Papers.arxiv_2606_27120.Game
public import Papers.arxiv_2606_27120.Trees

/-!
# Unicyclic Graphs and Sharpness Constructions

Formalization of Theorem `\label{thm:unicyclic}` from Section 3 of Jakovac,
Klavžar, Mikalački, and Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`), under
standard Lean axioms, stated directly on the canonical `SimpleGraph.IsUnicyclic` carrier from
`PaperLib.Combinatorics.SimpleGraph.PendantPruning`:

* **Bounds**: `sabotageNumber_unicyclic_bounds` proves
  $\mathrm{sab}^-(G) \le \mathrm{sab}(G) \le \mathrm{sab}^-(G) + 1$ for every finite unicyclic
  graph `G`.
* **Lower-bound sharpness**: `isUnicyclic_cycleGraph` and
  `sabotageNumber_cycleGraph_eq_lowerSabotageNumber` show $\mathrm{sab}(C_n) = \mathrm{sab}^-(C_n)$
  for all $n \ge 3$.
* **Upper-bound sharpness**: `sharpBaseTree`, `sharpFoldVert`, `unicyclicSharpGraph`,
  `isUnicyclic_unicyclicSharpGraph`, `sabotageNumber_unicyclicSharpGraph`, and
  `lowerSabotageNumber_unicyclicSharpGraph` show
  $\mathrm{sab}(G) = \mathrm{sab}^-(G) + 1 = h + 2$ for every $h \ge 2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

/-! ### Unicyclic Graph Bounds -/

section Unicyclic

private lemma connected_deleteEdges_singleton_of_not_isBridge {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {e : Sym2 V} (hb : ¬G.IsBridge e) : (G.deleteEdges {e}).Connected := by
  induction e using Sym2.ind with
  | _ x y =>
    have hreach_xy : (G.deleteEdges {s(x, y)}).Reachable x y := by
      by_contra hnot; exact hb (isBridge_iff.mpr hnot)
    refine { preconnected := fun u v ↦ ?_, nonempty := hG.nonempty }
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      by_cases heq : s(a, b) = s(x, y)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach_xy.trans ih
        · exact hreach_xy.symm.trans ih
      · exact (deleteEdges_adj.mpr ⟨hab, heq⟩).reachable.trans ih

/-- **Theorem `\label{thm:unicyclic}` (bounds)**: for every finite unicyclic graph `G`,
`lowerSabotageNumber G ≤ sabotageNumber G ∧ sabotageNumber G ≤ lowerSabotageNumber G + 1`. -/
theorem sabotageNumber_unicyclic_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    lowerSabotageNumber G ≤ sabotageNumber G ∧ sabotageNumber G ≤ lowerSabotageNumber G + 1 := by
  have hconn : G.Connected := (isUnicyclic_iff.mp hG).1
  have hGcard : G.edgeFinset.card = Fintype.card V := (isUnicyclic_iff.mp hG).2
  have h3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  have : Nonempty V := hconn.nonempty
  refine ⟨lowerSabotageNumber_le_sabotageNumber hconn, ?_⟩
  have hedge_ne : G.edgeSet.Nonempty :=
    edgeSet_nonempty.mpr (G.edgeFinset_nonempty.mp (Finset.card_pos.mp (by omega)))
  classical
  have hGcard' : G.edgeFinset.card = Fintype.card V := by
    convert hGcard
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty hedge_ne]; intro u₁ u₂ h12
  obtain ⟨T₀, hT₀G, hT₀⟩ := hconn.exists_spanning_tree
  have hco := card_edgeFinset_coTree_add_card_verts hT₀G hT₀
  obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.coTree T₀).edgeFinset.card)
  induction c using Sym2.ind with
  | _ a b =>
    have hc_adj : (G.coTree T₀).Adj a b := (G.coTree T₀).mem_edgeSet.mp (mem_edgeFinset.mp hc_mem)
    let C := fundamentalCycle hT₀G hT₀ hc_adj
    have hC : C.IsCycle := fundamentalCycle_isCycle hT₀G hT₀ hc_adj
    have hC_fin : 3 ≤ C.edges.toFinset.card := by
      rw [List.toFinset_card_of_nodup hC.isTrail.edges_nodup, Walk.length_edges]
      exact hC.three_le_length
    obtain ⟨e, he_fin, he_ne⟩ : ∃ e ∈ C.edges.toFinset, e ≠ s(u₁, u₂) := by
      by_contra hno; push Not at hno
      have hle := Finset.card_le_card
        (fun e he ↦ Finset.mem_singleton.mpr (hno e he) : C.edges.toFinset ⊆ {s(u₁, u₂)})
      simp at hle; omega
    have he_edges : e ∈ C.edges := List.mem_toFinset.mp he_fin
    have he_G : e ∈ G.edgeFinset := mem_edgeFinset.mpr (C.edges_subset_edgeSet he_edges)
    let T_e := G.deleteEdges {e}
    have hTe_edges : T_e.edgeFinset = G.edgeFinset.erase e := by
      ext e'; simp [T_e, edgeSet_deleteEdges, and_comm]
    have hTe_tree : T_e.IsTree := by
      refine isTree_iff_connected_and_card.mpr
        ⟨connected_deleteEdges_singleton_of_not_isBridge hconn
          fun hb ↦ hb.notMem_edges_of_isCycle hC he_edges, ?_⟩
      rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
        hTe_edges, Finset.card_erase_of_mem he_G, hGcard']; omega
    have hblk := sabotageBlockerVal_le_of_mem (v := u₂) (vis := {u₁, u₂})
      (Finset.mem_erase.mpr ⟨he_ne, he_G⟩)
    have hpair_eq : ({u₁, u₂} : Finset V) = {u₂} ∪ {u₁} := by ext z; simp [or_comm]
    have hunion := sabotageRunnerVal_union_le u₂ {u₂} {u₁} ((G.edgeFinset.erase s(u₁, u₂)).erase e)
    rw [← hpair_eq, Finset.card_singleton] at hunion
    have her_sub : (G.edgeFinset.erase s(u₁, u₂)).erase e ⊆ T_e.edgeFinset := by
      rw [hTe_edges]; exact fun x hx ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)⟩
    have hmono := sabotageRunnerVal_mono_rem (v := u₂) (vis := {u₂}) her_sub
    have hrun_le : sabotageRunnerVal u₂ {u₂} T_e.edgeFinset ≤ sabotageNumber T_e := by
      rw [sabotageRunnerVal_le_iff]; refine ⟨by simpa using one_le_sabotageNumber T_e, ?_⟩
      intro w _ hmem; rw [Finset.pair_comm w u₂]
      exact le_sabotageNumber_of_adj (T_e.mem_edgeSet.mp (mem_edgeFinset.mp hmem))
    have hTe_lo : sabotageNumber T_e ≤ lowerSabotageNumber G :=
      le_lowerSabotageNumber_of_isTree (G.deleteEdges_le {e}) hTe_tree
    omega

/-- Every cycle graph `cycleGraph n` (`3 ≤ n`) is unicyclic. -/
theorem isUnicyclic_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [isUnicyclic_iff]
  refine ⟨{ preconnected := fun i j ↦ ?_, nonempty := ⟨0⟩ }, ?_⟩
  · have hreach : ∀ k : ℕ, (cycleGraph (m + 3)).Reachable (0 : Fin (m + 3))
        ⟨k % (m + 3), Nat.mod_lt _ (by omega)⟩ := by
      intro k; induction k with
      | zero => exact Reachable.refl _
      | succ k ih =>
        refine ih.trans (Adj.reachable (cycleGraph_adj.mpr (Or.inr ?_)))
        have hstep : (⟨(k + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
            ⟨k % (m + 3), Nat.mod_lt _ (by omega)⟩ + 1 :=
          Fin.ext (by simp [Fin.val_add, Nat.add_mod])
        rw [hstep, add_sub_cancel_left]
    have hi : (⟨i.1 % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.2)
    have hj : (⟨j.1 % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.2)
    exact (hi ▸ hreach i.1).symm.trans (hj ▸ hreach j.1)
  · have hdeg := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hdeg
    simp only [Fintype.card_fin]; omega

/-- Lower bound sharpness in Theorem `\label{thm:unicyclic}`: `cycleGraph n` (`3 ≤ n`) satisfies
`sabotageNumber (cycleGraph n) = lowerSabotageNumber (cycleGraph n)`. -/
theorem sabotageNumber_cycleGraph_eq_lowerSabotageNumber {n : ℕ} (hn : 3 ≤ n) :
    sabotageNumber (cycleGraph n) = lowerSabotageNumber (cycleGraph n) := by
  have hconn : (cycleGraph n).Connected := (isUnicyclic_iff.mp (isUnicyclic_cycleGraph hn)).1
  apply le_antisymm _ (lowerSabotageNumber_le_sabotageNumber hconn)
  rw [sabotageNumber_cycleGraph hn]
  obtain ⟨T, hTG, hT⟩ := hconn.exists_spanning_tree
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card
    (by simp; omega : 1 < Fintype.card (Fin n))
  obtain ⟨p⟩ := hT.connected u v
  cases p with | nil => exact absurd rfl huv | cons h _ =>
    exact (two_le_sabotageNumber_of_adj h).trans (le_lowerSabotageNumber_of_isTree hTG hT)

/-! ### Upper-Bound Sharpness Construction (`unicyclicSharpGraph`) -/

/-- Symmetric adjacency relation on `ℕ` for `sharpBaseTree`. -/
@[expose] def sharpBaseAdj (x y : ℕ) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (1 ≤ x ∧ (y = 2 * x ∨ y = 2 * x + 1)) ∨ (1 ≤ y ∧ (x = 2 * y ∨ x = 2 * y + 1))

/-- Decidability of `sharpBaseAdj`. -/
instance instDecidableRelSharpBaseAdj : DecidableRel sharpBaseAdj := fun _ _ ↦ by
  unfold sharpBaseAdj; infer_instance

/-- The 1-indexed binary tree of height `h` rooted at `1` together with pendant leaf `0` adjacent
to `1`, on `Fin (2 ^ (h + 1))`. -/
@[expose] def sharpBaseTree (h : ℕ) : SimpleGraph (Fin (2 ^ (h + 1))) where
  Adj x y := sharpBaseAdj x.1 y.1
  symm := Std.Symm.mk fun _ _ (hxy : sharpBaseAdj _ _) ↦ by
    rcases hxy with h1 | h1 | h1 | h1 <;> simp only [sharpBaseAdj] <;> tauto
  loopless := ⟨fun x hxx ↦ by rcases hxx with h1 | h1 | h1 | h1 <;> omega⟩

/-- Decidability of adjacency in `sharpBaseTree h`. -/
instance instDecidableRelSharpBaseTreeAdj (h : ℕ) : DecidableRel (sharpBaseTree h).Adj :=
  fun x y ↦ instDecidableRelSharpBaseAdj x.1 y.1

private lemma isTree_sharpBaseTree (h : ℕ) : (sharpBaseTree h).IsTree := by
  have hpos : 0 < 2 ^ (h + 1) := Nat.one_le_two_pow
  refine isTree_of_unique_smaller_adj hpos (sharpBaseTree h)
    (fun v hv ↦ ?_) (fun v a b ha hb hav hbv ↦ ?_)
  · have hv_lt : v.1 < 2 ^ (h + 1) := v.2
    by_cases hv1 : v.1 = 1
    · exact ⟨⟨0, hpos⟩, by dsimp; omega,
        show (sharpBaseTree h).Adj _ _ from Or.inr (Or.inl ⟨hv1, rfl⟩)⟩
    · refine ⟨⟨v.1 / 2, by omega⟩, by dsimp; omega,
        show (sharpBaseTree h).Adj _ _ from Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, ?_⟩))⟩
      dsimp only; rcases Nat.mod_two_eq_zero_or_one v.1 with hmod | hmod
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  · change sharpBaseAdj v.1 a.1 at ha; change sharpBaseAdj v.1 b.1 at hb; apply Fin.ext
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      rcases hb with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ <;> omega

/-- Vertex identification map folding the rightmost leaf `3 * 2 ^ (h - 1) - 1` of the left subtree
and the leftmost leaf `3 * 2 ^ (h - 1)` of the right subtree onto a single vertex. -/
def sharpFoldVert (h : ℕ) (x : Fin (2 ^ (h + 1))) : Fin (2 ^ (h + 1) - 1) :=
  ⟨min (if x.1 < 3 * 2 ^ (h - 1) then x.1 else x.1 - 1) (2 ^ (h + 1) - 2), by
    have : 2 ≤ 2 ^ (h + 1) := Nat.le_self_pow (by omega) 2; omega⟩

/-- The unicyclic graph of order `2 ^ (h + 1) - 1` (`h ≥ 2`) achieving the upper bound
$\mathrm{sab}(G) = \mathrm{sab}^-(G) + 1 = h + 2$, obtained from `sharpBaseTree h` by identifying
the rightmost leaf of the left subtree of `1` with the leftmost leaf of the right subtree of `1`. -/
@[expose] def unicyclicSharpGraph (h : ℕ) : SimpleGraph (Fin (2 ^ (h + 1) - 1)) where
  Adj a b := a ≠ b ∧ ∃ x y : Fin (2 ^ (h + 1)),
    sharpFoldVert h x = a ∧ sharpFoldVert h y = b ∧ (sharpBaseTree h).Adj x y
  symm := Std.Symm.mk fun _ _ hab ↦
    ⟨hab.1.symm, hab.2.elim fun x ⟨y, hx, hy, hadj⟩ ↦ ⟨y, x, hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `unicyclicSharpGraph h`. -/
instance instDecidableRelUnicyclicSharpGraphAdj (h : ℕ) :
    DecidableRel (unicyclicSharpGraph h).Adj := fun a b ↦ by
  dsimp only [unicyclicSharpGraph]; infer_instance

private lemma sharpCut_bounds {h : ℕ} (hh : 2 ≤ h) :
    6 ≤ 3 * 2 ^ (h - 1) ∧ 3 * 2 ^ (h - 1) < 2 ^ (h + 1) := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 2 := ⟨h - 2, by omega⟩
  have h1 : 1 ≤ 2 ^ (h' + 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (h' + 2 + 1) = 4 * 2 ^ (h' + 1) := by
    rw [show h' + 2 + 1 = (h' + 1) + 2 from by omega, pow_add]; ring
  rw [show h' + 2 - 1 = h' + 1 from by omega]; omega

private lemma sharpFoldVert_surjective {h : ℕ} (hh : 2 ≤ h) :
    Function.Surjective (sharpFoldVert h) := by
  intro a; have ha_lt := a.2; have hcut := (sharpCut_bounds hh).2
  by_cases ha : a.1 < 3 * 2 ^ (h - 1)
  · refine ⟨⟨a.1, by omega⟩, Fin.ext ?_⟩
    simp only [sharpFoldVert, ha, ↓reduceIte]; omega
  · refine ⟨⟨a.1 + 1, by omega⟩, Fin.ext ?_⟩
    have hnot : ¬(a.1 + 1 < 3 * 2 ^ (h - 1)) := by omega
    simp only [sharpFoldVert, hnot, ↓reduceIte]; omega

private lemma sharpFoldVert_eq_iff {h : ℕ} (hh : 2 ≤ h) (u v : Fin (2 ^ (h + 1))) :
    sharpFoldVert h u = sharpFoldVert h v ↔
      u = v ∨ (u.1 = 3 * 2 ^ (h - 1) - 1 ∧ v.1 = 3 * 2 ^ (h - 1)) ∨
        (u.1 = 3 * 2 ^ (h - 1) ∧ v.1 = 3 * 2 ^ (h - 1) - 1) := by
  have hcut := (sharpCut_bounds hh).1
  have hp : 2 ^ h = 2 * 2 ^ (h - 1) := by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    rw [show h' + 1 - 1 = h' from by omega, pow_succ]; ring
  simp only [sharpFoldVert, Fin.ext_iff]; split_ifs <;> omega

private lemma sharpFoldVert_ne_of_lt_cut {h : ℕ} (hh : 2 ≤ h) {u v : Fin (2 ^ (h + 1))}
    (hu : u.1 < 3 * 2 ^ (h - 1) - 1) (huv : u ≠ v) : sharpFoldVert h u ≠ sharpFoldVert h v := by
  intro heq; rcases (sharpFoldVert_eq_iff hh u v).mp heq with rfl | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma sharpFoldVert_ne_of_adj {h : ℕ} (hh : 2 ≤ h) {u v : Fin (2 ^ (h + 1))}
    (huv : (sharpBaseTree h).Adj u v) : sharpFoldVert h u ≠ sharpFoldVert h v := by
  intro hfeq; rcases (sharpFoldVert_eq_iff hh u v).mp hfeq with rfl | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact huv.ne rfl
  all_goals change sharpBaseAdj u.1 v.1 at huv; rcases huv with h1 | h1 | h1 | h1 <;> omega

/-- Every unicyclic sharp graph `unicyclicSharpGraph h` (`2 ≤ h`) is unicyclic. -/
theorem isUnicyclic_unicyclicSharpGraph {h : ℕ} (hh : 2 ≤ h) :
    (unicyclicSharpGraph h).IsUnicyclic := by
  have htree := isTree_sharpBaseTree h; have hcut := sharpCut_bounds hh
  rw [isUnicyclic_iff]
  refine ⟨{ preconnected := fun a b ↦ ?_, nonempty := ⟨⟨0, by omega⟩⟩ }, ?_⟩
  · obtain ⟨x, rfl⟩ := sharpFoldVert_surjective hh a
    obtain ⟨y, rfl⟩ := sharpFoldVert_surjective hh b
    obtain ⟨p⟩ := htree.connected x y
    induction p with
    | nil => exact Reachable.refl _
    | @cons u v w huv _ ih =>
      exact (Adj.reachable (show (unicyclicSharpGraph h).Adj _ _ from
        ⟨sharpFoldVert_ne_of_adj hh huv, u, v, rfl, rfl, huv⟩)).trans ih
  · have hinj_edge : Set.InjOn (Sym2.map (sharpFoldVert h)) (sharpBaseTree h).edgeFinset := by
      intro e₁ he₁ e₂ he₂ heq; induction e₁ using Sym2.ind with
      | _ u₁ v₁ => induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 := (sharpBaseTree h).mem_edgeSet.mp (mem_edgeFinset.mp he₁)
          have h2 := (sharpBaseTree h).mem_edgeSet.mp (mem_edgeFinset.mp he₂)
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          have hpair_eq : ∀ {a₁ b₁ a₂ b₂ : Fin (2 ^ (h + 1))},
              (sharpBaseTree h).Adj a₁ b₁ → (sharpBaseTree h).Adj a₂ b₂ →
              sharpFoldVert h a₁ = sharpFoldVert h a₂ →
              sharpFoldVert h b₁ = sharpFoldVert h b₂ → s(a₁, b₁) = s(a₂, b₂) := by
            intro a₁ b₁ a₂ b₂ ha hb hfa hfb; have hcut1 := (sharpCut_bounds hh).1
            have heven : 3 * 2 ^ (h - 1) = 6 * 2 ^ (h - 2) := by
              obtain ⟨h', rfl⟩ : ∃ h', h = h' + 2 := ⟨h - 2, by omega⟩
              rw [show h' + 2 - 1 = (h' + 2 - 2) + 1 from by omega, pow_succ]; ring
            change sharpBaseAdj a₁.1 b₁.1 at ha; change sharpBaseAdj a₂.1 b₂.1 at hb
            rcases (sharpFoldVert_eq_iff hh a₁ a₂).mp hfa with rfl | ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩ <;>
              rcases (sharpFoldVert_eq_iff hh b₁ b₂).mp hfb with rfl | ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
            · rfl
            all_goals exfalso; rcases ha with h | h | h | h <;>
              rcases hb with k | k | k | k <;> omega
          rcases heq with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
          · exact hpair_eq h1 h2 hfa hfb
          · exact (hpair_eq h1 h2.symm hfa hfb).trans Sym2.eq_swap
    have himg_eq : (sharpBaseTree h).edgeFinset.image (Sym2.map (sharpFoldVert h)) =
        (unicyclicSharpGraph h).edgeFinset := by
      ext e; induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_image, mem_edgeFinset, mem_edgeSet]; constructor
        · rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with
          | _ x y =>
            have hxy := (sharpBaseTree h).mem_edgeSet.mp he'
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨sharpFoldVert_ne_of_adj hh hxy, x, y, rfl, rfl, hxy⟩
            · exact ⟨(sharpFoldVert_ne_of_adj hh hxy).symm, y, x, rfl, rfl, hxy.symm⟩
        · rintro ⟨_, x, y, rfl, rfl, hxy⟩
          exact ⟨s(x, y), (sharpBaseTree h).mem_edgeSet.mpr hxy, rfl⟩
    have hcard_t := htree.card_edgeFinset
    rw [← himg_eq, Finset.card_image_of_injOn hinj_edge]
    simp only [Fintype.card_fin] at hcard_t ⊢; omega

private lemma lowerSabotageNumber_unicyclicSharpGraph_le {h : ℕ} (hh : 2 ≤ h) :
    lowerSabotageNumber (unicyclicSharpGraph h) ≤ h + 1 := by
  classical
  have h8 : 8 ≤ 2 ^ (h + 1) :=
    (show 8 = 2 ^ 3 from rfl) ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have : Nonempty (Fin (2 ^ (h + 1) - 1)) := ⟨⟨0, by omega⟩⟩
  rw [lowerSabotageNumber_le_iff]; intro T _ hT
  have hcard_eq : Fintype.card (Fin (2 ^ (h + 1) - 1)) = 2 ^ (h + 1) - 1 := Fintype.card_fin _
  rw [sabotageNumber_eq_of_isTree hT (by omega), treeSabotageFormula_le_iff]; intro u d ht
  have hd_card : 2 ^ (d + 1) - 1 ≤ 2 ^ (h + 1) - 1 := by simpa using ht.two_pow_sub_one_le_card
  have hd_le_h : d ≤ h := by
    have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by omega : 2 ^ (d + 1) ≤ 2 ^ (h + 1))
    omega
  rcases lt_or_eq_of_le hd_le_h with hlt | rfl
  · split_ifs <;> omega
  · have hdeg2 := degree_le_two_of_isCompleteBinarySubtree_full hT (by omega) hcard_eq ht
    have hnot3 : ¬2 < T.degree u := by omega
    simp only [hnot3, ↓reduceIte]; omega

/-- Upper bound sharpness in Theorem `\label{thm:unicyclic}` (Runner's strategy):
`sabotageNumber (unicyclicSharpGraph h) = h + 2` for every `2 ≤ h`. -/
theorem sabotageNumber_unicyclicSharpGraph {h : ℕ} (hh : 2 ≤ h) :
    sabotageNumber (unicyclicSharpGraph h) = h + 2 := by
  have hbounds := sabotageNumber_unicyclic_bounds (isUnicyclic_unicyclicSharpGraph hh)
  have hlo_le := lowerSabotageNumber_unicyclicSharpGraph_le hh; have hcut := sharpCut_bounds hh
  classical
  let V₀ := Fin (2 ^ (h + 1)); let V' := Fin (2 ^ (h + 1) - 1); let f := sharpFoldVert h
  let descSet : ℕ → ℕ → Set V₀ :=
    fun x d ↦ { z | ∃ k ≤ d, 2 ^ k * x ≤ z.1 ∧ z.1 < 2 ^ k * (x + 1) }
  let branchEdges : ℕ → ℕ → Set (Sym2 V') := fun x d ↦
    { e | ∃ u ∈ descSet x d, ∃ v ∈ descSet x d, (sharpBaseTree h).Adj u v ∧ e = s(f u, f v) }
  have hp_h : 2 ^ h = 2 * 2 ^ (h - 1) := by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    rw [show h' + 1 - 1 = h' from by omega, pow_succ]; ring
  have hstrat : ∀ d ≤ h, ∀ x : V₀, 2 ^ (h - d) ≤ x.1 → x.1 < 2 ^ (h - d + 1) →
      ∀ (vis : Finset V') (rem : Finset (Sym2 V')), f x ∈ vis →
      (∀ z ∈ descSet x.1 d, z ≠ x → f z ∉ vis) → branchEdges x.1 d ⊆ (rem : Set (Sym2 V')) →
      d + vis.card ≤ sabotageBlockerVal (f x) vis rem := by
    intro d; induction d with
    | zero => intro _ x _ _ vis rem _ _ _; simpa using card_le_sabotageBlockerVal _ vis rem
    | succ d ih =>
      intro hdh x hx_lo hx_hi vis rem hx_vis hdisj_vis hrem_sub
      have hx_pos : 1 ≤ x.1 := Nat.one_le_of_lt (lt_of_lt_of_le Nat.one_le_two_pow hx_lo)
      have hpow_step : 2 ^ (h - d) = 2 * 2 ^ (h - (d + 1)) := by
        rw [show h - d = (h - (d + 1)) + 1 from by omega, pow_succ]; ring
      have hpow_step2 : 2 ^ (h - d + 1) = 2 * 2 ^ (h - (d + 1) + 1) := by
        rw [show h - d + 1 = (h - (d + 1) + 1) + 1 from by omega, pow_succ]; ring
      have hx_lt_two_h : x.1 < 2 ^ h := hx_hi.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hx_lt_cut : x.1 < 3 * 2 ^ (h - 1) - 1 := by omega
      let y₁ : V₀ := ⟨2 * x.1, by omega⟩; let y₂ : V₀ := ⟨2 * x.1 + 1, by omega⟩
      have hadj₁ : (sharpBaseTree h).Adj x y₁ :=
        show (sharpBaseTree h).Adj _ _ from Or.inr (Or.inr (Or.inl ⟨hx_pos, Or.inl rfl⟩))
      have hadj₂ : (sharpBaseTree h).Adj x y₂ :=
        show (sharpBaseTree h).Adj _ _ from Or.inr (Or.inr (Or.inl ⟨hx_pos, Or.inr rfl⟩))
      have hy₁_desc : y₁ ∈ descSet x.1 (d + 1) := ⟨1, by omega, by simp [y₁], by simp [y₁]⟩
      have hy₂_desc : y₂ ∈ descSet x.1 (d + 1) := ⟨1, by omega, by simp [y₂], by simp [y₂]; omega⟩
      have hx_desc : x ∈ descSet x.1 (d + 1) := ⟨0, Nat.zero_le _, by simp, by simp⟩
      have hfold_y₁_ne : f y₁ ≠ f x :=
        (sharpFoldVert_ne_of_lt_cut hh hx_lt_cut (Fin.ne_of_val_ne (by dsimp [y₁]; omega))).symm
      have hfold_y₂_ne : f y₂ ≠ f x :=
        (sharpFoldVert_ne_of_lt_cut hh hx_lt_cut (Fin.ne_of_val_ne (by dsimp [y₂]; omega))).symm
      have hfold_y12_ne : f y₁ ≠ f y₂ := by
        have heven : 3 * 2 ^ (h - 1) = 6 * 2 ^ (h - 2) := by
          obtain ⟨h', rfl⟩ : ∃ h', h = h' + 2 := ⟨h - 2, by omega⟩
          rw [show h' + 2 - 1 = (h' + 2 - 2) + 1 from by omega, pow_succ]; ring
        intro heq; rcases (sharpFoldVert_eq_iff hh y₁ y₂).mp heq with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (congrArg Fin.val h') (by dsimp [y₁, y₂]; omega)
        all_goals dsimp [y₁, y₂] at h1 h2; omega
      have he₁_mem : s(f x, f y₁) ∈ rem := hrem_sub ⟨x, hx_desc, y₁, hy₁_desc, hadj₁, rfl⟩
      rw [le_sabotageBlockerVal_iff ⟨s(f x, f y₁), he₁_mem⟩]; intro e _
      have hdesc_sub : ∀ {y : ℕ}, (y = 2 * x.1 ∨ y = 2 * x.1 + 1) →
          ∀ z ∈ descSet y d, z ∈ descSet x.1 (d + 1) ∧ z ≠ x := by
        intro y hy z ⟨k, hk, hlo, hhi⟩
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hr_lo : 2 ^ (k + 1) * x.1 = 2 ^ k * (2 * x.1) := by rw [pow_succ]; ring
        have hr_mid : 2 ^ k * (2 * x.1 + 1) = 2 ^ k * (2 * x.1) + 2 ^ k := by ring
        have hr_mid2 : 2 ^ k * (2 * x.1 + 2) = 2 ^ k * (2 * x.1) + 2 * 2 ^ k := by ring
        have hr_hi : 2 ^ (k + 1) * (x.1 + 1) = 2 ^ k * (2 * x.1 + 2) := by rw [pow_succ]; ring
        have h2x : 2 * x.1 ≤ 2 ^ k * (2 * x.1) := Nat.le_mul_of_pos_left _ (by omega)
        rcases hy with rfl | rfl
        · exact ⟨⟨k + 1, Nat.succ_le_succ hk, by omega, by omega⟩,
            Fin.ne_of_val_ne (fun h ↦ by rw [h] at hlo; omega)⟩
        · rw [hr_mid] at hlo; rw [show 2 * x.1 + 1 + 1 = 2 * x.1 + 2 from rfl] at hhi
          exact ⟨⟨k + 1, Nat.succ_le_succ hk, by omega, by omega⟩,
            Fin.ne_of_val_ne (fun h ↦ by rw [h] at hlo; omega)⟩
      have hdesc_disj : Disjoint (descSet y₁.1 d) (descSet y₂.1 d) := by
        rw [Set.disjoint_left]; rintro z ⟨k₁, _, hlo₁, hhi₁⟩ ⟨k₂, _, hlo₂, hhi₂⟩
        have hy₁_eq : y₁.1 = 2 * x.1 := rfl; have hy₂_eq : y₂.1 = 2 * x.1 + 1 := rfl
        have hy₂_plus : y₂.1 + 1 = 2 * x.1 + 2 := rfl
        rw [hy₁_eq] at hlo₁ hhi₁; rw [hy₂_eq] at hlo₂ hhi₂; rw [hy₂_plus] at hhi₂
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · have hp := Nat.mul_le_mul_right (2 * x.1 + 1)
            (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlt.le)
          exact absurd (hp.trans hlo₂) (not_le.mpr hhi₁)
        · omega
        · have hp := Nat.mul_le_mul_right (2 * x.1) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgt)
          have hp2 := Nat.mul_le_mul_left (2 ^ k₂) (show 2 * x.1 + 2 ≤ 2 * (2 * x.1) by omega)
          rw [pow_succ] at hp; rw [← mul_assoc] at hp2
          exact absurd ((hp2.trans hp).trans hlo₁) (not_le.mpr hhi₂)
      have hdisjB : Disjoint (insert s(f x, f y₁) (branchEdges y₁.1 d))
          (insert s(f x, f y₂) (branchEdges y₂.1 d)) := by
        rw [Set.disjoint_left]; intro e' he₁ he₂
        have hcut_mem : ∀ {a b}, a ∈ descSet y₁.1 d → b ∈ descSet y₂.1 d → f a = f b →
            a.1 = 3 * 2 ^ (h - 1) - 1 ∨ a.1 = 3 * 2 ^ (h - 1) := by
          intro a b ha hb hfeq
          rcases (sharpFoldVert_eq_iff hh a b).mp hfeq with rfl | ⟨ha_v, _⟩ | ⟨ha_v, _⟩
          · exact absurd hb (Set.disjoint_left.mp hdesc_disj ha)
          · exact Or.inl ha_v
          · exact Or.inr ha_v
        rcases he₁ with rfl | ⟨u₁, hu₁, v₁, hv₁, huv₁, rfl⟩
        · rcases he₂ with heq | ⟨u₂, hu₂, v₂, hv₂, _, heq⟩
          · rcases Sym2.eq_iff.mp heq with ⟨_, h12⟩ | ⟨hx2, _⟩
            · exact hfold_y12_ne h12
            · exact hfold_y₂_ne hx2.symm
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact sharpFoldVert_ne_of_lt_cut hh hx_lt_cut
                (hdesc_sub (Or.inr rfl) u₂ hu₂).2.symm h1
            · exact sharpFoldVert_ne_of_lt_cut hh hx_lt_cut
                (hdesc_sub (Or.inr rfl) v₂ hv₂).2.symm h1
        · rcases he₂ with heq | ⟨u₂, hu₂, v₂, hv₂, _, heq⟩
          · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact sharpFoldVert_ne_of_lt_cut hh hx_lt_cut
                (hdesc_sub (Or.inl rfl) u₁ hu₁).2.symm h1.symm
            · exact sharpFoldVert_ne_of_lt_cut hh hx_lt_cut
                (hdesc_sub (Or.inl rfl) v₁ hv₁).2.symm h2.symm
          · have hpair : (u₁.1 = 3 * 2 ^ (h - 1) - 1 ∨ u₁.1 = 3 * 2 ^ (h - 1)) ∧
                (v₁.1 = 3 * 2 ^ (h - 1) - 1 ∨ v₁.1 = 3 * 2 ^ (h - 1)) := by
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨hcut_mem hu₁ hu₂ h1, hcut_mem hv₁ hv₂ h2⟩
              · exact ⟨hcut_mem hu₁ hv₂ h1, hcut_mem hv₁ hu₂ h2⟩
            change sharpBaseAdj u₁.1 v₁.1 at huv₁
            rcases huv₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega
      have hstep : ∀ {y : V₀}, (y = y₁ ∨ y = y₂) → (sharpBaseTree h).Adj x y → f y ≠ f x →
          e ∉ insert s(f x, f y) (branchEdges y.1 d) →
          d + 1 + vis.card ≤ sabotageRunnerVal (f x) vis (rem.erase e) := by
        intro y hy_or hadj_xy hfy_ne he_not
        have hy_val : y.1 = 2 * x.1 ∨ y.1 = 2 * x.1 + 1 := by
          rcases hy_or with rfl | rfl <;> simp [y₁, y₂]
        have hy_desc_x := hdesc_sub hy_val y ⟨0, Nat.zero_le _, by simp, by simp⟩
        have hy_lo : 2 ^ (h - d) ≤ y.1 := by rcases hy_val with h' | h' <;> omega
        have hy_hi : y.1 < 2 ^ (h - d + 1) := by rcases hy_val with h' | h' <;> omega
        have hdisj_y : ∀ z ∈ descSet y.1 d, z ≠ y → f z ∉ insert (f y) vis := by
          intro z hz hzy hmem; rcases Finset.mem_insert.mp hmem with hfz | hz_vis
          · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
            · rcases hz with ⟨k, hk, hlo, hhi⟩; rcases Nat.le_zero.mp hk with rfl
              simp only [pow_zero, one_mul] at hlo hhi; exact absurd (Fin.ext (by omega)) hzy
            · have hy_lt_cut : y.1 < 3 * 2 ^ (h - 1) - 1 := by
                have := hy_hi.trans_le (Nat.pow_le_pow_right (by omega) (by omega : h - d + 1 ≤ h))
                omega
              exact sharpFoldVert_ne_of_lt_cut hh hy_lt_cut hzy.symm hfz.symm
          · obtain ⟨hzx, hzne⟩ := hdesc_sub hy_val z hz; exact hdisj_vis z hzx hzne hz_vis
        have hrem_y : branchEdges y.1 d ⊆
            (((rem.erase e).erase s(f x, f y) : Finset (Sym2 V')) : Set (Sym2 V')) := by
          rintro e' ⟨u, hu, v, hv, huv, rfl⟩
          have hu_sub := hdesc_sub hy_val u hu; have hv_sub := hdesc_sub hy_val v hv
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
            ⟨fun heq ↦ he_not (Or.inr ⟨u, hu, v, hv, huv, heq.symm⟩),
              hrem_sub ⟨u, hu_sub.1, v, hv_sub.1, huv, rfl⟩⟩⟩
          intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact sharpFoldVert_ne_of_lt_cut hh hx_lt_cut hu_sub.2.symm h1.symm
          · exact sharpFoldVert_ne_of_lt_cut hh hx_lt_cut hv_sub.2.symm h2.symm
        have hih := ih (by omega) y hy_lo hy_hi (insert (f y) vis)
          ((rem.erase e).erase s(f x, f y)) (Finset.mem_insert_self _ _) hdisj_y hrem_y
        rw [Finset.card_insert_of_notMem (hdisj_vis y hy_desc_x.1 hy_desc_x.2)] at hih
        have hxy_mem : s(f x, f y) ∈ rem.erase e := Finset.mem_erase.mpr
          ⟨fun heq ↦ he_not (Or.inl heq.symm), hrem_sub ⟨x, hx_desc, y, hy_desc_x.1, hadj_xy, rfl⟩⟩
        exact (by omega : d + 1 + vis.card ≤ d + (vis.card + 1)).trans
          (hih.trans (le_sabotageRunnerVal_of_mem hfy_ne hxy_mem))
      by_cases heB₁ : e ∈ insert s(f x, f y₁) (branchEdges y₁.1 d)
      · exact hstep (Or.inr rfl) hadj₂ hfold_y₂_ne (Set.disjoint_left.mp hdisjB heB₁)
      · exact hstep (Or.inl rfl) hadj₁ hfold_y₁_ne heB₁
  have h8 : 8 ≤ 2 ^ (h + 1) :=
    (show 8 = 2 ^ 3 from rfl) ▸ Nat.pow_le_pow_right (by omega) (by omega)
  let v₀ : V₀ := ⟨0, by omega⟩; let v₁ : V₀ := ⟨1, by omega⟩
  have hfold0 : f v₀ = ⟨0, by omega⟩ := by ext; simp [f, sharpFoldVert, v₀]
  have hv₁_val : v₁.1 = 1 := rfl
  have hfold1 : f v₁ = ⟨1, by omega⟩ := by
    simp only [f, sharpFoldVert, hv₁_val, Fin.ext_iff]; split_ifs <;> omega
  have hadj01 : (unicyclicSharpGraph h).Adj (f v₀) (f v₁) := by
    refine ⟨?_, v₀, v₁, rfl, rfl, show (sharpBaseTree h).Adj _ _ from Or.inl ⟨rfl, rfl⟩⟩
    rw [hfold0, hfold1]; intro h'; exact absurd (congrArg Fin.val h') (by dsimp; omega)
  have hv₀_ne : ∀ z : V₀, 1 ≤ z.1 → f z ≠ f v₀ := fun z hz ↦
    (sharpFoldVert_ne_of_lt_cut hh (by dsimp [v₀]; omega)
      (Fin.ne_of_val_ne (fun h ↦ by dsimp [v₀] at h; omega))).symm
  have hbranch_sub : branchEdges v₁.1 h ⊆
      (((unicyclicSharpGraph h).edgeFinset.erase s(f v₀, f v₁) : Finset (Sym2 V')) :
        Set (Sym2 V')) := by
    rintro e ⟨u, hu, v, hv, huv, rfl⟩
    have hu1 : 1 ≤ u.1 := by
      rcases hu with ⟨k, _, hlo, _⟩; have := @Nat.one_le_two_pow k; dsimp [v₁] at hlo; omega
    have hv1 : 1 ≤ v.1 := by
      rcases hv with ⟨k, _, hlo, _⟩; have := @Nat.one_le_two_pow k; dsimp [v₁] at hlo; omega
    have hne_01 : s(f u, f v) ≠ s(f v₀, f v₁) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv₀_ne u hu1 h1
      · exact hv₀_ne v hv1 h2
    exact Finset.mem_erase.mpr ⟨hne_01, mem_edgeFinset.mpr ((unicyclicSharpGraph h).mem_edgeSet.mpr
      ⟨sharpFoldVert_ne_of_adj hh huv, u, v, rfl, rfl, huv⟩)⟩
  have hdisj01 : ∀ z ∈ descSet v₁.1 h, z ≠ v₁ → f z ∉ ({f v₀, f v₁} : Finset V') := by
    intro z hz hzv hmem
    have hz_gt1 : 1 < z.1 := by
      rcases hz with ⟨k, _, hlo, _⟩; have := @Nat.one_le_two_pow k; dsimp [v₁] at hlo
      have : z.1 ≠ 1 := fun h1' ↦ hzv (Fin.ext h1'); omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hfz0 | hfz1
    · exact hv₀_ne z (by omega) hfz0
    · exact sharpFoldVert_ne_of_lt_cut hh (by dsimp [v₁]; omega) hzv.symm hfz1.symm
  have hval := hstrat h le_rfl v₁ (by simp [v₁]) (by simp [v₁]) {f v₀, f v₁}
    ((unicyclicSharpGraph h).edgeFinset.erase s(f v₀, f v₁)) (by simp) hdisj01 hbranch_sub
  have hpair_card : ({f v₀, f v₁} : Finset V').card = 2 := Finset.card_pair hadj01.ne
  have hge := (by omega : h + 2 ≤ h + ({f v₀, f v₁} : Finset V').card).trans
    (hval.trans (le_sabotageNumber_of_adj hadj01))
  omega

/-- Lower sabotage number of the upper-bound sharpness family in Theorem `\label{thm:unicyclic}`:
`lowerSabotageNumber (unicyclicSharpGraph h) = h + 1` for every `2 ≤ h`. -/
theorem lowerSabotageNumber_unicyclicSharpGraph {h : ℕ} (hh : 2 ≤ h) :
    lowerSabotageNumber (unicyclicSharpGraph h) = h + 1 := by
  have := sabotageNumber_unicyclic_bounds (isUnicyclic_unicyclicSharpGraph hh)
  have := sabotageNumber_unicyclicSharpGraph hh
  have := lowerSabotageNumber_unicyclicSharpGraph_le hh; omega

end Unicyclic

end Papers.arxiv_2606_27120

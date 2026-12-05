module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11283.HierarchicalQueries
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Applications: Partitioned Marginals, Tree-MRF, and Lattice Queries (arXiv:2606.11283)

Formalization of Sections 7.2, 7.3, and 7.4 (`main.tex:851-899`) of Ghazi, Guzmán, Kamath, Knop,
Kumar, and Manurangsi (`arXiv:2606.11283`). Section 7.1 (`prop:treewidth_laminar`,
`card_laminar_le`, and the Case-2 refutation of `thm:noisy_LP_hierarchical_queries`) lives in
`HierarchicalQueries.lean`.

## Main definitions

* `partitionedMarginal`: `b`-block `k`-way partitioned marginal queries (Section 7.2,
  `main.tex:857-858`).
* `TreeEdge`, `treeMRFQueries`: one-way plus tree-edge two-way marginals (Section 7.3,
  `main.tex:868-872`).
* `GridIdx`, `GridEdge`, `evalGridLit`, `latticeQueries`: `d`-dimensional grid lattice queries
  (Section 7.4, `main.tex:885-888`).

## Main results

* `card_partitionedMarginal`, `treewidth_partitioned_marginals`: Section 7.2 cardinality
  `b · 2^k` and exact treewidth `tw = k` (`main.tex:858`).
* `treewidth_treeMRF_le_six`: **Proposition (`main.tex:874-876`)** proving constant treewidth
  (`≤ 6`) for tree-structured MRF queries.
* `treewidth_lattice_queries_le`: **Proposition (`main.tex:890-892`)** proving
  `tw ≤ 2 ∏_{k < d - 1} I_k` for `d`-dimensional lattice queries.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2606_11283

/-! ### Section 7.2: Partitioned Marginal Queries -/

/-- Partitioned `k`-way marginal queries over `b` disjoint blocks of size `k` (`d = b * k`,
`main.tex:857-858`). -/
@[expose] def partitionedMarginal (b k : ℕ) :
    Fin b × (Fin k → Bool) → BoolQuery (b * k) :=
  fun ⟨ℓ, a⟩ x ↦ decide (∀ r : Fin k, x ⟨ℓ.val * k + r.val, by
    have h1 : (ℓ.val + 1) * k ≤ b * k := Nat.mul_le_mul_right k ℓ.isLt
    linarith [r.isLt]⟩ = a r)

/-- Cardinality of the partitioned marginal query family equals `b · 2^k` (`main.tex:858`). -/
theorem card_partitionedMarginal (b k : ℕ) :
    Fintype.card (Fin b × (Fin k → Bool)) = b * 2 ^ k := by
  simp

private theorem scope_partitionedMarginal (b k : ℕ) (ℓ : Fin b) (a : Fin k → Bool) :
    scope (partitionedMarginal b k (ℓ, a)) =
      Finset.univ.image fun r : Fin k ↦ (⟨ℓ.val * k + r.val, by
        have h1 : (ℓ.val + 1) * k ≤ b * k := Nat.mul_le_mul_right k ℓ.isLt
        linarith [r.isLt]⟩ : Fin (b * k)) := by
  ext i
  rw [mem_scope, Finset.mem_image]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hnot
    apply hx
    simp only [partitionedMarginal]
    congr 1
    apply propext
    refine forall_congr' fun r ↦ ?_
    have hne : (⟨ℓ.val * k + r.val, by
        have h1 : (ℓ.val + 1) * k ≤ b * k := Nat.mul_le_mul_right k ℓ.isLt
        linarith [r.isLt]⟩ : Fin (b * k)) ≠ i := fun h ↦ hnot ⟨r, Finset.mem_univ r, h⟩
    simp [hne]
  · rintro ⟨r, _, rfl⟩
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (by intro hk0; subst hk0; exact Fin.elim0 r)
    let x : Domain (b * k) := fun j ↦
      if j.val / k = ℓ.val then a ⟨j.val % k, Nat.mod_lt _ hk_pos⟩ else false
    refine ⟨x, ?_⟩
    have hx_true : partitionedMarginal b k (ℓ, a) x = true := by
      simp only [partitionedMarginal, decide_eq_true_eq]
      intro r'
      have hdiv : (ℓ.val * k + r'.val) / k = ℓ.val := by
        rw [Nat.mul_comm ℓ.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt r'.isLt, add_zero]
      have hmod : (ℓ.val * k + r'.val) % k = r'.val := by
        rw [Nat.mul_comm ℓ.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt r'.isLt]
      dsimp only [x]
      rw [ite_eq_left hdiv]
      congr 1; exact Fin.ext hmod
    have hflip_false : partitionedMarginal b k (ℓ, a)
        (flipCoord x ⟨ℓ.val * k + r.val, by
          have h1 : (ℓ.val + 1) * k ≤ b * k := Nat.mul_le_mul_right k ℓ.isLt
          linarith [r.isLt]⟩) = false := by
      simp only [partitionedMarginal, decide_eq_false_iff_not, not_forall]
      refine ⟨r, ?_⟩
      have hdiv : (ℓ.val * k + r.val) / k = ℓ.val := by
        rw [Nat.mul_comm ℓ.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (ℓ.val * k + r.val) % k = r.val := by
        rw [Nat.mul_comm ℓ.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      rw [flipCoord_self]
      dsimp only [x]
      rw [ite_eq_left hdiv]
      have heq : (⟨(ℓ.val * k + r.val) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = r := Fin.ext hmod
      rw [heq]
      cases a r <;> decide
    rw [hx_true, hflip_false]
    decide

/-- **Section 7.2 exact treewidth (`main.tex:858`)**: for `b ≥ 1`, the incidence graph of the
partitioned `k`-way marginal query family has treewidth exactly `k`. -/
theorem treewidth_partitioned_marginals (b k : ℕ) (hb : 0 < b) :
    familyTreewidth (partitionedMarginal b k) = k := by
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hbot : incidenceGraph (partitionedMarginal b 0) = ⊥ := by
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        rcases u with i | q <;> rcases v with j | r
        · exact incidenceGraph_adj_inl_inl _ _ _
        · exact Fin.elim0 (by simpa using i)
        · exact Fin.elim0 (by simpa using j)
        · exact incidenceGraph_adj_inr_inr _ _ _
      exact (SimpleGraph.treewidth_eq_zero_iff.mpr hbot).le
    · let eQ := Fintype.equivFin (Fin b × (Fin k → Bool))
      let M : ℕ := Fintype.card (Fin b × (Fin k → Bool))
      let N : ℕ := b + M
      let blockBag : Fin b → Finset (Fin (b * k) ⊕ (Fin b × (Fin k → Bool))) :=
        fun ℓ ↦ Finset.univ.image fun r : Fin k ↦ Sum.inl ⟨ℓ.val * k + r.val, by
          have h1 : (ℓ.val + 1) * k ≤ b * k := Nat.mul_le_mul_right k ℓ.isLt
          linarith [r.isLt]⟩
      let parentFn : Fin (N + 1) → Fin (N + 1) := fun t ↦
        if ht0 : t.val = 0 then 0
        else if htb : t.val ≤ b then 0
        else ⟨(eQ.symm ⟨t.val - b - 1, by omega⟩).1.val + 1, by omega⟩
      let bagFn : Fin (N + 1) → Finset (Fin (b * k) ⊕ (Fin b × (Fin k → Bool))) := fun t ↦
        if ht0 : t.val = 0 then ∅
        else if htb : t.val ≤ b then blockBag ⟨t.val - 1, by omega⟩
        else
          let q := eQ.symm ⟨t.val - b - 1, by omega⟩
          insert (Sum.inr q) (blockBag q.1)
      have hbag_leaf : ∀ q : Fin b × (Fin k → Bool),
          bagFn ⟨b + (eQ q).val + 1, by omega⟩ = insert (Sum.inr q) (blockBag q.1) := by
        intro q
        dsimp only [bagFn]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have hidx : (⟨b + (eQ q).val + 1 - b - 1, by omega⟩ : Fin M) = eQ q :=
          Fin.ext (by dsimp; omega)
        rw [hidx, Equiv.symm_apply_apply]
      let R : (incidenceGraph (partitionedMarginal b k)).RootedTreeDecomposition N :=
        { parent := parentFn
          parent_zero := by simp [parentFn]
          parent_lt := fun t ht ↦ by
            have ht0 : t.val ≠ 0 := fun h ↦ ht (Fin.ext h)
            dsimp only [parentFn]
            rw [dite_eq_right ht0]
            split_ifs with htb
            · exact Fin.pos_iff_ne_zero.mpr ht
            · exact Fin.mk_lt_mk.mpr (by omega)
          bag := bagFn
          exists_mem_bag := fun v ↦ by
            rcases v with i | q
            · have hdiv : i.val / k < b := by
                have hlt : i.val < k * b := by rw [Nat.mul_comm k b]; exact i.isLt
                exact Nat.div_lt_of_lt_mul hlt
              refine ⟨⟨i.val / k + 1, by omega⟩, ?_⟩
              dsimp only [bagFn]
              have hne : i.val / k + 1 ≠ 0 := Nat.succ_ne_zero _
              have hle : i.val / k + 1 ≤ b := Nat.succ_le_of_lt hdiv
              simp only [hne, hle, ↓reduceDIte, blockBag, Nat.add_sub_cancel, Finset.mem_image,
                Finset.mem_univ, true_and, Sum.inl.injEq, Fin.ext_iff]
              exact ⟨⟨i.val % k, Nat.mod_lt _ hk⟩, by
                dsimp; rw [mul_comm, Nat.div_add_mod]⟩
            · exact ⟨⟨b + (eQ q).val + 1, by omega⟩, by
                rw [hbag_leaf]; exact Finset.mem_insert_self _ _⟩
          exists_adj_mem_bag := fun u v huv ↦ by
            rcases u with i | q <;> rcases v with j | r
            · exact absurd huv (incidenceGraph_adj_inl_inl _ _ _)
            · rw [incidenceGraph_adj_inl_inr, scope_partitionedMarginal] at huv
              obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp huv
              refine ⟨⟨b + (eQ r).val + 1, by omega⟩, ?_, ?_⟩
              · rw [hbag_leaf]
                exact Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, congrArg Sum.inl hr0⟩)
              · rw [hbag_leaf]; exact Finset.mem_insert_self _ _
            · rw [incidenceGraph_adj_inr_inl, scope_partitionedMarginal] at huv
              obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp huv
              refine ⟨⟨b + (eQ q).val + 1, by omega⟩, ?_, ?_⟩
              · rw [hbag_leaf]; exact Finset.mem_insert_self _ _
              · rw [hbag_leaf]
                exact Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, congrArg Sum.inl hr0⟩)
            · exact absurd huv (incidenceGraph_adj_inr_inr _ _ _)
          top_unique := fun v t₁ t₂ ht₁ htop₁ ht₂ htop₂ ↦ by
            rcases v with i | q
            · have hchar : ∀ t : Fin (N + 1), Sum.inl i ∈ bagFn t →
                  (t = 0 ∨ Sum.inl i ∉ bagFn (parentFn t)) → t.val = i.val / k + 1 := by
                intro t ht htop
                dsimp only [bagFn] at ht
                split_ifs at ht with ht0 htb
                · exact absurd ht (Finset.notMem_empty _)
                · simp only [blockBag, Finset.mem_image, Finset.mem_univ, true_and,
                    Sum.inl.injEq, Fin.ext_iff] at ht
                  rcases ht with ⟨r, hr⟩
                  have hdiv : i.val / k = t.val - 1 := by
                    rw [← hr, mul_comm (t.val - 1) k, Nat.mul_add_div hk,
                      Nat.div_eq_of_lt r.isLt, add_zero]
                  omega
                · exfalso
                  rcases htop with rfl | hnotp
                  · exact ht0 rfl
                  · apply hnotp
                    simp only [Finset.mem_insert, reduceCtorEq, false_or] at ht
                    have hqlt : (eQ.symm ⟨t.val - b - 1, by omega⟩).1.val < b :=
                      (eQ.symm ⟨t.val - b - 1, by omega⟩).1.isLt
                    dsimp only [parentFn, bagFn]
                    rw [dite_eq_right ht0, dite_eq_right htb, dite_eq_right (by dsimp; omega),
                      dite_eq_left (by dsimp; omega)]
                    simpa [Nat.add_sub_cancel] using ht
              exact Fin.ext ((hchar t₁ ht₁ htop₁).trans (hchar t₂ ht₂ htop₂).symm)
            · have hchar : ∀ t : Fin (N + 1), Sum.inr q ∈ bagFn t →
                  t.val = b + (eQ q).val + 1 := by
                intro t ht
                dsimp only [bagFn] at ht
                split_ifs at ht with ht0 htb
                · exact absurd ht (Finset.notMem_empty _)
                · simp [blockBag] at ht
                · simp only [Finset.mem_insert, Sum.inr.injEq, blockBag, Finset.mem_image,
                    reduceCtorEq, and_false, exists_false, or_false] at ht
                  have h1 : (⟨t.val - b - 1, by omega⟩ : Fin M) = eQ q :=
                    eQ.symm.injective (ht.symm.trans (eQ.symm_apply_apply q).symm)
                  have := congrArg Fin.val h1
                  dsimp at this; omega
              exact Fin.ext ((hchar t₁ ht₁).trans (hchar t₂ ht₂).symm) }
      refine SimpleGraph.treewidth_le_iff_exists_rooted.mpr ⟨N, R, ?_⟩
      rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
      intro t
      dsimp only [R, bagFn]
      split_ifs with ht0 htb
      · exact Nat.zero_le _
      · calc (blockBag ⟨t.val - 1, by omega⟩).card
            ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
          _ ≤ k + 1 := Nat.le_succ _
      · calc (insert _ (blockBag _)).card
            ≤ (blockBag _).card + 1 := Finset.card_insert_le _ _
          _ ≤ k + 1 := Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1
  · let eBool := (Fintype.equivFin (Fin k → Bool)).symm
    let f : completeBipartite k (Fintype.card (Fin k → Bool)) →g
        incidenceGraph (partitionedMarginal b k) :=
      { toFun := fun u ↦ match u with
          | Sum.inl r => Sum.inl ⟨r.val, by
              have h1 : 1 * k ≤ b * k := Nat.mul_le_mul_right k hb
              linarith [r.isLt]⟩
          | Sum.inr m => Sum.inr (⟨0, hb⟩, eBool m)
        map_rel' := by
          intro u v huv
          rcases u with r | m <;> rcases v with r' | m'
          · exact absurd huv (completeBipartite_adj_inl_inl _ _)
          · rw [incidenceGraph_adj_inl_inr, scope_partitionedMarginal]
            exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by simp⟩
          · rw [incidenceGraph_adj_inr_inl, scope_partitionedMarginal]
            exact Finset.mem_image.mpr ⟨r', Finset.mem_univ _, by simp⟩
          · exact absurd huv (completeBipartite_adj_inr_inr _ _) }
    have hf_inj : Function.Injective f := by
      intro u v huv
      rcases u with r | m <;> rcases v with r' | m'
      · change (Sum.inl ⟨r.val, _⟩ : Fin (b * k) ⊕ (Fin b × (Fin k → Bool))) =
            Sum.inl ⟨r'.val, _⟩ at huv
        injection huv with h
        exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h))
      · simp [f] at huv
      · simp [f] at huv
      · change (Sum.inr (⟨0, hb⟩, eBool m) : Fin (b * k) ⊕ (Fin b × (Fin k → Bool))) =
            Sum.inr (⟨0, hb⟩, eBool m') at huv
        injection huv with h; exact congrArg Sum.inr (eBool.injective (congrArg Prod.snd h))
    have hK := SimpleGraph.treewidth_le_of_hom f hf_inj
    rw [treewidth_completeBipartite, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hK
    have hk_le : k ≤ min k (2 ^ k) := le_min le_rfl (Nat.lt_two_pow_self.le)
    exact hk_le.trans hK

/-! ### Section 7.3: Tree-Structured Markov Random Fields -/

/-- Oriented edge set of a graph `T` on `Fin d` (`u < v`, `T.Adj u v`). -/
abbrev TreeEdge {d : ℕ} (T : SimpleGraph (Fin d)) : Type :=
  {e : Fin d × Fin d // T.Adj e.1 e.2 ∧ e.1 < e.2}

/-- Tree-structured MRF queries (`main.tex:868-872`): all one-way marginals `f_i(x) = x_i`
plus all four two-way marginals `ℓ_1(x_u) · ℓ_2(x_v)` on each tree edge `{u, v} ∈ E(T)`. -/
@[expose] def treeMRFQueries {d : ℕ} (T : SimpleGraph (Fin d)) :
    Fin d ⊕ (TreeEdge T × Bool × Bool) → BoolQuery d
  | Sum.inl i => fun x ↦ x i
  | Sum.inr (e, b₁, b₂) => fun x ↦ (x e.1.1 == b₁) && (x e.1.2 == b₂)

/-- **Proposition (`main.tex:874-876`)**: for any tree `T` on `Fin d`, the tree-structured MRF
query family has constant treewidth `≤ 6` (each bag of the rooted tree decomposition on `T` has
size at most `7`: `{s, parent s}`, the one-way query `f_s`, and the `4` two-way queries on the
edge `{s, parent s}`). -/
theorem treewidth_treeMRF_le_six {d : ℕ} (T : SimpleGraph (Fin d)) (hT : T.IsTree) :
    familyTreewidth (treeMRFQueries T) ≤ 6 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  let V := Fin d ⊕ (Fin d ⊕ (TreeEdge T × Bool × Bool))
  let edgeQueriesAt : Fin d → Finset V := fun s ↦
    (Finset.univ.filter fun q : TreeEdge T × Bool × Bool ↦
      q.1.1.1 ∈ ({s, hT.parent r s} : Finset (Fin d)) ∧
      q.1.1.2 ∈ ({s, hT.parent r s} : Finset (Fin d))).image (Sum.inr ∘ Sum.inr)
  let bagFn : Fin d → Finset V := fun s ↦
    ({Sum.inl s, Sum.inl (hT.parent r s), Sum.inr (Sum.inl s)} : Finset V) ∪ edgeQueriesAt s
  let D : (incidenceGraph (treeMRFQueries T)).TreeDecomposition (Fin d) :=
    { tree := T
      isTree := hT
      bag := bagFn
      exists_mem_bag := fun v ↦ by
        rcases v with i | (i | ⟨e, b₁, b₂⟩)
        · exact ⟨i, Finset.mem_union_left _ (by simp)⟩
        · exact ⟨i, Finset.mem_union_left _ (by simp)⟩
        · rcases (hT.adj_iff_parent r).mp e.2.1 with ⟨_, h⟩ | ⟨_, h⟩
          · refine ⟨e.1.1, Finset.mem_union_right _ ?_⟩
            exact Finset.mem_image.mpr ⟨(e, b₁, b₂), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp [h], by simp [h]⟩, rfl⟩
          · refine ⟨e.1.2, Finset.mem_union_right _ ?_⟩
            exact Finset.mem_image.mpr ⟨(e, b₁, b₂), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simp [h], by simp [h]⟩, rfl⟩
      exists_adj_mem_bag := fun u v huv ↦ by
        have hpair : ∀ (i : Fin d) (q : Fin d ⊕ (TreeEdge T × Bool × Bool)),
            i ∈ scope (treeMRFQueries T q) →
            ∃ s : Fin d, Sum.inl i ∈ bagFn s ∧ Sum.inr q ∈ bagFn s := by
          intro i q hiq
          rcases q with j | ⟨e, b₁, b₂⟩
          · have hij : i = j := by
              rw [mem_scope] at hiq
              rcases hiq with ⟨x, hx⟩
              by_contra hne
              exact hx (by simp [treeMRFQueries, Ne.symm hne])
            subst hij
            exact ⟨i, Finset.mem_union_left _ (by simp), Finset.mem_union_left _ (by simp)⟩
          · have hi_uv : i = e.1.1 ∨ i = e.1.2 := by
              rw [mem_scope] at hiq
              rcases hiq with ⟨x, hx⟩
              by_contra hnot
              push Not at hnot
              exact hx (by simp [treeMRFQueries, Ne.symm hnot.1, Ne.symm hnot.2])
            rcases (hT.adj_iff_parent r).mp e.2.1 with ⟨_, h⟩ | ⟨_, h⟩
            · refine ⟨e.1.1, Finset.mem_union_left _ ?_, Finset.mem_union_right _ ?_⟩
              · rcases hi_uv with rfl | rfl <;> simp [h]
              · exact Finset.mem_image.mpr ⟨(e, b₁, b₂), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by simp [h], by simp [h]⟩, rfl⟩
            · refine ⟨e.1.2, Finset.mem_union_left _ ?_, Finset.mem_union_right _ ?_⟩
              · rcases hi_uv with rfl | rfl <;> simp [h]
              · exact Finset.mem_image.mpr ⟨(e, b₁, b₂), Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by simp [h], by simp [h]⟩, rfl⟩
        rcases u with i | q <;> rcases v with j | q'
        · exact absurd huv (incidenceGraph_adj_inl_inl _ _ _)
        · exact hpair i q' ((incidenceGraph_adj_inl_inr _ _ _).mp huv)
        · obtain ⟨s, h1, h2⟩ := hpair j q ((incidenceGraph_adj_inr_inl _ _ _).mp huv)
          exact ⟨s, h2, h1⟩
        · exact absurd huv (incidenceGraph_adj_inr_inr _ _ _)
      preconnected_bag := fun v ↦ by
        rcases v with i | (i | ⟨e, b₁, b₂⟩)
        · have hreach : ∀ (s : Fin d) (hs : Sum.inl i ∈ bagFn s),
              (T.induce {t | Sum.inl i ∈ bagFn t}).Reachable ⟨s, hs⟩
                ⟨i, Finset.mem_union_left _ (by simp)⟩ := by
            intro s hs
            have hsp : i = s ∨ i = hT.parent r s := by
              simpa [bagFn, edgeQueriesAt] using hs
            rcases hsp with rfl | hip
            · exact SimpleGraph.Reachable.refl _
            · by_cases hsr : s = r
              · subst hsr
                have his : i = s := hip.trans (hT.parent_self s)
                subst his; exact SimpleGraph.Reachable.refl _
              · have hadj := hT.adj_parent r hsr
                rw [← hip] at hadj
                exact SimpleGraph.Adj.reachable (G := T.induce _) hadj
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          exact (hreach a ha).trans (hreach b hb).symm
        · rintro ⟨a, ha⟩ ⟨b, hb⟩
          simp only [Set.mem_ofPred_eq, bagFn, edgeQueriesAt, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, false_or,
            Finset.mem_image, Function.comp_apply, and_false, exists_false, or_false] at ha hb
          have hab : a = b := ha.symm.trans hb
          subst hab; exact SimpleGraph.Reachable.refl _
        · rintro ⟨a, ha⟩ ⟨b, hb⟩
          have hmem_uv : ∀ {s : Fin d}, Sum.inr (Sum.inr (e, b₁, b₂)) ∈ bagFn s →
              s = e.1.1 ∨ s = e.1.2 := by
            intro s hs
            simp only [bagFn, edgeQueriesAt, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or, Finset.mem_image,
              Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            rcases hs with ⟨q, ⟨h1, h2⟩, hq⟩
            subst hq
            have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.2
            rcases h1 with rfl | h1p
            · exact Or.inl rfl
            · rcases h2 with rfl | h2p
              · exact Or.inr rfl
              · exact absurd (h1p.trans h2p.symm) hne
          rcases hmem_uv ha with rfl | rfl <;> rcases hmem_uv hb with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (G := T.induce _) e.2.1
          · exact SimpleGraph.Adj.reachable (G := T.induce _) e.2.1.symm
          · exact SimpleGraph.Reachable.refl _ }
  refine (SimpleGraph.treewidth_le_width D).trans ?_
  rw [SimpleGraph.TreeDecomposition.width_le_iff]
  intro s
  dsimp only [D, bagFn]
  have h1 : ({Sum.inl s, Sum.inl (hT.parent r s), Sum.inr (Sum.inl s)} : Finset V).card ≤ 3 :=
    Finset.card_le_three
  have h2 : (edgeQueriesAt s).card ≤ 4 := by
    dsimp only [edgeQueriesAt]
    refine Finset.card_image_le.trans ?_
    let S := Finset.univ.filter fun q : TreeEdge T × Bool × Bool ↦
      q.1.1.1 ∈ ({s, hT.parent r s} : Finset (Fin d)) ∧
      q.1.1.2 ∈ ({s, hT.parent r s} : Finset (Fin d))
    have hinj : Set.InjOn (fun q : TreeEdge T × Bool × Bool ↦ q.2) (S : Set _) := by
      intro q₁ hq₁ q₂ hq₂ h2eq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
      have heq_e : q₁.1 = q₂.1 := by
        apply Subtype.ext
        have h1ne : q₁.1.1.1 < q₁.1.1.2 := q₁.1.2.2
        have h2ne : q₂.1.1.1 < q₂.1.1.2 := q₂.1.2.2
        rcases hq₁.1 with h11 | h11 <;> rcases hq₁.2 with h12 | h12 <;>
          rcases hq₂.1 with h21 | h21 <;> rcases hq₂.2 with h22 | h22 <;>
          first
          | (rw [h11, h12] at h1ne; exact absurd h1ne (lt_irrefl _))
          | (rw [h21, h22] at h2ne; exact absurd h2ne (lt_irrefl _))
          | (rw [h11, h12] at h1ne; rw [h21, h22] at h2ne;
              exact absurd (h1ne.trans h2ne) (lt_irrefl _))
          | exact Prod.ext (h11.trans h21.symm) (h12.trans h22.symm)
      exact Prod.ext heq_e h2eq
    calc S.card ≤ (Finset.univ : Finset (Bool × Bool)).card :=
          Finset.card_le_card_of_injOn (fun q ↦ q.2) (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = 4 := by decide
  calc ({Sum.inl s, Sum.inl (hT.parent r s), Sum.inr (Sum.inl s)} ∪ edgeQueriesAt s).card
      ≤ ({Sum.inl s, Sum.inl (hT.parent r s), Sum.inr (Sum.inl s)} : Finset V).card +
          (edgeQueriesAt s).card := Finset.card_union_le _ _
    _ ≤ 3 + 4 := Nat.add_le_add h1 h2

/-! ### Section 7.4: Geometric and Spatial Families (Lattice Queries) -/

/-- Vertices of the `d`-dimensional discrete grid `[I_0] × ⋯ × [I_{d-1}]` (`main.tex:885`). -/
abbrev GridIdx {d : ℕ} (I : Fin d → ℕ) : Type :=
  ∀ k : Fin d, Fin (I k)

/-- Oriented grid edges: pairs `(u, v)` differing by `+1` in exactly one coordinate
(`main.tex:885`). -/
abbrev GridEdge {d : ℕ} (I : Fin d → ℕ) : Type :=
  {e : GridIdx I × GridIdx I //
    ∃ k : Fin d, (∀ j ≠ k, e.1 j = e.2 j) ∧ (e.1 k).val + 1 = (e.2 k).val}

/-- Literal evaluation `ℓ ∈ {x, 1 - x, 1}` (`main.tex:887`). -/
@[expose] def evalGridLit : Fin 3 → Bool → Bool
  | 0, b => b
  | 1, b => !b
  | 2, _ => true

/-- Lattice query family `f_{e, ℓ₁, ℓ₂}(x) = ℓ₁(x_u) · ℓ₂(x_v)` indexed by grid edges and literal
pairs (`main.tex:887`), transported to `Fin (Fintype.card (GridIdx I))`. -/
noncomputable def latticeQueries {d : ℕ} (I : Fin d → ℕ) :
    GridEdge I × Fin 3 × Fin 3 → BoolQuery (Fintype.card (GridIdx I)) :=
  fun ⟨e, ℓ₁, ℓ₂⟩ x ↦
    evalGridLit ℓ₁ (x (Fintype.equivFin (GridIdx I) e.1.1)) &&
    evalGridLit ℓ₂ (x (Fintype.equivFin (GridIdx I) e.1.2))

/-- **Proposition (`main.tex:890-892`)**: for any `(m + 1)`-dimensional lattice with positive side
lengths `I : Fin (m + 1) → ℕ` (in particular whenever `I_0 ≤ ⋯ ≤ I_m`), the treewidth of the
lattice query family is at most `2 · ∏_{k < m} I_k`. -/
theorem treewidth_lattice_queries_le {m : ℕ} (I : Fin (m + 1) → ℕ) (hI : ∀ k, 0 < I k) :
    familyTreewidth (latticeQueries I) ≤ 2 * ∏ k : Fin m, I k.castSucc := by
  classical
  let eG : GridIdx I ≃ Fin (Fintype.card (GridIdx I)) := Fintype.equivFin (GridIdx I)
  let Q := GridEdge I × Fin 3 × Fin 3
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let L : ℕ := I (Fin.last m)
  have hL : 0 < L := hI (Fin.last m)
  let N : ℕ := (L - 1) + Fintype.card Q
  let V := Fin (Fintype.card (GridIdx I)) ⊕ Q
  let spineBag : Fin L → Finset V := fun t ↦
    (Finset.univ.filter fun u : Fin (Fintype.card (GridIdx I)) ↦
      (eG.symm u (Fin.last m)).val = t.val ∨
      (0 < t.val ∧ (eG.symm u (Fin.last m)).val + 1 = t.val)).image Sum.inl
  let leafBag : Q → Finset V := fun q ↦
    {Sum.inl (eG q.1.1.1), Sum.inl (eG q.1.1.2), Sum.inr q}
  have hendpoints_in_spine : ∀ q : Q,
      Sum.inl (eG q.1.1.1) ∈ spineBag (q.1.1.2 (Fin.last m)) ∧
      Sum.inl (eG q.1.1.2) ∈ spineBag (q.1.1.2 (Fin.last m)) := by
    intro q
    constructor
    · refine Finset.mem_image.mpr ⟨eG q.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [Equiv.symm_apply_apply]
      obtain ⟨k, hkj, hinc⟩ := q.1.2
      by_cases hk : k = Fin.last m
      · subst hk; exact Or.inr ⟨by omega, hinc⟩
      · exact Or.inl (congrArg Fin.val (hkj (Fin.last m) (Ne.symm hk)))
    · refine Finset.mem_image.mpr ⟨eG q.1.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact Or.inl rfl
  let parentFn : Fin (N + 1) → Fin (N + 1) := fun t ↦
    if ht : t.val < L then ⟨t.val - 1, by omega⟩
    else ⟨((eQ.symm ⟨t.val - L, by omega⟩).1.1.2 (Fin.last m)).val, by
      have := ((eQ.symm ⟨t.val - L, by omega⟩).1.1.2 (Fin.last m)).isLt; omega⟩
  let bagFn : Fin (N + 1) → Finset V := fun t ↦
    if ht : t.val < L then spineBag ⟨t.val, ht⟩
    else leafBag (eQ.symm ⟨t.val - L, by omega⟩)
  have hbag_leaf : ∀ q : Q, bagFn ⟨L + (eQ q).val, by omega⟩ = leafBag q := by
    intro q
    dsimp only [bagFn]
    rw [dite_eq_right (by omega)]
    have hidx : (⟨L + (eQ q).val - L, by omega⟩ : Fin (Fintype.card Q)) = eQ q :=
      Fin.ext (by dsimp; omega)
    rw [hidx, Equiv.symm_apply_apply]
  let R : (incidenceGraph (latticeQueries I)).RootedTreeDecomposition N :=
    { parent := parentFn
      parent_zero := by
        dsimp only [parentFn]
        split_ifs with h0
        · rfl
        · exact absurd (by simpa using hL) h0
      parent_lt := fun t ht ↦ by
        have ht0 : 0 < t.val := Fin.pos_iff_ne_zero.mpr ht
        dsimp only [parentFn]
        split_ifs with htL
        · exact Fin.mk_lt_mk.mpr (by omega)
        · have hlt := ((eQ.symm ⟨t.val - L, by omega⟩).1.1.2 (Fin.last m)).isLt
          exact Fin.mk_lt_mk.mpr (by omega)
      bag := bagFn
      exists_mem_bag := fun v ↦ by
        rcases v with u | q
        · refine ⟨⟨(eG.symm u (Fin.last m)).val, by
              have := (eG.symm u (Fin.last m)).isLt; omega⟩, ?_⟩
          dsimp only [bagFn]
          rw [dite_eq_left (eG.symm u (Fin.last m)).isLt]
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
        · exact ⟨⟨L + (eQ q).val, by omega⟩, by rw [hbag_leaf]; simp [leafBag]⟩
      exists_adj_mem_bag := fun u v huv ↦ by
        have hpair : ∀ (x : Fin (Fintype.card (GridIdx I))) (q : Q),
            x ∈ scope (latticeQueries I q) →
            ∃ t : Fin (N + 1), Sum.inl x ∈ bagFn t ∧ Sum.inr q ∈ bagFn t := by
          intro x q hxq
          rcases q with ⟨e, ℓ₁, ℓ₂⟩
          have hx_end : x = eG e.1.1 ∨ x = eG e.1.2 := by
            rw [mem_scope] at hxq
            rcases hxq with ⟨y, hy⟩
            by_contra hnot
            push Not at hnot
            exact hy (by simp [latticeQueries, eG, Ne.symm hnot.1, Ne.symm hnot.2])
          refine ⟨⟨L + (eQ (e, ℓ₁, ℓ₂)).val, by omega⟩, ?_, ?_⟩
          · rw [hbag_leaf]; rcases hx_end with rfl | rfl <;> simp [leafBag]
          · rw [hbag_leaf]; simp [leafBag]
        rcases u with x | q <;> rcases v with y | q'
        · exact absurd huv (incidenceGraph_adj_inl_inl _ _ _)
        · exact hpair x q' ((incidenceGraph_adj_inl_inr _ _ _).mp huv)
        · obtain ⟨t, h1, h2⟩ := hpair y q ((incidenceGraph_adj_inr_inl _ _ _).mp huv)
          exact ⟨t, h2, h1⟩
        · exact absurd huv (incidenceGraph_adj_inr_inr _ _ _)
      top_unique := fun v t₁ t₂ ht₁ htop₁ ht₂ htop₂ ↦ by
        rcases v with x | q
        · have hchar : ∀ t : Fin (N + 1), Sum.inl x ∈ bagFn t →
              (t = 0 ∨ Sum.inl x ∉ bagFn (parentFn t)) →
              t.val = (eG.symm x (Fin.last m)).val := by
            intro t ht htop
            dsimp only [bagFn] at ht
            split_ifs at ht with htL
            · simp only [spineBag, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Sum.inl.injEq] at ht
              rcases ht with ⟨x', hx', rfl⟩
              rcases hx' with heq | ⟨htpos, hinc⟩
              · exact heq.symm
              · exfalso
                rcases htop with rfl | hnotp
                · exact Nat.lt_irrefl 0 htpos
                · apply hnotp
                  dsimp only [parentFn, bagFn]
                  rw [dite_eq_left htL, dite_eq_left (by dsimp; omega)]
                  exact Finset.mem_image.mpr ⟨x', Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, Or.inl (by dsimp; omega)⟩, rfl⟩
            · exfalso
              set q := eQ.symm ⟨t.val - L, by omega⟩
              simp only [leafBag, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
                reduceCtorEq, or_false] at ht
              rcases htop with rfl | hnotp
              · exact htL hL
              · apply hnotp
                dsimp only [parentFn, bagFn]
                rw [dite_eq_right htL, dite_eq_left (q.1.1.2 (Fin.last m)).isLt]
                rcases ht with rfl | rfl
                · exact (hendpoints_in_spine q).1
                · exact (hendpoints_in_spine q).2
          exact Fin.ext ((hchar t₁ ht₁ htop₁).trans (hchar t₂ ht₂ htop₂).symm)
        · have hchar : ∀ t : Fin (N + 1), Sum.inr q ∈ bagFn t → t.val = L + (eQ q).val := by
            intro t ht
            dsimp only [bagFn] at ht
            split_ifs at ht with htL
            · simp [spineBag] at ht
            · simp only [leafBag, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
                Sum.inr.injEq] at ht
              have h1 : (⟨t.val - L, by omega⟩ : Fin (Fintype.card Q)) = eQ q :=
                eQ.symm.injective (ht.symm.trans (eQ.symm_apply_apply q).symm)
              have := congrArg Fin.val h1
              dsimp at this; omega
          exact Fin.ext ((hchar t₁ ht₁).trans (hchar t₂ ht₂).symm) }
  refine SimpleGraph.treewidth_le_iff_exists_rooted.mpr ⟨N, R, ?_⟩
  rw [SimpleGraph.RootedTreeDecomposition.width_le_iff]
  intro t
  set P : ℕ := ∏ k : Fin m, I k.castSucc
  have hP_pos : 0 < P := Finset.prod_pos fun k _ ↦ hI k.castSucc
  have hslice_card : ∀ c : Fin L,
      (Finset.univ.filter fun u : Fin (Fintype.card (GridIdx I)) ↦
        eG.symm u (Fin.last m) = c).card = P := by
    intro c
    let eSlice : (∀ k : Fin m, Fin (I k.castSucc)) ≃
        {g : GridIdx I // g (Fin.last m) = c} :=
      { toFun := fun g ↦ ⟨Fin.snoc (α := fun k ↦ Fin (I k)) g c,
          Fin.snoc_last (α := fun k ↦ Fin (I k)) c g⟩
        invFun := fun g k ↦ g.1 k.castSucc
        left_inv := fun g ↦ funext fun k ↦ Fin.snoc_castSucc (α := fun k ↦ Fin (I k)) c g k
        right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| funext fun k ↦ by
          dsimp only
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · exact (Fin.snoc_last (α := fun k ↦ Fin (I k)) c _).trans hg.symm
          · exact Fin.snoc_castSucc (α := fun k ↦ Fin (I k)) c _ j }
    have hbij : (Finset.univ.filter fun u : Fin (Fintype.card (GridIdx I)) ↦
        eG.symm u (Fin.last m) = c).card =
        Fintype.card (∀ k : Fin m, Fin (I k.castSucc)) := by
      change _ = (Finset.univ : Finset (∀ k : Fin m, Fin (I k.castSucc))).card
      refine Finset.card_bij (fun u hu ↦ eSlice.symm ⟨eG.symm u, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ h
        have h1 := congrArg Subtype.val (eSlice.symm.injective h)
        exact eG.symm.injective h1
      · intro g _
        have hg_prop : eG.symm (eG (eSlice g).1) (Fin.last m) = c := by
          rw [Equiv.symm_apply_apply]; exact (eSlice g).2
        refine ⟨eG (eSlice g).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_prop⟩, ?_⟩
        have : (⟨eG.symm (eG (eSlice g).1), hg_prop⟩ : {g : GridIdx I // g (Fin.last m) = c}) =
            eSlice g := Subtype.ext (Equiv.symm_apply_apply eG _)
        rw [this, Equiv.symm_apply_apply]
    rw [hbij, Fintype.card_pi]
    simp [P]
  dsimp only [R, bagFn]
  split_ifs with htL
  · dsimp only [spineBag]
    refine Finset.card_image_le.trans ?_
    let S1 := Finset.univ.filter fun u : Fin (Fintype.card (GridIdx I)) ↦
      eG.symm u (Fin.last m) = ⟨t.val, htL⟩
    by_cases ht0 : 0 < t.val
    · let S2 := Finset.univ.filter fun u : Fin (Fintype.card (GridIdx I)) ↦
        eG.symm u (Fin.last m) = ⟨t.val - 1, by omega⟩
      have hsub : (Finset.univ.filter fun u : Fin (Fintype.card (GridIdx I)) ↦
          (eG.symm u (Fin.last m)).val = t.val ∨
          (0 < t.val ∧ (eG.symm u (Fin.last m)).val + 1 = t.val)) ⊆ S1 ∪ S2 := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2,
          Fin.ext_iff] at hu ⊢
        rcases hu with h1 | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr (by omega)
      calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
        _ ≤ S1.card + S2.card := Finset.card_union_le _ _
        _ = P + P := by rw [hslice_card, hslice_card]
        _ ≤ 2 * P + 1 := by omega
    · have hsub : (Finset.univ.filter fun u : Fin (Fintype.card (GridIdx I)) ↦
          (eG.symm u (Fin.last m)).val = t.val ∨
          (0 < t.val ∧ (eG.symm u (Fin.last m)).val + 1 = t.val)) ⊆ S1 := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, Fin.ext_iff] at hu ⊢
        rcases hu with h1 | ⟨hpos, _⟩
        · exact h1
        · exact absurd hpos ht0
      calc _ ≤ S1.card := Finset.card_le_card hsub
        _ = P := hslice_card _
        _ ≤ 2 * P + 1 := by omega
  · have h3 : (leafBag (eQ.symm ⟨t.val - L, by omega⟩)).card ≤ 3 := Finset.card_le_three
    omega

end Papers.arxiv_2606_11283

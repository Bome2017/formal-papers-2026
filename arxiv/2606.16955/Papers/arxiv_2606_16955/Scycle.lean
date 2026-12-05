module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.ExtensionsDisjoint
public import Papers.arxiv_2606_16955.ExtensionsPathTwo
public import Papers.arxiv_2606_16955.ExtensionsSimple
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# `S`-Cycles of Copies, Their `n`-Conformity, and Order Extensions

Formalization of Section 3.2 (`def:Scycle` and `lem:Scycle-conform`) of `arXiv:2606.16955`,
together with a reusable lexicographic order-extension helper (`ExtVert`, `extInl`, `extCopyMap`)
for constructing `S`-cycles and gluing copies along shared skeletons.
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Cyclic Indexing and `S`-Cycles (`def:Scycle`) -/

section SCycleDef

/-- Cyclic successor modulo `l` on `Fin l`. -/
@[expose] def cyclicSucc {l : ℕ} (i : Fin l) : Fin l :=
  ⟨(i.1 + 1) % l, Nat.mod_lt _ i.pos⟩

theorem cyclicSucc_def {l : ℕ} (i : Fin l) :
    cyclicSucc i = ⟨(i.1 + 1) % l, Nat.mod_lt _ i.pos⟩ := rfl

@[simp]
theorem cyclicSucc_val {l : ℕ} (i : Fin l) : (cyclicSucc i).1 = (i.1 + 1) % l := rfl

theorem cyclicSucc_iterate_val {l : ℕ} (k : ℕ) (i : Fin l) :
    (cyclicSucc^[k] i).1 = (i.1 + k) % l := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicSucc_val, ih, Nat.mod_add_mod, add_assoc]

theorem cyclicSucc_injective {l : ℕ} : Function.Injective (cyclicSucc (l := l)) := by
  intro i j h
  have hmod : (i.1 + 1) % l = (j.1 + 1) % l := congrArg Fin.val h
  have hi := i.isLt; have hj := j.isLt
  apply Fin.ext
  by_cases hi1 : i.1 + 1 < l <;> by_cases hj1 : j.1 + 1 < l
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
  · have : j.1 + 1 = l := by omega
    rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at hmod; omega
  · have : i.1 + 1 = l := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
  · omega

theorem cyclicSucc_iterate_ne {l k : ℕ} (hk1 : 1 ≤ k) (hkl : k < l) (i : Fin l) :
    cyclicSucc^[k] i ≠ i := by
  intro h
  have hmod : (i.1 + k) % l = i.1 := (cyclicSucc_iterate_val k i).symm.trans (congrArg Fin.val h)
  have hi := i.isLt
  by_cases hik : i.1 + k < l
  · rw [Nat.mod_eq_of_lt hik] at hmod; omega
  · have hlt : i.1 + k - l < l := by omega
    have heq : i.1 + k = l + (i.1 + k - l) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at hmod; omega

theorem cyclicSucc_ne {l : ℕ} (hl : 2 ≤ l) (i : Fin l) : cyclicSucc i ≠ i := by
  simpa [Function.iterate_succ_apply'] using cyclicSucc_iterate_ne (k := 1) le_rfl (by omega) i

theorem cyclicSucc_cyclicSucc_ne {l : ℕ} (hl : 3 ≤ l) (i : Fin l) :
    cyclicSucc (cyclicSucc i) ≠ i := by
  simpa [Function.iterate_succ_apply'] using
    cyclicSucc_iterate_ne (k := 2) (by omega) (by omega) i

theorem cyclicSucc_three_ne {l : ℕ} (hl : 4 ≤ l) (i : Fin l) :
    cyclicSucc (cyclicSucc (cyclicSucc i)) ≠ i := by
  simpa [Function.iterate_succ_apply'] using
    cyclicSucc_iterate_ne (k := 3) (by omega) (by omega) i

theorem cyclicSucc_four_ne {l : ℕ} (hl : 5 ≤ l) (i : Fin l) :
    cyclicSucc (cyclicSucc (cyclicSucc (cyclicSucc i))) ≠ i := by
  simpa [Function.iterate_succ_apply'] using
    cyclicSucc_iterate_ne (k := 4) (by omega) (by omega) i

private lemma cyclicSucc_eq_of_lt {l : ℕ} (k : ℕ) (hk1 : k + 1 < l) :
    cyclicSucc ⟨k, by omega⟩ = (⟨k + 1, hk1⟩ : Fin l) := by
  apply Fin.ext; change (k + 1) % l = k + 1; exact Nat.mod_eq_of_lt hk1

private lemma cyclicSucc_last_eq_zero {l : ℕ} (hl : 1 ≤ l) :
    cyclicSucc ⟨l - 1, by omega⟩ = (⟨0, by omega⟩ : Fin l) := by
  apply Fin.ext; change (l - 1 + 1) % l = 0
  rw [show l - 1 + 1 = l by omega, Nat.mod_self]

private lemma sym2_eq_of_mem_of_ne {V : Type*} {u v : V} {p : Sym2 V}
    (hne : u ≠ v) (hu : u ∈ p) (hv : v ∈ p) : p = s(u, v) := by
  induction p using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with hvb | hvb
    · exact (hne hvb.symm).elim
    · rw [hvb]
    · rw [hvb, Sym2.eq_swap]
    · exact (hne hvb.symm).elim

/-- Skeleton graph `S` of an `S`-cycle (`def:Scycle`): a subgraph with `l ≥ 3` edges
`e : Fin l → Sym2 V`, no isolated vertices, every vertex in at most two edges, and only
consecutive edges modulo `l` sharing a vertex (so `S` is either an `l`-cycle or a family of
pairwise vertex-disjoint paths). -/
structure IsSCycleSkeleton {V : Type*} (S : Subgraph (⊤ : SimpleGraph V))
    {l : ℕ} (e : Fin l → Sym2 V) : Prop where
  /-- `S` has at least `3` edges. -/
  three_le : 3 ≤ l
  /-- Every `e i` is an edge of `S`. -/
  mem_edgeSet : ∀ i : Fin l, e i ∈ S.spanningCoe.edgeSet
  /-- The edge enumeration `e` is injective. -/
  edge_inj : Function.Injective e
  /-- Every edge of `S` appears in the enumeration `e`. -/
  edge_surj : ∀ ⦃u v : V⦄, S.Adj u v → ∃ i : Fin l, s(u, v) = e i
  /-- `S` has no isolated vertices. -/
  no_isolated : S.verts ⊆ ⋃ i : Fin l, {v : V | v ∈ e i}
  /-- Only consecutive edges modulo `l` share a vertex. -/
  consecutive : ∀ i j : Fin l, i ≠ j → (∃ v : V, v ∈ e i ∧ v ∈ e j) →
    j = cyclicSucc i ∨ i = cyclicSucc j
  /-- Every vertex belongs to at most two edges of `S`. -/
  at_most_two_edges : ∀ (v : V) (i j k : Fin l),
    i ≠ j → j ≠ k → i ≠ k → v ∈ e i → v ∈ e j → v ∈ e k → False

namespace IsSCycleSkeleton

theorem verts_eq {V : Type*} {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ}
    {e : Fin l → Sym2 V} (h : IsSCycleSkeleton S e) :
    S.verts = ⋃ i : Fin l, {v : V | v ∈ e i} := by
  refine Set.Subset.antisymm h.no_isolated fun v hv => ?_
  obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hv
  have hed := h.mem_edgeSet i
  generalize he : e i = p at hed hvi
  induction p using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hed
    rcases Sym2.mem_iff.mp hvi with rfl | rfl
    · exact hed.fst_mem
    · exact hed.snd_mem

theorem edgeSet_eq {V : Type*} {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ}
    {e : Fin l → Sym2 V} (h : IsSCycleSkeleton S e) :
    S.spanningCoe.edgeSet = Set.range e := by
  ext p
  induction p using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj]
    refine ⟨fun hadj => let ⟨i, hi⟩ := h.edge_surj hadj; ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ?_⟩
    have hed := h.mem_edgeSet i
    rwa [hi, SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hed

theorem edgeSet_ncard {V : Type*} {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ}
    {e : Fin l → Sym2 V} (h : IsSCycleSkeleton S e) :
    S.spanningCoe.edgeSet.ncard = l := by
  rw [h.edgeSet_eq, Set.ncard_range_of_injective h.edge_inj, Nat.card_fin]

theorem mem_inter_subsingleton {V : Type*} {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ}
    {e : Fin l → Sym2 V} (h : IsSCycleSkeleton S e) {i j : Fin l} (hij : i ≠ j) :
    {v : V | v ∈ e i ∧ v ∈ e j}.Subsingleton := by
  intro u hu v hv
  by_contra huv
  have hei : e i = s(u, v) := sym2_eq_of_mem_of_ne huv hu.1 hv.1
  have hej : e j = s(u, v) := sym2_eq_of_mem_of_ne huv hu.2 hv.2
  exact hij (h.edge_inj (hei.trans hej.symm))

theorem at_most_two_edges_of_four_le {V : Type*} {l : ℕ} (hl : 4 ≤ l)
    {e : Fin l → Sym2 V}
    (hconsec : ∀ i j : Fin l, i ≠ j → (∃ v : V, v ∈ e i ∧ v ∈ e j) →
      j = cyclicSucc i ∨ i = cyclicSucc j)
    {v : V} {i j k : Fin l} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : v ∈ e i) (hj : v ∈ e j) (hk : v ∈ e k) : False := by
  have c1 := hconsec i j hij ⟨v, hi, hj⟩
  have c2 := hconsec j k hjk ⟨v, hj, hk⟩
  have c3 := hconsec i k hik ⟨v, hi, hk⟩
  rcases c1 with rfl | rfl
  · rcases c2 with rfl | hji
    · rcases c3 with hki | hki
      · exact cyclicSucc_ne (by omega) (cyclicSucc i) hki
      · exact cyclicSucc_three_ne hl i hki.symm
    · exact hik (cyclicSucc_injective hji)
  · rcases c2 with hjk' | rfl
    · exact hik hjk'.symm
    · rcases c3 with hki | hki
      · exact cyclicSucc_three_ne hl k hki.symm
      · exact cyclicSucc_ne (by omega) (cyclicSucc k) hki

end IsSCycleSkeleton

/-- Witnessed `S`-cycle (`def:Scycle`): an `F`-system `(Z, Set.range φ)` with
`Z = ⨆ i, copySubgraph F (φ i)` satisfying conditions (i) and (ii) of `def:Scycle` with respect
to skeleton `(S, e)`. -/
structure IsSCycleWith {W V : Type*} [LinearOrder W] [LinearOrder V]
    (Z : Subgraph (⊤ : SimpleGraph V)) (F : SimpleGraph W)
    (S : Subgraph (⊤ : SimpleGraph V)) {l : ℕ} (e : Fin l → Sym2 V)
    (φ : Fin l → (W ↪o V)) : Prop where
  /-- `(S, e)` is a valid `S`-cycle skeleton. -/
  skeleton : IsSCycleSkeleton S e
  /-- Every `φ i` is an ordered induced copy of `F` in `Z`. -/
  ind_copy : ∀ i : Fin l, IsIndCopyIn Z F (φ i)
  /-- `Z` is the union of the copies `copySubgraph F (φ i)`. -/
  sup_eq : Z = ⨆ i : Fin l, copySubgraph F (φ i)
  /-- Condition (i), edges: `E(F_i) ∩ E(S) = {e_i, e_{i+1}}`. -/
  edge_inter : ∀ i j : Fin l,
    e j ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet ↔ j = i ∨ j = cyclicSucc i
  /-- Condition (i), vertices: `V(F_i) ∩ V(S) = e_i ∪ e_{i+1}`. -/
  vert_inter_skeleton : ∀ i : Fin l,
    Set.range (φ i) ∩ S.verts = {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)}
  /-- Condition (ii): `V(F_i) ∩ V(F_j) = (e_i ∪ e_{i+1}) ∩ (e_j ∪ e_{j+1})` for `i ≠ j`. -/
  inter_copies : ∀ i j : Fin l, i ≠ j →
    Set.range (φ i) ∩ Set.range (φ j) =
      {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)} ∩
      {v : V | v ∈ e j ∨ v ∈ e (cyclicSucc j)}

/-- An ordered `F`-system `(Z, ℬ)` is an `S`-cycle (`def:Scycle`) if there exist enumerations
`e : Fin l → Sym2 V` of `E(S)` and `φ : Fin l → (W ↪o V)` of `ℬ` satisfying `IsSCycleWith`. -/
@[expose] def IsSCycle {W V : Type*} [LinearOrder W] [LinearOrder V]
    (Z : Subgraph (⊤ : SimpleGraph V)) (F : SimpleGraph W)
    (ℬ : Set (W ↪o V)) (S : Subgraph (⊤ : SimpleGraph V)) (l : ℕ) : Prop :=
  ∃ (e : Fin l → Sym2 V) (φ : Fin l → (W ↪o V)),
    ℬ = Set.range φ ∧ IsSCycleWith Z F S e φ

theorem isSCycle_def {W V : Type*} [LinearOrder W] [LinearOrder V]
    (Z : Subgraph (⊤ : SimpleGraph V)) (F : SimpleGraph W)
    (ℬ : Set (W ↪o V)) (S : Subgraph (⊤ : SimpleGraph V)) (l : ℕ) :
    IsSCycle Z F ℬ S l =
      (∃ (e : Fin l → Sym2 V) (φ : Fin l → (W ↪o V)),
        ℬ = Set.range φ ∧ IsSCycleWith Z F S e φ) := rfl

@[simp]
theorem isSCycle_iff {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {ℬ : Set (W ↪o V)} {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} :
    IsSCycle Z F ℬ S l ↔
      ∃ (e : Fin l → Sym2 V) (φ : Fin l → (W ↪o V)),
        ℬ = Set.range φ ∧ IsSCycleWith Z F S e φ := Iff.rfl

namespace IsSCycleWith

theorem φ_injective {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (h : IsSCycleWith Z F S e φ) : Function.Injective φ := by
  intro i j hij
  by_contra hne
  have h1 : e i ∈ (copySubgraph F (φ j)).spanningCoe.edgeSet :=
    hij ▸ (h.edge_inter i i).mpr (Or.inl rfl)
  have h2 : e (cyclicSucc i) ∈ (copySubgraph F (φ j)).spanningCoe.edgeSet :=
    hij ▸ (h.edge_inter i (cyclicSucc i)).mpr (Or.inr rfl)
  rw [h.edge_inter] at h1 h2
  rcases h1 with rfl | rfl
  · exact hne rfl
  · exact h2.elim (cyclicSucc_cyclicSucc_ne h.skeleton.three_le j)
      (fun h2' => hne (cyclicSucc_injective h2'))

private theorem inter_nonempty_indices_aux {W V : Type*} [LinearOrder W] [LinearOrder V]
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hs : IsSCycleSkeleton S e)
    (hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)} ∩
        {v : V | v ∈ e j ∨ v ∈ e (cyclicSucc j)})
    {i j : Fin l} (hne : (Set.range (φ i) ∩ Set.range (φ j)).Nonempty) :
    j = i ∨ j = cyclicSucc i ∨ i = cyclicSucc j ∨
      j = cyclicSucc (cyclicSucc i) ∨ i = cyclicSucc (cyclicSucc j) := by
  by_cases hij : i = j
  · exact Or.inl hij.symm
  · obtain ⟨v, hv⟩ := hne
    rw [hinter i j hij] at hv
    rcases hv with ⟨hvi | hvi, hvj | hvj⟩
    · rcases hs.consecutive i j hij ⟨v, hvi, hvj⟩ with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
    · by_cases hij' : i = cyclicSucc j
      · exact Or.inr (Or.inr (Or.inl hij'))
      · rcases hs.consecutive i (cyclicSucc j) hij' ⟨v, hvi, hvj⟩ with h1 | h2
        · exact (hij (cyclicSucc_injective h1.symm)).elim
        · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
    · by_cases hij' : cyclicSucc i = j
      · exact Or.inr (Or.inl hij'.symm)
      · rcases hs.consecutive (cyclicSucc i) j hij' ⟨v, hvi, hvj⟩ with h1 | h2
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
        · exact (hij (cyclicSucc_injective h2)).elim
    · have hij' : cyclicSucc i ≠ cyclicSucc j := fun h' => hij (cyclicSucc_injective h')
      rcases hs.consecutive (cyclicSucc i) (cyclicSucc j) hij' ⟨v, hvi, hvj⟩ with h1 | h2
      · exact Or.inr (Or.inl (cyclicSucc_injective h1))
      · exact Or.inr (Or.inr (Or.inl (cyclicSucc_injective h2)))

private theorem inter_eq_edge_of_succ_aux {W V : Type*} [LinearOrder W] [LinearOrder V]
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hs : IsSCycleSkeleton S e) (hl5 : 5 ≤ l)
    (hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)} ∩
        {v : V | v ∈ e j ∨ v ∈ e (cyclicSucc j)})
    (i : Fin l) :
    Set.range (φ i) ∩ Set.range (φ (cyclicSucc i)) = {v : V | v ∈ e (cyclicSucc i)} := by
  have hne : i ≠ cyclicSucc i := (cyclicSucc_ne (by omega) i).symm
  rw [hinter i (cyclicSucc i) hne]
  ext v
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact h2
    · have hne' : i ≠ cyclicSucc (cyclicSucc i) :=
        (cyclicSucc_cyclicSucc_ne (by omega) i).symm
      rcases hs.consecutive i (cyclicSucc (cyclicSucc i)) hne' ⟨v, h1, h2⟩ with hc | hc
      · exact (cyclicSucc_ne (by omega) (cyclicSucc i) hc).elim
      · exact (cyclicSucc_three_ne (by omega) i hc.symm).elim
    · exact h1
    · exact h1
  · intro hv
    exact ⟨Or.inr hv, Or.inl hv⟩

private theorem inter_cyclicSucc2_subsingleton {W V : Type*} [LinearOrder W] [LinearOrder V]
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hs : IsSCycleSkeleton S e) (hl5 : 5 ≤ l)
    (hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)} ∩
        {v : V | v ∈ e j ∨ v ∈ e (cyclicSucc j)})
    (i : Fin l) :
    (Set.range (φ i) ∩ Set.range (φ (cyclicSucc (cyclicSucc i)))).Subsingleton := by
  have hij : i ≠ cyclicSucc (cyclicSucc i) := (cyclicSucc_cyclicSucc_ne (by omega) i).symm
  have h1 : cyclicSucc (cyclicSucc i) ≠ cyclicSucc i := cyclicSucc_ne (by omega) (cyclicSucc i)
  have hsub : Set.range (φ i) ∩ Set.range (φ (cyclicSucc (cyclicSucc i))) ⊆
      {v : V | v ∈ e (cyclicSucc i) ∧ v ∈ e (cyclicSucc (cyclicSucc i))} := by
    intro v hv
    rw [hinter i _ hij] at hv
    rcases hv with ⟨hi | hi, hj | hj⟩
    · rcases hs.consecutive i _ hij ⟨v, hi, hj⟩ with hc | hc
      · exact (h1 hc).elim
      · exact (cyclicSucc_three_ne (by omega) i hc.symm).elim
    · rcases hs.consecutive i _ (cyclicSucc_three_ne (by omega) i).symm ⟨v, hi, hj⟩ with hc | hc
      · exact (cyclicSucc_cyclicSucc_ne (by omega) (cyclicSucc i) hc).elim
      · exact (cyclicSucc_four_ne (by omega) i hc.symm).elim
    · exact ⟨hi, hj⟩
    · have hne3 : cyclicSucc i ≠ cyclicSucc (cyclicSucc (cyclicSucc i)) := fun hc =>
        cyclicSucc_cyclicSucc_ne (by omega) (cyclicSucc i) hc.symm
      rcases hs.consecutive _ _ hne3 ⟨v, hi, hj⟩ with hc | hc
      · exact (cyclicSucc_ne (by omega) (cyclicSucc (cyclicSucc i)) hc).elim
      · exact (cyclicSucc_three_ne (by omega) (cyclicSucc i) hc.symm).elim
  exact (hs.mem_inter_subsingleton h1.symm).anti hsub

private theorem inter_subsingleton_of_non_consec_aux {W V : Type*} [LinearOrder W] [LinearOrder V]
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hs : IsSCycleSkeleton S e) (hl5 : 5 ≤ l)
    (hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)} ∩
        {v : V | v ∈ e j ∨ v ∈ e (cyclicSucc j)})
    {i j : Fin l} (hij : i ≠ j) (h1 : j ≠ cyclicSucc i) (h2 : i ≠ cyclicSucc j) :
    (Set.range (φ i) ∩ Set.range (φ j)).Subsingleton := by
  by_cases hne : (Set.range (φ i) ∩ Set.range (φ j)).Nonempty
  · rcases inter_nonempty_indices_aux hs hinter hne with rfl | h' | h' | rfl | rfl
    · exact (hij rfl).elim
    · exact (h1 h').elim
    · exact (h2 h').elim
    · exact inter_cyclicSucc2_subsingleton hs hl5 hinter i
    · rw [Set.inter_comm]
      exact inter_cyclicSucc2_subsingleton hs hl5 hinter j
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.subsingleton_empty

theorem inter_nonempty_indices {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (h : IsSCycleWith Z F S e φ) {i j : Fin l}
    (hne : (Set.range (φ i) ∩ Set.range (φ j)).Nonempty) :
    j = i ∨ j = cyclicSucc i ∨ i = cyclicSucc j ∨
      j = cyclicSucc (cyclicSucc i) ∨ i = cyclicSucc (cyclicSucc j) :=
  inter_nonempty_indices_aux h.skeleton h.inter_copies hne

theorem inter_eq_edge_of_succ {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (h : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l) (i : Fin l) :
    Set.range (φ i) ∩ Set.range (φ (cyclicSucc i)) = {v : V | v ∈ e (cyclicSucc i)} :=
  inter_eq_edge_of_succ_aux h.skeleton hl5 h.inter_copies i

theorem inter_subsingleton_of_non_consec {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (h : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {i j : Fin l} (hij : i ≠ j) (h1 : j ≠ cyclicSucc i) (h2 : i ≠ cyclicSucc j) :
    (Set.range (φ i) ∩ Set.range (φ j)).Subsingleton :=
  inter_subsingleton_of_non_consec_aux h.skeleton hl5 h.inter_copies hij h1 h2

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  classical
  by_cases he : s = ∅
  · simp [he]
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr he
    simp [Set.Subset.antisymm (fun y hy => hs hy hx) (Set.singleton_subset_iff.mpr hx)]

theorem ncard_inter_ge_two {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (h : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {i j : Fin l} (hij : i ≠ j) (hcard : 2 ≤ (Set.range (φ i) ∩ Set.range (φ j)).ncard) :
    (j = cyclicSucc i ∧ Set.range (φ i) ∩ Set.range (φ j) = {v : V | v ∈ e (cyclicSucc i)}) ∨
    (i = cyclicSucc j ∧ Set.range (φ i) ∩ Set.range (φ j) = {v : V | v ∈ e i}) := by
  by_cases h1 : j = cyclicSucc i
  · subst h1; exact Or.inl ⟨rfl, h.inter_eq_edge_of_succ hl5 i⟩
  · by_cases h2 : i = cyclicSucc j
    · subst h2; refine Or.inr ⟨rfl, ?_⟩; rw [Set.inter_comm]; exact h.inter_eq_edge_of_succ hl5 j
    · have hle := ncard_le_one_of_subsingleton (h.inter_subsingleton_of_non_consec hl5 hij h1 h2)
      omega

private theorem hasCleanIntersection_succ {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (h : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l) (i : Fin l) :
    HasCleanIntersection Z.spanningCoe (Set.range (φ i)) (Set.range (φ (cyclicSucc i))) := by
  have hZ : e (cyclicSucc i) ∈ Z.spanningCoe.edgeSet :=
    SimpleGraph.edgeSet_mono
      (Subgraph.spanningCoe_le_of_le (h.ind_copy i).copySubgraph_le)
      ((h.edge_inter i (cyclicSucc i)).mpr (Or.inr rfl))
  generalize hp : e (cyclicSucc i) = p at hZ
  induction p using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hZ
    refine Or.inr ⟨u, v, hZ, ?_⟩
    rw [h.inter_eq_edge_of_succ hl5 i, hp]
    ext z
    simp [Sym2.mem_iff]

theorem hasCleanIntersection {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (h : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {i j : Fin l} (hij : i ≠ j) :
    HasCleanIntersection Z.spanningCoe (Set.range (φ i)) (Set.range (φ j)) := by
  by_cases h1 : j = cyclicSucc i
  · subst h1; exact hasCleanIntersection_succ h hl5 i
  · by_cases h2 : i = cyclicSucc j
    · subst h2; exact (hasCleanIntersection_succ h hl5 j).symm
    · exact Or.inl (h.inter_subsingleton_of_non_consec hl5 hij h1 h2)

/-- For `l ≥ 5`, `IsSCycleWith` follows automatically once `Z = ⨆ i, copySubgraph F (φ i)` and
the skeleton and intersection conditions hold (`ind_copy` is deduced from clean intersections). -/
theorem of_five_le {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hl5 : 5 ≤ l)
    (hs : IsSCycleSkeleton S e)
    (hsup : Z = ⨆ i : Fin l, copySubgraph F (φ i))
    (hedge : ∀ i j : Fin l,
      e j ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet ↔ j = i ∨ j = cyclicSucc i)
    (hvs : ∀ i : Fin l, Set.range (φ i) ∩ S.verts = {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)})
    (hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)} ∩
        {v : V | v ∈ e j ∨ v ∈ e (cyclicSucc j)}) :
    IsSCycleWith Z F S e φ := by
  refine ⟨hs, fun i => ?_, hsup, hedge, hvs, hinter⟩
  refine ⟨fun w => ?_, fun u v => ?_⟩
  · rw [hsup, Subgraph.verts_iSup, Set.mem_iUnion]
    exact ⟨i, Set.mem_range_self w⟩
  · refine ⟨fun hadj => ?_, fun hadj => ?_⟩
    · rw [hsup, Subgraph.iSup_adj] at hadj
      obtain ⟨j, hj⟩ := hadj
      by_cases hij : i = j
      · subst hij
        exact (copySubgraph_adj_apply F (φ i) u v).mp hj
      · have hu_in : φ i u ∈ Set.range (φ i) ∩ Set.range (φ j) :=
          ⟨Set.mem_range_self u, hj.fst_mem⟩
        have hv_in : φ i v ∈ Set.range (φ i) ∩ Set.range (φ j) :=
          ⟨Set.mem_range_self v, hj.snd_mem⟩
        have hne : φ i u ≠ φ i v := (copySubgraph F (φ j)).adj_sub hj
        have adj_of_edge : ∀ k : Fin l, (k = i ∨ k = cyclicSucc i) →
            Set.range (φ i) ∩ Set.range (φ j) = {v : V | v ∈ e k} → F.Adj u v := by
          intro k hk heq
          have hmem_u : φ i u ∈ e k := (Set.ext_iff.mp heq (φ i u)).mp hu_in
          have hmem_v : φ i v ∈ e k := (Set.ext_iff.mp heq (φ i v)).mp hv_in
          have hes : e k = s(φ i u, φ i v) := sym2_eq_of_mem_of_ne hne hmem_u hmem_v
          have heFi := (hedge i k).mpr hk
          rw [hes, SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj,
            copySubgraph_adj_apply] at heFi
          exact heFi
        by_cases h1 : j = cyclicSucc i
        · subst h1
          exact adj_of_edge (cyclicSucc i) (Or.inr rfl)
            (inter_eq_edge_of_succ_aux hs hl5 hinter i)
        · by_cases h2 : i = cyclicSucc j
          · subst h2
            have heq := inter_eq_edge_of_succ_aux hs hl5 hinter j
            rw [Set.inter_comm] at heq
            exact adj_of_edge (cyclicSucc j) (Or.inl rfl) heq
          · have hsub := inter_subsingleton_of_non_consec_aux hs hl5 hinter hij h1 h2
            exact (hne (hsub hu_in hv_in)).elim
    · rw [hsup, Subgraph.iSup_adj]
      exact ⟨i, (copySubgraph_adj_apply F (φ i) u v).mpr hadj⟩

end IsSCycleWith

end SCycleDef

/-! ### 2. `n`-Conformity of `S`-Cycles (`lem:Scycle-conform`) -/

section SCycleConform

private lemma fin_ne {l a b : ℕ} {ha : a < l} {hb : b < l} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin l) ≠ ⟨b, hb⟩ := fun he => h (congrArg Fin.val he)

private lemma fin_le_succ_iff {l k : ℕ} (hk1 : k + 1 < l) (j : Fin l) :
    j.1 ≤ k + 1 ↔ j.1 ≤ k ∨ j = ⟨k + 1, hk1⟩ :=
  ⟨fun h => (Nat.lt_or_eq_of_le h).imp Nat.lt_succ_iff.mp Fin.ext,
    fun h => h.elim Nat.le_succ_of_le (fun he => by subst he; rfl)⟩

private def prefixGraph {W V : Type*} [Preorder W] [Preorder V]
    (F : SimpleGraph W) {l : ℕ} (φ : Fin l → (W ↪o V)) (k : ℕ) :
    Subgraph (⊤ : SimpleGraph V) :=
  ⨆ (j : Fin l) (_ : j.1 ≤ k), copySubgraph F (φ j)

private def prefixCopies {W V : Type*} [Preorder W] [Preorder V]
    {l : ℕ} (φ : Fin l → (W ↪o V)) (k : ℕ) :
    Set (W ↪o V) :=
  {ψ | ∃ j : Fin l, j.1 ≤ k ∧ φ j = ψ}

private lemma mem_prefixGraph_verts_iff {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} {φ : Fin l → (W ↪o V)} {k : ℕ} {v : V} :
    v ∈ (prefixGraph F φ k).verts ↔ ∃ j : Fin l, j.1 ≤ k ∧ v ∈ Set.range (φ j) := by
  simp only [prefixGraph, Subgraph.verts_iSup, Set.mem_iUnion, copySubgraph_verts, exists_prop]

private lemma prefixGraph_adj_iff {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} {φ : Fin l → (W ↪o V)} {k : ℕ} {u v : V} :
    (prefixGraph F φ k).Adj u v ↔
      ∃ j : Fin l, j.1 ≤ k ∧ (copySubgraph F (φ j)).Adj u v := by
  simp only [prefixGraph, Subgraph.iSup_adj, exists_prop]

private lemma finite_prefixGraph_verts {W V : Type*} [Preorder W] [Preorder V]
    [Finite W] (F : SimpleGraph W) {l : ℕ} (φ : Fin l → (W ↪o V)) (k : ℕ) :
    Finite (prefixGraph F φ k).verts := by
  have hsub : (prefixGraph F φ k).verts ⊆ ⋃ j : Fin l, Set.range (φ j) := fun v hv =>
    let ⟨j, _, hjv⟩ := mem_prefixGraph_verts_iff.mp hv; Set.mem_iUnion.mpr ⟨j, hjv⟩
  exact ((Set.finite_iUnion fun j => Set.finite_range (φ j)).subset hsub).to_subtype

private lemma prefixGraph_le {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hS : IsSCycleWith Z F S e φ) (k : ℕ) :
    prefixGraph F φ k ≤ Z :=
  iSup₂_le fun j _ => (hS.ind_copy j).copySubgraph_le

private lemma prefixGraph_zero {W V : Type*} [Preorder W] [Preorder V]
    (F : SimpleGraph W) {l : ℕ} (h0 : 0 < l) (φ : Fin l → (W ↪o V)) :
    prefixGraph F φ 0 = copySubgraph F (φ ⟨0, h0⟩) := by
  ext u v
  · rw [mem_prefixGraph_verts_iff, copySubgraph_verts]
    exact ⟨fun ⟨j, hj, h⟩ => (Fin.ext (Nat.le_zero.mp hj) : j = ⟨0, h0⟩) ▸ h,
      fun h => ⟨⟨0, h0⟩, le_rfl, h⟩⟩
  · rw [prefixGraph_adj_iff]
    exact ⟨fun ⟨j, hj, h⟩ => (Fin.ext (Nat.le_zero.mp hj) : j = ⟨0, h0⟩) ▸ h,
      fun h => ⟨⟨0, h0⟩, le_rfl, h⟩⟩

private lemma prefixGraph_succ {W V : Type*} [Preorder W] [Preorder V]
    (F : SimpleGraph W) {l : ℕ} (φ : Fin l → (W ↪o V)) {k : ℕ} (hk1 : k + 1 < l) :
    prefixGraph F φ (k + 1) = prefixGraph F φ k ⊔ copySubgraph F (φ ⟨k + 1, hk1⟩) := by
  ext u v
  · simp only [mem_prefixGraph_verts_iff, Subgraph.verts_sup, Set.mem_union,
      copySubgraph_verts, fin_le_succ_iff hk1]
    exact ⟨fun ⟨j, hj, h⟩ => hj.elim (fun h1 => Or.inl ⟨j, h1, h⟩) (fun h2 => Or.inr (h2 ▸ h)),
      by rintro (⟨j, hj, h⟩ | h); exacts [⟨j, Or.inl hj, h⟩, ⟨⟨k + 1, hk1⟩, Or.inr rfl, h⟩]⟩
  · simp only [prefixGraph_adj_iff, Subgraph.sup_adj, fin_le_succ_iff hk1]
    exact ⟨fun ⟨j, hj, h⟩ => hj.elim (fun h1 => Or.inl ⟨j, h1, h⟩) (fun h2 => Or.inr (h2 ▸ h)),
      by rintro (⟨j, hj, h⟩ | h); exacts [⟨j, Or.inl hj, h⟩, ⟨⟨k + 1, hk1⟩, Or.inr rfl, h⟩]⟩

private lemma prefixGraph_last {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hS : IsSCycleWith Z F S e φ) :
    prefixGraph F φ (l - 1) = Z := by
  have hl := hS.skeleton.three_le
  rw [hS.sup_eq]
  ext u v
  · simp only [mem_prefixGraph_verts_iff, Subgraph.verts_iSup, Set.mem_iUnion, copySubgraph_verts]
    exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, Nat.le_sub_one_of_lt j.isLt, h⟩⟩
  · simp only [prefixGraph_adj_iff, Subgraph.iSup_adj]
    exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, Nat.le_sub_one_of_lt j.isLt, h⟩⟩

private lemma prefixCopies_zero {W V : Type*} [Preorder W] [Preorder V]
    {l : ℕ} (h0 : 0 < l) (φ : Fin l → (W ↪o V)) :
    prefixCopies φ 0 = {φ ⟨0, h0⟩} := by
  ext ψ
  simp only [prefixCopies, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨j, hj, h⟩ => ?_, fun h => ⟨⟨0, h0⟩, le_rfl, h.symm⟩⟩
  have hj0 : j = ⟨0, h0⟩ := Fin.ext (Nat.le_zero.mp hj)
  exact (hj0 ▸ h).symm

private lemma prefixCopies_succ {W V : Type*} [Preorder W] [Preorder V]
    {l : ℕ} (φ : Fin l → (W ↪o V)) {k : ℕ} (hk1 : k + 1 < l) :
    prefixCopies φ (k + 1) = insert (φ ⟨k + 1, hk1⟩) (prefixCopies φ k) := by
  ext ψ
  simp only [prefixCopies, Set.mem_insert_iff, fin_le_succ_iff hk1]
  exact ⟨fun ⟨j, hj, h⟩ => hj.elim (fun h1 => Or.inr ⟨j, h1, h⟩) (fun h2 => Or.inl (h2 ▸ h).symm),
    by rintro (rfl | ⟨j, hj, h⟩); exacts [⟨⟨k + 1, hk1⟩, Or.inr rfl, rfl⟩, ⟨j, Or.inl hj, h⟩]⟩

private lemma prefixCopies_last {W V : Type*} [Preorder W] [Preorder V]
    {l : ℕ} (_hl : 1 ≤ l) (φ : Fin l → (W ↪o V)) :
    prefixCopies φ (l - 1) = Set.range φ := by
  ext ψ
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, Nat.le_sub_one_of_lt j.isLt, h⟩⟩

private lemma prefix_isIndCopyIn {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hS : IsSCycleWith Z F S e φ) (k : ℕ) :
    ∀ ψ ∈ prefixCopies φ k, IsIndCopyIn (prefixGraph F φ k) F ψ := by
  rintro ψ ⟨j, hj, rfl⟩
  refine ⟨fun w => mem_prefixGraph_verts_iff.mpr ⟨j, hj, Set.mem_range_self w⟩, fun u v => ?_⟩
  exact ⟨fun hadj => ((hS.ind_copy j).map_adj_iff u v).mp ((prefixGraph_le hS k).2 hadj),
    fun hadj => prefixGraph_adj_iff.mpr ⟨j, hj, (copySubgraph_adj_apply F (φ j) u v).mpr hadj⟩⟩

private lemma prefix_cover {W V : Type*} [Preorder W] [Preorder V]
    (F : SimpleGraph W) {l : ℕ} (φ : Fin l → (W ↪o V)) (k : ℕ) :
    ∀ w ∈ (prefixGraph F φ k).verts, ∃ ψ ∈ prefixCopies φ k, w ∈ Set.range ψ := fun _ hw =>
  let ⟨j, hj, hwj⟩ := mem_prefixGraph_verts_iff.mp hw; ⟨φ j, ⟨j, hj, rfl⟩, hwj⟩

section
variable {W V : Type*} [LinearOrder W] [LinearOrder V]
  {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
  {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
  {φ : Fin l → (W ↪o V)}

private lemma inter_last_zero_eq (hS : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l) :
    Set.range (φ ⟨l - 2, by omega⟩) ∩ Set.range (φ ⟨0, by omega⟩) =
      {v : V | v ∈ e ⟨l - 1, by omega⟩ ∧ v ∈ e ⟨0, by omega⟩} := by
  have hne : (⟨l - 2, by omega⟩ : Fin l) ≠ ⟨0, by omega⟩ := fin_ne (by omega)
  have hs1 : cyclicSucc ⟨l - 2, by omega⟩ = (⟨l - 1, by omega⟩ : Fin l) :=
    (cyclicSucc_eq_of_lt (l - 2) (by omega)).trans (Fin.ext (by dsimp; omega))
  have hs2 : cyclicSucc ⟨0, by omega⟩ = (⟨1, by omega⟩ : Fin l) :=
    cyclicSucc_eq_of_lt 0 (by omega)
  have hs3 : cyclicSucc ⟨1, by omega⟩ = (⟨2, by omega⟩ : Fin l) :=
    cyclicSucc_eq_of_lt 1 (by omega)
  have hs0 : cyclicSucc ⟨l - 1, by omega⟩ = (⟨0, by omega⟩ : Fin l) :=
    cyclicSucc_last_eq_zero (by omega)
  rw [hS.inter_copies ⟨l - 2, by omega⟩ ⟨0, by omega⟩ hne, hs1, hs2]
  ext v
  refine ⟨fun ⟨hv1, hv2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨Or.inr h1, Or.inl h2⟩⟩
  have chk : ∀ {a b : Fin l}, a ≠ b → cyclicSucc a ≠ b → cyclicSucc b ≠ a →
      v ∈ e a → v ∈ e b → False := fun hab h1 h2 ha hb =>
    (hS.skeleton.consecutive _ _ hab ⟨v, ha, hb⟩).elim (fun h => h1 h.symm) (fun h => h2 h.symm)
  rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
  · exact (chk hne (hs1 ▸ fin_ne (by omega)) (hs2 ▸ fin_ne (by omega)) h1 h2).elim
  · exact (chk (fin_ne (by omega)) (hs1 ▸ fin_ne (by omega)) (hs3 ▸ fin_ne (by omega)) h1 h2).elim
  · exact ⟨h1, h2⟩
  · exact (chk (fin_ne (by omega)) (hs0 ▸ fin_ne (by omega)) (hs3 ▸ fin_ne (by omega)) h1 h2).elim

private lemma index_dist_two_step (hS : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {k : ℕ} (hk : k + 2 ≤ l) {v : V}
    (hv : k + 2 = l → ¬ (v ∈ e ⟨l - 1, by omega⟩ ∧ v ∈ e ⟨0, by omega⟩))
    {j m : Fin l} (hj : j.1 ≤ k) (hvj : v ∈ Set.range (φ j)) (hvm : v ∈ Set.range (φ m))
    (h : m = cyclicSucc (cyclicSucc j)) : m.1 = j.1 + 2 := by
  have hm_val := congrArg Fin.val h
  simp only [cyclicSucc_val, Nat.mod_add_mod] at hm_val
  by_cases hlt : j.1 + 2 < l
  · rw [Nat.mod_eq_of_lt hlt] at hm_val; exact hm_val
  · have hj_eq : j.1 = l - 2 := by omega
    have hkl : k + 2 = l := by omega
    have heq2 : j.1 + 2 = l + 0 := by omega
    rw [heq2, Nat.add_mod_left, Nat.zero_mod] at hm_val
    have hv_mem : v ∈ Set.range (φ ⟨l - 2, by omega⟩) ∩ Set.range (φ ⟨0, by omega⟩) :=
      ⟨(Fin.ext hj_eq : j = ⟨l - 2, by omega⟩) ▸ hvj, (Fin.ext hm_val : m = ⟨0, by omega⟩) ▸ hvm⟩
    rw [inter_last_zero_eq hS hl5] at hv_mem
    exact (hv hkl hv_mem).elim

private lemma index_dist_le_two_of_mem_inter (hS : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {k : ℕ} (hk : k + 2 ≤ l) {v : V}
    (hv : k + 2 = l → ¬ (v ∈ e ⟨l - 1, by omega⟩ ∧ v ∈ e ⟨0, by omega⟩))
    {j m : Fin l} (hj : j.1 ≤ k) (hm : m.1 ≤ k)
    (hvj : v ∈ Set.range (φ j)) (hvm : v ∈ Set.range (φ m)) :
    j.1 ≤ m.1 + 2 ∧ m.1 ≤ j.1 + 2 := by
  rcases hS.inter_nonempty_indices ⟨v, hvj, hvm⟩ with h | h | h | h | h
  · subst h; exact ⟨by omega, by omega⟩
  · have := congrArg Fin.val h; rw [cyclicSucc_val, Nat.mod_eq_of_lt (by omega)] at this; omega
  · have := congrArg Fin.val h; rw [cyclicSucc_val, Nat.mod_eq_of_lt (by omega)] at this; omega
  · have := index_dist_two_step hS hl5 hk hv hj hvj hvm h; omega
  · have := index_dist_two_step hS hl5 hk hv hm hvm hvj h; omega

end

private noncomputable def idxFinset {W V : Type*} [Preorder W] [Preorder V] {l : ℕ}
    (φ : Fin l → (W ↪o V)) (k : ℕ) (v : V) : Finset ℕ := by
  classical
  exact (Finset.range (k + 1)).filter fun j => ∃ hj : j < l, v ∈ Set.range (φ ⟨j, hj⟩)

private lemma idxFinset_nonempty {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} {φ : Fin l → (W ↪o V)} {k : ℕ} {v : V}
    (hv : v ∈ (prefixGraph F φ k).verts) : (idxFinset φ k v).Nonempty := by
  classical
  obtain ⟨j, hj, hvj⟩ := mem_prefixGraph_verts_iff.mp hv
  exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), j.isLt, hvj⟩⟩

private noncomputable def minIdx {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} (φ : Fin l → (W ↪o V)) (k : ℕ) {v : V}
    (hv : v ∈ (prefixGraph F φ k).verts) : ℕ :=
  (idxFinset φ k v).min' (idxFinset_nonempty hv)

private noncomputable def maxIdx {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} (φ : Fin l → (W ↪o V)) (k : ℕ) {v : V}
    (hv : v ∈ (prefixGraph F φ k).verts) : ℕ :=
  (idxFinset φ k v).max' (idxFinset_nonempty hv)

private lemma minIdx_mem_range {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} {φ : Fin l → (W ↪o V)} {k : ℕ} {v : V}
    (hv : v ∈ (prefixGraph F φ k).verts) :
    minIdx φ k hv ≤ k ∧ ∃ hlt : minIdx φ k hv < l, v ∈ Set.range (φ ⟨minIdx φ k hv, hlt⟩) := by
  classical
  have hm := Finset.min'_mem (idxFinset φ k v) (idxFinset_nonempty hv)
  simp only [idxFinset, Finset.mem_filter, Finset.mem_range] at hm
  exact ⟨Nat.lt_succ_iff.mp hm.1, hm.2⟩

private lemma maxIdx_mem_range {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} {φ : Fin l → (W ↪o V)} {k : ℕ} {v : V}
    (hv : v ∈ (prefixGraph F φ k).verts) :
    maxIdx φ k hv ≤ k ∧ ∃ hlt : maxIdx φ k hv < l, v ∈ Set.range (φ ⟨maxIdx φ k hv, hlt⟩) := by
  classical
  have hm := Finset.max'_mem (idxFinset φ k v) (idxFinset_nonempty hv)
  simp only [idxFinset, Finset.mem_filter, Finset.mem_range] at hm
  exact ⟨Nat.lt_succ_iff.mp hm.1, hm.2⟩

private lemma minIdx_le_of_mem {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} {φ : Fin l → (W ↪o V)} {k : ℕ} {v : V}
    (hv : v ∈ (prefixGraph F φ k).verts) {j : Fin l} (hj : j.1 ≤ k) (hvj : v ∈ Set.range (φ j)) :
    minIdx φ k hv ≤ j.1 := by
  classical
  exact Finset.min'_le _ _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), j.isLt, hvj⟩)

private lemma le_maxIdx_of_mem {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {l : ℕ} {φ : Fin l → (W ↪o V)} {k : ℕ} {v : V}
    (hv : v ∈ (prefixGraph F φ k).verts) {j : Fin l} (hj : j.1 ≤ k) (hvj : v ∈ Set.range (φ j)) :
    j.1 ≤ maxIdx φ k hv := by
  classical
  exact Finset.le_max' _ _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), j.isLt, hvj⟩)

private lemma idx_walk_bounds {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hS : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {k : ℕ} (hk : k + 2 ≤ l) {H : Subgraph (⊤ : SimpleGraph V)}
    (hH : H ≤ prefixGraph F φ k)
    (havoid : k + 2 = l → ∀ z ∈ H.verts, ¬ (z ∈ e ⟨l - 1, by omega⟩ ∧ z ∈ e ⟨0, by omega⟩))
    {u v : H.verts} (p : H.coe.Walk u v) :
    maxIdx φ k (hH.1 v.2) ≤ maxIdx φ k (hH.1 u.2) + 2 * p.length ∧
    minIdx φ k (hH.1 v.2) ≤ minIdx φ k (hH.1 u.2) + 2 * p.length := by
  induction p with
  | nil => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | @cons a b c hadj q ih =>
    obtain ⟨m, hm, hm_adj⟩ := prefixGraph_adj_iff.mp (hH.2 hadj)
    obtain ⟨hmax_b_le, _, hbm_max⟩ := maxIdx_mem_range (hH.1 b.2)
    have hdist_max := index_dist_le_two_of_mem_inter hS hl5 hk
      (fun hkl => havoid hkl b.1 b.2) hmax_b_le hm hbm_max hm_adj.snd_mem
    have hm_le_max_a := le_maxIdx_of_mem (hH.1 a.2) hm hm_adj.fst_mem
    obtain ⟨hmin_a_le, _, ham_min⟩ := minIdx_mem_range (hH.1 a.2)
    have hdist_min := index_dist_le_two_of_mem_inter hS hl5 hk
      (fun hkl => havoid hkl a.1 a.2) hmin_a_le hm ham_min hm_adj.fst_mem
    have hmin_b_le_m := minIdx_le_of_mem (hH.1 b.2) hm hm_adj.snd_mem
    dsimp only at hdist_max hdist_min; simp only [Walk.length_cons]; constructor <;> omega

private lemma two_mul_subgraphEdistSet_ge_of_walk_le {V : Type*}
    {H : Subgraph (⊤ : SimpleGraph V)} {X Y : Set V} {c : ℕ}
    (hwalk : ∀ (u v : H.verts), u.1 ∈ X → v.1 ∈ Y → ∀ (p : H.coe.Walk u v), c ≤ 2 * p.length) :
    ((c : ℕ) : ℕ∞) ≤ 2 * subgraphEdistSet H X Y := by
  have hhalf : (((c + 1) / 2 : ℕ) : ℕ∞) ≤ subgraphEdistSet H X Y := by
    refine le_iInf fun u => le_iInf fun hu => le_iInf fun v => le_iInf fun hv => ?_
    by_cases htop : H.coe.edist u v = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
      rw [← hp, ENat.natCast_le_natCast]
      have := hwalk u v hu hv p; omega
  have hmul : (((2 * ((c + 1) / 2) : ℕ) : ℕ∞)) ≤ 2 * subgraphEdistSet H X Y := by
    simpa [Nat.cast_mul] using mul_le_mul_right hhalf 2
  exact (ENat.natCast_le_natCast.mpr (by omega)).trans hmul

private lemma scycle_edist_sum_ge {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hS : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {k : ℕ} (hk : k + 2 ≤ l) {H : Subgraph (⊤ : SimpleGraph V)}
    (hH : H ≤ prefixGraph F φ k)
    (havoid : k + 2 = l → ∀ z ∈ H.verts, ¬ (z ∈ e ⟨l - 1, by omega⟩ ∧ z ∈ e ⟨0, by omega⟩))
    {X Z' : Set V} {M_X m_Z : ℕ}
    (hX : ∀ u (hu : u ∈ H.verts), u ∈ X → maxIdx φ k (hH.1 hu) ≤ M_X)
    (hZ : ∀ v (hv : v ∈ H.verts), v ∈ Z' → m_Z ≤ minIdx φ k (hH.1 hv))
    {j : Fin l} (hj : j.1 ≤ k) {Y : Set V} (hY : Y ⊆ Set.range (φ j)) :
    ((m_Z - M_X : ℕ) : ℕ∞) ≤ 2 * (subgraphEdistSet H X Y + subgraphEdistSet H Z' Y) := by
  have h1 : (((j.1 - M_X : ℕ) : ℕ∞)) ≤ 2 * subgraphEdistSet H X Y := by
    refine two_mul_subgraphEdistSet_ge_of_walk_le fun u y hu hy p => ?_
    have hmax := (idx_walk_bounds hS hl5 hk hH havoid p).1
    have hj_le := le_maxIdx_of_mem (hH.1 y.2) hj (hY hy)
    have hu_le := hX u.1 u.2 hu
    omega
  have h2 : (((m_Z - j.1 : ℕ) : ℕ∞)) ≤ 2 * subgraphEdistSet H Z' Y := by
    rw [subgraphEdistSet_comm]
    refine two_mul_subgraphEdistSet_ge_of_walk_le fun y v hy hv p => ?_
    have hmin := (idx_walk_bounds hS hl5 hk hH havoid p).2
    have hmin_le := minIdx_le_of_mem (hH.1 y.2) hj (hY hy)
    have hv_ge := hZ v.1 v.2 hv
    omega
  simpa [mul_add] using (ENat.natCast_le_natCast.mpr
    (by omega : m_Z - M_X ≤ (j.1 - M_X) + (m_Z - j.1))).trans
      (by simpa [Nat.cast_add] using add_le_add h1 h2)

private lemma le_of_two_mul_le_two_mul {a b : ℕ∞} (h : (2 : ℕ∞) * a ≤ 2 * b) : a ≤ b := by
  by_cases hb : b = ⊤
  · subst hb; exact le_top
  · by_cases ha : a = ⊤
    · subst ha
      rw [ENat.mul_top (by decide), ← ENat.natCast_toNat hb] at h
      have hcast : ((2 * b.toNat : ℕ) : ℕ∞) = 2 * (b.toNat : ℕ∞) := by push_cast; rfl
      rw [← hcast] at h
      exact absurd h (not_le_of_gt (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _)))
    · rw [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb] at h ⊢
      have h' : ((2 * a.toNat : ℕ) : ℕ∞) ≤ ((2 * b.toNat : ℕ) : ℕ∞) := by
        simpa [Nat.cast_mul] using h
      exact ENat.natCast_le_natCast.mpr (by have := ENat.natCast_le_natCast.mp h'; omega)

private lemma scycle_dsum_bound {W : Type*} (F : SimpleGraph W) {n l : ℕ}
    (hl : max (10 : ℕ∞)
      (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞)) ((2 * n + 6 : ℕ) : ℕ∞)) ≤ l)
    {dsum : ℕ∞} (hdsum : ((l - 4 : ℕ) : ℕ∞) ≤ 2 * dsum) :
    max (3 : ℕ∞) (max (min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞)) ((n + 1 : ℕ) : ℕ∞)) ≤ dsum := by
  have h10 : 10 ≤ l := ENat.natCast_le_natCast.mp ((le_max_left _ _).trans hl)
  have h26 : 2 * n + 6 ≤ l :=
    ENat.natCast_le_natCast.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hl))
  have of_two_mul : ∀ m : ℕ, 2 * m ≤ l - 4 → (m : ℕ∞) ≤ dsum := fun m hm =>
    le_of_two_mul_le_two_mul ((by norm_cast : (2 : ℕ∞) * m = ((2 * m : ℕ) : ℕ∞)) ▸
      (ENat.natCast_le_natCast.mpr hm).trans hdsum)
  refine max_le (of_two_mul 3 (by omega)) (max_le ?_ (of_two_mul (n + 1) (by omega)))
  rcases min_le_iff.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hl)) with h_og | h_4n
  · refine (min_le_left _ _).trans ?_
    by_cases htop : F.eoddGirth = ⊤
    · have h2top : (2 : ℕ∞) * ⊤ + 2 = ⊤ := by
        simp [ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)]
      rw [htop, h2top] at h_og
      exact absurd h_og (not_le_of_gt (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top l)))
    · let g := F.eoddGirth.toNat
      have hg : (g : ℕ∞) = F.eoddGirth := ENat.natCast_toNat htop
      have hg3 : 3 ≤ g := ENat.natCast_le_natCast.mp (hg.symm ▸ F.three_le_eoddGirth)
      rw [← hg] at h_og ⊢
      have h2g : 2 * g + 2 ≤ l :=
        ENat.natCast_le_natCast.mp (by simpa [Nat.cast_add, Nat.cast_mul] using h_og)
      rw [show (g : ℕ∞) - 1 = ((g - 1 : ℕ) : ℕ∞) by
        rw [← Nat.cast_one (R := ℕ∞), ← ENat.natCast_sub]]
      exact of_two_mul (g - 1) (by omega)
  · have h4n : 4 * n + 4 ≤ l := ENat.natCast_le_natCast.mp h_4n
    exact (min_le_right _ _).trans (of_two_mul (2 * n) (by omega))

section
variable {W V : Type*} [LinearOrder W] [LinearOrder V]
  {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
  {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
  {φ : Fin l → (W ↪o V)}

private lemma copySubgraph_adj_of_eq_e (hS : IsSCycleWith Z F S e φ)
    {i j : Fin l} {a b : V} (he : e j = s(a, b)) (hij : j = i ∨ j = cyclicSucc i) :
    (copySubgraph F (φ i)).Adj a b := by
  have hemem := (hS.edge_inter i j).mpr hij
  rw [he, SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hemem
  exact hemem

private lemma prefix_inter_step (hS : IsSCycleWith Z F S e φ)
    {k : ℕ} (hk3 : k + 3 ≤ l) {v : V}
    (hv : v ∈ Set.range (φ ⟨k + 1, by omega⟩) ∩ (prefixGraph F φ k).verts) :
    v ∈ e ⟨k + 1, by omega⟩ ∨
      (k + 3 = l ∧ v ∈ e ⟨l - 1, by omega⟩ ∧ v ∈ e ⟨0, by omega⟩) := by
  have hk1 : k + 1 < l := by omega
  obtain ⟨j, hj_le, hvj⟩ := mem_prefixGraph_verts_iff.mp hv.2
  have hne : (⟨k + 1, hk1⟩ : Fin l) ≠ j := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hv_mem : v ∈ Set.range (φ ⟨k + 1, hk1⟩) ∩ Set.range (φ j) := ⟨hv.1, hvj⟩
  rw [hS.inter_copies ⟨k + 1, hk1⟩ j hne] at hv_mem
  have hs1 : cyclicSucc ⟨k + 1, hk1⟩ = (⟨k + 2, by omega⟩ : Fin l) :=
    cyclicSucc_eq_of_lt (k + 1) (by omega)
  have hs2 : cyclicSucc j = (⟨j.1 + 1, by omega⟩ : Fin l) := cyclicSucc_eq_of_lt j.1 (by omega)
  have hcheck : ∀ m : Fin l, m.1 ≤ k + 1 → v ∈ e (cyclicSucc ⟨k + 1, hk1⟩) → v ∈ e m →
      v ∈ e ⟨k + 1, hk1⟩ ∨
        (k + 3 = l ∧ v ∈ e ⟨l - 1, by omega⟩ ∧ v ∈ e ⟨0, by omega⟩) := by
    intro m hm hA hB
    by_cases hmk1 : m.1 = k + 1
    · exact Or.inl ((Fin.ext hmk1 : m = ⟨k + 1, hk1⟩) ▸ hB)
    · have hne_m : m ≠ cyclicSucc ⟨k + 1, hk1⟩ := fun h => by
        have hv' := congrArg Fin.val h; rw [hs1] at hv'; dsimp at hv'; omega
      rcases hS.skeleton.consecutive m (cyclicSucc ⟨k + 1, hk1⟩) hne_m ⟨v, hB, hA⟩ with hc | hc
      · have hv' := congrArg Fin.val hc
        rw [hs1, cyclicSucc_val, Nat.mod_eq_of_lt (by omega)] at hv'; dsimp at hv'; omega
      · by_cases hkl : k + 3 = l
        · have hs_eq : cyclicSucc ⟨k + 1, hk1⟩ = (⟨l - 1, by omega⟩ : Fin l) :=
            hs1.trans (Fin.ext (by dsimp; omega))
          have h0 : cyclicSucc (cyclicSucc ⟨k + 1, hk1⟩) = (⟨0, by omega⟩ : Fin l) := by
            rw [hs_eq]; exact cyclicSucc_last_eq_zero (by omega)
          rw [hs_eq] at hA; rw [h0] at hc
          exact Or.inr ⟨hkl, hA, hc ▸ hB⟩
        · have hv' := congrArg Fin.val hc
          rw [cyclicSucc_val, hs1] at hv'; dsimp at hv'
          rw [Nat.mod_eq_of_lt (by omega)] at hv'; omega
  rcases hv_mem with ⟨hA | hA, hB | hB⟩
  · exact Or.inl hA
  · exact Or.inl hA
  · exact hcheck j (by omega) hA hB
  · exact hcheck (cyclicSucc j) (by rw [hs2]; dsimp; omega) hA hB

private lemma prefix_isConform_le_sub_three [Finite W] (hS : IsSCycleWith Z F S e φ) (n : ℕ) :
    ∀ k : ℕ, k + 3 ≤ l →
      IsConform F (prefixGraph F φ k).coe
        (copySet (prefixGraph F φ k) F (prefixCopies φ k)) n := by
  intro k
  induction k with
  | zero =>
    intro hk3
    have h0 : 0 < l := by omega
    rw [prefixGraph_zero F h0 φ, prefixCopies_zero h0 φ]
    exact isConform_singleton_copySubgraph F (φ ⟨0, h0⟩) n
  | succ k ih =>
    intro hk4
    have hk1 : k + 1 < l := by omega
    rw [prefixGraph_succ F φ hk1, prefixCopies_succ φ hk1]
    have : Finite (prefixGraph F φ k).verts := finite_prefixGraph_verts F φ k
    generalize he : e ⟨k + 1, hk1⟩ = p
    induction p using Sym2.ind with
    | _ a b =>
      have hab_F0 : (copySubgraph F (φ ⟨k, by omega⟩)).Adj a b :=
        copySubgraph_adj_of_eq_e hS he (Or.inr (cyclicSucc_eq_of_lt k hk1).symm)
      have hab_B : (prefixGraph F φ k).Adj a b :=
        prefixGraph_adj_iff.mpr ⟨⟨k, by omega⟩, le_rfl, hab_F0⟩
      have hab_F1 : (copySubgraph F (φ ⟨k + 1, hk1⟩)).Adj a b :=
        copySubgraph_adj_of_eq_e hS he (Or.inl rfl)
      have hinter : Set.range (φ ⟨k + 1, hk1⟩) ∩ (prefixGraph F φ k).verts = {a, b} := by
        refine Set.Subset.antisymm ?_ ?_
        · intro v hv
          rcases prefix_inter_step hS (by omega) hv with h1 | h2
          · rw [he, Sym2.mem_iff] at h1; exact h1
          · omega
        · intro v hv
          rcases hv with rfl | rfl
          · exact ⟨hab_F1.fst_mem, hab_B.fst_mem⟩
          · exact ⟨hab_F1.snd_mem, hab_B.snd_mem⟩
      exact (isConform_simple_ext (prefix_isIndCopyIn hS k) (ih (by omega))
        (Or.inr ⟨a, b, hab_B, hab_F1, hinter⟩)).2

private lemma mem_e_or_succ_of_mem_range (hS : IsSCycleWith Z F S e φ)
    {i t : Fin l} {v : V} (hvi : v ∈ Set.range (φ i)) (hvt : v ∈ e t) :
    v ∈ e i ∨ v ∈ e (cyclicSucc i) :=
  (hS.vert_inter_skeleton i).subset ⟨hvi, hS.skeleton.verts_eq ▸ Set.mem_iUnion.mpr ⟨t, hvt⟩⟩

private lemma prefix_isConform_sub_two [Finite W] (hS : IsSCycleWith Z F S e φ) (n : ℕ)
    (hl : max (10 : ℕ∞)
      (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞)) ((2 * n + 6 : ℕ) : ℕ∞)) ≤ l) :
    IsConform F (prefixGraph F φ (l - 2)).coe
      (copySet (prefixGraph F φ (l - 2)) F (prefixCopies φ (l - 2))) n := by
  have h10 : 10 ≤ l := ENat.natCast_le_natCast.mp ((le_max_left _ _).trans hl)
  have hl5 : 5 ≤ l := by omega
  have hl2_eq : l - 3 + 1 = l - 2 := by omega
  have hk1 : (l - 3) + 1 < l := by omega
  have hB_conf := prefix_isConform_le_sub_three hS n (l - 3) (by omega)
  have : Finite (prefixGraph F φ (l - 3)).verts := finite_prefixGraph_verts F φ (l - 3)
  rw [← hl2_eq, prefixGraph_succ F φ hk1, prefixCopies_succ φ hk1]
  have hfin_eq : (⟨l - 3 + 1, hk1⟩ : Fin l) = ⟨l - 2, by omega⟩ := Fin.ext hl2_eq
  rw [hfin_eq]
  generalize he : e ⟨l - 2, by omega⟩ = p
  induction p using Sym2.ind with
  | _ a b =>
    have hs_l3 : cyclicSucc ⟨l - 3, by omega⟩ = (⟨l - 2, by omega⟩ : Fin l) :=
      (cyclicSucc_eq_of_lt (l - 3) hk1).trans hfin_eq
    have hab_B : (prefixGraph F φ (l - 3)).Adj a b := prefixGraph_adj_iff.mpr
      ⟨⟨l - 3, by omega⟩, le_rfl, copySubgraph_adj_of_eq_e hS he (Or.inr hs_l3.symm)⟩
    have hab_F_cur : (copySubgraph F (φ ⟨l - 2, by omega⟩)).Adj a b :=
      copySubgraph_adj_of_eq_e hS he (Or.inl rfl)
    by_cases hy_ex : ∃ y : V, y ∈ e ⟨l - 1, by omega⟩ ∧ y ∈ e ⟨0, by omega⟩
    · obtain ⟨y, hy_last, hy_zero⟩ := hy_ex
      have hy_F0 : y ∈ Set.range (φ ⟨0, by omega⟩) :=
        ((hS.vert_inter_skeleton ⟨0, by omega⟩).symm.subset (Or.inl hy_zero)).1
      have hy_Fl2 : y ∈ Set.range (φ ⟨l - 2, by omega⟩) := by
        have hhs : cyclicSucc ⟨l - 2, by omega⟩ = (⟨l - 1, by omega⟩ : Fin l) :=
          (cyclicSucc_eq_of_lt (l := l) (l - 2) (by omega)).trans (Fin.ext (by dsimp; omega))
        exact ((hS.vert_inter_skeleton ⟨l - 2, by omega⟩).symm.subset (Or.inr (hhs ▸ hy_last))).1
      have hy_B : y ∈ (prefixGraph F φ (l - 3)).verts :=
        mem_prefixGraph_verts_iff.mpr ⟨⟨0, by omega⟩, Nat.zero_le _, hy_F0⟩
      have hy_not_e : y ∉ e ⟨l - 2, by omega⟩ := fun hyl2 =>
        hS.skeleton.at_most_two_edges y ⟨0, by omega⟩ ⟨l - 2, by omega⟩ ⟨l - 1, by omega⟩
          (fin_ne (by omega)) (fin_ne (by omega)) (fin_ne (by omega)) hy_zero hyl2 hy_last
      have hya : y ≠ a := fun h => hy_not_e (by rw [he, Sym2.mem_iff]; exact Or.inl h)
      have hyb : y ≠ b := fun h => hy_not_e (by rw [he, Sym2.mem_iff]; exact Or.inr h)
      have hinter : Set.range (φ ⟨l - 2, by omega⟩) ∩ (prefixGraph F φ (l - 3)).verts =
          {a, b, y} := by
        refine Set.Subset.antisymm ?_ ?_
        · intro v hv
          rcases prefix_inter_step hS (by omega) (hfin_eq ▸ hv) with h1 | h2
          · rw [hfin_eq] at h1; rw [he, Sym2.mem_iff] at h1; rcases h1 with rfl | rfl <;> simp
          · have hsub := hS.skeleton.mem_inter_subsingleton
              (fin_ne (by omega) : (⟨l - 1, by omega⟩ : Fin l) ≠ ⟨0, by omega⟩)
            exact Or.inr (Or.inr (hsub h2.2 ⟨hy_last, hy_zero⟩))
        · rintro v (rfl | rfl | rfl)
          · exact ⟨hab_F_cur.fst_mem, hab_B.fst_mem⟩
          · exact ⟨hab_F_cur.snd_mem, hab_B.snd_mem⟩
          · exact ⟨hy_Fl2, hy_B⟩
      have hdist : ∀ ψ ∈ prefixCopies φ (l - 3),
          max (3 : ℕ∞) (max (min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞)) ((n + 1 : ℕ) : ℕ∞)) ≤
            subgraphEdistSet (prefixGraph F φ (l - 3)) {a, b} (Set.range ψ) +
              subgraphEdistSet (prefixGraph F φ (l - 3)) {y} (Set.range ψ) := by
        rintro ψ ⟨j, hj, rfl⟩
        have hX : ∀ u (hu : u ∈ (prefixGraph F φ (l - 3)).verts), u ∈ ({y} : Set V) →
            maxIdx φ (l - 3) hu ≤ 0 := by
          intro u hu huy
          rw [Set.mem_singleton_iff] at huy; rcases huy with rfl
          obtain ⟨hmax_le, hlt, hum⟩ := maxIdx_mem_range hu
          have hor : ∀ t : Fin l, u ∈ e t → t = ⟨0, by omega⟩ ∨ t = ⟨l - 1, by omega⟩ := by
            intro t hut; by_contra ht; push Not at ht
            exact hS.skeleton.at_most_two_edges u ⟨0, by omega⟩ ⟨l - 1, by omega⟩ t
              (fin_ne (by omega)) (Ne.symm ht.2) (Ne.symm ht.1) hy_zero hy_last hut
          rcases mem_e_or_succ_of_mem_range hS hum hy_zero with h_cur | h_next
          · rcases hor _ h_cur with ht | ht <;> have hval := congrArg Fin.val ht <;>
              dsimp at hval <;> omega
          · have hs_m := cyclicSucc_eq_of_lt (l := l) (maxIdx φ (l - 3) hu) (by omega)
            rcases hor _ h_next with ht | ht <;>
              (have hval := congrArg Fin.val (hs_m.symm.trans ht); dsimp at hval; omega)
        have hZ : ∀ v (hv : v ∈ (prefixGraph F φ (l - 3)).verts), v ∈ ({a, b} : Set V) →
            l - 4 ≤ minIdx φ (l - 3) hv := by
          intro v hv hvab
          have hve : v ∈ e ⟨l - 2, by omega⟩ := by rw [he, Sym2.mem_iff]; exact hvab
          obtain ⟨hmin_le, hlt, hvm⟩ := minIdx_mem_range hv
          have hbound : ∀ m : Fin l, m.1 ≤ l - 2 → v ∈ e m → l - 3 ≤ m.1 := by
            intro m hm hvm_e
            by_cases hml2 : m = ⟨l - 2, by omega⟩
            · rw [hml2]; dsimp; omega
            · rcases hS.skeleton.consecutive m ⟨l - 2, by omega⟩ hml2 ⟨v, hvm_e, hve⟩ with
                hc | hc <;>
                have hval := congrArg Fin.val hc <;>
                (rw [cyclicSucc_val] at hval; dsimp at hval;
                  rw [Nat.mod_eq_of_lt (by omega)] at hval; omega)
          rcases mem_e_or_succ_of_mem_range hS hvm hve with h1 | h2
          · have := hbound ⟨minIdx φ (l - 3) hv, hlt⟩ (by dsimp; omega) h1; dsimp at this; omega
          · have hs_min := cyclicSucc_eq_of_lt (l := l) (minIdx φ (l - 3) hv) (by omega)
            have := hbound (cyclicSucc ⟨minIdx φ (l - 3) hv, hlt⟩)
              (by rw [hs_min]; dsimp; omega) h2
            rw [hs_min] at this; dsimp at this; omega
        have hed := scycle_edist_sum_ge hS hl5 (k := l - 3) (by omega) le_rfl
          (fun hkl => by omega) hX hZ hj Set.Subset.rfl
        rw [add_comm, Nat.sub_zero] at hed
        exact scycle_dsum_bound F hl hed
      exact (isConform_extend_ve (prefix_isIndCopyIn hS (l - 3)) hB_conf
        (prefix_cover F φ (l - 3)) hab_B hy_B hya hyb hdist hinter hab_F_cur).2
    · push Not at hy_ex
      have hinter : Set.range (φ ⟨l - 2, by omega⟩) ∩ (prefixGraph F φ (l - 3)).verts =
          {a, b} := by
        refine Set.Subset.antisymm ?_ ?_
        · intro v hv
          rcases prefix_inter_step hS (by omega) (hfin_eq ▸ hv) with h1 | h2
          · rw [hfin_eq] at h1; rw [he, Sym2.mem_iff] at h1; exact h1
          · exact (hy_ex v h2.2.1 h2.2.2).elim
        · rintro v (rfl | rfl)
          · exact ⟨hab_F_cur.fst_mem, hab_B.fst_mem⟩
          · exact ⟨hab_F_cur.snd_mem, hab_B.snd_mem⟩
      exact (isConform_simple_ext (prefix_isIndCopyIn hS (l - 3)) hB_conf
        (Or.inr ⟨a, b, hab_B, hab_F_cur, hinter⟩)).2

private lemma sym2_extract_other_of_edgeSet {V : Type*} {S : Subgraph (⊤ : SimpleGraph V)}
    {p : Sym2 V} (hed : p ∈ S.spanningCoe.edgeSet) {y : V} (hy : y ∈ p) :
    ∃ x : V, x ≠ y ∧ p = s(x, y) := by
  induction p using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hed
    have huv : u ≠ v := S.adj_sub hed
    rw [Sym2.mem_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨v, huv.symm, Sym2.eq_swap⟩
    · exact ⟨u, huv, rfl⟩

private lemma mem_e_zero_maxIdx_le (hS : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {k : ℕ} (hk : k + 2 ≤ l) {H : Subgraph (⊤ : SimpleGraph V)}
    (hH : H ≤ prefixGraph F φ k) {u : V} (hu : u ∈ H.verts)
    (hu0 : u ∈ e ⟨0, by omega⟩) (hu_not_last : u ∉ e ⟨l - 1, by omega⟩) :
    maxIdx φ k (hH.1 hu) ≤ 1 := by
  obtain ⟨hmax_le, hlt, hum⟩ := maxIdx_mem_range (hH.1 hu)
  have hbound : ∀ m : Fin l, u ∈ e m → m.1 ≤ 1 ∨ m.1 = l - 1 := by
    intro m hum_e
    by_cases hm0 : m = ⟨0, by omega⟩
    · left; rw [hm0]; dsimp; omega
    · rcases hS.skeleton.consecutive m ⟨0, by omega⟩ hm0 ⟨u, hum_e, hu0⟩ with hc | hc
      · have hv := congrArg Fin.val hc; rw [cyclicSucc_val] at hv; dsimp at hv
        by_cases hml1 : m.1 + 1 < l
        · rw [Nat.mod_eq_of_lt hml1] at hv; left; omega
        · right; omega
      · have hv := congrArg Fin.val hc; rw [cyclicSucc_val] at hv; dsimp at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; left; omega
  rcases mem_e_or_succ_of_mem_range hS hum hu0 with h1 | h2
  · rcases hbound ⟨maxIdx φ k (hH.1 hu), hlt⟩ h1 with hb | hb
    · dsimp at hb; exact hb
    · exact (hu_not_last ((Fin.ext (by dsimp at hb ⊢; exact hb) :
        (⟨maxIdx φ k (hH.1 hu), hlt⟩ : Fin l) = ⟨l - 1, by omega⟩) ▸ h1)).elim
  · have hs_m := cyclicSucc_eq_of_lt (l := l) (maxIdx φ k (hH.1 hu)) (by omega)
    rcases hbound (cyclicSucc ⟨maxIdx φ k (hH.1 hu), hlt⟩) h2 with hb | hb
    · rw [hs_m] at hb; dsimp at hb; omega
    · exact (hu_not_last ((Fin.ext (by dsimp; exact hb) :
        cyclicSucc ⟨maxIdx φ k (hH.1 hu), hlt⟩ = ⟨l - 1, by omega⟩) ▸ h2)).elim

private lemma mem_e_last_minIdx_ge (hS : IsSCycleWith Z F S e φ) (hl5 : 5 ≤ l)
    {k : ℕ} (hk : k + 2 ≤ l) {H : Subgraph (⊤ : SimpleGraph V)}
    (hH : H ≤ prefixGraph F φ k) {v : V} (hv : v ∈ H.verts)
    (hv_last : v ∈ e ⟨l - 1, by omega⟩) (hv_not_zero : v ∉ e ⟨0, by omega⟩) :
    l - 3 ≤ minIdx φ k (hH.1 hv) := by
  obtain ⟨hmin_le, hlt, hvm⟩ := minIdx_mem_range (hH.1 hv)
  have hbound : ∀ m : Fin l, v ∈ e m → l - 2 ≤ m.1 := by
    intro m hvm_e
    by_cases hml1 : m = ⟨l - 1, by omega⟩
    · rw [hml1]; dsimp; omega
    · rcases hS.skeleton.consecutive m ⟨l - 1, by omega⟩ hml1 ⟨v, hvm_e, hv_last⟩ with hc | hc
      · have hval := congrArg Fin.val hc; rw [cyclicSucc_val] at hval; dsimp at hval
        by_cases hm1 : m.1 + 1 < l
        · rw [Nat.mod_eq_of_lt hm1] at hval; omega
        · omega
      · rw [cyclicSucc_last_eq_zero (by omega)] at hc
        exact (hv_not_zero (hc ▸ hvm_e)).elim
  rcases mem_e_or_succ_of_mem_range hS hvm hv_last with h1 | h2
  · have := hbound ⟨minIdx φ k (hH.1 hv), hlt⟩ h1; dsimp at this; omega
  · have hs_m := cyclicSucc_eq_of_lt (l := l) (minIdx φ k (hH.1 hv)) (by omega)
    have := hbound (cyclicSucc ⟨minIdx φ k (hH.1 hv), hlt⟩) h2
    rw [hs_m] at this; dsimp at this; omega

private lemma scycle_last_dsum_bound (hS : IsSCycleWith Z F S e φ) {n : ℕ}
    (hl : max (10 : ℕ∞)
      (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞)) ((2 * n + 6 : ℕ) : ℕ∞)) ≤ l)
    {H : Subgraph (⊤ : SimpleGraph V)} (hH : H ≤ prefixGraph F φ (l - 2))
    (havoid : ∀ w ∈ H.verts,
      ¬ (w ∈ e ⟨l - 1, by have := hS.skeleton.three_le; omega⟩ ∧
        w ∈ e ⟨0, by have := hS.skeleton.three_le; omega⟩))
    {A B : Set V}
    (hA : ∀ v ∈ A, v ∈ e ⟨l - 1, by have := hS.skeleton.three_le; omega⟩)
    (hB : ∀ u ∈ B, u ∈ e ⟨0, by have := hS.skeleton.three_le; omega⟩)
    {j : Fin l} (hj : j.1 ≤ l - 2) {Y : Set V} (hY : Y ⊆ Set.range (φ j)) :
    max (3 : ℕ∞) (max (min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞)) ((n + 1 : ℕ) : ℕ∞)) ≤
      subgraphEdistSet H A Y + subgraphEdistSet H B Y := by
  have h10 : 10 ≤ l := ENat.natCast_le_natCast.mp ((le_max_left _ _).trans hl)
  have hl5 : 5 ≤ l := by omega
  have hX : ∀ u (hu : u ∈ H.verts), u ∈ B → maxIdx φ (l - 2) (hH.1 hu) ≤ 1 := fun u hu huB =>
    mem_e_zero_maxIdx_le hS hl5 (by omega) hH hu (hB u huB) (fun h => havoid u hu ⟨h, hB u huB⟩)
  have hZ : ∀ v (hv : v ∈ H.verts), v ∈ A → l - 3 ≤ minIdx φ (l - 2) (hH.1 hv) := fun v hv hvA =>
    mem_e_last_minIdx_ge hS hl5 (by omega) hH hv (hA v hvA) (fun h => havoid v hv ⟨hA v hvA, h⟩)
  have hed := scycle_edist_sum_ge hS hl5 (k := l - 2) (by omega) hH (fun _ => havoid) hX hZ hj hY
  rw [add_comm] at hed
  exact scycle_dsum_bound F hl (by simpa [show l - 3 - 1 = l - 4 by omega] using hed)

end

/-- Every witnessed `S`-cycle of length `l` at least
`max {10, min {2 og(F) + 2, 4n + 4}, 2n + 6}` is `n`-conform (`lem:Scycle-conform`). -/
theorem isConform_of_isSCycleWith {W V : Type*} [LinearOrder W] [LinearOrder V] [Finite W]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (n : ℕ) (hS : IsSCycleWith Z F S e φ)
    (hl : max (10 : ℕ∞)
      (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞)) ((2 * n + 6 : ℕ) : ℕ∞)) ≤ l) :
    IsConform F Z.coe (copySet Z F (Set.range φ)) n := by
  have h10 : 10 ≤ l := ENat.natCast_le_natCast.mp ((le_max_left _ _).trans hl)
  have hB_conf := prefix_isConform_sub_two hS n hl
  have : Finite (prefixGraph F φ (l - 2)).verts := finite_prefixGraph_verts F φ (l - 2)
  have hlast_eq : l - 2 + 1 = l - 1 := by omega
  have hk1 : l - 2 + 1 < l := by omega
  have h_fin_eq : (⟨l - 2 + 1, hk1⟩ : Fin l) = ⟨l - 1, by omega⟩ := Fin.ext hlast_eq
  have hs_l2 : cyclicSucc ⟨l - 2, by omega⟩ = (⟨l - 1, by omega⟩ : Fin l) :=
    (cyclicSucc_eq_of_lt (l - 2) hk1).trans h_fin_eq
  have hs_last : cyclicSucc ⟨l - 1, by omega⟩ = (⟨0, by omega⟩ : Fin l) :=
    cyclicSucc_last_eq_zero (by omega)
  have hinter_sub : Set.range (φ ⟨l - 1, by omega⟩) ∩ (prefixGraph F φ (l - 2)).verts ⊆
      {v : V | v ∈ e ⟨l - 1, by omega⟩ ∨ v ∈ e ⟨0, by omega⟩} := by
    intro v hv
    obtain ⟨j, _, hvj⟩ := mem_prefixGraph_verts_iff.mp hv.2
    have hne : (⟨l - 1, by omega⟩ : Fin l) ≠ j := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hv_mem : v ∈ Set.range (φ ⟨l - 1, by omega⟩) ∩ Set.range (φ j) := ⟨hv.1, hvj⟩
    rw [hS.inter_copies ⟨l - 1, by omega⟩ j hne, hs_last] at hv_mem
    exact hv_mem.1
  rw [← prefixGraph_last hS, ← prefixCopies_last (by omega : 1 ≤ l) φ,
    ← hlast_eq, prefixGraph_succ F φ hk1, prefixCopies_succ φ hk1, h_fin_eq]
  by_cases hy_ex : ∃ y : V, y ∈ e ⟨l - 1, by omega⟩ ∧ y ∈ e ⟨0, by omega⟩
  · obtain ⟨y, hy_last, hy_zero⟩ := hy_ex
    obtain ⟨x, hxy, he_last⟩ :=
      sym2_extract_other_of_edgeSet (hS.skeleton.mem_edgeSet ⟨l - 1, by omega⟩) hy_last
    obtain ⟨z, hzy, he_zero⟩ :=
      sym2_extract_other_of_edgeSet (hS.skeleton.mem_edgeSet ⟨0, by omega⟩) hy_zero
    have he_zero' : e ⟨0, by omega⟩ = s(y, z) := he_zero.trans Sym2.eq_swap
    have hxy_B : (prefixGraph F φ (l - 2)).Adj x y := prefixGraph_adj_iff.mpr
      ⟨⟨l - 2, by omega⟩, le_rfl, copySubgraph_adj_of_eq_e hS he_last (Or.inr hs_l2.symm)⟩
    have hyz_B : (prefixGraph F φ (l - 2)).Adj y z := prefixGraph_adj_iff.mpr
      ⟨⟨0, by omega⟩, Nat.zero_le _, copySubgraph_adj_of_eq_e hS he_zero' (Or.inl rfl)⟩
    have hxy_F' : (copySubgraph F (φ ⟨l - 1, by omega⟩)).Adj x y :=
      copySubgraph_adj_of_eq_e hS he_last (Or.inl rfl)
    have hyz_F' : (copySubgraph F (φ ⟨l - 1, by omega⟩)).Adj y z :=
      copySubgraph_adj_of_eq_e hS he_zero' (Or.inr hs_last.symm)
    have hinter : Set.range (φ ⟨l - 1, by omega⟩) ∩ (prefixGraph F φ (l - 2)).verts =
        {x, y, z} := by
      refine Set.Subset.antisymm ?_ ?_
      · intro v hv
        rcases hinter_sub hv with h1 | h2
        · rw [he_last, Sym2.mem_iff] at h1; rcases h1 with rfl | rfl <;> simp
        · rw [he_zero', Sym2.mem_iff] at h2; rcases h2 with rfl | rfl <;> simp
      · rintro v (rfl | rfl | rfl)
        · exact ⟨hxy_F'.fst_mem, hxy_B.fst_mem⟩
        · exact ⟨hxy_F'.snd_mem, hxy_B.snd_mem⟩
        · exact ⟨hyz_F'.snd_mem, hyz_B.snd_mem⟩
    have hsub_yz : {v : V | v ∈ e ⟨l - 1, by omega⟩ ∧ v ∈ e ⟨0, by omega⟩}.Subsingleton :=
      hS.skeleton.mem_inter_subsingleton (fin_ne (l := l) (a := l - 1) (b := 0) (by omega))
    have hx_last : x ∈ e ⟨l - 1, by omega⟩ := by rw [he_last, Sym2.mem_iff]; exact Or.inl rfl
    have hz_zero : z ∈ e ⟨0, by omega⟩ := by rw [he_zero', Sym2.mem_iff]; exact Or.inr rfl
    have hdist : ∀ ψ ∈ prefixCopies φ (l - 2),
        max (3 : ℕ∞) ((n + 1 : ℕ) : ℕ∞) ≤
          subgraphEdistSet ((prefixGraph F φ (l - 2)).induce
            ((prefixGraph F φ (l - 2)).verts \ {y})) {x} (Set.range ψ \ {y}) +
          subgraphEdistSet ((prefixGraph F φ (l - 2)).induce
            ((prefixGraph F φ (l - 2)).verts \ {y})) {z} (Set.range ψ \ {y}) := by
      rintro ψ ⟨j, hj, rfl⟩
      have hfull := scycle_last_dsum_bound hS hl
        (H := (prefixGraph F φ (l - 2)).induce ((prefixGraph F φ (l - 2)).verts \ {y}))
        ⟨Set.sdiff_subset, fun _ _ hadj => hadj.2.2⟩
        (fun w hw hwe => hw.2 (hsub_yz hwe ⟨hy_last, hy_zero⟩))
        (fun _ hw => (Set.mem_singleton_iff.mp hw).symm ▸ hx_last)
        (fun _ hw => (Set.mem_singleton_iff.mp hw).symm ▸ hz_zero) hj
        (Y := Set.range (φ j) \ {y}) Set.sdiff_subset
      exact max_le ((le_max_left _ _).trans hfull)
        ((le_max_right _ _).trans ((le_max_right _ _).trans hfull))
    exact (isConform_extend_P2 (prefix_isIndCopyIn hS (l - 2)) hB_conf
      (prefix_cover F φ (l - 2)) hxy_B hyz_B hdist hinter hxy_F' hyz_F').2
  · push Not at hy_ex
    generalize he_last : e ⟨l - 1, by omega⟩ = p_last
    generalize he_zero : e ⟨0, by omega⟩ = p_zero
    induction p_last using Sym2.ind with
    | _ a b =>
      induction p_zero using Sym2.ind with
      | _ x y =>
        have hab_B : (prefixGraph F φ (l - 2)).Adj a b := prefixGraph_adj_iff.mpr
          ⟨⟨l - 2, by omega⟩, le_rfl, copySubgraph_adj_of_eq_e hS he_last (Or.inr hs_l2.symm)⟩
        have hxy_B : (prefixGraph F φ (l - 2)).Adj x y := prefixGraph_adj_iff.mpr
          ⟨⟨0, by omega⟩, Nat.zero_le _, copySubgraph_adj_of_eq_e hS he_zero (Or.inl rfl)⟩
        have hab_F' : (copySubgraph F (φ ⟨l - 1, by omega⟩)).Adj a b :=
          copySubgraph_adj_of_eq_e hS he_last (Or.inl rfl)
        have hxy_F' : (copySubgraph F (φ ⟨l - 1, by omega⟩)).Adj x y :=
          copySubgraph_adj_of_eq_e hS he_zero (Or.inr hs_last.symm)
        have hdisj : Disjoint ({a, b} : Set V) ({x, y} : Set V) := by
          rw [Set.disjoint_left]; intro w hw1 hw2
          exact hy_ex w (by rw [he_last, Sym2.mem_iff]; exact hw1)
            (by rw [he_zero, Sym2.mem_iff]; exact hw2)
        have hinter : Set.range (φ ⟨l - 1, by omega⟩) ∩ (prefixGraph F φ (l - 2)).verts =
            {a, b, x, y} := by
          refine Set.Subset.antisymm ?_ ?_
          · intro v hv
            rcases hinter_sub hv with h1 | h2
            · rw [he_last, Sym2.mem_iff] at h1; rcases h1 with rfl | rfl <;> simp
            · rw [he_zero, Sym2.mem_iff] at h2; rcases h2 with rfl | rfl <;> simp
          · rintro v (rfl | rfl | rfl | rfl)
            · exact ⟨hab_F'.fst_mem, hab_B.fst_mem⟩
            · exact ⟨hab_F'.snd_mem, hab_B.snd_mem⟩
            · exact ⟨hxy_F'.fst_mem, hxy_B.fst_mem⟩
            · exact ⟨hxy_F'.snd_mem, hxy_B.snd_mem⟩
        have hdist : ∀ ψ ∈ prefixCopies φ (l - 2),
            max (3 : ℕ∞) (max (min (F.eoddGirth - 1) ((2 * n : ℕ) : ℕ∞)) ((n + 1 : ℕ) : ℕ∞)) ≤
              subgraphEdistSet (prefixGraph F φ (l - 2)) {a, b} (Set.range ψ) +
                subgraphEdistSet (prefixGraph F φ (l - 2)) {x, y} (Set.range ψ) := by
          rintro ψ ⟨j, hj, rfl⟩
          exact scycle_last_dsum_bound hS hl le_rfl (fun _ _ h => hy_ex _ h.1 h.2)
            (fun _ hw => by rw [he_last, Sym2.mem_iff]; exact hw)
            (fun _ hw => by rw [he_zero, Sym2.mem_iff]; exact hw) hj Set.Subset.rfl
        exact (isConform_extend_2m (prefix_isIndCopyIn hS (l - 2)) hB_conf
          (prefix_cover F φ (l - 2)) hab_B hxy_B hdisj hdist hinter hab_F' hxy_F').2

/-- Every `S`-cycle `(Z, ℬ)` with `|E(S)| = l` at least
`max {10, min {2 og(F) + 2, 4n + 4}, 2n + 6}` is `n`-conform (`lem:Scycle-conform`). -/
theorem isConform_of_isSCycle {W V : Type*} [LinearOrder W] [LinearOrder V] [Finite W]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W} {ℬ : Set (W ↪o V)}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} (n : ℕ) (hS : IsSCycle Z F ℬ S l)
    (hl : max (10 : ℕ∞)
      (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞)) ((2 * n + 6 : ℕ) : ℕ∞)) ≤ l) :
    (∀ ψ ∈ ℬ, IsIndCopyIn Z F ψ) ∧ IsConform F Z.coe (copySet Z F ℬ) n := by
  obtain ⟨e, φ, rfl, hSw⟩ := hS
  refine ⟨?_, isConform_of_isSCycleWith n hSw hl⟩
  rintro ψ ⟨i, rfl⟩
  exact hSw.ind_copy i

end SCycleConform

/-! ### 3. Order Extension over Shared Skeletons -/

section OrderExtension

/-- Ordered vertex carrier extending a shared base `A` with branch-tagged copy vertices. -/
abbrev ExtVert (A I W : Type*) := WithBot A ×ₗ WithBot (I ×ₗ W)

variable {A I W : Type*} [LinearOrder A] [LinearOrder I] [LinearOrder W]

/-- Canonical order embedding of the shared base `A` into `ExtVert A I W`. -/
@[expose] def extInl : A ↪o ExtVert A I W :=
  OrderEmbedding.ofStrictMono
    (fun a => toLex ((a : WithBot A), (⊥ : WithBot (I ×ₗ W))))
    fun _ _ hab => Prod.Lex.toLex_lt_toLex.mpr (Or.inl (WithBot.coe_lt_coe.mpr hab))

theorem extInl_def :
    ⇑(extInl : A ↪o ExtVert A I W) =
      fun a : A => toLex ((a : WithBot A), (⊥ : WithBot (I ×ₗ W))) :=
  rfl

theorem extInl_apply (a : A) :
    (extInl a : ExtVert A I W) = toLex ((a : WithBot A), (⊥ : WithBot (I ×ₗ W))) :=
  rfl

private noncomputable def extCopyMapFun (i : I) (K : Finset W) (ι : W → A) (w : W) :
    ExtVert A I W :=
  if w ∈ K then extInl (ι w)
  else toLex ((K.filter (· ≤ w)).sup (fun k => (ι k : WithBot A)),
    ((toLex (i, w) : I ×ₗ W) : WithBot (I ×ₗ W)))

private lemma extCopyMapFun_strictMono (i : I) (K : Finset W) (ι : W → A)
    (hmono : ∀ a ∈ K, ∀ b ∈ K, a < b → ι a < ι b) :
    StrictMono (extCopyMapFun (I := I) i K ι) := by
  intro w₁ w₂ hw
  by_cases h₁ : w₁ ∈ K <;> by_cases h₂ : w₂ ∈ K
  · simp only [extCopyMapFun, h₁, h₂, ↓reduceIte, extInl_apply, Prod.Lex.toLex_lt_toLex,
      WithBot.coe_lt_coe]
    exact Or.inl (hmono w₁ h₁ w₂ h₂ hw)
  · simp only [extCopyMapFun, h₁, h₂, ↓reduceIte, extInl_apply, Prod.Lex.toLex_lt_toLex]
    have hle : (ι w₁ : WithBot A) ≤ (K.filter (· ≤ w₂)).sup (fun k => (ι k : WithBot A)) :=
      Finset.le_sup (f := fun k => (ι k : WithBot A)) (Finset.mem_filter.mpr ⟨h₁, le_of_lt hw⟩)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, WithBot.bot_lt_coe _⟩
  · simp only [extCopyMapFun, h₁, h₂, ↓reduceIte, extInl_apply, Prod.Lex.toLex_lt_toLex]
    refine Or.inl ?_
    have hsub : ∀ k ∈ K.filter (· ≤ w₁), (ι k : WithBot A) < (ι w₂ : WithBot A) := fun k hk =>
      WithBot.coe_lt_coe.mpr (hmono k (Finset.mem_filter.mp hk).1 w₂ h₂
        (lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hw))
    generalize K.filter (· ≤ w₁) = S at hsub ⊢
    induction S using Finset.induction_on with
    | empty => simp [WithBot.bot_lt_coe]
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      have ha := hsub a (Finset.mem_insert_self a s)
      have hs := ih fun k hk => hsub k (Finset.mem_insert_of_mem hk)
      rcases le_total (ι a : WithBot A) (s.sup fun k => (ι k : WithBot A)) with hle | hle
      · rwa [sup_of_le_right hle]
      · rwa [sup_of_le_left hle]
  · simp only [extCopyMapFun, h₁, h₂, ↓reduceIte, Prod.Lex.toLex_lt_toLex]
    have hle : (K.filter (· ≤ w₁)).sup (fun k => (ι k : WithBot A)) ≤
        (K.filter (· ≤ w₂)).sup (fun k => (ι k : WithBot A)) :=
      Finset.sup_mono fun k hk =>
        Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hk).1, le_trans (Finset.mem_filter.mp hk).2 (le_of_lt hw)⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, WithBot.coe_lt_coe.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hw⟩))⟩

/-- Order embedding extending a map `ι` strictly monotone on `K : Finset W` into
`ExtVert A I W`, sending `w ∉ K` to branch-tagged fresh vertices strictly interleaved above
`ι '' {k ∈ K | k ≤ w}`. -/
noncomputable def extCopyMap (i : I) (K : Finset W) (ι : W → A)
    (hmono : ∀ a ∈ K, ∀ b ∈ K, a < b → ι a < ι b) :
    W ↪o ExtVert A I W :=
  OrderEmbedding.ofStrictMono (extCopyMapFun i K ι)
    (extCopyMapFun_strictMono i K ι hmono)

theorem extCopyMap_strictMono (i : I) (K : Finset W) (ι : W → A)
    (hmono : ∀ a ∈ K, ∀ b ∈ K, a < b → ι a < ι b) :
    StrictMono (extCopyMap i K ι hmono) :=
  (extCopyMap i K ι hmono).strictMono

@[simp]
theorem extCopyMap_of_mem {i : I} {K : Finset W} {ι : W → A}
    (hmono : ∀ a ∈ K, ∀ b ∈ K, a < b → ι a < ι b) {w : W} (hw : w ∈ K) :
    extCopyMap i K ι hmono w = extInl (ι w) := by
  change extCopyMapFun i K ι w = extInl (ι w)
  simp [extCopyMapFun, hw]

theorem extCopyMap_of_notMem {i : I} {K : Finset W} {ι : W → A}
    (hmono : ∀ a ∈ K, ∀ b ∈ K, a < b → ι a < ι b) {w : W} (hw : w ∉ K) :
    extCopyMap i K ι hmono w = toLex ((K.filter (· ≤ w)).sup (fun k => (ι k : WithBot A)),
      ((toLex (i, w) : I ×ₗ W) : WithBot (I ×ₗ W))) := by
  change extCopyMapFun i K ι w = _
  simp [extCopyMapFun, hw]

theorem extCopyMap_mem_range_extInl_iff {i : I} {K : Finset W} {ι : W → A}
    (hmono : ∀ a ∈ K, ∀ b ∈ K, a < b → ι a < ι b) {w : W} :
    extCopyMap i K ι hmono w ∈ Set.range (extInl : A ↪o ExtVert A I W) ↔ w ∈ K := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun hw => ⟨ι w, (extCopyMap_of_mem hmono hw).symm⟩⟩
  by_contra hw
  have h2 := congrArg (fun x => (ofLex x).2) ha
  rw [extInl_apply, extCopyMap_of_notMem hmono hw] at h2
  exact WithBot.bot_ne_coe h2

theorem range_extCopyMap_inter_range_extInl (i : I) (K : Finset W) (ι : W → A)
    (hmono : ∀ a ∈ K, ∀ b ∈ K, a < b → ι a < ι b) :
    Set.range (extCopyMap i K ι hmono) ∩ Set.range (extInl : A ↪o ExtVert A I W) =
      extInl '' (ι '' (K : Set W)) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨w, rfl⟩, hx⟩
    have hw := (extCopyMap_mem_range_extInl_iff hmono).mp hx
    rw [extCopyMap_of_mem hmono hw]
    exact ⟨ι w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w, extCopyMap_of_mem hmono hw⟩, Set.mem_range_self _⟩

theorem range_extCopyMap_inter_image_extInl (i : I) (K : Finset W) (ι : W → A)
    (hmono : ∀ a ∈ K, ∀ b ∈ K, a < b → ι a < ι b) (S : Set A) :
    Set.range (extCopyMap i K ι hmono) ∩ ((extInl : A ↪o ExtVert A I W) '' S) =
      (extInl : A ↪o ExtVert A I W) '' ((ι '' (K : Set W)) ∩ S) := by
  rw [← Set.inter_eq_self_of_subset_right
      (Set.image_subset_range (extInl : A ↪o ExtVert A I W) S),
    ← Set.inter_assoc, range_extCopyMap_inter_range_extInl,
    Set.image_inter (extInl : A ↪o ExtVert A I W).injective]

theorem range_extCopyMap_inter {i₁ i₂ : I} (hi : i₁ ≠ i₂)
    (K₁ K₂ : Finset W) (ι₁ ι₂ : W → A)
    (h₁ : ∀ a ∈ K₁, ∀ b ∈ K₁, a < b → ι₁ a < ι₁ b)
    (h₂ : ∀ a ∈ K₂, ∀ b ∈ K₂, a < b → ι₂ a < ι₂ b) :
    Set.range (extCopyMap i₁ K₁ ι₁ h₁) ∩ Set.range (extCopyMap i₂ K₂ ι₂ h₂) =
      (extInl : A ↪o ExtVert A I W) '' ((ι₁ '' (K₁ : Set W)) ∩ (ι₂ '' (K₂ : Set W))) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨w₁, rfl⟩, ⟨w₂, hw₂⟩⟩
    by_cases hk₁ : w₁ ∈ K₁
    · have hk₂ : w₂ ∈ K₂ := (extCopyMap_mem_range_extInl_iff h₂).mp
        ⟨ι₁ w₁, (hw₂.trans (extCopyMap_of_mem h₁ hk₁)).symm⟩
      rw [extCopyMap_of_mem h₁ hk₁] at hw₂ ⊢
      rw [extCopyMap_of_mem h₂ hk₂] at hw₂
      exact ⟨ι₁ w₁, ⟨⟨w₁, hk₁, rfl⟩, ⟨w₂, hk₂,
        ((extInl : A ↪o ExtVert A I W).injective hw₂.symm).symm⟩⟩, rfl⟩
    · have hk₂ : w₂ ∉ K₂ := fun hk₂ => hk₁ ((extCopyMap_mem_range_extInl_iff h₁).mp
        ⟨ι₂ w₂, (hw₂.symm.trans (extCopyMap_of_mem h₂ hk₂)).symm⟩)
      have h2 := congrArg (fun z => (ofLex z).2) hw₂.symm
      rw [extCopyMap_of_notMem h₁ hk₁, extCopyMap_of_notMem h₂ hk₂] at h2
      exact (hi (congrArg (fun z => (ofLex z).1) (WithBot.coe_injective h2))).elim
  · rintro ⟨_, ⟨⟨w₁, hk₁, rfl⟩, ⟨w₂, hk₂, hι⟩⟩, rfl⟩
    exact ⟨⟨w₁, extCopyMap_of_mem h₁ hk₁⟩,
      ⟨w₂, (extCopyMap_of_mem h₂ hk₂).trans (congrArg (extInl : A ↪o ExtVert A I W) hι)⟩⟩

end OrderExtension

end Papers.arxiv_2606_16955

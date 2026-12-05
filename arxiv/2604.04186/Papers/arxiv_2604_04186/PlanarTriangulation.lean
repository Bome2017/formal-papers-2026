module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.Combinatorics.SimpleGraph.Dart

/-!
# Combinatorial Planar Triangulations and `ZMod 2` Parity Helpers

Supporting module for `PlanarSeparator.lean`. Provides:
1. Permutation orbit helpers (`perm_zpow_fixed`, `perm_zpow_invariant`, `perm_zpow_mod_three`)
   and `ZMod 2` graph-parity lemmas (`even_card_perm_xor`, `acyclic_eq_bot_of_even_ncard`,
   `exists_sink_of_tree`, `walkGraph`, `walkGraph_ncard_zmod2`).
2. `planarMap_not_sameFace_symm`: in a `2`-connected planar map, no dart shares a face with its
   reverse.
3. `exists_planarMap_triangulation`: every `2`-connected finite Wagner-planar graph embeds as a
   spanning subgraph of a `2`-connected triangulation `(H, M : PlanarMap H)` with
   `(M.facePerm ^ 3) d = d` for every dart `d`.
4. `dart_eq_of_sameFace_and_symm`: in a `2`-connected simple triangulation on `≥ 4` vertices,
   every ordered pair of distinct faces shares at most one dart.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

section PermAndParity

variable {V α : Type*}

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma nat_cast_zmod2_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

lemma perm_zpow_fixed (σ : Equiv.Perm α) {a : α} (hfix : σ a = a) (k : ℤ) :
    (σ ^ k) a = a := by
  have hinv : σ⁻¹ a = a := σ.injective (by simp [hfix])
  refine Int.induction_on k (by simp) ?_ ?_
  · intro n ih
    rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
  · intro n ih
    rw [sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, hinv, ih]

lemma perm_zpow_prop_iff (σ : Equiv.Perm α) (P : α → Prop)
    (hstep : ∀ x : α, P (σ x) ↔ P x) (a : α) (k : ℤ) :
    P ((σ ^ k) a) ↔ P a := by
  have hinv : ∀ x : α, P (σ⁻¹ x) ↔ P x := fun x ↦ by
    have := (hstep (σ⁻¹ x)).symm
    simpa using this
  refine Int.induction_on k Iff.rfl ?_ ?_
  · intro n ih
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hstep]
    exact ih
  · intro n ih
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv]
    exact ih

lemma perm_zpow_eq_of_inv (σ : Equiv.Perm α) {β : Type*} (f : α → β)
    (hstep : ∀ x : α, f (σ x) = f x) (a : α) (k : ℤ) :
    f ((σ ^ k) a) = f a := by
  have hinv : ∀ x : α, f (σ⁻¹ x) = f x := fun x ↦ by
    have := (hstep (σ⁻¹ x)).symm
    simpa using this
  refine Int.induction_on k rfl ?_ ?_
  · intro n ih
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hstep, ih]
  · intro n ih
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]

lemma perm_zpow_mod_three (σ : Equiv.Perm α) {a : α} (h3 : (σ ^ 3) a = a) (k : ℤ) :
    (σ ^ k) a = a ∨ (σ ^ k) a = σ a ∨ (σ ^ k) a = (σ ^ 2) a := by
  have h3pow : ∀ q : ℤ, (σ ^ (3 * q)) a = a := fun q ↦ by
    rw [zpow_mul]
    have h3z : (σ ^ (3 : ℤ)) a = a := by simpa using h3
    exact perm_zpow_fixed (σ ^ (3 : ℤ)) h3z q
  have hdiv : 3 * (k / 3) + k % 3 = k := Int.mul_ediv_add_emod k 3
  have hmod0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  have hmod3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hsplit : (σ ^ k) a = (σ ^ (k % 3)) a := by
    calc (σ ^ k) a = (σ ^ (3 * (k / 3) + k % 3)) a := by rw [hdiv]
      _ = (σ ^ (k % 3) * σ ^ (3 * (k / 3))) a := by rw [add_comm, zpow_add]
      _ = (σ ^ (k % 3)) a := by rw [Equiv.Perm.mul_apply, h3pow (k / 3)]
  rw [hsplit]
  rcases hcases with h0 | h1 | h2
  · left; simp [h0]
  · right; left; simp [h1]
  · right; right; rw [h2]; rfl

/-- For any permutation `ρ` on a finite type `V` and any predicate `P : V → Prop`, the number of
elements `x : V` where `P x` disagrees with `P (ρ x)` is even. -/
lemma even_card_perm_xor [Fintype V] (ρ : Equiv.Perm V) (P : V → Prop) [DecidablePred P] :
    Even (Finset.univ.filter fun x : V ↦ ¬ (P x ↔ P (ρ x))).card := by
  rw [← nat_cast_zmod2_eq_zero_iff]
  let f : V → ZMod 2 := fun x ↦ if P x then 1 else 0
  have hterm : ∀ x : V,
      (if ¬ (P x ↔ P (ρ x)) then (1 : ZMod 2) else 0) = f x + f (ρ x) := by
    intro x
    by_cases h1 : P x <;> by_cases h2 : P (ρ x)
    · simp only [f, h1, h2, iff_self, not_true_eq_false, ↓reduceIte]
      exact (zmod2_add_self 1).symm
    · simp [f, h1, h2]
    · simp [f, h1, h2]
    · simp [f, h1, h2]
  have hsum : ((Finset.univ.filter fun x : V ↦ ¬ (P x ↔ P (ρ x))).card : ZMod 2) =
      ∑ x : V, (f x + f (ρ x)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with h
    · simpa [h] using hterm x
    · simpa [h] using hterm x
  rw [hsum, Finset.sum_add_distrib, Equiv.sum_comp ρ f]
  exact zmod2_add_self _

/-- Every finite acyclic simple graph in which every vertex has even degree (measured via
`(B.neighborSet v).ncard`) has no edges. -/
lemma acyclic_eq_bot_of_even_ncard [Finite V] (B : SimpleGraph V)
    (hacyc : B.IsAcyclic) (heven : ∀ v : V, Even (B.neighborSet v).ncard) : B = ⊥ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hne
  have hex : ∃ u v : V, B.Adj u v := by
    by_contra hno
    push Not at hno
    apply hne
    ext u v
    simp [hno u v]
  obtain ⟨u, v, huv⟩ := hex
  let C := B.connectedComponentMk u
  let BC : SimpleGraph C.supp := B.induce C.supp
  have hBC_conn : BC.Connected := by
    have : Nonempty C.supp := ⟨⟨u, (SimpleGraph.ConnectedComponent.mem_supp_iff C u).mpr rfl⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hx : B.connectedComponentMk x.1 = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C x.1).mp x.2
    have hy : B.connectedComponentMk y.1 = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C y.1).mp y.2
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (hx.trans hy.symm)
    refine ⟨w.induce C.supp fun z hz ↦ ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr (w.takeUntil z hz).reachable.symm).trans hx
  have hBC_acyc : BC.IsAcyclic := by
    intro x c hc
    have hmap : (c.map (SimpleGraph.Embedding.induce (G := B) C.supp).toHom).IsCycle :=
      SimpleGraph.Walk.IsCycle.map (SimpleGraph.Embedding.induce (G := B) C.supp).injective hc
    exact hacyc _ hmap
  have hBC_tree : BC.IsTree := ⟨hBC_conn, hBC_acyc⟩
  have hdeg_eq : ∀ x : C.supp, BC.degree x = (B.neighborSet x.1).ncard := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      Set.ncard_eq_toFinset_card (B.neighborSet x.1) (Set.toFinite _)]
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact (Set.toFinite _).mem_toFinset.mpr hy
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro w hw
      have hadj : B.Adj x.1 w := (Set.toFinite _).mem_toFinset.mp hw
      have hx : B.connectedComponentMk x.1 = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C x.1).mp x.2
      have hwC : w ∈ C.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hx
      exact ⟨⟨w, hwC⟩, (SimpleGraph.mem_neighborFinset BC x ⟨w, hwC⟩).mpr hadj, rfl⟩
  have hcard2 : 2 ≤ Fintype.card C.supp := by
    have huC : u ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C u).mpr rfl
    have hvC : v ∈ C.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.eq.mpr huv.reachable.symm
    have hne_uv : (⟨u, huC⟩ : C.supp) ≠ ⟨v, hvC⟩ := fun h ↦
      huv.ne (congrArg Subtype.val h)
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne_uv⟩
  have hdeg_ge2 : ∀ x : C.supp, 2 ≤ BC.degree x := by
    intro x
    have hev : Even (BC.degree x) := (hdeg_eq x).symm ▸ heven x.1
    have hpos : 0 < BC.degree x := by
      obtain ⟨y, hy⟩ : ∃ y : C.supp, y ≠ x := by
        obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card C.supp)
        by_cases hxa : x = a
        · exact ⟨b, hxa ▸ hab.symm⟩
        · exact ⟨a, Ne.symm hxa⟩
      obtain ⟨w⟩ := hBC_conn.preconnected x y
      cases w with
      | nil => exact (hy rfl).elim
      | @cons _ z _ hxz _ =>
        have hmem : z ∈ BC.neighborFinset x := (SimpleGraph.mem_neighborFinset BC x z).mpr hxz
        have := Finset.card_pos.mpr ⟨z, hmem⟩
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using this
    obtain ⟨k, hk⟩ := hev
    omega
  have hsum_lo : 2 * Fintype.card C.supp ≤ ∑ x : C.supp, BC.degree x := by
    calc 2 * Fintype.card C.supp
        = ∑ _x : C.supp, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ x : C.supp, BC.degree x := Finset.sum_le_sum fun x _ ↦ hdeg_ge2 x
  have hhand := BC.sum_degrees_eq_twice_card_edges
  have htree_e := hBC_tree.card_edgeFinset
  omega

/-- Every orientation of the edges of a finite tree has a sink (a vertex with no outgoing edge). -/
lemma exists_sink_of_tree [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (dir : V → V → Prop)
    (hsub : ∀ {u v : V}, dir u v → T.Adj u v)
    (hasym : ∀ {u v : V}, dir u v → ¬ dir v u) :
    ∃ s : V, ∀ v : V, ¬ dir s v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hno
  push Not at hno
  let outFin (u : V) : Finset V := Finset.univ.filter fun v ↦ dir u v
  have hout_pos : ∀ u : V, 1 ≤ (outFin u).card := by
    intro u
    obtain ⟨v, hv⟩ := hno u
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  let dirEdges : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ dir p.1 p.2
  have hsum_eq : ∑ u : V, (outFin u).card = dirEdges.card := by
    have h1 : dirEdges = (Finset.univ.sigma outFin).map
        ⟨fun x : Σ _ : V, V ↦ (x.1, x.2),
          fun a b h ↦ by
            cases a; cases b
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            dsimp at h1 h2; subst h1; subst h2; rfl⟩ := by
      ext ⟨u, v⟩
      simp only [dirEdges, outFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_sigma]
      constructor
      · intro h; exact ⟨⟨u, v⟩, h, rfl⟩
      · rintro ⟨⟨a, b⟩, h, heq⟩
        cases heq; exact h
    rw [h1, Finset.card_map, Finset.card_sigma]
  have hdir_le : dirEdges.card ≤ T.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p : V × V ↦ s(p.1, p.2)) ?_ ?_
    · intro p hp
      have hdp : dir p.1 p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      exact hsub hdp
    · intro p₁ hp₁ p₂ hp₂ heq
      have hd1 : dir p₁.1 p₁.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have hd2 : dir p₂.1 p₂.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hasym hd1 hd2).elim
  have hsum_ge : Fintype.card V ≤ ∑ u : V, (outFin u).card := by
    calc Fintype.card V
        = ∑ _u : V, 1 := by simp
      _ ≤ ∑ u : V, (outFin u).card := Finset.sum_le_sum fun u _ ↦ hout_pos u
  have htree_e := hT.card_edgeFinset
  omega

/-- Symmetric difference of two simple graphs has `ZMod 2` neighborhood cardinality equal to the sum
of their `ZMod 2` neighborhood cardinalities. -/
lemma ncard_symmDiff_zmod2 [Finite V] (G₁ G₂ : SimpleGraph V) (x : V) :
    let Δ : SimpleGraph V :=
      { Adj := fun u v ↦ (G₁.Adj u v ∧ ¬ G₂.Adj u v) ∨ (G₂.Adj u v ∧ ¬ G₁.Adj u v)
        symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h' ↦ h2 h'.symm⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h' ↦ h2 h'.symm⟩)⟩
        loopless := ⟨fun u h ↦ h.elim (fun h' ↦ G₁.loopless.irrefl u h'.1)
          (fun h' ↦ G₂.loopless.irrefl u h'.1)⟩ }
    ((Δ.neighborSet x).ncard : ZMod 2) =
      ((G₁.neighborSet x).ncard : ZMod 2) + ((G₂.neighborSet x).ncard : ZMod 2) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro Δ
  have hfilt : ∀ (H : SimpleGraph V),
      ((H.neighborSet x).ncard : ZMod 2) = ∑ y : V, if H.Adj x y then (1 : ZMod 2) else 0 := by
    intro H
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    have hset : (Set.toFinite (H.neighborSet x)).toFinset =
        Finset.univ.filter fun y ↦ H.Adj x y := by
      ext y; simp [SimpleGraph.mem_neighborSet]
    rw [hset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  rw [hfilt Δ, hfilt G₁, hfilt G₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h1 : G₁.Adj x y <;> by_cases h2 : G₂.Adj x y
  · simp only [Δ, h1, h2, not_true_eq_false, and_false, or_self, ↓reduceIte]
    exact (zmod2_add_self 1).symm
  · simp [Δ, h1, h2]
  · simp [Δ, h1, h2]
  · simp [Δ, h1, h2]

/-- Edge subgraph of a walk `p : G.Walk u v`. -/
def walkGraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : SimpleGraph V where
  Adj a b := s(a, b) ∈ p.edges
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl a (p.edges_subset_edgeSet h)⟩

lemma walkGraph_adj_iff {G : SimpleGraph V} {u v a b : V} (p : G.Walk u v) :
    (walkGraph p).Adj a b ↔ s(a, b) ∈ p.edges := by
  unfold walkGraph; rfl

/-- Parity of degrees in the edge graph of a trail `p : G.Walk u v`: odd precisely at the
endpoints `u, v` (or everywhere even if `u = v`). -/
lemma walkGraph_ncard_zmod2 [Finite V] [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsTrail) (x : V) :
    (((walkGraph p).neighborSet x).ncard : ZMod 2) =
      (if x = u then (1 : ZMod 2) else 0) + (if x = v then (1 : ZMod 2) else 0) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  induction p with
  | @nil a =>
    have hempty : (walkGraph (SimpleGraph.Walk.nil (G := G) (u := a))).neighborSet x = ∅ := by
      ext y; simp [SimpleGraph.mem_neighborSet, walkGraph_adj_iff]
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    exact (zmod2_add_self _).symm
  | @cons a b c hab q ih =>
    have hnd := hp.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    have hq_trail : q.IsTrail := ⟨hnd.2⟩
    have hdisj : s(a, b) ∉ q.edges := hnd.1
    have hfilt : ∀ (H : SimpleGraph V),
        ((H.neighborSet x).ncard : ZMod 2) = ∑ y : V, if H.Adj x y then (1 : ZMod 2) else 0 := by
      intro H
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      have hset : (Set.toFinite (H.neighborSet x)).toFinset =
          Finset.univ.filter fun y ↦ H.Adj x y := by
        ext y; simp [SimpleGraph.mem_neighborSet]
      rw [hset, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    have hdiff : (((walkGraph (.cons hab q)).neighborSet x).ncard : ZMod 2) =
        (((walkGraph q).neighborSet x).ncard : ZMod 2) +
          ((if x = a then (1 : ZMod 2) else 0) + (if x = b then (1 : ZMod 2) else 0)) := by
      rw [hfilt (walkGraph (.cons hab q)), hfilt (walkGraph q)]
      have hsingle : (if x = a then (1 : ZMod 2) else 0) + (if x = b then (1 : ZMod 2) else 0) =
          ∑ y : V, if s(x, y) = s(a, b) then (1 : ZMod 2) else 0 := by
        have hab_ne : a ≠ b := hab.ne
        have hstep : ∀ y : V, (s(x, y) = s(a, b)) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := fun y ↦
          Sym2.eq_iff
        by_cases hxa : x = a
        · subst hxa
          have hxb : x ≠ b := hab_ne
          simp only [↓reduceIte, hxb, add_zero]
          rw [Finset.sum_eq_single b]
          · simp
          · intro y _ hyb
            have : s(x, y) ≠ s(x, b) := by
              rw [Ne, hstep]; rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
              · exact hyb rfl
              · exact hxb h1
            simp [this]
          · intro hb; exact (hb (Finset.mem_univ _)).elim
        · by_cases hxb : x = b
          · subst hxb
            simp only [hxa, ↓reduceIte, zero_add]
            rw [Finset.sum_eq_single a]
            · simp [Sym2.eq_swap]
            · intro y _ hya
              have : s(x, y) ≠ s(a, x) := by
                rw [Ne, hstep]; rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
                · exact hxa h1
                · exact hya rfl
              simp [this]
            · intro ha; exact (ha (Finset.mem_univ _)).elim
          · simp only [hxa, hxb, ↓reduceIte, add_zero]
            symm
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have : s(x, y) ≠ s(a, b) := by
              rw [Ne, hstep]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hxa h1
              · exact hxb h1
            simp [this]
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases heq : s(x, y) = s(a, b)
      · simp [walkGraph_adj_iff, SimpleGraph.Walk.edges_cons, heq, hdisj]
      · simp [walkGraph_adj_iff, SimpleGraph.Walk.edges_cons, heq]
    rw [hdiff, ih hq_trail]
    have hbb : (if x = b then (1 : ZMod 2) else 0) + (if x = b then (1 : ZMod 2) else 0) = 0 :=
      zmod2_add_self _
    calc ((if x = b then (1 : ZMod 2) else 0) + (if x = c then (1 : ZMod 2) else 0)) +
          ((if x = a then (1 : ZMod 2) else 0) + (if x = b then (1 : ZMod 2) else 0))
        = ((if x = b then (1 : ZMod 2) else 0) + (if x = b then (1 : ZMod 2) else 0)) +
          ((if x = a then (1 : ZMod 2) else 0) + (if x = c then (1 : ZMod 2) else 0)) := by ring
      _ = (if x = a then (1 : ZMod 2) else 0) + (if x = c then (1 : ZMod 2) else 0) := by
          rw [hbb, zero_add]

/-- Handshaking card identity: the number of darts equals twice the number of undirected edges. -/
lemma card_dart_eq_twice_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card G.Dart = 2 * G.edgeFinset.card := by
  classical
  let e : G.Dart ≃ Σ v : V, G.neighborSet v :=
    { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩
      invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun d ↦ by cases d with | mk p h => cases p; rfl
      right_inv := fun p ↦ by rcases p with ⟨v, ⟨w, h⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hdeg : ∀ v : V, Fintype.card (G.neighborSet v) = G.degree v := fun v ↦
    SimpleGraph.card_neighborSet_eq_degree (G := G) (v := v)
  simp_rw [hdeg]
  exact G.sum_degrees_eq_twice_card_edges

end PermAndParity

section PlanarTriangulation

variable {V : Type*}

/-- In any `2`-connected planar map, no dart lies on the same face as its reverse. -/
lemma planarMap_not_sameFace_symm [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (M : SimpleGraph.PlanarMap H) (d : H.Dart) :
    ¬ M.SameFace d.symm d := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro hsame
  have hfst : (M.facePerm d).fst = d.symm.fst := by
    rw [M.facePerm_fst]; rfl
  have hsame' : M.SameFace (M.facePerm d) d.symm :=
    (M.sameFace_symm ⟨1, by simp⟩).trans hsame.symm
  have heq : M.facePerm d = d.symm := M.eq_of_sameFace_of_fst_eq h2 hsame' hfst
  have hrot_fix : M.rot d.symm = d.symm := by
    simpa [SimpleGraph.PlanarMap.facePerm_apply] using heq
  have hdeg : 2 ≤ H.degree d.snd := h2.two_le_degree_of_two d.snd
  have hcard : 2 ≤ Fintype.card {e : H.Dart // e.fst = d.snd} := by
    rw [Fintype.card_congr (H.dartFstEquivNeighborSet d.snd),
      SimpleGraph.card_neighborSet_eq_degree]
    exact hdeg
  obtain ⟨e₁, e₂, hne⟩ := Fintype.one_lt_card_iff.mp
    (by omega : 1 < Fintype.card {e : H.Dart // e.fst = d.snd})
  have hfix : ∀ e : H.Dart, e.fst = d.snd → e = d.symm := by
    intro e he
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d.symm e he.symm
    rw [perm_zpow_fixed M.rot hrot_fix k] at hk
    exact hk.symm
  exact hne (Subtype.ext ((hfix e₁.1 e₁.2).trans (hfix e₂.1 e₂.2).symm))

/-- Every `2`-connected finite Wagner-planar graph embeds as a spanning subgraph of a `2`-connected
combinatorial planar triangulation `(H, M)` in which every face has length `3`. -/
theorem exists_planarMap_triangulation [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hW : G.IsWagnerPlanar) :
    ∃ (H : SimpleGraph V) (M : SimpleGraph.PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (M.facePerm ^ 3) d = d := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨H₁, hGH₁, _, h2₁, ⟨M₁⟩⟩ :=
    SimpleGraph.exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2 hW
  obtain ⟨v₀⟩ := h2₁.nonempty
  have hdeg0 : 2 ≤ H₁.degree v₀ := h2₁.two_le_degree_of_two v₀
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < (H₁.neighborFinset v₀).card)
  let d₁ : H₁.Dart := ⟨(v₀, w₀), (SimpleGraph.mem_neighborFinset H₁ v₀ w₀).mp hw₀⟩
  -- Pass 1: triangulate all faces other than `d_out₂`.
  obtain ⟨H₂, M₂, d_out₂, hH₁₂, h2₂, _, _, _, htri₂⟩ :=
    SimpleGraph.exists_nearTriangulation h2₁ M₁ d₁
  have hnot_same : ¬ M₂.SameFace d_out₂.symm d_out₂ :=
    planarMap_not_sameFace_symm h2₂ M₂ d_out₂
  have hper₂ : (M₂.facePerm ^ 3) d_out₂.symm = d_out₂.symm := htri₂ d_out₂.symm hnot_same
  -- Every vertex on the face of `d_out₂.symm` is one of its `3` dart tails.
  let S₃ : Finset V :=
    {d_out₂.symm.fst, (M₂.facePerm d_out₂.symm).fst, ((M₂.facePerm ^ 2) d_out₂.symm).fst}
  have houter₂_sub : ∀ v : V, SimpleGraph.onOuter M₂ d_out₂.symm v → v ∈ S₃ := by
    intro v hv
    rw [SimpleGraph.onOuter_iff] at hv
    obtain ⟨e, ⟨k, hk⟩, rfl⟩ := hv
    rcases perm_zpow_mod_three M₂.facePerm hper₂ k with h0 | h1 | h2'
    · rw [← hk, h0]; simp [S₃]
    · rw [← hk, h1]; simp [S₃]
    · rw [← hk, h2']; simp [S₃]
  -- Pass 2: triangulate all faces other than `d_out₃` (which inherits `onOuter` of `d_out₂.symm`).
  obtain ⟨H₃, M₃, d_out₃, hH₂₃, h2₃, _, _, houter_iff, htri₃⟩ :=
    SimpleGraph.exists_nearTriangulation h2₂ M₂ d_out₂.symm
  refine ⟨H₃, M₃, hGH₁.trans (hH₁₂.trans hH₂₃), h2₃, ?_⟩
  have hper_out₃ : (M₃.facePerm ^ 3) d_out₃ = d_out₃ := by
    obtain ⟨m, hm3, hperm, _, hfst_inj, _, _⟩ := M₃.exists_faceCycle_enum h2₃ d_out₃
    have hS₃_card : S₃.card ≤ 3 := by
      calc S₃.card ≤ ({(M₂.facePerm d_out₂.symm).fst, ((M₂.facePerm ^ 2) d_out₂.symm).fst} :
            Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({((M₂.facePerm ^ 2) d_out₂.symm).fst} : Finset V).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hm_le : m ≤ S₃.card := by
      have h1 : (Finset.univ : Finset (Fin m)).card ≤ S₃.card := by
        refine Finset.card_le_card_of_injOn
          (fun i : Fin m ↦ ((M₃.facePerm ^ i.1) d_out₃).fst) ?_ ?_
        · intro i _
          rw [Finset.mem_coe]
          have hon3 : SimpleGraph.onOuter M₃ d_out₃ ((M₃.facePerm ^ i.1) d_out₃).fst := by
            rw [SimpleGraph.onOuter_iff]
            exact ⟨(M₃.facePerm ^ i.1) d_out₃, ⟨i.1, by simp⟩, rfl⟩
          exact houter₂_sub _ ((houter_iff _).mp hon3)
        · intro i _ j _ heq
          exact hfst_inj heq
      simpa using h1
    have hm_eq : m = 3 := by omega
    rwa [← hm_eq]
  intro d
  by_cases hsame : M₃.SameFace d d_out₃
  · obtain ⟨k, hk⟩ := hsame
    have hconj : (M₃.facePerm ^ 3) ((M₃.facePerm ^ k) d) =
        (M₃.facePerm ^ k) ((M₃.facePerm ^ 3) d) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, ← zpow_add,
        add_comm]
    apply (M₃.facePerm ^ k).injective
    rw [← hconj, hk, hper_out₃]
  · exact htri₃ d hsame

/-- In a `2`-connected simple planar triangulation on `≥ 4` vertices, two darts sharing both their
left face and their right face must be identical. -/
theorem dart_eq_of_sameFace_and_symm [Fintype V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (M : SimpleGraph.PlanarMap H)
    (htri : ∀ d : H.Dart, (M.facePerm ^ 3) d = d)
    (hcard4 : 4 ≤ Fintype.card V)
    {d₁ d₂ : H.Dart} (h1 : M.SameFace d₁ d₂) (h2f : M.SameFace d₁.symm d₂.symm) :
    d₁ = d₂ := by
  classical
  by_contra hne
  have hstep_or : d₂ = M.facePerm d₁ ∨ d₁ = M.facePerm d₂ := by
    obtain ⟨k, hk⟩ := h1
    rcases perm_zpow_mod_three M.facePerm (htri d₁) k with h0 | h1' | h2'
    · exact (hne (h0.symm.trans hk)).elim
    · exact Or.inl (hk.symm.trans h1')
    · right
      have hd2 : d₂ = (M.facePerm ^ 2) d₁ := hk.symm.trans h2'
      rw [hd2]
      have h3 : (M.facePerm ^ 3) d₁ = M.facePerm ((M.facePerm ^ 2) d₁) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [← h3, htri d₁]
  have hdeg2 : ∀ {e₁ e₂ : H.Dart}, e₂ = M.facePerm e₁ → M.SameFace e₁.symm e₂.symm →
      ∀ e : H.Dart, e.fst = e₁.snd → e = e₁.symm ∨ e = e₂ := by
    intro e₁ e₂ he₂ hs e he
    have hrot1 : M.rot e₁.symm = e₂ := by
      simpa [SimpleGraph.PlanarMap.facePerm_apply] using he₂.symm
    have hfst2 : (M.facePerm e₂.symm).fst = e₁.symm.fst := by
      rw [M.facePerm_fst]
      change e₂.fst = e₁.snd
      rw [he₂, M.facePerm_fst]
    have hsame2 : M.SameFace (M.facePerm e₂.symm) e₁.symm :=
      (M.sameFace_symm ⟨1, by simp⟩).trans hs.symm
    have hfp2 : M.facePerm e₂.symm = e₁.symm := M.eq_of_sameFace_of_fst_eq h2 hsame2 hfst2
    have hrot2 : M.rot e₂ = e₁.symm := by
      simpa [SimpleGraph.PlanarMap.facePerm_apply] using hfp2
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq e₁.symm e (by change e₁.snd = e.fst; exact he.symm)
    have hrot_inv1 : M.rot⁻¹ e₂ = e₁.symm := M.rot.injective (by simp [hrot1])
    have hrot_inv2 : M.rot⁻¹ e₁.symm = e₂ := M.rot.injective (by simp [hrot2])
    have hpair : ∀ m : ℤ, (M.rot ^ m) e₁.symm = e₁.symm ∨ (M.rot ^ m) e₁.symm = e₂ := fun m ↦
      Int.induction_on m (Or.inl (by simp))
        (fun n ih ↦ by
          rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hrot1
          · exact Or.inl hrot2)
        (fun n ih ↦ by
          have hstep' : (M.rot ^ (-(n : ℤ) - 1)) e₁.symm =
              M.rot⁻¹ ((M.rot ^ (-(n : ℤ))) e₁.symm) := by
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          rw [hstep']
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hrot_inv2
          · exact Or.inl hrot_inv1)
    rw [← hk]
    exact hpair k
  suffices hcontra : ∀ {e₁ e₂ : H.Dart}, e₂ = M.facePerm e₁ → M.SameFace e₁.symm e₂.symm → False by
    rcases hstep_or with h | h
    · exact hcontra h h2f
    · exact hcontra h h2f.symm
  intro e₁ e₂ he₂ hs
  let e₃ : H.Dart := M.facePerm e₂
  have he₁_eq : e₁ = M.facePerm e₃ := by
    have : M.facePerm e₃ = (M.facePerm ^ 3) e₁ := by
      simp [e₃, he₂, pow_succ', Equiv.Perm.mul_apply]
    rw [this, htri e₁]
  have hfp_e1s : M.facePerm e₁.symm = e₃.symm := by
    have hfp2 : M.facePerm e₂.symm = e₁.symm := by
      have hfst2 : (M.facePerm e₂.symm).fst = e₁.symm.fst := by
        rw [M.facePerm_fst]; change e₂.fst = e₁.snd; rw [he₂, M.facePerm_fst]
      exact M.eq_of_sameFace_of_fst_eq h2 ((M.sameFace_symm ⟨1, by simp⟩).trans hs.symm) hfst2
    have hf3 : M.facePerm (M.facePerm e₁.symm) = e₂.symm := by
      have : (M.facePerm ^ 3) e₂.symm = M.facePerm (M.facePerm (M.facePerm e₂.symm)) := by
        simp [pow_succ', Equiv.Perm.mul_apply]
      rw [htri e₂.symm, hfp2] at this
      exact this.symm
    have hfst_eq : (M.facePerm e₁.symm).fst = e₃.symm.fst := by
      rw [M.facePerm_fst]
      change e₁.fst = e₃.snd
      have : e₁.fst = (M.facePerm e₃).fst := congrArg (fun x : H.Dart ↦ x.fst) he₁_eq
      rwa [M.facePerm_fst] at this
    have hsnd_eq : (M.facePerm e₁.symm).snd = e₃.symm.snd := by
      have h1 : (M.facePerm (M.facePerm e₁.symm)).fst = (M.facePerm e₁.symm).snd :=
        M.facePerm_fst _
      rw [hf3] at h1
      change e₂.snd = (M.facePerm e₁.symm).snd at h1
      rw [← h1]
      change e₂.snd = e₃.fst
      exact (M.facePerm_fst e₂).symm
    apply SimpleGraph.Dart.ext
    exact Prod.ext hfst_eq hsnd_eq
  have hs23 : M.SameFace e₂.symm e₃.symm := hs.symm.trans (hfp_e1s ▸ ⟨1, by simp⟩)
  have hs31 : M.SameFace e₃.symm e₁.symm := hs23.symm.trans hs.symm
  let Tset : Finset V := {e₁.snd, e₂.snd, e₃.snd}
  have hTcard : Tset.card ≤ 3 := by
    calc Tset.card ≤ ({e₂.snd, e₃.snd} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({e₃.snd} : Finset V).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  have hclosed : ∀ x ∈ Tset, ∀ y : V, H.Adj x y → y ∈ Tset := by
    have he1_fst : e₁.fst = e₃.snd := by rw [he₁_eq, M.facePerm_fst]
    have he2_fst : e₂.fst = e₁.snd := by rw [he₂, M.facePerm_fst]
    have he3_fst : e₃.fst = e₂.snd := M.facePerm_fst e₂
    intro x hx y hxy
    let e : H.Dart := ⟨(x, y), hxy⟩
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · rcases hdeg2 he₂ hs e rfl with h | h
      · have : y = e₁.fst := congrArg (fun d : H.Dart ↦ d.snd) h
        exact Or.inr (Or.inr (this.trans he1_fst))
      · exact Or.inr (Or.inl (congrArg (fun d : H.Dart ↦ d.snd) h))
    · rcases hdeg2 rfl hs23 e rfl with h | h
      · have : y = e₂.fst := congrArg (fun d : H.Dart ↦ d.snd) h
        exact Or.inl (this.trans he2_fst)
      · exact Or.inr (Or.inr (congrArg (fun d : H.Dart ↦ d.snd) h))
    · rcases hdeg2 he₁_eq hs31 e rfl with h | h
      · have : y = e₃.fst := congrArg (fun d : H.Dart ↦ d.snd) h
        exact Or.inr (Or.inl (this.trans he3_fst))
      · exact Or.inl (congrArg (fun d : H.Dart ↦ d.snd) h)
  have hall : ∀ y : V, y ∈ Tset := by
    intro y
    obtain ⟨w⟩ := (h2.connected (by norm_num)).preconnected e₁.snd y
    have hmem : ∀ {a b : V} (p : H.Walk a b), a ∈ Tset → b ∈ Tset := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h _ ih => intro ha; exact ih (hclosed _ ha _ h)
    exact hmem w (by simp [Tset])
  have hle3 : Fintype.card V ≤ 3 := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ Tset.card := Finset.card_le_card fun y _ ↦ hall y
      _ ≤ 3 := hTcard
  omega

end PlanarTriangulation

end Papers.arxiv_2604_04186

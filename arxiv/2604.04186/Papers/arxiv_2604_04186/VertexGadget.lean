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

public import Papers.arxiv_2604_04186.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Vertex Steiner Gadget (Lemma 1)

Formalizes Section 4, Lemma 1 (`lem:vertexGadget`) of Bhore–Chang–Conroy–Filtser–Oh–Wein–Zheng,
*"DAG Covers for Structured Graphs: The Steiner Point Effect"* (`arXiv:2604.04186`), together with
its subset-restricted variant `vertexGadgetOn` (used in both Theorem 3 and Theorem 4) and the
disjoint-Steiner union theorem establishing DAG-ness, domination, and edge-count bounds.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

open scoped ENNReal

universe u

section SortedSubset

variable {V : Type u} [Fintype V]

/-- Elements of `A ⊆ V` sorted in increasing order of the bijection `σ : V ≃ Fin (Fintype.card V)`.
-/
noncomputable def sortedSubset (A : Finset V) (σ : V ≃ Fin (Fintype.card V)) : List V := by
  classical
  exact ((List.finRange (Fintype.card V)).map σ.symm).filter fun v ↦ decide (v ∈ A)

lemma sortedSubset_nodup (A : Finset V) (σ : V ≃ Fin (Fintype.card V)) :
    (sortedSubset A σ).Nodup := by
  classical
  unfold sortedSubset
  exact ((List.nodup_finRange _).map σ.symm.injective).filter _

lemma mem_sortedSubset_iff (A : Finset V) (σ : V ≃ Fin (Fintype.card V)) (v : V) :
    v ∈ sortedSubset A σ ↔ v ∈ A := by
  classical
  unfold sortedSubset
  simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨σ v, σ.symm_apply_apply v⟩, h⟩⟩

lemma length_sortedSubset (A : Finset V) (σ : V ≃ Fin (Fintype.card V)) :
    (sortedSubset A σ).length = A.card := by
  classical
  have h1 : (sortedSubset A σ).toFinset = A := by
    ext v
    simp [List.mem_toFinset, mem_sortedSubset_iff]
  calc (sortedSubset A σ).length
      = (sortedSubset A σ).toFinset.card :=
        (List.toFinset_card_of_nodup (sortedSubset_nodup A σ)).symm
    _ = A.card := congrArg Finset.card h1

lemma sortedSubset_strictMono (A : Finset V) (σ : V ≃ Fin (Fintype.card V))
    {i j : ℕ} (hi : i < (sortedSubset A σ).length) (hj : j < (sortedSubset A σ).length)
    (hij : i < j) :
    σ ((sortedSubset A σ)[i]'hi) < σ ((sortedSubset A σ)[j]'hj) := by
  classical
  have hpair : (sortedSubset A σ).Pairwise (fun a b ↦ σ a < σ b) := by
    unfold sortedSubset
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_map]
    have hfr : (List.finRange (Fintype.card V)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp [Fin.lt_def, hab]
    exact hfr.imp fun h ↦ by simpa using h
  exact (List.pairwise_iff_getElem.mp hpair) i j hi hj hij

end SortedSubset

section VertexGadget

variable {V : Type u} [Fintype V]

/-- Subset-restricted vertex Steiner gadget `D_x` on `A ⊆ V` with respect to total order
`σ : V ≃ Fin (Fintype.card V)` and center `x : V` (Lemma 1 and Section 5).
Vertices are `V ⊕ Fin (sortedSubset A σ).length`, with `|A|` Steiner points `u_0, ..., u_{|A|-1}`
and at most `3 |A|` edges:
- `(u_i, u_{i+1})` of weight `0`,
- `(u_i, a_i)` of weight `d_G(x, a_i)` when `x ⇝_G a_i`,
- `(a_i, u_{i+1})` of weight `d_G(a_i, x)` when `a_i ⇝_G x`. -/
noncomputable def vertexGadgetOn (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) :
    WeightedDigraph (V ⊕ Fin (sortedSubset A σ).length) where
  Adj p q := match p, q with
    | .inl _, .inl _ => False
    | .inr i, .inr j => j.1 = i.1 + 1
    | .inr i, .inl v => (sortedSubset A σ)[i.1] = v ∧ G.Reachable x v
    | .inl v, .inr j =>
        ∃ i : Fin (sortedSubset A σ).length,
          j.1 = i.1 + 1 ∧ (sortedSubset A σ)[i.1] = v ∧ G.Reachable v x
  loopless p := match p with
    | .inl _ => fun h ↦ h
    | .inr i => by dsimp; omega
  weight p q := match p, q with
    | .inl _, .inl _ => 0
    | .inr _, .inr _ => 0
    | .inr _, .inl v => (G.dist x v).toReal
    | .inl v, .inr _ => (G.dist v x).toReal
  weight_nonneg {p q} _ := match p, q with
    | .inl _, .inl _ => le_rfl
    | .inr _, .inr _ => le_rfl
    | .inr _, .inl _ => ENNReal.toReal_nonneg
    | .inl _, .inr _ => ENNReal.toReal_nonneg

lemma vertexGadgetOn_noVV (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) (u v : V) :
    ¬ (vertexGadgetOn G A σ x).Adj (.inl u) (.inl v) := by
  unfold vertexGadgetOn; exact fun h ↦ h

lemma vertexGadgetOn_adj_inr_inr (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) (i j : Fin (sortedSubset A σ).length) :
    (vertexGadgetOn G A σ x).Adj (.inr i) (.inr j) ↔ j.1 = i.1 + 1 := by
  unfold vertexGadgetOn; rfl

lemma vertexGadgetOn_adj_inr_inl (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) (i : Fin (sortedSubset A σ).length) (v : V) :
    (vertexGadgetOn G A σ x).Adj (.inr i) (.inl v) ↔
      (sortedSubset A σ)[i.1] = v ∧ G.Reachable x v := by
  unfold vertexGadgetOn; rfl

lemma vertexGadgetOn_adj_inl_inr (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) (v : V) (j : Fin (sortedSubset A σ).length) :
    (vertexGadgetOn G A σ x).Adj (.inl v) (.inr j) ↔
      ∃ i : Fin (sortedSubset A σ).length,
        j.1 = i.1 + 1 ∧ (sortedSubset A σ)[i.1] = v ∧ G.Reachable v x := by
  unfold vertexGadgetOn; rfl

lemma vertexGadgetOn_weight_inr_inr (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) (i j : Fin (sortedSubset A σ).length) :
    (vertexGadgetOn G A σ x).weight (.inr i) (.inr j) = 0 := by
  unfold vertexGadgetOn; rfl

lemma vertexGadgetOn_weight_inr_inl (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) (i : Fin (sortedSubset A σ).length) (v : V) :
    (vertexGadgetOn G A σ x).weight (.inr i) (.inl v) = (G.dist x v).toReal := by
  unfold vertexGadgetOn; rfl

lemma vertexGadgetOn_weight_inl_inr (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) (v : V) (j : Fin (sortedSubset A σ).length) :
    (vertexGadgetOn G A σ x).weight (.inl v) (.inr j) = (G.dist v x).toReal := by
  unfold vertexGadgetOn; rfl

/-- Global integer rank function for `vertexGadgetOn G A σ x`:
original vertex `v` gets `2 * σ v + 1`, Steiner point `i` gets `2 * σ a_i`. -/
noncomputable def gadgetRank (A : Finset V) (σ : V ≃ Fin (Fintype.card V)) :
    V ⊕ Fin (sortedSubset A σ).length → ℕ
  | .inl v => 2 * (σ v).1 + 1
  | .inr i => 2 * (σ ((sortedSubset A σ)[i.1])).1

lemma gadgetRank_strictMono (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V)
    {p q : V ⊕ Fin (sortedSubset A σ).length}
    (h : (vertexGadgetOn G A σ x).Adj p q) :
    gadgetRank A σ p < gadgetRank A σ q := by
  cases p with
  | inl u => cases q with
    | inl v => exact False.elim (vertexGadgetOn_noVV G A σ x u v h)
    | inr j =>
      rcases (vertexGadgetOn_adj_inl_inr G A σ x u j).mp h with ⟨i, hj, rfl, _⟩
      have hlt : σ ((sortedSubset A σ)[i.1]) < σ ((sortedSubset A σ)[j.1]) :=
        sortedSubset_strictMono A σ i.2 j.2 (by omega)
      have hlt' : (σ ((sortedSubset A σ)[i.1])).1 < (σ ((sortedSubset A σ)[j.1])).1 := hlt
      simp only [gadgetRank]
      omega
  | inr i => cases q with
    | inl v =>
      rcases (vertexGadgetOn_adj_inr_inl G A σ x i v).mp h with ⟨rfl, _⟩
      simp only [gadgetRank]
      omega
    | inr j =>
      have hj : j.1 = i.1 + 1 := (vertexGadgetOn_adj_inr_inr G A σ x i j).mp h
      have hlt : σ ((sortedSubset A σ)[i.1]) < σ ((sortedSubset A σ)[j.1]) :=
        sortedSubset_strictMono A σ i.2 j.2 (by omega)
      have hlt' : (σ ((sortedSubset A σ)[i.1])).1 < (σ ((sortedSubset A σ)[j.1])).1 := hlt
      simp only [gadgetRank]
      omega

theorem vertexGadgetOn_isDAG (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) :
    (vertexGadgetOn G A σ x).IsDAG :=
  WeightedDigraph.isDAG_of_rank (gadgetRank A σ)
    (fun _ _ h ↦ gadgetRank_strictMono G A σ x h)

/-- `vertexGadgetOn G A σ x` dominates `G` on all pairs `u, v ∈ V`. -/
theorem vertexGadgetOn_dominating (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) (u v : V) :
    G.dist u v ≤ (vertexGadgetOn G A σ x).dist (.inl u) (.inl v) := by
  refine WeightedDigraph.le_dist_iff.mpr fun p ↦ ?_
  cases p with
  | nil => simp
  | @cons _ mid _ hstep rest =>
    cases mid with
    | inl w => exact False.elim (vertexGadgetOn_noVV G A σ x u w hstep)
    | inr j =>
      rcases (vertexGadgetOn_adj_inl_inr G A σ x u j).mp hstep with ⟨i, _, rfl, hreach_ux⟩
      have htail : ∀ {a b : V ⊕ Fin (sortedSubset A σ).length}
          (q : (vertexGadgetOn G A σ x).DWalk a b) (v₀ : V),
          a ≠ .inl v₀ → b = .inl v₀ → G.dist x v₀ ≤ q.walkWeight := by
        intro a b q
        induction q with
        | nil =>
          intro v₀ hne heq
          exact (hne heq).elim
        | @cons a₁ a₂ a₃ h₁₂ q' ih =>
          intro v₀ _ heq
          subst heq
          rw [WeightedDigraph.DWalk.walkWeight_cons]
          by_cases ha₂ : a₂ = .inl v₀
          · subst ha₂
            cases a₁ with
            | inl w => exact False.elim (vertexGadgetOn_noVV G A σ x w v₀ h₁₂)
            | inr k =>
              rcases (vertexGadgetOn_adj_inr_inl G A σ x k v₀).mp h₁₂ with ⟨_, hreach_xv⟩
              rw [vertexGadgetOn_weight_inr_inl,
                ENNReal.ofReal_toReal (WeightedDigraph.dist_ne_top_iff.mpr hreach_xv)]
              exact le_self_add
          · exact (ih v₀ ha₂ rfl).trans le_add_self
      have h2 : G.dist x v ≤ rest.walkWeight := htail rest v (by simp) rfl
      rw [WeightedDigraph.DWalk.walkWeight_cons, vertexGadgetOn_weight_inl_inr,
        ENNReal.ofReal_toReal (WeightedDigraph.dist_ne_top_iff.mpr hreach_ux)]
      exact (G.dist_triangle _ x v).trans (add_le_add le_rfl h2)

/-- Zero-weight chain walk from Steiner point `i` to Steiner point `j` for `i ≤ j`. -/
private lemma exists_steiner_chain_walk (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V)
    {i j : Fin (sortedSubset A σ).length} (hij : i ≤ j) :
    ∃ p : (vertexGadgetOn G A σ x).DWalk (.inr i) (.inr j), p.walkWeight = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d := ⟨j.1 - i.1, by omega⟩
  induction d generalizing j with
  | zero =>
    have heq : j = i := Fin.ext (by omega)
    subst heq
    exact ⟨.nil, by simp⟩
  | succ d' ih =>
    have hj' : i.1 + d' < (sortedSubset A σ).length := by omega
    obtain ⟨p, hp⟩ := ih (j := ⟨i.1 + d', hj'⟩) (by simp [Fin.le_def]) rfl
    have hadj : (vertexGadgetOn G A σ x).Adj (.inr ⟨i.1 + d', hj'⟩) (.inr j) :=
      (vertexGadgetOn_adj_inr_inr G A σ x _ _).mpr (by omega)
    refine ⟨p.append (.cons hadj .nil), ?_⟩
    rw [WeightedDigraph.DWalk.walkWeight_append, hp, WeightedDigraph.DWalk.walkWeight_cons,
      WeightedDigraph.DWalk.walkWeight_nil, vertexGadgetOn_weight_inr_inr, ENNReal.ofReal_zero]
    simp

/-- For every `u, v ∈ A` with `σ u < σ v`, `vertexGadgetOn G A σ x` achieves distance at most
`d_G(u, x) + d_G(x, v)` (Lemma 1). -/
theorem vertexGadgetOn_dist_le (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) (huv : σ u < σ v) :
    (vertexGadgetOn G A σ x).dist (.inl u) (.inl v) ≤ G.dist u x + G.dist x v := by
  by_cases h1 : G.Reachable u x
  · by_cases h2 : G.Reachable x v
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_sortedSubset_iff A σ u).mpr hu)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_sortedSubset_iff A σ v).mpr hv)
      have hij : i < j := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hji
        · exact lt_irrefl _ huv
        · exact lt_asymm huv (sortedSubset_strictMono A σ hj hi hji)
      have hi1 : i + 1 < (sortedSubset A σ).length := by omega
      have hstep1 : (vertexGadgetOn G A σ x).Adj
          (.inl (sortedSubset A σ)[i]) (.inr ⟨i + 1, hi1⟩) :=
        (vertexGadgetOn_adj_inl_inr G A σ x _ _).mpr ⟨⟨i, hi⟩, rfl, rfl, h1⟩
      obtain ⟨pchain, hpchain⟩ := exists_steiner_chain_walk G A σ x
        (i := ⟨i + 1, hi1⟩) (j := ⟨j, hj⟩) (by simp [Fin.le_def]; omega)
      have hstep2 : (vertexGadgetOn G A σ x).Adj
          (.inr ⟨j, hj⟩) (.inl (sortedSubset A σ)[j]) :=
        (vertexGadgetOn_adj_inr_inl G A σ x _ _).mpr ⟨rfl, h2⟩
      let walk : (vertexGadgetOn G A σ x).DWalk
          (.inl (sortedSubset A σ)[i]) (.inl (sortedSubset A σ)[j]) :=
        .cons hstep1 (pchain.append (.cons hstep2 .nil))
      have hwt := (vertexGadgetOn G A σ x).dist_le_walkWeight walk
      have hcalc : walk.walkWeight = G.dist ((sortedSubset A σ)[i]) x +
          G.dist x ((sortedSubset A σ)[j]) := by
        dsimp only [walk]
        rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_append,
          hpchain, WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_nil,
          add_zero, zero_add, vertexGadgetOn_weight_inl_inr, vertexGadgetOn_weight_inr_inl,
          ENNReal.ofReal_toReal (WeightedDigraph.dist_ne_top_iff.mpr h1),
          ENNReal.ofReal_toReal (WeightedDigraph.dist_ne_top_iff.mpr h2)]
      rwa [hcalc] at hwt
    · rw [WeightedDigraph.dist_eq_top_iff.mpr h2, add_top]; exact le_top
  · rw [WeightedDigraph.dist_eq_top_iff.mpr h1, top_add]; exact le_top

/-- Edge count of `vertexGadgetOn G A σ x` is at most `3 * A.card` (Lemma 1). -/
theorem vertexGadgetOn_edge_ncard_le (G : WeightedDigraph V) (A : Finset V)
    (σ : V ≃ Fin (Fintype.card V)) (x : V) :
    let D := vertexGadgetOn G A σ x
    ({e : (V ⊕ Fin (sortedSubset A σ).length) × (V ⊕ Fin (sortedSubset A σ).length) |
      D.Adj e.1 e.2}).ncard ≤ 3 * A.card := by
  classical
  intro D
  let m := (sortedSubset A σ).length
  have hm : m = A.card := length_sortedSubset A σ
  let f1 : Fin m → (V ⊕ Fin m) × (V ⊕ Fin m) := fun i ↦
    if h : i.1 + 1 < m then (.inr i, .inr ⟨i.1 + 1, h⟩) else (.inr i, .inr i)
  let f2 : Fin m → (V ⊕ Fin m) × (V ⊕ Fin m) := fun i ↦
    (.inr i, .inl (sortedSubset A σ)[i.1])
  let f3 : Fin m → (V ⊕ Fin m) × (V ⊕ Fin m) := fun i ↦
    if h : i.1 + 1 < m then (.inl (sortedSubset A σ)[i.1], .inr ⟨i.1 + 1, h⟩)
    else (.inr i, .inr i)
  let S : Finset ((V ⊕ Fin m) × (V ⊕ Fin m)) :=
    (Finset.univ.image f1) ∪ (Finset.univ.image f2) ∪ (Finset.univ.image f3)
  have hsub : {e : (V ⊕ Fin m) × (V ⊕ Fin m) | D.Adj e.1 e.2} ⊆ (S : Set _) := by
    rintro ⟨p, q⟩ hadj
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range]
    cases p with
    | inl u => cases q with
      | inl v => exact False.elim (vertexGadgetOn_noVV G A σ x u v hadj)
      | inr j =>
        rcases (vertexGadgetOn_adj_inl_inr G A σ x u j).mp hadj with ⟨i, hj, rfl, _⟩
        refine Or.inr ⟨i, ?_⟩
        have hi1 : i.1 + 1 < m := by omega
        simp only [f3, hi1, ↓reduceDIte]
        exact Prod.ext rfl (congrArg Sum.inr (Fin.ext hj.symm))
    | inr i => cases q with
      | inl v =>
        rcases (vertexGadgetOn_adj_inr_inl G A σ x i v).mp hadj with ⟨rfl, _⟩
        exact Or.inl (Or.inr ⟨i, rfl⟩)
      | inr j =>
        have hj : j.1 = i.1 + 1 := (vertexGadgetOn_adj_inr_inr G A σ x i j).mp hadj
        have hi1 : i.1 + 1 < m := by omega
        refine Or.inl (Or.inl ⟨i, ?_⟩)
        simp only [f1, hi1, ↓reduceDIte]
        exact Prod.ext rfl (congrArg Sum.inr (Fin.ext hj.symm))
  have hcardS : S.card ≤ 3 * m := by
    have h1 : (Finset.univ.image f1).card ≤ m :=
      (Finset.card_image_le).trans (by simp)
    have h2 : (Finset.univ.image f2).card ≤ m :=
      (Finset.card_image_le).trans (by simp)
    have h3 : (Finset.univ.image f3).card ≤ m :=
      (Finset.card_image_le).trans (by simp)
    have hu1 : ((Finset.univ.image f1) ∪ (Finset.univ.image f2)).card ≤
        (Finset.univ.image f1).card + (Finset.univ.image f2).card := Finset.card_union_le _ _
    have hu2 : S.card ≤ ((Finset.univ.image f1) ∪ (Finset.univ.image f2)).card +
        (Finset.univ.image f3).card := Finset.card_union_le _ _
    omega
  calc ({e : (V ⊕ Fin m) × (V ⊕ Fin m) | D.Adj e.1 e.2}).ncard
      ≤ (S : Set _).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet S)
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ 3 * m := hcardS
    _ = 3 * A.card := by rw [hm]

/-- **Disjoint Steiner union of vertex gadgets**:
For any finite family of pairs `(A k, x k)` (`k : ι`) sharing a common vertex ordering `σ`, the
disjoint Steiner union `D_σ = ⋃_k vertexGadgetOn G (A k) σ (x k)` is:
1. a DAG,
2. dominating `G` on all pairs `(u, v)`,
3. attaining `d_{D_σ}(u, v) ≤ d_G(u, x k) + d_G(x k, v)` whenever `u, v ∈ A k` and `σ u < σ v`,
4. having total edge count at most `3 * ∑ k, (A k).card`. -/
noncomputable def gadgetUnion (G : WeightedDigraph V) {ι : Type*}
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V) :
    WeightedDigraph (V ⊕ Σ k : ι, Fin (sortedSubset (A k) σ).length) :=
  WeightedDigraph.disjointSteinerUnion fun k ↦ vertexGadgetOn G (A k) σ (x k)

lemma gadgetUnion_adj_inl_inl (G : WeightedDigraph V) {ι : Type*}
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V) (u v : V) :
    ¬ (gadgetUnion G A σ x).Adj (.inl u) (.inl v) := by
  unfold gadgetUnion
  rw [WeightedDigraph.disjointSteinerUnion_adj_inl_inl]
  rintro ⟨k, hk⟩
  exact vertexGadgetOn_noVV G (A k) σ (x k) u v hk

lemma gadgetUnion_adj_inl_inr (G : WeightedDigraph V) {ι : Type*}
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V)
    (u : V) (k : ι) (j : Fin (sortedSubset (A k) σ).length) :
    (gadgetUnion G A σ x).Adj (.inl u) (.inr ⟨k, j⟩) ↔
      (vertexGadgetOn G (A k) σ (x k)).Adj (.inl u) (.inr j) := by
  unfold gadgetUnion
  exact WeightedDigraph.disjointSteinerUnion_adj_inl_inr
    (fun k ↦ vertexGadgetOn G (A k) σ (x k)) u k j

lemma gadgetUnion_adj_inr_inl (G : WeightedDigraph V) {ι : Type*}
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V)
    (k : ι) (i : Fin (sortedSubset (A k) σ).length) (v : V) :
    (gadgetUnion G A σ x).Adj (.inr ⟨k, i⟩) (.inl v) ↔
      (vertexGadgetOn G (A k) σ (x k)).Adj (.inr i) (.inl v) := by
  unfold gadgetUnion
  exact WeightedDigraph.disjointSteinerUnion_adj_inr_inl
    (fun k ↦ vertexGadgetOn G (A k) σ (x k)) k i v

lemma gadgetUnion_adj_inr_inr (G : WeightedDigraph V) {ι : Type*}
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V)
    (k₁ k₂ : ι) (i : Fin (sortedSubset (A k₁) σ).length)
    (j : Fin (sortedSubset (A k₂) σ).length) :
    (gadgetUnion G A σ x).Adj (.inr ⟨k₁, i⟩) (.inr ⟨k₂, j⟩) ↔
      ∃ hk : k₁ = k₂, (vertexGadgetOn G (A k₁) σ (x k₁)).Adj (.inr i) (.inr (hk ▸ j)) := by
  unfold gadgetUnion
  exact WeightedDigraph.disjointSteinerUnion_adj_inr_inr
    (fun k ↦ vertexGadgetOn G (A k) σ (x k)) k₁ k₂ i j

theorem gadgetUnion_isDAG (G : WeightedDigraph V) {ι : Type*}
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V) :
    (gadgetUnion G A σ x).IsDAG := by
  let rk : V ⊕ (Σ k : ι, Fin (sortedSubset (A k) σ).length) → ℕ
    | .inl v => 2 * (σ v).1 + 1
    | .inr ⟨k, i⟩ => 2 * (σ ((sortedSubset (A k) σ)[i.1])).1
  refine WeightedDigraph.isDAG_of_rank rk fun p q hadj ↦ ?_
  cases p with
  | inl u => cases q with
    | inl v => exact False.elim (gadgetUnion_adj_inl_inl G A σ x u v hadj)
    | inr ki =>
      rcases ki with ⟨k, j⟩
      exact gadgetRank_strictMono G (A k) σ (x k) (p := .inl u) (q := .inr j)
        ((gadgetUnion_adj_inl_inr G A σ x u k j).mp hadj)
  | inr ki => cases q with
    | inl v =>
      rcases ki with ⟨k, i⟩
      exact gadgetRank_strictMono G (A k) σ (x k) (p := .inr i) (q := .inl v)
        ((gadgetUnion_adj_inr_inl G A σ x k i v).mp hadj)
    | inr kj =>
      rcases ki with ⟨k₁, i⟩
      rcases kj with ⟨k₂, j⟩
      rcases (gadgetUnion_adj_inr_inr G A σ x k₁ k₂ i j).mp hadj with ⟨rfl, h'⟩
      exact gadgetRank_strictMono G (A k₁) σ (x k₁) (p := .inr i) (q := .inr j) h'

theorem gadgetUnion_dominating (G : WeightedDigraph V) {ι : Type*}
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V) (u v : V) :
    G.dist u v ≤ (gadgetUnion G A σ x).dist (.inl u) (.inl v) := by
  unfold gadgetUnion
  exact WeightedDigraph.dist_le_disjointSteinerUnion G
    (fun k ↦ vertexGadgetOn G (A k) σ (x k))
    (fun k ↦ vertexGadgetOn_dominating G (A k) σ (x k))
    (fun k ↦ vertexGadgetOn_noVV G (A k) σ (x k)) u v

theorem gadgetUnion_dist_le (G : WeightedDigraph V) {ι : Type*}
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V)
    (k : ι) {u v : V} (hu : u ∈ A k) (hv : v ∈ A k) (huv : σ u < σ v) :
    (gadgetUnion G A σ x).dist (.inl u) (.inl v) ≤ G.dist u (x k) + G.dist (x k) v := by
  unfold gadgetUnion
  exact (WeightedDigraph.disjointSteinerUnion_dist_le
    (fun k ↦ vertexGadgetOn G (A k) σ (x k))
    (fun k ↦ vertexGadgetOn_noVV G (A k) σ (x k)) k u v).trans
    (vertexGadgetOn_dist_le G (A k) σ (x k) hu hv huv)

theorem gadgetUnion_edge_ncard_le (G : WeightedDigraph V) {ι : Type*} [Fintype ι]
    (A : ι → Finset V) (σ : V ≃ Fin (Fintype.card V)) (x : ι → V) :
    let D := gadgetUnion G A σ x
    let W := V ⊕ Σ k : ι, Fin (sortedSubset (A k) σ).length
    ({e : W × W | D.Adj e.1 e.2}).ncard ≤ 3 * ∑ k : ι, (A k).card := by
  classical
  intro D W
  let liftEdge : (k : ι) →
      (V ⊕ Fin (sortedSubset (A k) σ).length) × (V ⊕ Fin (sortedSubset (A k) σ).length) →
      W × W :=
    fun k e ↦ (Sum.map id (Sigma.mk k) e.1, Sum.map id (Sigma.mk k) e.2)
  let Ek (k : ι) : Set (W × W) :=
    liftEdge k '' {e | (vertexGadgetOn G (A k) σ (x k)).Adj e.1 e.2}
  have hcov : {e : W × W | D.Adj e.1 e.2} ⊆ ⋃ k : ι, Ek k := by
    rintro ⟨p, q⟩ hadj
    rw [Set.mem_iUnion]
    cases p with
    | inl u => cases q with
      | inl v => exact False.elim (gadgetUnion_adj_inl_inl G A σ x u v hadj)
      | inr kj =>
        rcases kj with ⟨k, j⟩
        exact ⟨k, (.inl u, .inr j), (gadgetUnion_adj_inl_inr G A σ x u k j).mp hadj, rfl⟩
    | inr ki => cases q with
      | inl v =>
        rcases ki with ⟨k, i⟩
        exact ⟨k, (.inr i, .inl v), (gadgetUnion_adj_inr_inl G A σ x k i v).mp hadj, rfl⟩
      | inr kj =>
        rcases ki with ⟨k₁, i⟩
        rcases kj with ⟨k₂, j⟩
        rcases (gadgetUnion_adj_inr_inr G A σ x k₁ k₂ i j).mp hadj with ⟨rfl, h'⟩
        exact ⟨k₁, (.inr i, .inr j), h', rfl⟩
  have hfin_k : ∀ k : ι, (Ek k).Finite := fun k ↦ (Set.toFinite _).image _
  have hcard_k : ∀ k : ι, (Ek k).ncard ≤ 3 * (A k).card := fun k ↦
    (Set.ncard_image_le (Set.toFinite _)).trans (vertexGadgetOn_edge_ncard_le G (A k) σ (x k))
  have hunion : (⋃ k : ι, Ek k).ncard ≤ ∑ k : ι, (Ek k).ncard := by
    have hEq : (⋃ k : ι, Ek k) = ⋃ k ∈ (Finset.univ : Finset ι), Ek k := by simp
    rw [hEq]
    clear hcov hEq
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      exact (Set.ncard_union_le (Ek a) _).trans (Nat.add_le_add_left ih _)
  calc ({e : W × W | D.Adj e.1 e.2}).ncard
      ≤ (⋃ k : ι, Ek k).ncard := Set.ncard_le_ncard hcov (Set.finite_iUnion hfin_k)
    _ ≤ ∑ k : ι, (Ek k).ncard := hunion
    _ ≤ ∑ k : ι, 3 * (A k).card := Finset.sum_le_sum fun k _ ↦ hcard_k k
    _ = 3 * ∑ k : ι, (A k).card := (Finset.mul_sum _ _ _).symm

/-- **Lemma 1 (`lem:vertexGadget`)**:
Given an `n`-vertex digraph `G = (V, E, w)`, a total order `σ : V ≃ Fin n` over `V`, and a
vertex `x ∈ V`, there is a DAG `D_x` on `V ⊕ Fin n` (`n` Steiner points) with at most `3n` edges
such that:
1. `D_x` admits a topological order `τ` whose restriction to `V` induces `σ`;
2. for all `u, v ∈ V`, `d_G(u, v) ≤ d_{D_x}(u, v)`, and whenever `σ u < σ v`,
   `d_{D_x}(u, v) ≤ d_G(u, x) + d_G(x, v)`. -/
theorem exists_vertex_gadget (G : WeightedDigraph V) (σ : V ≃ Fin (Fintype.card V)) (x : V) :
    ∃ (S : Type u) (_ : Fintype S) (D : WeightedDigraph (V ⊕ S))
      (τ : (V ⊕ S) ≃ Fin (Fintype.card (V ⊕ S))),
      Fintype.card S = Fintype.card V ∧
      D.IsDAG ∧
      D.IsTopologicalOrder τ ∧
      (∀ u v : V, τ (.inl u) < τ (.inl v) ↔ σ u < σ v) ∧
      (∀ u v : V, G.dist u v ≤ D.dist (.inl u) (.inl v)) ∧
      (∀ u v : V, σ u < σ v → D.dist (.inl u) (.inl v) ≤ G.dist u x + G.dist x v) ∧
      ({e : (V ⊕ S) × (V ⊕ S) | D.Adj e.1 e.2}).ncard ≤ 3 * Fintype.card V := by
  classical
  let n := Fintype.card V
  let m := (sortedSubset (Finset.univ : Finset V) σ).length
  have hm : m = n := by
    simpa [m, n] using length_sortedSubset (Finset.univ : Finset V) σ
  let D := vertexGadgetOn G Finset.univ σ x
  have hget : ∀ i : Fin m, (σ ((sortedSubset (Finset.univ : Finset V) σ)[i.1])).1 = i.1 := by
    have huniv : sortedSubset (Finset.univ : Finset V) σ =
        (List.finRange n).map σ.symm := by
      unfold sortedSubset
      simp [n]
    intro i
    have hi : i.1 < ((List.finRange n).map σ.symm).length := by
      rw [List.length_map, List.length_finRange]; omega
    have h1 : (sortedSubset (Finset.univ : Finset V) σ)[i.1] =
        ((List.finRange n).map σ.symm)[i.1]'hi := by simp [huniv]
    rw [h1, List.getElem_map, List.getElem_finRange]
    simp
  let τFun : V ⊕ Fin m → Fin (Fintype.card (V ⊕ Fin m)) := fun p ↦
    match p with
    | .inl v => ⟨2 * (σ v).1 + 1, by simp [Fintype.card_sum, n, hm]; omega⟩
    | .inr i => ⟨2 * i.1, by simp [Fintype.card_sum, n, hm]; omega⟩
  have hτ_inj : Function.Injective τFun := by
    intro p q heq
    have hval : (τFun p).1 = (τFun q).1 := congrArg Fin.val heq
    cases p with
    | inl u => cases q with
      | inl v =>
        simp only [τFun] at hval
        exact congrArg Sum.inl (σ.injective (Fin.ext (by omega)))
      | inr j => simp only [τFun] at hval; omega
    | inr i => cases q with
      | inl v => simp only [τFun] at hval; omega
      | inr j =>
        simp only [τFun] at hval
        exact congrArg Sum.inr (Fin.ext (by omega))
  let τ : (V ⊕ Fin m) ≃ Fin (Fintype.card (V ⊕ Fin m)) :=
    Equiv.ofBijective τFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτ_inj, by simp⟩)
  let e : V ⊕ ULift.{u} (Fin m) ≃ V ⊕ Fin m := Equiv.sumCongr (Equiv.refl V) Equiv.ulift
  let D' : WeightedDigraph (V ⊕ ULift.{u} (Fin m)) :=
    { Adj := fun p q ↦ D.Adj (e p) (e q)
      loopless := fun p ↦ D.loopless (e p)
      weight := fun p q ↦ D.weight (e p) (e q)
      weight_nonneg := fun h ↦ D.weight_nonneg h }
  let τ' : (V ⊕ ULift.{u} (Fin m)) ≃ Fin (Fintype.card (V ⊕ ULift.{u} (Fin m))) :=
    e.trans (τ.trans (Fin.castOrderIso (by simp [Fintype.card_sum])).toEquiv)
  refine ⟨ULift.{u} (Fin m), inferInstance, D', τ', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hm, n]
  · refine WeightedDigraph.isDAG_of_rank (fun p ↦ gadgetRank Finset.univ σ (e p)) ?_
    intro p q h
    exact gadgetRank_strictMono G Finset.univ σ x h
  · rw [WeightedDigraph.isTopologicalOrder_iff]
    intro p q hadj
    change (τFun (e p)).1 < (τFun (e q)).1
    have hlt := gadgetRank_strictMono G Finset.univ σ x hadj
    have hrk : ∀ r : V ⊕ Fin m, (τFun r).1 = gadgetRank Finset.univ σ r := by
      intro r; cases r with
      | inl v => rfl
      | inr i => simp [τFun, gadgetRank, hget i]
    rwa [hrk, hrk]
  · intro u v
    change (2 * (σ u).1 + 1 < 2 * (σ v).1 + 1) ↔ σ u < σ v
    rw [Fin.lt_def]
    omega
  · intro u v
    refine (vertexGadgetOn_dominating G Finset.univ σ x u v).trans ?_
    refine WeightedDigraph.le_dist_iff.mpr fun p ↦ ?_
    have h1 := D.dist_le_walkWeight (p.map e (fun _ _ h ↦ h))
    rwa [p.walkWeight_map_eq e (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl)] at h1
  · intro u v huv
    refine (?_ : D'.dist (.inl u) (.inl v) ≤ D.dist (.inl u) (.inl v)).trans
      (vertexGadgetOn_dist_le G Finset.univ σ x (Finset.mem_univ u) (Finset.mem_univ v) huv)
    refine WeightedDigraph.le_dist_iff.mpr fun p ↦ ?_
    have hmap : ∀ ⦃a b : V ⊕ Fin m⦄, D.Adj a b → D'.Adj (e.symm a) (e.symm b) := by
      intro a b h; change D.Adj (e (e.symm a)) (e (e.symm b)); simpa using h
    have hwt : ∀ ⦃a b : V ⊕ Fin m⦄, D.Adj a b → D'.weight (e.symm a) (e.symm b) = D.weight a b := by
      intro a b _; change D.weight (e (e.symm a)) (e (e.symm b)) = D.weight a b; simp
    have h1 := D'.dist_le_walkWeight (p.map e.symm hmap)
    rwa [p.walkWeight_map_eq e.symm hmap hwt] at h1
  · let eProd : (V ⊕ ULift.{u} (Fin m)) × (V ⊕ ULift.{u} (Fin m)) ≃ (V ⊕ Fin m) × (V ⊕ Fin m) :=
      Equiv.prodCongr e e
    have himg : eProd '' {p | D'.Adj p.1 p.2} = {p | D.Adj p.1 p.2} := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨⟨p₁, p₂⟩, h, heq⟩
        have h1 : e p₁ = a := congrArg Prod.fst heq
        have h2 : e p₂ = b := congrArg Prod.snd heq
        rw [← h1, ← h2]
        exact h
      · intro h
        refine ⟨(e.symm a, e.symm b), ?_, ?_⟩
        · change D.Adj (e (e.symm a)) (e (e.symm b)); simpa using h
        · exact Prod.ext (e.apply_symm_apply a) (e.apply_symm_apply b)
    rw [← Set.ncard_image_of_injective _ eProd.injective, himg]
    simpa using vertexGadgetOn_edge_ncard_le G Finset.univ σ x

end VertexGadget

end Papers.arxiv_2604_04186

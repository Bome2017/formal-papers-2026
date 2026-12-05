module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.Defs
public import Papers.arxiv_2607_13677.PlanarDegeneracy
public import PaperLib.Combinatorics.GraphMinor.Treewidth
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Low-Treedepth Colorings, Nešetřil–Ossona de Mendez, and Trémaux Trees

This module completes the structural preliminaries for Section 4.4 of Yi-Jun Chang, Yi-Xuan Lee,
and Meng-Tsung Tsai, *"Local Certification of Vertex and Edge Connectivity"* (`arXiv:2607.13677`,
`main.tex:771-866`), unconditionally under standard Lean axioms:

1. **Treedepth structural lemmas and Zhu greedy coloring**:
   - `treedepth_path_support_le`: every simple path in treedepth `≤ d` has `≤ 2^d - 1` vertices.
   - `admitsLowTreedepthColorings_of_hasBoundedExpansion`.
2. **Treewidth converse and Nešetřil–Ossona de Mendez characterization** (`main.tex:804-810`):
   - `hasTreewidthLe_of_hasTreedepthLe`, `hasBoundedExpansion_of_admitsLowTreedepthColorings`.
   - `thm_nesetril_ossona_de_mendez` and `admitsLowTreedepthColorings_isWagnerPlanar`.
3. **Trémaux spanning-tree treedepth decompositions** (`main.tex:852-866`, `main.tex:1298-1375`):
   - `exists_tremaux_tree` and `exists_spanning_treedepthDecomp`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Treedepth Structural Lemmas and Zhu Greedy Coloring -/

section TreedepthAndColoring

variable {V W : Type*}

/-- Strict depth monotonicity along `IsForestAncestor`: if `u` is a proper ancestor of `v`,
then `D.level u < D.level v`. -/
theorem TreedepthDecomp.level_lt_of_ancestor {G : SimpleGraph V} {h : ℕ}
    (D : TreedepthDecomp G h) {u v : V} (hanc : IsForestAncestor D.parent u v) (hne : u ≠ v) :
    (D.level u : ℕ) < D.level v := by
  rw [isForestAncestor_iff] at hanc
  induction hanc with
  | refl => exact (hne rfl).elim
  | @tail b c hab hbc ih =>
    have hlt := D.level_parent_lt c b hbc
    by_cases hub : u = b
    · subst hub; exact hlt
    · exact lt_trans (ih hub) hlt

/-- Antisymmetry of `IsForestAncestor` in a `TreedepthDecomp`. -/
theorem TreedepthDecomp.ancestor_antisymm {G : SimpleGraph V} {h : ℕ}
    (D : TreedepthDecomp G h) {u v : V}
    (h1 : IsForestAncestor D.parent u v) (h2 : IsForestAncestor D.parent v u) : u = v := by
  by_contra hne
  have := D.level_lt_of_ancestor h1 hne
  have := D.level_lt_of_ancestor h2 (Ne.symm hne)
  omega

/-- Any two ancestors of the same vertex `v` are comparable under `IsForestAncestor`. -/
theorem TreedepthDecomp.ancestor_total {G : SimpleGraph V} {h : ℕ}
    (D : TreedepthDecomp G h) {u₁ u₂ v : V}
    (h1 : IsForestAncestor D.parent u₁ v) (h2 : IsForestAncestor D.parent u₂ v) :
    IsForestAncestor D.parent u₁ u₂ ∨ IsForestAncestor D.parent u₂ u₁ := by
  simp only [isForestAncestor_iff] at h1 h2 ⊢
  induction h1 with
  | refl => exact Or.inr h2
  | @tail b c h1b hbc ih =>
    rcases Relation.ReflTransGen.cases_tail h2 with heq | ⟨b', h2b', hb'c⟩
    · subst heq
      exact Or.inl (Relation.ReflTransGen.tail h1b hbc)
    · have hbb' : b = b' := Option.some.inj (hbc.symm.trans hb'c)
      subst hbb'
      exact ih h2b'

/-- In any walk of `G`, the minimum-`level` vertex on the walk is an ancestor of every vertex
on the walk. -/
private lemma TreedepthDecomp.min_level_ancestor_of_walk {G : SimpleGraph V} {h : ℕ}
    (D : TreedepthDecomp G h) {a b : V} (p : G.Walk a b)
    {w₀ : V} (hw₀ : w₀ ∈ p.support) (hmin : ∀ x ∈ p.support, (D.level w₀ : ℕ) ≤ D.level x) :
    ∀ x ∈ p.support, IsForestAncestor D.parent w₀ x := by
  classical
  have hstep : ∀ {x y : V}, x ∈ p.support → y ∈ p.support → G.Adj x y →
      IsForestAncestor D.parent w₀ x → IsForestAncestor D.parent w₀ y := by
    intro x y _ hy hadj hax
    rcases D.edge_comparable hadj with hxy | hyx
    · exact hax.trans hxy
    · rcases D.ancestor_total hax hyx with hwy | hyw
      · exact hwy
      · by_cases heq : y = w₀
        · subst heq; exact isForestAncestor_refl _ _
        · have hlt := D.level_lt_of_ancestor hyw heq
          have hle := hmin y hy
          omega
  intro x hx
  have hreach : (G.induce {t : V | t ∈ p.support}).Reachable ⟨w₀, hw₀⟩ ⟨x, hx⟩ := by
    have hp1 := walkLiftInduce (S := {t : V | t ∈ p.support}) (p.takeUntil w₀ hw₀) fun t ht ↦
      Walk.support_takeUntil_subset_support p hw₀ ht
    have hp2 := walkLiftInduce (S := {t : V | t ∈ p.support}) (p.takeUntil x hx) fun t ht ↦
      Walk.support_takeUntil_subset_support p hx ht
    exact hp1.reverse.reachable.trans hp2.reachable
  obtain ⟨q⟩ := hreach
  suffices ∀ {s t : {z : V | z ∈ p.support}} (w : (G.induce {z : V | z ∈ p.support}).Walk s t),
      IsForestAncestor D.parent w₀ s.1 → IsForestAncestor D.parent w₀ t.1 from
    this q (isForestAncestor_refl _ _)
  intro s t w hs
  induction w with
  | nil => exact hs
  | @cons u' v' _ hadj _ ih => exact ih (hstep u'.2 v'.2 hadj hs)

/-- Restricting a `TreedepthDecomp G (d + 1)` to vertices with `1 ≤ level v` gives a
`TreedepthDecomp (G.induce {v | 1 ≤ level v}) d`. -/
private def TreedepthDecomp.restrictPos {G : SimpleGraph V} {d : ℕ}
    (D : TreedepthDecomp G (d + 1)) :
    TreedepthDecomp (G.induce {v : V | 1 ≤ (D.level v : ℕ)}) d := by
  classical
  let S : Set V := {v : V | 1 ≤ (D.level v : ℕ)}
  let parent' : S → Option S := fun v ↦
    match D.parent v.1 with
    | none => none
    | some p => if hp : p ∈ S then some ⟨p, hp⟩ else none
  have hanc' : ∀ {a b : S}, IsForestAncestor D.parent a.1 b.1 →
      IsForestAncestor parent' a b := by
    intro a b hanc
    suffices ∀ {x y : V}, IsForestAncestor D.parent x y →
        ∀ (hx : x ∈ S) (hy : y ∈ S), IsForestAncestor parent' ⟨x, hx⟩ ⟨y, hy⟩ from
      this hanc a.2 b.2
    intro x y hxy
    rw [isForestAncestor_iff] at hxy
    induction hxy with
    | refl => intro hx hy; exact isForestAncestor_refl _ _
    | @tail m n hxm hmn ih =>
      intro hx hn
      have hmS : m ∈ S := by
        by_cases hxm_eq : x = m
        · rwa [← hxm_eq]
        · have hlt := D.level_lt_of_ancestor (isForestAncestor_iff.mpr hxm) hxm_eq
          have hx1 : 1 ≤ (D.level x : ℕ) := hx
          change 1 ≤ (D.level m : ℕ); omega
      have hstep : parent' ⟨n, hn⟩ = some ⟨m, hmS⟩ := by
        dsimp only [parent']; rw [hmn]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hmS)]
      exact (ih hx hmS).trans (isForestAncestor_of_parent hstep)
  exact {
    parent := parent'
    level := fun v ↦ ⟨(D.level v.1 : ℕ) - 1, by
      have h1 := (D.level v.1).2; have h2 : 1 ≤ (D.level v.1 : ℕ) := v.2; omega⟩
    level_parent_lt := fun v p hp ↦ by
      dsimp only [parent'] at hp
      cases hDv : D.parent v.1 with
      | none => simp [hDv] at hp
      | some q =>
        rw [hDv] at hp; dsimp only at hp
        split_ifs at hp with hq
        have hqp : ⟨q, hq⟩ = p := Option.some.inj hp
        subst hqp
        have hlt := D.level_parent_lt v.1 q hDv
        have hq1 : 1 ≤ (D.level q : ℕ) := hq
        have hv1 : 1 ≤ (D.level v.1 : ℕ) := v.2
        dsimp only; omega
    edge_comparable := fun u v hadj ↦ by
      rcases D.edge_comparable hadj with h1 | h2
      · exact Or.inl (hanc' h1)
      · exact Or.inr (hanc' h2)
  }

/-- Every simple path in a graph of treedepth at most `d` has at most `2 ^ d - 1` vertices. -/
theorem treedepth_path_support_le {G : SimpleGraph V} {d : ℕ}
    (hD : HasTreedepthLe G d) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    p.support.length ≤ 2 ^ d - 1 := by
  obtain ⟨D⟩ := hasTreedepthLe_iff.mp hD
  induction d generalizing V G a b with
  | zero => exact (Fin.elim0 (D.level a))
  | succ d ih =>
    classical
    have hne : p.support.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr p.start_mem_support⟩
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      Finset.exists_min_image p.support.toFinset (fun x ↦ (D.level x : ℕ)) hne
    have hw₀ : w₀ ∈ p.support := List.mem_toFinset.mp hw₀_mem
    have hmin : ∀ x ∈ p.support, (D.level w₀ : ℕ) ≤ D.level x := fun x hx ↦
      hw₀_min x (List.mem_toFinset.mpr hx)
    have hanc := D.min_level_ancestor_of_walk p hw₀ hmin
    let S : Set V := {v : V | 1 ≤ (D.level v : ℕ)}
    have hother_S : ∀ x ∈ p.support, x ≠ w₀ → x ∈ S := by
      intro x hx hne'
      have hlt := D.level_lt_of_ancestor (hanc x hx) hne'.symm
      change 1 ≤ (D.level x : ℕ); omega
    let D' := D.restrictPos
    let p₁ := p.takeUntil w₀ hw₀
    let p₂ := p.dropUntil w₀ hw₀
    have hp_app : p₁.append p₂ = p := Walk.take_spec p hw₀
    have hp₁_path : p₁.IsPath := hp.takeUntil hw₀
    have hp₂_path : p₂.IsPath := hp.dropUntil hw₀
    have hlen_sum : p.support.length = p₁.length + p₂.length + 1 := by
      rw [Walk.length_support, ← hp_app, Walk.length_append]
    have hbranch : ∀ {c : V} (q : G.Walk w₀ c), q.IsPath →
        (∀ x ∈ q.support, x ≠ w₀ → x ∈ S) → q.length ≤ 2 ^ d - 1 := by
      intro c q hq hqS
      cases q with
      | nil => simp
      | @cons _ y _ hwy q' =>
        have hnodup := hq.support_nodup
        have hw₀_not : w₀ ∉ q'.support := (List.nodup_cons.mp hnodup).1
        have hq'S : ∀ x ∈ q'.support, x ∈ S := fun x hx ↦
          hqS x (List.mem_cons_of_mem _ hx) (fun h ↦ hw₀_not (h ▸ hx))
        let qLift := walkLiftInduce q' hq'S
        have hqLift_path : qLift.IsPath := by
          rw [Walk.isPath_def]
          exact List.Nodup.of_map Subtype.val
            ((walkLiftInduce_support_map q' hq'S).symm ▸ (List.nodup_cons.mp hnodup).2)
        have hle := ih (hasTreedepthLe_iff.mpr ⟨D'⟩) hqLift_path D'
        have hlen_eq : qLift.support.length = q'.length + 1 := by
          rw [Walk.length_support, walkLiftInduce_length]
        rw [hlen_eq] at hle
        simpa only [Walk.length_cons] using hle
    have h1 : p₁.length ≤ 2 ^ d - 1 := by
      have hrev := hbranch p₁.reverse hp₁_path.reverse fun x hx hne' ↦
        hother_S x (Walk.support_takeUntil_subset_support p hw₀ (by simpa using hx)) hne'
      simpa using hrev
    have h2 : p₂.length ≤ 2 ^ d - 1 :=
      hbranch p₂ hp₂_path fun x hx hne' ↦
        hother_S x (Walk.support_dropUntil_subset_support p hw₀ hx) hne'
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hpow' : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    omega

/-- Passing to an induced subgraph preserves `HasTreedepthLe`. -/
theorem HasTreedepthLe.induce {G : SimpleGraph V} {h : ℕ}
    (hD : HasTreedepthLe G h) (S : Set V) : HasTreedepthLe (G.induce S) h := by
  classical
  obtain ⟨D⟩ := hasTreedepthLe_iff.mp hD
  let nearestAnc : ∀ (k : ℕ), V → Option S := fun k ↦
    Nat.rec (fun _ ↦ none)
      (fun _ rec v ↦
        match D.parent v with
        | none => none
        | some p => if hp : p ∈ S then some ⟨p, hp⟩ else rec p) k
  let parent' : S → Option S := fun v ↦ nearestAnc (D.level v.1) v.1
  have hna_anc : ∀ (k : ℕ) (v : V) (p : S),
      nearestAnc k v = some p → IsForestAncestor D.parent p.1 v ∧ p.1 ≠ v := by
    intro k
    induction k with
    | zero => intro _ _ h; simp [nearestAnc] at h
    | succ k ih =>
      intro v p h
      dsimp only [nearestAnc] at h
      cases hDv : D.parent v with
      | none => simp [hDv] at h
      | some q =>
        rw [hDv] at h; dsimp only at h
        split_ifs at h with hq
        · have hqp : ⟨q, hq⟩ = p := Option.some.inj h
          subst hqp
          refine ⟨isForestAncestor_of_parent hDv, fun heq ↦ ?_⟩
          have := D.level_parent_lt v q hDv; dsimp only at heq; rw [heq] at this; omega
        · obtain ⟨h1, _⟩ := ih q p h
          refine ⟨h1.trans (isForestAncestor_of_parent hDv), fun heq ↦ ?_⟩
          have hlt1 := D.level_parent_lt v q hDv
          have hle2 : (D.level p.1 : ℕ) ≤ D.level q := by
            by_cases hpq : p.1 = q
            · rw [hpq]
            · exact le_of_lt (D.level_lt_of_ancestor h1 hpq)
          rw [heq] at hle2; omega
  have hna_find : ∀ (k : ℕ) {a b : V}, IsForestAncestor D.parent a b → a ≠ b →
      a ∈ S → (D.level b : ℕ) ≤ k → ∃ p : S, nearestAnc k b = some p ∧
        IsForestAncestor D.parent a p.1 := by
    intro k
    induction k with
    | zero =>
      intro a b hab hne _ hlev
      have := D.level_lt_of_ancestor hab hne; omega
    | succ k ih =>
      intro a b hab hne haS hlev
      rw [isForestAncestor_iff] at hab
      rcases Relation.ReflTransGen.cases_tail hab with heq | ⟨q, haq, hqb⟩
      · exact (hne heq.symm).elim
      · dsimp only [nearestAnc]
        rw [hqb]; dsimp only
        split_ifs with hqS
        · exact ⟨⟨q, hqS⟩, rfl, isForestAncestor_iff.mpr haq⟩
        · have haq_ne : a ≠ q := fun h ↦ hqS (h ▸ haS)
          have hq_lev : (D.level q : ℕ) ≤ k := by
            have := D.level_parent_lt b q hqb; omega
          exact ih (isForestAncestor_iff.mpr haq) haq_ne haS hq_lev
  have hanc_lift : ∀ (k : ℕ) {a b : S}, (D.level b.1 : ℕ) ≤ k →
      IsForestAncestor D.parent a.1 b.1 → IsForestAncestor parent' a b := by
    intro k
    induction k with
    | zero =>
      intro a b hlev hab
      by_cases heq : a = b
      · subst heq; exact isForestAncestor_refl _ _
      · have := D.level_lt_of_ancestor hab (Subtype.coe_ne_coe.mpr heq); omega
    | succ k ih =>
      intro a b hlev hab
      by_cases heq : a = b
      · subst heq; exact isForestAncestor_refl _ _
      · obtain ⟨p, hp_eq, hap⟩ := hna_find (D.level b.1) hab (Subtype.coe_ne_coe.mpr heq) a.2 le_rfl
        have hpb := hna_anc (D.level b.1) b.1 p hp_eq
        have hp_lt : (D.level p.1 : ℕ) < D.level b.1 := D.level_lt_of_ancestor hpb.1 hpb.2
        have hstep : parent' b = some p := hp_eq
        exact (ih (by omega) hap).trans (isForestAncestor_of_parent hstep)
  exact hasTreedepthLe_iff.mpr ⟨{
    parent := parent'
    level := fun v ↦ D.level v.1
    level_parent_lt := fun v p hp ↦ by
      obtain ⟨h1, h2⟩ := hna_anc (D.level v.1) v.1 p hp
      exact D.level_lt_of_ancestor h1 h2
    edge_comparable := fun u v hadj ↦ by
      rcases D.edge_comparable hadj with h1 | h2
      · exact Or.inl (hanc_lift (D.level v.1) le_rfl h1)
      · exact Or.inr (hanc_lift (D.level u.1) le_rfl h2)
  }⟩

/-- Transporting `HasTreedepthLe` along a graph isomorphism. -/
theorem HasTreedepthLe.of_iso {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (e : G ≃g H) (hH : HasTreedepthLe H d) : HasTreedepthLe G d := by
  obtain ⟨D⟩ := hasTreedepthLe_iff.mp hH
  let parent' : V → Option V := fun v ↦ (D.parent (e v)).map e.symm
  have hanc : ∀ {a b : V}, IsForestAncestor D.parent (e a) (e b) →
      IsForestAncestor parent' a b := by
    intro a b h
    suffices ∀ {x y : W}, IsForestAncestor D.parent x y →
        IsForestAncestor parent' (e.symm x) (e.symm y) by
      simpa using this h
    intro x y hxy
    rw [isForestAncestor_iff] at hxy
    induction hxy with
    | refl => exact isForestAncestor_refl _ _
    | @tail m n _ hmn ih =>
      exact ih.trans (isForestAncestor_of_parent (by simp [parent', hmn]))
  exact hasTreedepthLe_iff.mpr ⟨{
    parent := parent'
    level := fun v ↦ D.level (e v)
    level_parent_lt := fun v p hp ↦ by
      simp only [parent', Option.map_eq_some_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simpa using D.level_parent_lt (e v) q hq
    edge_comparable := fun u v hadj ↦ by
      rcases D.edge_comparable (e.map_rel_iff.mpr hadj) with h1 | h2
      · exact Or.inl (hanc h1)
      · exact Or.inr (hanc h2)
  }⟩

/-- Combining treedepth decompositions of all connected components of `G`. -/
private lemma hasTreedepthLe_of_components {G : SimpleGraph V} {d : ℕ}
    (hcomp : ∀ C : G.ConnectedComponent, HasTreedepthLe C.toSimpleGraph d) :
    HasTreedepthLe G d := by
  classical
  let D : ∀ C : G.ConnectedComponent, TreedepthDecomp C.toSimpleGraph d :=
    fun C ↦ Classical.choice (hasTreedepthLe_iff.mp (hcomp C))
  let parent' : V → Option V := fun v ↦
    ((D (G.connectedComponentMk v)).parent ⟨v, rfl⟩).map Subtype.val
  have hanc : ∀ (C : G.ConnectedComponent) {a b : C.supp},
      IsForestAncestor (D C).parent a b → IsForestAncestor parent' a.1 b.1 := by
    intro C a b hab
    rw [isForestAncestor_iff] at hab
    induction hab with
    | refl => exact isForestAncestor_refl _ _
    | @tail m n _ hmn ih =>
      have hnC : G.connectedComponentMk n.1 = C := n.2
      have hstep : parent' n.1 = some m.1 := by
        dsimp only [parent']
        have hpar : ∀ {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂)
            (x : V) (hx₁ : G.connectedComponentMk x = C₁) (hx₂ : G.connectedComponentMk x = C₂),
            ((D C₁).parent ⟨x, hx₁⟩).map Subtype.val =
            ((D C₂).parent ⟨x, hx₂⟩).map Subtype.val := by
          rintro _ _ rfl _ _ _; rfl
        have hneq : (⟨n.1, n.2⟩ : C.supp) = n := Subtype.ext rfl
        rw [hpar hnC n.1 rfl n.2, hneq, hmn]; rfl
      exact ih.trans (isForestAncestor_of_parent hstep)
  exact hasTreedepthLe_iff.mpr ⟨{
    parent := parent'
    level := fun v ↦ (D (G.connectedComponentMk v)).level ⟨v, rfl⟩
    level_parent_lt := fun v p hp ↦ by
      simp only [parent', Option.map_eq_some_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hqC : G.connectedComponentMk q.1 = G.connectedComponentMk v := q.2
      have hlt := (D (G.connectedComponentMk v)).level_parent_lt ⟨v, rfl⟩ q hq
      have hlev : ∀ {C₁ C₂ : G.ConnectedComponent} (hC : C₁ = C₂)
          (x : V) (hx₁ : G.connectedComponentMk x = C₁) (hx₂ : G.connectedComponentMk x = C₂),
          (D C₁).level ⟨x, hx₁⟩ = (D C₂).level ⟨x, hx₂⟩ := by
        rintro _ _ rfl _ _ _; rfl
      rw [hlev hqC q.1 rfl q.2]; exact hlt
    edge_comparable := fun u v hadj ↦ by
      let C := G.connectedComponentMk u
      have hvC : G.connectedComponentMk v = C := ConnectedComponent.sound hadj.symm.reachable
      rcases (D C).edge_comparable (u := ⟨u, rfl⟩) (v := ⟨v, hvC⟩) hadj with h1 | h2
      · exact Or.inl (hanc C h1)
      · exact Or.inr (hanc C h2)
  }⟩

/-- Adding a single root vertex `r` increases treedepth by at most `1`. -/
private lemma hasTreedepthLe_add_root {G : SimpleGraph V} {d : ℕ} (r : V)
    (hcompl : HasTreedepthLe (G.induce ({r}ᶜ : Set V)) d) :
    HasTreedepthLe G (d + 1) := by
  classical
  obtain ⟨D⟩ := hasTreedepthLe_iff.mp hcompl
  let parent' : V → Option V := fun v ↦
    if hv : v = r then none
    else match D.parent ⟨v, hv⟩ with
      | none => some r
      | some p => some p.1
  let level' : V → Fin (d + 1) := fun v ↦
    if hv : v = r then ⟨0, Nat.zero_lt_succ d⟩
    else ⟨(D.level ⟨v, hv⟩ : ℕ) + 1, Nat.succ_lt_succ (D.level ⟨v, hv⟩).2⟩
  have hr_anc : ∀ v : V, IsForestAncestor parent' r v := by
    suffices ∀ (k : ℕ) (v : V), (level' v : ℕ) ≤ k → IsForestAncestor parent' r v from
      fun v ↦ this (level' v) v le_rfl
    intro k
    induction k with
    | zero =>
      intro v hlev
      by_cases hv : v = r
      · subst hv; exact isForestAncestor_refl _ _
      · simp [level', hv] at hlev
    | succ k ih =>
      intro v hlev
      by_cases hv : v = r
      · subst hv; exact isForestAncestor_refl _ _
      · cases hDv : D.parent ⟨v, hv⟩ with
        | none =>
          have hp : parent' v = some r := by simp [parent', hv, hDv]
          exact isForestAncestor_of_parent hp
        | some p =>
          have hp : parent' v = some p.1 := by simp [parent', hv, hDv]
          have hp_lev : (level' p.1 : ℕ) ≤ k := by
            have hlt := D.level_parent_lt ⟨v, hv⟩ p hDv
            have hne : p.1 ≠ r := p.2
            have hpeq : (⟨p.1, hne⟩ : ({r}ᶜ : Set V)) = p := Subtype.ext rfl
            simp only [level', dite_eq_right_of_eq_false (eq_false hne),
              dite_eq_right_of_eq_false (eq_false hv), hpeq] at hlev ⊢
            omega
          exact (ih p.1 hp_lev).trans (isForestAncestor_of_parent hp)
  have hanc_lift : ∀ {a b : ({r}ᶜ : Set V)},
      IsForestAncestor D.parent a b → IsForestAncestor parent' a.1 b.1 := by
    intro a b hab
    rw [isForestAncestor_iff] at hab
    induction hab with
    | refl => exact isForestAncestor_refl _ _
    | @tail m n _ hmn ih =>
      have hnne : n.1 ≠ r := n.2
      have hp : parent' n.1 = some m.1 := by
        dsimp only [parent']
        rw [dite_eq_right_of_eq_false (eq_false hnne)]
        have hneq : (⟨n.1, hnne⟩ : ({r}ᶜ : Set V)) = n := Subtype.ext rfl
        rw [hneq, hmn]
      exact ih.trans (isForestAncestor_of_parent hp)
  exact hasTreedepthLe_iff.mpr ⟨{
    parent := parent'
    level := level'
    level_parent_lt := fun v p hp ↦ by
      dsimp only [parent'] at hp
      split_ifs at hp with hv
      cases hDv : D.parent ⟨v, hv⟩ with
      | none =>
        rw [hDv] at hp; have hpr : r = p := Option.some.inj hp; subst hpr
        simp [level', hv]
      | some q =>
        rw [hDv] at hp; have hqp : q.1 = p := Option.some.inj hp; subst hqp
        have hqne : q.1 ≠ r := q.2
        have hqeq : (⟨q.1, hqne⟩ : ({r}ᶜ : Set V)) = q := Subtype.ext rfl
        have hlt := D.level_parent_lt ⟨v, hv⟩ q hDv
        simp only [level', dite_eq_right_of_eq_false (eq_false hqne),
          dite_eq_right_of_eq_false (eq_false hv), hqeq]
        omega
    edge_comparable := fun u v hadj ↦ by
      by_cases hu : u = r
      · subst hu; exact Or.inl (hr_anc v)
      · by_cases hv : v = r
        · subst hv; exact Or.inr (hr_anc u)
        · rcases D.edge_comparable (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj with h1 | h2
          · exact Or.inl (hanc_lift h1)
          · exact Or.inr (hanc_lift h2)
  }⟩

/-- **Zhu greedy low-treedepth coloring from weak coloring number**:
if `G` has a linear order with `orderedWeakColoringNumber (2 ^ (p - 1)) ≤ M`, then `G` admits a
coloring with `M + 1` colors where every `≤ p` colors induce a subgraph of treedepth `≤ p`. -/
private lemma exists_lowTreedepthColoring_of_weakColoring [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {p M : ℕ} (hp : 1 ≤ p)
    (hwcol : G.orderedWeakColoringNumber (2 ^ (p - 1)) ≤ M) :
    ∃ φ : V → Fin (M + 1), ∀ X : Finset (Fin (M + 1)), X.card ≤ p →
      HasTreedepthLe (G.induce {v : V | φ v ∈ X}) p := by
  classical
  let r := 2 ^ (p - 1)
  let e : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  have hgreedy : ∀ n : ℕ, n ≤ Fintype.card V →
      ∃ φ : (i : Fin (Fintype.card V)) → i.1 < n → Fin (M + 1),
        ∀ (i j : Fin (Fintype.card V)) (hi : i.1 < n) (hj : j.1 < n),
          e j ∈ G.weakReachableSet r (e i) → φ j hj ≠ φ i hi := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨φ₀, hφ₀⟩ := ih (by omega)
      let i₀ : Fin (Fintype.card V) := ⟨n, hn⟩
      let used : Finset (Fin (M + 1)) :=
        Finset.univ.biUnion fun j : Fin (Fintype.card V) ↦
          if h : j.1 < n ∧ e j ∈ G.weakReachableSet r (e i₀) then {φ₀ j h.1} else ∅
      have hused_card : used.card ≤ M := by
        let S : Finset (Fin (Fintype.card V)) :=
          Finset.univ.filter fun j ↦ j.1 < n ∧ e j ∈ G.weakReachableSet r (e i₀)
        have hsub : used ⊆ S.attach.image fun j ↦ φ₀ j.1 (Finset.mem_filter.mp j.2).2.1 := by
          intro c hc
          simp only [used, Finset.mem_biUnion, Finset.mem_univ, true_and] at hc
          obtain ⟨j, hj⟩ := hc
          split_ifs at hj with h
          · rw [Finset.mem_singleton] at hj
            exact Finset.mem_image.mpr ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
              Finset.mem_attach _ _, hj.symm⟩
          · simp at hj
        have hScard : S.card ≤ (G.weakReachableSet r (e i₀)).ncard := by
          have himg : (S.image e : Set V) ⊆ G.weakReachableSet r (e i₀) := by
            intro x hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hj).2.2
          calc S.card = (S.image e).card := (Finset.card_image_of_injective S e.injective).symm
            _ = ((S.image e : Finset V) : Set V).ncard := (Set.ncard_coe_finset _).symm
            _ ≤ (G.weakReachableSet r (e i₀)).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
        have hle_M : (G.weakReachableSet r (e i₀)).ncard ≤ M := by
          have h1 : (G.weakReachableSet r (e i₀)).ncard ≤ G.orderedWeakColoringNumber r := by
            rw [G.orderedWeakColoringNumber_def]
            exact Finset.le_sup (f := fun u : V ↦ (G.weakReachableSet r u).ncard)
              (Finset.mem_univ (e i₀))
          exact le_trans h1 hwcol
        calc used.card
            ≤ (S.attach.image _).card := Finset.card_le_card hsub
          _ ≤ S.attach.card := Finset.card_image_le
          _ = S.card := Finset.card_attach
          _ ≤ M := le_trans hScard hle_M
      have hex_c : ∃ c : Fin (M + 1), c ∉ used := by
        by_contra hall; push Not at hall
        have : (Finset.univ : Finset (Fin (M + 1))).card ≤ used.card :=
          Finset.card_le_card fun c _ ↦ hall c
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨c₀, hc₀⟩ := hex_c
      refine ⟨fun i hi ↦ if h : i.1 < n then φ₀ i h else c₀, fun i j hi hj hreach ↦ ?_⟩
      have hji : j < i := e.lt_iff_lt.mp ((G.mem_weakReachableSet_iff).mp hreach).1
      have hjn : j.1 < n := by have : j.1 < i.1 := hji; omega
      by_cases hin : i.1 < n
      · dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hjn), dite_eq_left_of_eq_true (eq_true hin)]
        exact hφ₀ i j hin hjn hreach
      · have hi_eq : i = i₀ := Fin.ext (show i.1 = n by omega)
        subst hi_eq
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hjn), dite_eq_right_of_eq_false (eq_false hin)]
        intro heq
        apply hc₀
        simp only [used, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨j, by
          rw [dite_eq_left_of_eq_true (eq_true ⟨hjn, hreach⟩)]
          exact Finset.mem_singleton.mpr heq.symm⟩
  obtain ⟨φ_fin, hφ_fin⟩ := hgreedy (Fintype.card V) le_rfl
  let φ : V → Fin (M + 1) := fun v ↦ φ_fin (e.symm v) (e.symm v).2
  have hφ : ∀ u w : V, w ∈ G.weakReachableSet r u → φ w ≠ φ u := by
    intro u w hreach
    have := hφ_fin (e.symm u) (e.symm w) (e.symm u).2 (e.symm w).2
    simpa [φ] using this (by simpa using hreach)
  have hind : ∀ k : ℕ, k ≤ p → ∀ X : Finset (Fin (M + 1)), X.card ≤ k →
      HasTreedepthLe (G.induce {v : V | φ v ∈ X}) k := by
    intro k
    induction k with
    | zero =>
      intro _ X hX
      have hX0 : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX)
      subst hX0
      exact hasTreedepthLe_iff.mpr ⟨{
        parent := fun v ↦ absurd v.2 (by simp)
        level := fun v ↦ absurd v.2 (by simp)
        level_parent_lt := fun v ↦ absurd v.2 (by simp)
        edge_comparable := fun v ↦ absurd v.2 (by simp)
      }⟩
    | succ k ih =>
      intro hk X hX
      apply hasTreedepthLe_of_components
      intro C
      have hC_ne : (Finset.univ : Finset C.supp).Nonempty := by
        obtain ⟨x, hx⟩ := C.nonempty_supp
        exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
      obtain ⟨v₀, _, hv₀_min⟩ :=
        Finset.exists_min_image (Finset.univ : Finset C.supp) (fun x : C.supp ↦ x.1.1) hC_ne
      let c₀ := φ v₀.1.1
      have huniq : ∀ u : C.supp, u ≠ v₀ → φ u.1.1 ≠ c₀ := by
        by_contra hex; push Not at hex
        have hex_len : ∃ m : ℕ, ∃ (u : C.supp) (q : C.toSimpleGraph.Walk v₀ u),
            u ≠ v₀ ∧ φ u.1.1 = c₀ ∧ q.IsPath ∧ q.length = m := by
          obtain ⟨u, huv₀, hcol⟩ := hex
          have hreach : C.toSimpleGraph.Reachable v₀ u := by
            have := ConnectedComponent.exact (v₀.2.trans u.2.symm)
            obtain ⟨w⟩ := this
            have hsub : ∀ x ∈ w.support, x ∈ C.supp := fun x hx ↦ by
              have hrx : (G.induce {v | φ v ∈ X}).Reachable v₀.1 x :=
                (w.takeUntil x hx).reachable
              exact (ConnectedComponent.sound hrx).symm.trans v₀.2
            exact ⟨walkLiftInduce w hsub⟩
          obtain ⟨q⟩ := hreach
          exact ⟨q.toPath.1.length, u, q.toPath.1, huv₀, hcol, q.toPath.2, rfl⟩
        let m₀ := Nat.find hex_len
        obtain ⟨u, q, huv₀, hcol_u, hq_path, hq_len⟩ := Nat.find_spec hex_len
        have hint_ne : ∀ x ∈ q.support, x ≠ v₀ → x ≠ u → φ x.1.1 ≠ c₀ := by
          intro x hx hxv₀ hxu hcol_x
          let q₁ := q.takeUntil x hx
          have hq₁_lt : q₁.length < m₀ := by
            dsimp only [m₀, q₁]
            rw [← hq_len]
            have hdrop := Walk.take_spec q hx
            have hdrop_pos : 0 < (q.dropUntil x hx).length := by
              cases hd : q.dropUntil x hx with
              | nil => exact (hxu rfl).elim
              | cons _ _ => simp
            have := congrArg Walk.length hdrop
            rw [Walk.length_append] at this
            omega
          exact Nat.find_min hex_len hq₁_lt ⟨x, q₁, hxv₀, hcol_x, hq_path.takeUntil hx, rfl⟩
        have hq_le_r : q.length ≤ r := by
          have hk_le : 2 ^ k ≤ r := Nat.pow_le_pow_right (by decide) (by omega)
          cases q with
          | nil => exact (huv₀ rfl).elim
          | @cons _ y _ hv₀y q' =>
            cases q' with
            | nil =>
              have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
              simp only [Walk.length_cons, Walk.length_nil] at *; omega
            | @cons _ z _ hyz q'' =>
              let qtail : C.toSimpleGraph.Walk y u := Walk.cons hyz q''
              have hqtail_path : qtail.IsPath := hq_path.of_cons
              have hv₀_not_tail : v₀ ∉ qtail.support := (List.nodup_cons.mp hq_path.support_nodup).1
              let qrev := qtail.reverse
              have hqrev_path : qrev.IsPath := hqtail_path.reverse
              cases hqr : qrev with
              | nil =>
                have : qtail.length = 0 := by
                  have := congrArg Walk.length hqr; simpa [qrev] using this
                simp [qtail] at this
              | @cons _ w _ huw qmid =>
                have hqmid_path : qmid.IsPath := (hqr ▸ hqrev_path).of_cons
                have hu_not_mid : u ∉ qmid.support :=
                  (List.nodup_cons.mp (hqr ▸ hqrev_path).support_nodup).1
                have hmid_col : ∀ x ∈ qmid.support, φ x.1.1 ∈ X.erase c₀ := by
                  intro x hx
                  have hx_qrev : x ∈ qrev.support := hqr ▸ List.mem_cons_of_mem _ hx
                  have hx_tail : x ∈ qtail.support := by simpa [qrev] using hx_qrev
                  have hxv₀ : x ≠ v₀ := fun h ↦ hv₀_not_tail (h ▸ hx_tail)
                  have hxu : x ≠ u := fun h ↦ hu_not_mid (h ▸ hx)
                  exact Finset.mem_erase.mpr
                    ⟨hint_ne x (List.mem_cons_of_mem _ hx_tail) hxv₀ hxu, x.1.2⟩
                let S' : Set V := {v : V | φ v ∈ X.erase c₀}
                have hX' : (X.erase c₀).card ≤ k := by
                  have hc₀_X : c₀ ∈ X := v₀.1.2
                  rw [Finset.card_erase_of_mem hc₀_X]; omega
                have htd' : HasTreedepthLe (G.induce S') k := ih (by omega) (X.erase c₀) hX'
                let qG : G.Walk w.1.1 y.1.1 :=
                  qmid.map ⟨fun t : C.supp ↦ t.1.1, fun h ↦ h⟩
                have hqG_S' : ∀ v ∈ qG.support, v ∈ S' := by
                  intro v hv
                  rw [Walk.support_map] at hv
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
                  exact hmid_col x hx
                let qLift := walkLiftInduce qG hqG_S'
                have hqLift_path : qLift.IsPath := by
                  rw [Walk.isPath_def]
                  have hqG_nodup : qG.support.Nodup := by
                    rw [Walk.support_map]
                    exact hqmid_path.support_nodup.map
                      (fun a b h ↦ Subtype.ext (Subtype.ext h))
                  exact List.Nodup.of_map Subtype.val
                    ((walkLiftInduce_support_map qG hqG_S').symm ▸ hqG_nodup)
                have hbound := treedepth_path_support_le htd' hqLift_path
                have hlen_mid : qLift.support.length = qmid.length + 1 := by
                  rw [Walk.length_support, walkLiftInduce_length]; simp [qG]
                have hlen_rev : qmid.length + 1 = qtail.length := by
                  have := congrArg Walk.length hqr
                  simp only [qrev, Walk.length_reverse, Walk.length_cons] at this
                  omega
                have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
                simp only [Walk.length_cons, qtail] at hlen_rev ⊢
                omega
        let pG : G.Walk u.1.1 v₀.1.1 := q.reverse.map ⟨fun t : C.supp ↦ t.1.1, fun h ↦ h⟩
        have hv₀_lt : v₀.1.1 < u.1.1 :=
          lt_of_le_of_ne (hv₀_min u (Finset.mem_univ _))
            (fun h ↦ huv₀ (Subtype.ext (Subtype.ext h.symm)))
        have hpG_path : pG.IsPath := by
          rw [Walk.isPath_def, Walk.support_map]
          exact hq_path.reverse.support_nodup.map (fun a b h ↦ Subtype.ext (Subtype.ext h))
        have hreach_weak : v₀.1.1 ∈ G.weakReachableSet r u.1.1 := by
          rw [G.mem_weakReachableSet_iff]
          refine ⟨hv₀_lt, pG, hpG_path, by simpa [pG] using hq_le_r, fun x hx ↦ ?_⟩
          rw [Walk.support_map] at hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
          exact hv₀_min t (Finset.mem_univ _)
        exact hφ u.1.1 v₀.1.1 hreach_weak hcol_u.symm
      have hX' : (X.erase c₀).card ≤ k := by
        have hc₀_X : c₀ ∈ X := v₀.1.2
        rw [Finset.card_erase_of_mem hc₀_X]; omega
      have htd' := ih (by omega) (X.erase c₀) hX'
      let S_sub : Set {v : V | φ v ∈ X.erase c₀} :=
        {v | ∃ h : v.1 ∈ {w | φ w ∈ X}, (⟨v.1, h⟩ : {w | φ w ∈ X}) ∈ C.supp ∧ v.1 ≠ v₀.1.1}
      let e_sub : C.toSimpleGraph.induce ({v₀}ᶜ : Set C.supp) ≃g
          (G.induce {v : V | φ v ∈ X.erase c₀}).induce S_sub :=
        { toFun := fun x ↦
            ⟨⟨x.1.1.1, Finset.mem_erase.mpr ⟨huniq x.1 x.2, x.1.1.2⟩⟩,
             x.1.1.2, x.1.2, fun h ↦ x.2 (Subtype.ext (Subtype.ext h))⟩
          invFun := fun y ↦
            ⟨⟨⟨y.1.1, y.2.1⟩, y.2.2.1⟩, fun h ↦ y.2.2.2 (congrArg (fun t : C.supp ↦ t.1.1) h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      have hcompl_td : HasTreedepthLe (C.toSimpleGraph.induce ({v₀}ᶜ : Set C.supp)) k :=
        (htd'.induce S_sub).of_iso e_sub
      exact hasTreedepthLe_add_root v₀ hcompl_td
  exact ⟨φ, fun X hX ↦ hind p le_rfl X hX⟩

/-- **Forward direction of Nešetřil–Ossona de Mendez**:
every graph class of bounded expansion admits low-treedepth colorings (with `f p = p`). -/
theorem admitsLowTreedepthColorings_of_hasBoundedExpansion.{u}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (hBE : HasBoundedExpansion 𝒞) :
    AdmitsLowTreedepthColorings 𝒞 := by
  obtain ⟨d, hd⟩ := hasBoundedExpansion_iff.mp hBE
  let A : ℕ → ℕ := fun r ↦ (2 * d r) * (1 + (r - 1) * (2 * d r + 1))
  let k : ℕ → ℕ := fun p ↦ (2 ^ (p - 1) * A (2 ^ (p - 1))) ^ (2 ^ (p - 1)) + 1
  rw [admitsLowTreedepthColorings_iff]
  refine ⟨id, k, fun V _ G hG p hp ↦ ?_⟩
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let r := 2 ^ (p - 1)
  have hr : 1 ≤ r := Nat.one_le_pow (p - 1) 2 (by decide)
  have hadm : G.admissibility r ≤ A r :=
    admissibility_le_of_shallowMinor_bound hr fun W _ H hHG ↦ hd r G hG H hHG
  have hwcol_le : G.weakColoringNumber r ≤ (r * A r) ^ r :=
    le_trans (G.weakColoringNumber_le_pow r)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left r hadm) r)
  let l₀ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hmem : G.weakColoringNumber r ∈
      {m : ℕ | ∃ _ : LinearOrder V, G.orderedWeakColoringNumber r ≤ m} :=
    Nat.sInf_mem ⟨@orderedWeakColoringNumber V _ l₀ G r, l₀, le_rfl⟩
  obtain ⟨l, hl⟩ := hmem
  let _ : LinearOrder V := l
  exact exists_lowTreedepthColoring_of_weakColoring G hp (le_trans hl hwcol_le)

end TreedepthAndColoring

/-! ### 2. Treewidth Converse and Nešetřil–Ossona de Mendez Characterization -/

section BoundedExpansionConverse

variable {V W : Type*}

/-- Every finite graph with `HasTreedepthLe G d` has treewidth at most `d`
(`G.HasTreewidthLe d`). -/
theorem hasTreewidthLe_of_hasTreedepthLe [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hD : HasTreedepthLe G d) : G.HasTreewidthLe d := by
  classical
  obtain ⟨D⟩ := hasTreedepthLe_iff.mp hD
  let pOpt : Option V → Option (Option V)
    | none => none
    | some v =>
      match D.parent v with
      | none => some none
      | some p => some (some p)
  let dep : Option V → ℕ
    | none => 0
    | some v => (D.level v : ℕ) + 1
  have hdep_lt : ∀ x y : Option V, pOpt x = some y → dep y < dep x := by
    intro x y h
    cases x with
    | none => simp [pOpt] at h
    | some v =>
      dsimp only [pOpt] at h
      cases hDv : D.parent v with
      | none => rw [hDv] at h; cases Option.some.inj h; simp [dep]
      | some p =>
        rw [hDv] at h; cases Option.some.inj h
        have := D.level_parent_lt v p hDv; simp [dep]; omega
  let T : SimpleGraph (Option V) := SimpleGraph.fromRel fun x y ↦ pOpt x = some y
  have hT_adj : ∀ x y : Option V, T.Adj x y ↔ x ≠ y ∧ (pOpt x = some y ∨ pOpt y = some x) := by
    intro x y; simp [T, SimpleGraph.fromRel_adj]
  have hreach_none : ∀ x : Option V, T.Reachable x none := by
    suffices ∀ (k : ℕ) (x : Option V), dep x ≤ k → T.Reachable x none from
      fun x ↦ this (dep x) x le_rfl
    intro k
    induction k with
    | zero =>
      intro x hx
      cases x with
      | none => exact Reachable.refl _
      | some v => simp [dep] at hx
    | succ k ih =>
      intro x hx
      cases x with
      | none => exact Reachable.refl _
      | some v =>
        cases hpx : pOpt (some v) with
        | none => simp [pOpt] at hpx; split at hpx <;> simp at hpx
        | some y =>
          have hlt := hdep_lt (some v) y hpx
          have hadj : T.Adj (some v) y :=
            (hT_adj _ _).mpr ⟨fun h ↦ by rw [h] at hlt; omega, Or.inl hpx⟩
          exact hadj.reachable.trans (ih y (by omega))
  have hT_conn : T.Connected :=
    @Connected.mk _ _ (fun x y ↦ (hreach_none x).trans (hreach_none y).symm) ⟨none⟩
  have hT_acyc : T.IsAcyclic := by
    intro u c hc
    have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset dep hne
    have hm : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' := c.rotate m hm
    have hc' : c'.IsCycle := hc.rotate hm
    have h3 : 3 ≤ c'.length := hc'.three_le_length
    cases hc'eq : c' with
    | nil => simp [hc'eq] at h3
    | @cons _ a _ hma w1 =>
      cases hw1 : w1.reverse with
      | nil =>
        have : w1.length = 0 := by have := congrArg Walk.length hw1; simpa using this
        simp [hc'eq, this] at h3
      | @cons _ b _ hmb w2 =>
        have ha_mem : a ∈ c.support := by
          have : a ∈ c'.support := hc'eq ▸ List.mem_cons_of_mem _ w1.start_mem_support
          rwa [Walk.mem_support_rotate_iff] at this
        have hb_mem : b ∈ c.support := by
          have : b ∈ w1.support := by
            have : b ∈ w1.reverse.support := hw1 ▸ List.mem_cons_of_mem _ w2.start_mem_support
            simpa using this
          have : b ∈ c'.support := hc'eq ▸ List.mem_cons_of_mem _ this
          rwa [Walk.mem_support_rotate_iff] at this
        have ha_le : dep a ≤ dep m := hm_max a (List.mem_toFinset.mpr ha_mem)
        have hb_le : dep b ≤ dep m := hm_max b (List.mem_toFinset.mpr hb_mem)
        have hpa : pOpt m = some a := by
          rcases ((hT_adj m a).mp hma).2 with h | h
          · exact h
          · have := hdep_lt a m h; omega
        have hpb : pOpt m = some b := by
          rcases ((hT_adj m b).mp hmb).2 with h | h
          · exact h
          · have := hdep_lt b m h; omega
        have hab : a = b := Option.some.inj (hpa.symm.trans hpb)
        have hnodup_tail : c'.support.tail.Nodup := hc'.support_nodup
        have hw1_nodup : w1.support.Nodup := by simpa [hc'eq] using hnodup_tail
        have hrev_nodup : w1.reverse.support.Nodup := by simpa using hw1_nodup
        rw [hw1] at hrev_nodup
        have hb_ne_a : b ≠ a := by
          cases hw2 : w2 with
          | nil =>
            have hw1len : w1.length = 1 := by
              simpa [hw2] using congrArg Walk.length hw1
            simp [hc'eq, hw1len] at h3
          | @cons _ x _ hbx w3 =>
            have ha_in_tail : a ∈ (Walk.cons hbx w3).support.tail := by
              have h1 : a ∈ w3.support := w3.end_mem_support
              simp [h1]
            have hnodup_b : (b :: (Walk.cons hbx w3).support.tail).Nodup := by
              have h2 := (List.nodup_cons.mp hrev_nodup).2
              simpa [hw2] using h2
            intro hba; exact (List.nodup_cons.mp hnodup_b).1 (hba ▸ ha_in_tail)
        exact hb_ne_a hab.symm
  have hT_tree : T.IsTree := ⟨hT_conn, hT_acyc⟩
  let X : Option V → Set V
    | none => ∅
    | some v => {u : V | IsForestAncestor D.parent u v}
  have hTD : G.IsTreeDecompositionOfWidthLe T X d := by
    refine ⟨⟨hT_tree, ?_, ?_, ?_⟩, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨some v, isForestAncestor_refl D.parent v⟩
    · intro u v hadj
      rcases D.edge_comparable hadj with h1 | h2
      · exact ⟨some v, h1, isForestAncestor_refl _ _⟩
      · exact ⟨some u, isForestAncestor_refl _ _, h2⟩
    · intro u
      have hto_u : ∀ x : {t : Option V | u ∈ X t},
          (T.induce {t : Option V | u ∈ X t}).Reachable x
            ⟨some u, isForestAncestor_refl D.parent u⟩ := by
        rintro ⟨t, ht⟩
        cases t with
        | none => exact ht.elim
        | some v =>
          change IsForestAncestor D.parent u v at ht
          rw [isForestAncestor_iff] at ht
          induction ht with
          | refl => exact Reachable.refl _
          | @tail b c hub hbc ih =>
            have hpc : pOpt (some c) = some (some b) := by simp [pOpt, hbc]
            have hne : (some c : Option V) ≠ some b := fun h ↦ by
              have := Option.some.inj h; subst this
              have := D.level_parent_lt c c hbc; omega
            have hadj : T.Adj (some c) (some b) := (hT_adj _ _).mpr ⟨hne, Or.inl hpc⟩
            exact (Adj.reachable (G := T.induce {t : Option V | u ∈ X t})
              (u := ⟨some c, isForestAncestor_iff.mpr (Relation.ReflTransGen.tail hub hbc)⟩)
              (v := ⟨some b, isForestAncestor_iff.mpr hub⟩) hadj).trans
              (ih (isForestAncestor_iff.mpr hub))
      intro x y
      exact (hto_u x).trans (hto_u y).symm
    · intro t
      refine ⟨Set.toFinite _, ?_⟩
      cases t with
      | none => simp [X]
      | some v =>
        have hinj : Set.InjOn D.level (X (some v)) := by
          intro a ha b hb heq
          by_contra hne
          rcases D.ancestor_total ha hb with h1 | h2
          · have := D.level_lt_of_ancestor h1 hne; rw [heq] at this; omega
          · have := D.level_lt_of_ancestor h2 (Ne.symm hne); rw [heq] at this; omega
        have hle := Nat.card_le_card_of_injective
          (fun a : X (some v) ↦ D.level a.1)
          (fun a b h ↦ Subtype.ext (hinj a.2 b.2 h))
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
        omega
  exact HasTreewidthLe.of_finite hTD

/-- Every finite chordal graph with clique number at most `t + 1` is `t`-subgraph-degenerate. -/
private lemma isSubgraphDegenerate_of_isChordal [Finite V] {G : SimpleGraph V} {t : ℕ}
    (hch : G.IsChordal) (hω : G.cliqueNum ≤ t + 1) : G.IsSubgraphDegenerate t := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [isSubgraphDegenerate_iff_forall_induce]
  intro S hS
  have _ : Nonempty (S : Set V) := hS.coe_sort
  obtain ⟨s, hs⟩ := (hch.induce (S : Set V)).exists_isSimplicial
  refine ⟨s, ?_⟩
  let K : Finset V := insert s.1 (((G.induce (S : Set V)).neighborFinset s).image Subtype.val)
  have hK_clique : G.IsClique (K : Set V) := by
    intro a ha b hb hab
    simp only [K, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
    rcases ha with rfl | ⟨a', ha', rfl⟩
    · rcases hb with rfl | ⟨b', hb', rfl⟩
      · exact (hab rfl).elim
      · exact hb'
    · rcases hb with rfl | ⟨b', hb', rfl⟩
      · exact ha'.symm
      · exact (isSimplicial_iff.mp hs) ha' hb' (fun h ↦ hab (congrArg Subtype.val h))
  have hK_le : K.card ≤ G.cliqueNum := by
    have h1 : G.IsNClique K.card K := ⟨hK_clique, rfl⟩
    exact le_csSup ⟨Fintype.card V, fun m ⟨s', hs'⟩ ↦ hs'.2 ▸ Finset.card_le_univ s'⟩ ⟨K, h1⟩
  have hs_not_in : s.1 ∉ ((G.induce (S : Set V)).neighborFinset s).image Subtype.val := by
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, not_exists, not_and]
    intro x hx heq
    have : x = s := Subtype.ext heq
    subst this; exact (G.induce (S : Set V)).ne_of_adj hx rfl
  have hK_card : K.card = (G.induce (S : Set V)).degree s + 1 := by
    rw [Finset.card_insert_of_notMem hs_not_in,
      Finset.card_image_of_injective _ Subtype.val_injective]
    rfl
  omega

/-- **Converse of Nešetřil–Ossona de Mendez**:
every graph class admitting low-treedepth colorings has bounded expansion. -/
theorem hasBoundedExpansion_of_admitsLowTreedepthColorings.{u}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (hLTD : AdmitsLowTreedepthColorings 𝒞) :
    HasBoundedExpansion 𝒞 := by
  obtain ⟨f, k, hfk⟩ := admitsLowTreedepthColorings_iff.mp hLTD
  rw [hasBoundedExpansion_iff]
  refine ⟨fun r ↦ 2 ^ (k (2 * r + 2)) * f (2 * r + 2), fun r V _ G hG W _ H hHG ↦ ?_⟩
  classical
  let p := 2 * r + 2
  have hp : 1 ≤ p := by omega
  let K := k p
  let t := f p
  obtain ⟨φ, hφ⟩ := hfk G hG p hp
  obtain ⟨B, c, hc, hrad, hdisj, hadj⟩ := isShallowMinor_iff.mp hHG
  let W_X : Finset (Fin K) → Set W := fun X ↦ {w : W | φ (c w) ∈ X}
  let G_X (X : Finset (Fin K)) : SimpleGraph {v : V | φ v ∈ X} := G.induce {v : V | φ v ∈ X}
  let subB : ∀ (X : Finset (Fin K)) (w : W), Set {v : V | φ v ∈ X} :=
    fun X w ↦ {z : {v : V | φ v ∈ X} | z.1 ∈ B w}
  let branchX : ∀ (X : Finset (Fin K)) (w : W_X X), Set {v : V | φ v ∈ X} :=
    fun X w ↦ Subtype.val '' (((G_X X).induce (subB X w.1)).connectedComponentMk
      ⟨⟨c w.1, w.2⟩, hc w.1⟩).supp
  let H_X : ∀ (X : Finset (Fin K)), SimpleGraph (W_X X) := fun X ↦
    { Adj := fun u v ↦ H.Adj u.1 v.1 ∧ ∃ x ∈ branchX X u, ∃ y ∈ branchX X v, (G_X X).Adj x y
      symm := ⟨fun _ _ ⟨h1, x, hx, y, hy, hxy⟩ ↦ ⟨h1.symm, y, hy, x, hx, hxy.symm⟩⟩
      loopless := ⟨fun u ⟨h1, _⟩ ↦ H.ne_of_adj h1 rfl⟩ }
  have hHX_bound : ∀ X : Finset (Fin K), X.card ≤ p →
      (H_X X).edgeSet.ncard ≤ t * Nat.card W := by
    intro X hXp
    have hminor : IsMinor (H_X X) (G_X X) := by
      refine ⟨branchX X, ?_, ?_, ?_, fun _ _ h ↦ h.2⟩
      · intro w
        exact ⟨⟨c w.1, w.2⟩, ⟨⟨⟨c w.1, w.2⟩, hc w.1⟩, rfl, rfl⟩⟩
      · intro w
        refine @Connected.mk _ _ (fun a b ↦ ?_)
          ⟨⟨⟨c w.1, w.2⟩, ⟨⟨⟨c w.1, w.2⟩, hc w.1⟩, rfl, rfl⟩⟩⟩
        obtain ⟨a', ha', ha_eq⟩ := a.2
        obtain ⟨b', hb', hb_eq⟩ := b.2
        have hreach : ((G_X X).induce (subB X w.1)).Reachable a' b' :=
          ConnectedComponent.exact (ha'.trans hb'.symm)
        obtain ⟨q⟩ := hreach
        have hq_sub : ∀ z ∈ q.support, z.1 ∈ branchX X w := fun z hz ↦ by
          refine ⟨z, ?_, rfl⟩
          exact (ConnectedComponent.sound (q.takeUntil z hz).reachable).symm.trans ha'
        let q' : ((G_X X).induce (branchX X w)).Walk a b := by
          have ha1 : (⟨a'.1, hq_sub a' q.start_mem_support⟩ : branchX X w) = a :=
            Subtype.ext ha_eq
          have hb1 : (⟨b'.1, hq_sub b' q.end_mem_support⟩ : branchX X w) = b :=
            Subtype.ext hb_eq
          rw [← ha1, ← hb1]
          exact walkLiftInduce (q.map ⟨Subtype.val, fun h ↦ h⟩) fun z hz ↦ by
            rw [Walk.support_map] at hz
            obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
            exact hq_sub z' hz'
        exact ⟨q'⟩
      · intro u v huv
        rw [Set.disjoint_left]
        rintro z ⟨z₁, _, rfl⟩ ⟨z₂, _, h2⟩
        have hval : z₁.1.1 = z₂.1.1 := congrArg Subtype.val h2.symm
        exact Set.disjoint_left.mp (hdisj (Subtype.coe_ne_coe.mpr huv)) z₁.2 (hval ▸ z₂.2)
    have htw_G : (G_X X).HasTreewidthLe t := hasTreewidthLe_of_hasTreedepthLe (hφ X hXp)
    have htw_H : (H_X X).HasTreewidthLe t := htw_G.of_isMinor hminor
    obtain ⟨H', hleH', hch, hω⟩ := hasTreewidthLe_iff_exists_isChordal_supergraph.mp htw_H
    have hdeg : H'.IsSubgraphDegenerate t := isSubgraphDegenerate_of_isChordal hch hω
    have _ : Fintype (W_X X) := Fintype.ofFinite (W_X X)
    have _ : Fintype W := Fintype.ofFinite W
    have hedge_le : (H_X X).edgeSet.ncard ≤ t * Nat.card (W_X X) := by
      have h1 : (H_X X).edgeSet.ncard ≤ H'.edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hleH') (Set.toFinite _)
      have h2 : H'.edgeSet.ncard ≤ t * Fintype.card (W_X X) := by
        rw [← H'.coe_edgeFinset, Set.ncard_coe_finset]
        exact hdeg.isDegenerate.card_edgeFinset_le
      rw [Nat.card_eq_fintype_card]; exact le_trans h1 h2
    have hW_le : Nat.card (W_X X) ≤ Nat.card W :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    exact le_trans hedge_le (Nat.mul_le_mul_left t hW_le)
  let embX : ∀ (X : Finset (Fin K)), (H_X X).edgeSet → Sym2 W := fun X e ↦
    Sym2.map Subtype.val e.1
  let GoodX : Finset (Finset (Fin K)) := Finset.univ.filter fun X ↦ X.card ≤ p
  have hcover : H.edgeSet ⊆ ⋃ X ∈ GoodX, Set.range (embX X) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj he
    obtain ⟨px, hpx⟩ := hrad u ⟨x, hx⟩
    obtain ⟨py, hpy⟩ := hrad v ⟨y, hy⟩
    let Sx : Finset V := (px.support.map Subtype.val).toFinset
    let Sy : Finset V := (py.support.map Subtype.val).toFinset
    let X : Finset (Fin K) := (Sx ∪ Sy).image φ
    have hXp : X.card ≤ p := by
      have h1 : Sx.card ≤ r + 1 := by
        calc Sx.card ≤ (px.support.map Subtype.val).length := List.toFinset_card_le _
          _ = px.length + 1 := by simp [Walk.length_support]
          _ ≤ r + 1 := by omega
      have h2 : Sy.card ≤ r + 1 := by
        calc Sy.card ≤ (py.support.map Subtype.val).length := List.toFinset_card_le _
          _ = py.length + 1 := by simp [Walk.length_support]
          _ ≤ r + 1 := by omega
      calc X.card ≤ (Sx ∪ Sy).card := Finset.card_image_le
        _ ≤ Sx.card + Sy.card := Finset.card_union_le _ _
        _ ≤ (r + 1) + (r + 1) := Nat.add_le_add h1 h2
        _ = p := by omega
    have hcu : φ (c u) ∈ X := Finset.mem_image.mpr ⟨c u, Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨c u, hc u⟩, px.start_mem_support, rfl⟩)), rfl⟩
    have hcv : φ (c v) ∈ X := Finset.mem_image.mpr ⟨c v, Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨c v, hc v⟩, py.start_mem_support, rfl⟩)), rfl⟩
    have hx_col : φ x ∈ X := Finset.mem_image.mpr ⟨x, Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨x, hx⟩, px.end_mem_support, rfl⟩)), rfl⟩
    have hy_col : φ y ∈ X := Finset.mem_image.mpr ⟨y, Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨y, hy⟩, py.end_mem_support, rfl⟩)), rfl⟩
    have hx_br : ⟨x, hx_col⟩ ∈ branchX X ⟨u, hcu⟩ := by
      refine ⟨⟨⟨x, hx_col⟩, hx⟩, ?_, rfl⟩
      have hpx_X : ∀ t ∈ px.support, φ t.1 ∈ X := fun t ht ↦
        Finset.mem_image.mpr ⟨t.1, Finset.mem_union_left _
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)), rfl⟩
      have hreach : ((G_X X).induce (subB X u)).Reachable
          ⟨⟨c u, hcu⟩, hc u⟩ ⟨⟨x, hx_col⟩, hx⟩ := by
        suffices ∀ {a b : B u} (q : (G.induce (B u)).Walk a b)
            (hq : ∀ t ∈ q.support, φ t.1 ∈ X),
            ((G_X X).induce (subB X u)).Reachable
              ⟨⟨a.1, hq a q.start_mem_support⟩, a.2⟩
              ⟨⟨b.1, hq b q.end_mem_support⟩, b.2⟩ from
          this px hpx_X
        intro a b q hq
        induction q with
        | nil => exact Reachable.refl _
        | @cons a₁ a₂ _ hadj q' ih =>
          exact (Adj.reachable (G := (G_X X).induce (subB X u))
            (u := ⟨⟨a₁.1, hq a₁ (List.mem_cons_self)⟩, a₁.2⟩)
            (v := ⟨⟨a₂.1, hq a₂ (List.mem_cons_of_mem _ q'.start_mem_support)⟩, a₂.2⟩)
            hadj).trans
            (ih fun t ht ↦ hq t (List.mem_cons_of_mem _ ht))
      exact (ConnectedComponent.sound hreach).symm
    have hy_br : ⟨y, hy_col⟩ ∈ branchX X ⟨v, hcv⟩ := by
      refine ⟨⟨⟨y, hy_col⟩, hy⟩, ?_, rfl⟩
      have hpy_X : ∀ t ∈ py.support, φ t.1 ∈ X := fun t ht ↦
        Finset.mem_image.mpr ⟨t.1, Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)), rfl⟩
      have hreach : ((G_X X).induce (subB X v)).Reachable
          ⟨⟨c v, hcv⟩, hc v⟩ ⟨⟨y, hy_col⟩, hy⟩ := by
        suffices ∀ {a b : B v} (q : (G.induce (B v)).Walk a b)
            (hq : ∀ t ∈ q.support, φ t.1 ∈ X),
            ((G_X X).induce (subB X v)).Reachable
              ⟨⟨a.1, hq a q.start_mem_support⟩, a.2⟩
              ⟨⟨b.1, hq b q.end_mem_support⟩, b.2⟩ from
          this py hpy_X
        intro a b q hq
        induction q with
        | nil => exact Reachable.refl _
        | @cons a₁ a₂ _ hadj q' ih =>
          exact (Adj.reachable (G := (G_X X).induce (subB X v))
            (u := ⟨⟨a₁.1, hq a₁ (List.mem_cons_self)⟩, a₁.2⟩)
            (v := ⟨⟨a₂.1, hq a₂ (List.mem_cons_of_mem _ q'.start_mem_support)⟩, a₂.2⟩)
            hadj).trans
            (ih fun t ht ↦ hq t (List.mem_cons_of_mem _ ht))
      exact (ConnectedComponent.sound hreach).symm
    have heX : (H_X X).Adj ⟨u, hcu⟩ ⟨v, hcv⟩ :=
      ⟨he, ⟨x, hx_col⟩, hx_br, ⟨y, hy_col⟩, hy_br, hxy⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXp⟩)
      ⟨⟨s(⟨u, hcu⟩, ⟨v, hcv⟩), heX⟩, rfl⟩
  have hbi : ∀ s : Finset (Finset (Fin K)),
      (⋃ X ∈ s, Set.range (embX X)).ncard ≤ ∑ X ∈ s, (Set.range (embX X)).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      have heq : (⋃ X ∈ insert a s, Set.range (embX X)) =
          Set.range (embX a) ∪ ⋃ X ∈ s, Set.range (embX X) := by ext x; simp
      rw [heq]
      exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
  have hGood_card : GoodX.card ≤ 2 ^ K := by
    calc GoodX.card
        ≤ (Finset.univ : Finset (Finset (Fin K))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ K := by simp [Fintype.card_fin]
  calc H.edgeSet.ncard
      ≤ (⋃ X ∈ GoodX, Set.range (embX X)).ncard := Set.ncard_le_ncard hcover (Set.toFinite _)
    _ ≤ ∑ X ∈ GoodX, (Set.range (embX X)).ncard := hbi GoodX
    _ ≤ ∑ X ∈ GoodX, (H_X X).edgeSet.ncard := Finset.sum_le_sum fun X _ ↦ by
        rw [← Set.image_univ]
        exact le_trans (Set.ncard_image_le (Set.toFinite _))
          (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
    _ ≤ ∑ _X ∈ GoodX, (t * Nat.card W) :=
        Finset.sum_le_sum fun X hX ↦ hHX_bound X (Finset.mem_filter.mp hX).2
    _ = GoodX.card * (t * Nat.card W) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ K * (t * Nat.card W) := Nat.mul_le_mul_right _ hGood_card
    _ = 2 ^ K * t * Nat.card W := by ring

/-- **Theorem (Nešetřil–Ossona de Mendez, `main.tex:804-807`)**:
a class of graphs has bounded expansion if and only if it admits low-treedepth colorings. -/
theorem thm_nesetril_ossona_de_mendez.{u}
    (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) :
    HasBoundedExpansion 𝒞 ↔ AdmitsLowTreedepthColorings 𝒞 :=
  ⟨admitsLowTreedepthColorings_of_hasBoundedExpansion,
   hasBoundedExpansion_of_admitsLowTreedepthColorings⟩

/-- **Planar graphs admit low-treedepth colorings** (`main.tex:809-810`). -/
theorem admitsLowTreedepthColorings_isWagnerPlanar.{u} :
    AdmitsLowTreedepthColorings (fun ⦃V : Type u⦄ (G : SimpleGraph V) ↦ G.IsWagnerPlanar) :=
  (thm_nesetril_ossona_de_mendez _).mp hasBoundedExpansion_isWagnerPlanar

end BoundedExpansionConverse

/-! ### 3. Trémaux Spanning-Tree Treedepth Decompositions -/

section TremauxSpanningTree

variable {V : Type*}

/-- Helper: given a walk `q : G.Walk a b` ending at `b` with `b ≠ a`, whose prefix avoids `a`
except at the start, extract a neighbor `w` of `a` and a subwalk from `w` to `b` avoiding `a`. -/
private lemma walk_first_step_avoid_start {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hab : b ≠ a) :
    ∃ (w : V) (q : G.Walk w b), G.Adj a w ∧ a ∉ q.support := by
  classical
  let pr := p.reverse
  have ha_mem : a ∈ pr.support := by simp [pr]
  let tu := pr.takeUntil a ha_mem
  have hne_take : ∀ {s t : V} (ww : G.Walk s t) (hs : a ∈ ww.support),
      ∀ z ∈ (ww.takeUntil a hs).support.dropLast, z ≠ a := by
    intro s t ww hs
    induction ww with
    | @nil u =>
      intro z hz
      have hu : a = u := List.mem_singleton.mp hs
      subst hu
      unfold Walk.takeUntil at hz; simp at hz
    | @cons a₁ a₂ b₁ h12 ww' ihw =>
      by_cases ha₁ : a₁ = a
      · subst ha₁; intro z hz
        unfold Walk.takeUntil at hz; simp at hz
      · intro z hz
        have ha_mem' : a ∈ ww'.support := by
          rcases List.mem_cons.mp hs with h | h
          · exact (ha₁ h.symm).elim
          · exact h
        have htu : (Walk.cons h12 ww').takeUntil a hs =
            Walk.cons h12 (ww'.takeUntil a ha_mem') := by
          simp [Walk.takeUntil, ha₁]
        rw [htu, Walk.support_cons] at hz
        have hne_nil : (ww'.takeUntil a ha_mem').support ≠ [] :=
          Walk.support_ne_nil (ww'.takeUntil a ha_mem')
        rw [List.dropLast_cons_of_ne_nil hne_nil] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ha₁
        · exact ihw _ z hz'
  cases hrev : tu.reverse with
  | nil =>
    have htu_len : tu.length = 0 := by
      have := congrArg Walk.length hrev; simpa using this
    exact (hab (Walk.eq_of_length_eq_zero htu_len)).elim
  | @cons _ w _ haw qtail =>
    refine ⟨w, qtail, haw, fun hmem ↦ ?_⟩
    have hmem_tu : a ∈ tu.support.dropLast := by
      have heq : tu = (Walk.cons haw qtail).reverse := by rw [← hrev]; simp
      rw [heq, Walk.support_reverse, Walk.support_cons, List.reverse_cons, List.dropLast_concat]
      exact List.mem_reverse.mpr hmem
    exact hne_take pr ha_mem a hmem_tu rfl

/-- Every finite connected graph `H` rooted at `r : V` admits a Trémaux (DFS) spanning tree
`parent : V → Option V` with exact tree depth `depth : V → ℕ`:
- `parent r = none` and `depth r = 0`;
- every `v ≠ r` has `parent v = some p` with `H.Adj v p` and `depth p + 1 = depth v`;
- every edge of `H` joins an ancestor and a descendant in `parent`. -/
theorem exists_tremaux_tree [Finite V] {H : SimpleGraph V} (hconn : H.Connected) (r : V) :
    ∃ (parent : V → Option V) (depth : V → ℕ),
      parent r = none ∧ depth r = 0 ∧
      (∀ v : V, v ≠ r → ∃ p : V, parent v = some p ∧ H.Adj v p ∧ depth p + 1 = depth v) ∧
      (∀ ⦃u v : V⦄, H.Adj u v → IsForestAncestor parent u v ∨ IsForestAncestor parent v u) := by
  suffices h : ∀ n : ℕ, ∀ {W : Type _} [Finite W] (G : SimpleGraph W),
      Nat.card W = n → G.Connected → ∀ r₀ : W,
        ∃ (parent : W → Option W) (depth : W → ℕ),
          parent r₀ = none ∧ depth r₀ = 0 ∧
          (∀ v : W, v ≠ r₀ → ∃ p : W, parent v = some p ∧ G.Adj v p ∧ depth p + 1 = depth v) ∧
          (∀ ⦃u v : W⦄, G.Adj u v → IsForestAncestor parent u v ∨ IsForestAncestor parent v u) from
    h (Nat.card V) H rfl hconn r
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ G hn hG r₀
    classical
    let G' := G.induce ({r₀}ᶜ : Set W)
    have hex_att : ∀ C : G'.ConnectedComponent, ∃ w : C.supp, G.Adj r₀ w.1.1 := by
      intro C
      obtain ⟨x, hx⟩ := C.nonempty_supp
      obtain ⟨p⟩ := hG.preconnected r₀ x.1
      obtain ⟨w, qtail, hrw, hr₀_not_tail⟩ := walk_first_step_avoid_start p x.2
      have hw_ne : w ≠ r₀ := fun h ↦ hr₀_not_tail (h ▸ qtail.start_mem_support)
      have hqtail_compl : ∀ t ∈ qtail.support, t ∈ ({r₀}ᶜ : Set W) := fun t ht htr ↦
        hr₀_not_tail (htr ▸ ht)
      have hreach : G'.Reachable ⟨w, hw_ne⟩ x := ⟨walkLiftInduce qtail hqtail_compl⟩
      have hwC : G'.connectedComponentMk ⟨w, hw_ne⟩ = C :=
        (ConnectedComponent.sound hreach).trans hx
      exact ⟨⟨⟨w, hw_ne⟩, hwC⟩, hrw⟩
    have hcomp_sol : ∀ C : G'.ConnectedComponent,
        ∃ (pC : C.supp → Option C.supp) (dC : C.supp → ℕ),
          pC (hex_att C).choose = none ∧ dC (hex_att C).choose = 0 ∧
          (∀ v : C.supp, v ≠ (hex_att C).choose →
            ∃ p : C.supp, pC v = some p ∧ C.toSimpleGraph.Adj v p ∧ dC p + 1 = dC v) ∧
          (∀ ⦃u v : C.supp⦄, C.toSimpleGraph.Adj u v →
            IsForestAncestor pC u v ∨ IsForestAncestor pC v u) := by
      intro C
      have hcard_lt : Nat.card C.supp < n := by
        rw [← hn]
        let S : Set W := Set.range fun x : C.supp ↦ x.1.1
        have hsub : S ⊂ Set.univ := by
          refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
          obtain ⟨⟨⟨_, hne⟩, _⟩, heq⟩ := h (Set.mem_univ r₀)
          exact hne heq
        have hinj : Function.Injective (fun x : C.supp ↦ x.1.1) :=
          fun a b h ↦ Subtype.ext (Subtype.ext h)
        have h1 : Nat.card C.supp = S.ncard := by
          rw [Set.ncard_range_of_injective hinj]
        rw [h1]
        simpa [Set.ncard_univ] using Set.ncard_lt_ncard hsub Set.finite_univ
      exact ih (Nat.card C.supp) hcard_lt C.toSimpleGraph rfl C.connected_toSimpleGraph
        (hex_att C).choose
    let pC : ∀ (C : G'.ConnectedComponent), C.supp → Option C.supp := fun C ↦ (hcomp_sol C).choose
    let dC : ∀ (C : G'.ConnectedComponent), C.supp → ℕ :=
      fun C ↦ (hcomp_sol C).choose_spec.choose
    have hpC_spec := fun C ↦ (hcomp_sol C).choose_spec.choose_spec
    let parent : W → Option W := fun v ↦
      if hv : v = r₀ then none
      else
        let C := G'.connectedComponentMk ⟨v, hv⟩
        match pC C ⟨⟨v, hv⟩, rfl⟩ with
        | none => some r₀
        | some q => some q.1.1
    let depth : W → ℕ := fun v ↦
      if hv : v = r₀ then 0
      else dC (G'.connectedComponentMk ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩ + 1
    have hstep_ne : ∀ v : W, v ≠ r₀ →
        ∃ p : W, parent v = some p ∧ G.Adj v p ∧ depth p + 1 = depth v := by
      intro v hv
      let C := G'.connectedComponentMk ⟨v, hv⟩
      by_cases hva : (⟨⟨v, hv⟩, rfl⟩ : C.supp) = (hex_att C).choose
      · refine ⟨r₀, ?_, ?_, ?_⟩
        · dsimp only [parent]; rw [dite_eq_right_of_eq_false (eq_false hv)]
          change (match pC C ⟨⟨v, hv⟩, rfl⟩ with | none => some r₀ | some q => some q.1.1) = some r₀
          rw [hva]; dsimp only [pC]; rw [(hpC_spec C).1]
        · have hadj := (hex_att C).choose_spec
          have hv_eq : v = (hex_att C).choose.1.1 := congrArg (fun t : C.supp ↦ t.1.1) hva
          exact hv_eq ▸ hadj.symm
        · dsimp only [depth]
          rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_right_of_eq_false (eq_false hv)]
          change 0 + 1 = dC C ⟨⟨v, hv⟩, rfl⟩ + 1
          rw [hva]; dsimp only [dC]; rw [(hpC_spec C).2.1]
      · obtain ⟨q, hq_eq, hq_adj, hq_dep⟩ := (hpC_spec C).2.2.1 ⟨⟨v, hv⟩, rfl⟩ hva
        refine ⟨q.1.1, ?_, hq_adj, ?_⟩
        · dsimp only [parent]; rw [dite_eq_right_of_eq_false (eq_false hv)]
          change (match pC C ⟨⟨v, hv⟩, rfl⟩ with | none => some r₀ | some q => some q.1.1) =
            some q.1.1
          dsimp only [pC]; rw [hq_eq]
        · have hqne : q.1.1 ≠ r₀ := q.1.2
          dsimp only [depth]
          rw [dite_eq_right_of_eq_false (eq_false hqne), dite_eq_right_of_eq_false (eq_false hv)]
          have hqC : G'.connectedComponentMk ⟨q.1.1, hqne⟩ = C := q.2
          have hdq : ∀ {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ = C₂)
              (x : ({r₀}ᶜ : Set W)) (hx₁ : G'.connectedComponentMk x = C₁)
              (hx₂ : G'.connectedComponentMk x = C₂),
              dC C₁ ⟨x, hx₁⟩ = dC C₂ ⟨x, hx₂⟩ := by rintro _ _ rfl _ _ _; rfl
          have hqeta : (⟨q.1.1, hqne⟩ : ({r₀}ᶜ : Set W)) = q.1 := Subtype.ext rfl
          rw [hdq hqC ⟨q.1.1, hqne⟩ rfl hqC]
          have hqeq : (⟨⟨q.1.1, hqne⟩, hqC⟩ : C.supp) = q := Subtype.ext hqeta
          rw [hqeq]; dsimp only [dC]; exact congrArg (· + 1) hq_dep
    have hr₀_anc : ∀ v : W, IsForestAncestor parent r₀ v := by
      suffices ∀ (k : ℕ) (v : W), depth v ≤ k → IsForestAncestor parent r₀ v from
        fun v ↦ this (depth v) v le_rfl
      intro k
      induction k with
      | zero =>
        intro v hv
        by_cases hvr : v = r₀
        · subst hvr; exact isForestAncestor_refl _ _
        · simp [depth, hvr] at hv
      | succ k ih =>
        intro v hv
        by_cases hvr : v = r₀
        · subst hvr; exact isForestAncestor_refl _ _
        · obtain ⟨p, hp_eq, _, hp_dep⟩ := hstep_ne v hvr
          exact (ih p (by omega)).trans (isForestAncestor_of_parent hp_eq)
    have hanc_C : ∀ (C : G'.ConnectedComponent) {a b : C.supp},
        IsForestAncestor (pC C) a b → IsForestAncestor parent a.1.1 b.1.1 := by
      intro C a b hab
      rw [isForestAncestor_iff] at hab
      induction hab with
      | refl => exact isForestAncestor_refl _ _
      | @tail m n _ hmn ih =>
        have hnne : n.1.1 ≠ r₀ := n.1.2
        have hnC : G'.connectedComponentMk ⟨n.1.1, hnne⟩ = C := n.2
        have hstep : parent n.1.1 = some m.1.1 := by
          dsimp only [parent]; rw [dite_eq_right_of_eq_false (eq_false hnne)]
          have hpar : ∀ {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ = C₂)
              (x : ({r₀}ᶜ : Set W)) (hx₁ : G'.connectedComponentMk x = C₁)
              (hx₂ : G'.connectedComponentMk x = C₂),
              (match pC C₁ ⟨x, hx₁⟩ with | none => some r₀ | some q => some q.1.1) =
              (match pC C₂ ⟨x, hx₂⟩ with | none => some r₀ | some q => some q.1.1) := by
            rintro _ _ rfl _ _ _; rfl
          rw [hpar hnC ⟨n.1.1, hnne⟩ rfl hnC]
          have hneq : (⟨⟨n.1.1, hnne⟩, hnC⟩ : C.supp) = n := Subtype.ext (Subtype.ext rfl)
          rw [hneq, hmn]
        exact ih.trans (isForestAncestor_of_parent hstep)
    refine ⟨parent, depth, by simp [parent], by simp [depth], hstep_ne, fun u v hadj ↦ ?_⟩
    by_cases hur : u = r₀
    · subst hur; exact Or.inl (hr₀_anc v)
    · by_cases hvr : v = r₀
      · subst hvr; exact Or.inr (hr₀_anc u)
      · let C := G'.connectedComponentMk ⟨u, hur⟩
        have hvC : G'.connectedComponentMk ⟨v, hvr⟩ = C :=
          ConnectedComponent.sound (Adj.reachable (G := G') (u := ⟨u, hur⟩) (v := ⟨v, hvr⟩)
            hadj).symm
        rcases (hpC_spec C).2.2.2 (u := ⟨⟨u, hur⟩, rfl⟩) (v := ⟨⟨v, hvr⟩, hvC⟩) hadj with h1 | h2
        · exact Or.inl (hanc_C C h1)
        · exact Or.inr (hanc_C C h2)

/-- **Spanning-tree treedepth decomposition** (`main.tex:852-866`, `main.tex:1298-1375`):
every finite connected nonempty graph `H` with `HasTreedepthLe H d` and root `r : V` admits a
`TreedepthDecomp H (2 ^ d)` that is a spanning tree of `H` rooted at `r`, i.e.:
`T.parent r = none`, `(T.level r : ℕ) = 0`, and every `v ≠ r` has `T.parent v = some p` with
`H.Adj v p` and `(T.level p : ℕ) + 1 = T.level v`. -/
theorem exists_spanning_treedepthDecomp [Finite V] {H : SimpleGraph V} {d : ℕ}
    (hconn : H.Connected) (htd : HasTreedepthLe H d) (r : V) :
    ∃ T : TreedepthDecomp H (2 ^ d),
      T.parent r = none ∧ (T.level r : ℕ) = 0 ∧
      ∀ v : V, v ≠ r → ∃ p : V, T.parent v = some p ∧ H.Adj v p ∧
        (T.level p : ℕ) + 1 = T.level v := by
  obtain ⟨parent, depth, hpr, hdr, hstep, hcomp⟩ := exists_tremaux_tree hconn r
  have hpath : ∀ (k : ℕ) (v : V), depth v = k →
      ∃ q : H.Walk v r, q.IsPath ∧ q.length = k ∧ ∀ x ∈ q.support, depth x ≤ k := by
    intro k
    induction k with
    | zero =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr; exact ⟨Walk.nil, Walk.IsPath.nil, rfl, by simp [hdr]⟩
      · obtain ⟨_, _, _, hdep⟩ := hstep v hvr; omega
    | succ k ih =>
      intro v hv
      have hvr : v ≠ r := fun h ↦ by rw [h, hdr] at hv; omega
      obtain ⟨p, _, hvp, hdep⟩ := hstep v hvr
      obtain ⟨q', hq'_path, hq'_len, hq'_dep⟩ := ih p (by omega)
      have hv_not : v ∉ q'.support := fun h ↦ by
        have := hq'_dep v h; omega
      refine ⟨Walk.cons hvp q', Walk.IsPath.cons hq'_path hv_not, by simp [hq'_len], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact le_trans (hq'_dep x hx') (by omega)
  have hdepth_lt : ∀ v : V, depth v < 2 ^ d := by
    intro v
    obtain ⟨q, hq_path, hq_len, _⟩ := hpath (depth v) v rfl
    have hle := treedepth_path_support_le htd hq_path
    rw [Walk.length_support, hq_len] at hle
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    omega
  refine ⟨{
    parent := parent
    level := fun v ↦ ⟨depth v, hdepth_lt v⟩
    level_parent_lt := fun v p hp ↦ by
      by_cases hvr : v = r
      · subst hvr; rw [hpr] at hp; simp at hp
      · obtain ⟨p', hp', _, hdep⟩ := hstep v hvr
        have : p' = p := Option.some.inj (hp'.symm.trans hp)
        subst this; dsimp only; omega
    edge_comparable := hcomp
  }, hpr, hdr, fun v hvr ↦ hstep v hvr⟩

end TremauxSpanningTree

end Papers.arxiv_2607_13677

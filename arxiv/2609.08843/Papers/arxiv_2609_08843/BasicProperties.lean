module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Pujol, "Graph-based automata",
   arXiv:2609.08843 (v1), https://arxiv.org/abs/2609.08843. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2609_08843.Defs
/-! # Basic Properties of Graph-Based Automata
This module formalizes Section 2.2 of `arXiv:2609.08843v1`: decorated path graphs `pathGraph w`,
Proposition 2 (`prop:basic-prop`), Proposition 4 (`prop:directed-cycle-necessary`), the 6-vertex
dumbbell counterexample, Corollary 5, the 3-colored rainbow triangle (`fig:rainbow_triangle`),
and Propositions 6, 7, and 8. -/
@[expose] public section
namespace Papers.arxiv_2609_08843
variable {V V₁ V₂ C : Type*}
/-! ### Decorated Path Graphs -/
/-- Underlying edge color of a directed step arrow `a : DirArrow C`. -/
def DirArrow.color : DirArrow C → C | .fwd c => c | .bwd c => c
@[simp] theorem DirArrow.color_fwd (c : C) : (DirArrow.fwd c).color = c := rfl
@[simp] theorem DirArrow.color_bwd (c : C) : (DirArrow.bwd c).color = c := rfl
@[simp] theorem DirArrow.color_inv (a : DirArrow C) : a.inv.color = a.color := by cases a <;> rfl
/-- The decorated path graph `A_w` on `Fin (w.length + 1)` realizing a word `w`. -/
def pathGraph (w : List (DirArrow C)) : DecoratedGraph (Fin (w.length + 1)) C where
  adj i j c := (∃ k : Fin w.length, i.1 = k.1 ∧ j.1 = k.1 + 1 ∧ w[k] = .fwd c) ∨
    (∃ k : Fin w.length, j.1 = k.1 ∧ i.1 = k.1 + 1 ∧ w[k] = .bwd c)
theorem pathGraph_def (w : List (DirArrow C)) (i j : Fin (w.length + 1)) (c : C) :
    (pathGraph w).adj i j c ↔ (∃ k : Fin w.length, i.1 = k.1 ∧ j.1 = k.1 + 1 ∧ w[k] = .fwd c) ∨
      (∃ k : Fin w.length, j.1 = k.1 ∧ i.1 = k.1 + 1 ∧ w[k] = .bwd c) := Iff.rfl
@[simp] theorem pathGraph_adj_iff (w : List (DirArrow C)) (i j : Fin (w.length + 1)) (c : C) :
    (pathGraph w).adj i j c ↔ (∃ k : Fin w.length, i.1 = k.1 ∧ j.1 = k.1 + 1 ∧ w[k] = .fwd c) ∨
      (∃ k : Fin w.length, j.1 = k.1 ∧ i.1 = k.1 + 1 ∧ w[k] = .bwd c) := Iff.rfl
theorem mem_pathGraph_toNFA_step_iff (w : List (DirArrow C)) (i j : Fin (w.length + 1))
    (a : DirArrow C) : j ∈ (pathGraph w).toNFA.step i a ↔
      (∃ k : Fin w.length, i.1 = k.1 ∧ j.1 = k.1 + 1 ∧ w[k] = a) ∨
      (∃ k : Fin w.length, j.1 = k.1 ∧ i.1 = k.1 + 1 ∧ (w[k]).inv = a) := by
  cases a with
  | fwd c =>
    simp only [DecoratedGraph.mem_toNFA_step_fwd, pathGraph_adj_iff]; refine or_congr Iff.rfl
      (exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by cases w[k] <;> simp)
  | bwd c =>
    simp only [DecoratedGraph.mem_toNFA_step_bwd, pathGraph_adj_iff]; rw [or_comm]
    refine or_congr (exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
      (exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_) <;>
    (cases w[k] <;> simp)
theorem pathGraph_step_castSucc (w : List (DirArrow C)) (k : Fin w.length) :
    k.succ ∈ (pathGraph w).toNFA.step k.castSucc w[k] :=
  (mem_pathGraph_toNFA_step_iff w k.castSucc k.succ w[k]).mpr (Or.inl ⟨k, rfl, rfl, rfl⟩)
private def pathGraphShiftHom (a : DirArrow C) (w : List (DirArrow C)) :
    pathGraph w →dg pathGraph (a :: w) where
  toFun := Fin.succ
  map_adj' {_ _ _} h := h.elim
    (fun ⟨k, hi, hj, hk⟩ ↦ Or.inl ⟨k.succ, congrArg (· + 1) hi, congrArg (· + 1) hj, hk⟩)
    (fun ⟨k, hj, hi, hk⟩ ↦ Or.inr ⟨k.succ, congrArg (· + 1) hj, congrArg (· + 1) hi, hk⟩)
private theorem last_mem_pathGraph_evalFrom_zero (w : List (DirArrow C)) :
    Fin.last w.length ∈ (pathGraph w).toNFA.evalFrom {0} w := by
  induction w with | nil => simp [Fin.last] | cons a w ih =>
    exact ((pathGraph (a :: w)).mem_evalFrom_singleton_cons _ _ _ _).mpr ⟨(0 : Fin _).succ,
      pathGraph_step_castSucc (a :: w) 0, (pathGraphShiftHom a w).evalFrom_subset ih⟩
theorem mem_pathGraph_language_self (w : List (DirArrow C)) : w ∈ (pathGraph w).language :=
  (pathGraph w).mem_language_iff.mpr ⟨0, Fin.last w.length, last_mem_pathGraph_evalFrom_zero w⟩
theorem pathGraph_isConnected (w : List (DirArrow C)) : (pathGraph w).IsConnected := by
  rw [DecoratedGraph.isConnected_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun i ↦ ?_⟩; induction i using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl 0 | succ k ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_); rw [DecoratedGraph.toSimpleGraph_adj]
    refine ⟨by simp [Fin.ext_iff], (w[k]).color, ?_⟩; cases h : w[k] <;>
      [exact Or.inl (Or.inl ⟨k, rfl, rfl, h⟩); exact Or.inr (Or.inr ⟨k, rfl, rfl, h⟩)]
/-! ### Proposition 2: Basic Properties of Graph-Based Languages -/
namespace DecoratedGraph
theorem language_wordInv (G : DecoratedGraph V C) {w : List (DirArrow C)} (hw : w ∈ G.language) :
    wordInv w ∈ G.language := let ⟨u, v, huv⟩ := G.mem_language_iff.mp hw
  G.mem_language_iff.mpr ⟨v, u, (G.mem_evalFrom_singleton_wordInv_iff u v w).mpr huv⟩
@[simp] theorem wordInv_mem_language_iff (G : DecoratedGraph V C) {w : List (DirArrow C)} :
    wordInv w ∈ G.language ↔ w ∈ G.language :=
  ⟨fun h ↦ wordInv_wordInv w ▸ G.language_wordInv h, G.language_wordInv⟩
theorem language_factor (G : DecoratedGraph V C) {x u y : List (DirArrow C)}
    (h : x ++ u ++ y ∈ G.language) : u ∈ G.language := by
  obtain ⟨p, q, hpq⟩ := G.mem_language_iff.mp h
  obtain ⟨r, hpr, _⟩ := (G.mem_evalFrom_singleton_append p q (x ++ u) y).mp hpq
  obtain ⟨s, _, hsr⟩ := (G.mem_evalFrom_singleton_append p r x u).mp hpr
  exact G.mem_language_iff.mpr ⟨s, r, hsr⟩
theorem language_prefix (G : DecoratedGraph V C) {u y : List (DirArrow C)}
    (h : u ++ y ∈ G.language) : u ∈ G.language :=
  G.language_factor (x := []) (u := u) (y := y) (by simpa using h)
theorem language_suffix (G : DecoratedGraph V C) {x u : List (DirArrow C)}
    (h : x ++ u ∈ G.language) : u ∈ G.language :=
  G.language_factor (x := x) (u := u) (y := []) (by simpa using h)
private theorem exists_hom_pathGraph_of_mem_evalFrom (G : DecoratedGraph V C) {u v : V}
    {w : List (DirArrow C)} (h : v ∈ G.toNFA.evalFrom {u} w) :
    ∃ f : pathGraph w →dg G, f 0 = u := by
  induction w generalizing u with
  | nil => exact ⟨⟨fun _ ↦ u, fun {_ _ _} h ↦ h.elim (fun ⟨k, _⟩ ↦ Fin.elim0 k)
      (fun ⟨k, _⟩ ↦ Fin.elim0 k)⟩, rfl⟩
  | cons a w ih =>
    obtain ⟨x, hx, hv⟩ := (G.mem_evalFrom_singleton_cons u v a w).mp h
    obtain ⟨f', hf'0⟩ := ih hv; refine ⟨⟨Fin.cases u f', fun {i j c} hij ↦ ?_⟩, rfl⟩
    rcases hij with ⟨k, hi, hj, hk⟩ | ⟨k, hj, hi, hk⟩ <;> cases k using Fin.cases
    · have hi' : i = 0 := Fin.ext hi; have hj' : j = (0 : Fin (w.length + 1)).succ := Fin.ext hj
      subst hi' hj'; change a = .fwd c at hk; subst hk
      rw [Fin.cases_zero, Fin.cases_succ, hf'0]; exact hx
    · rename_i k'; have hi' : i = k'.castSucc.succ := Fin.ext hi
      have hj' : j = k'.succ.succ := Fin.ext hj; subst hi' hj'
      exact f'.map_adj (Or.inl ⟨k', rfl, rfl, hk⟩)
    · have hj' : j = 0 := Fin.ext hj; have hi' : i = (0 : Fin (w.length + 1)).succ := Fin.ext hi
      subst hj' hi'; change a = .bwd c at hk; subst hk
      rw [Fin.cases_zero, Fin.cases_succ, hf'0]; exact hx
    · rename_i k'; have hj' : j = k'.castSucc.succ := Fin.ext hj
      have hi' : i = k'.succ.succ := Fin.ext hi; subst hj' hi'
      exact f'.map_adj (Or.inr ⟨k', rfl, rfl, hk⟩)
theorem mem_language_iff_nonempty_hom_pathGraph (G : DecoratedGraph V C)
    (w : List (DirArrow C)) : w ∈ G.language ↔ Nonempty (pathGraph w →dg G) :=
  ⟨fun hw ↦ let ⟨_, _, huv⟩ := G.mem_language_iff.mp hw
    ⟨(G.exists_hom_pathGraph_of_mem_evalFrom huv).choose⟩,
   fun ⟨f⟩ ↦ f.language_subset (mem_pathGraph_language_self w)⟩
private theorem mem_evalFrom_disjointUnion (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    {x y : V₁ ⊕ V₂} {w : List (DirArrow C)} (h : y ∈ (G ⊔dg H).toNFA.evalFrom {x} w) :
    (∃ u v : V₁, x = .inl u ∧ y = .inl v ∧ v ∈ G.toNFA.evalFrom {u} w) ∨
    (∃ u v : V₂, x = .inr u ∧ y = .inr v ∧ v ∈ H.toNFA.evalFrom {u} w) := by
  induction w generalizing x with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h; rcases x with u | u <;> subst h <;>
      [exact Or.inl ⟨u, u, rfl, rfl, by simp⟩; exact Or.inr ⟨u, u, rfl, rfl, by simp⟩]
  | cons a w ih =>
    obtain ⟨z, hxz, hzy⟩ := ((G ⊔dg H).mem_evalFrom_singleton_cons x y a w).mp h
    rcases ih hzy with ⟨u₁, v₁, rfl, rfl, hv₁⟩ | ⟨u₂, v₂, rfl, rfl, hv₂⟩ <;> rcases x with u₀ | u₀
    · exact Or.inl ⟨u₀, v₁, rfl, rfl,
        (G.mem_evalFrom_singleton_cons u₀ v₁ a w).mpr ⟨u₁, by cases a <;> exact hxz, hv₁⟩⟩
    · cases a <;> exact False.elim hxz
    · cases a <;> exact False.elim hxz
    · exact Or.inr ⟨u₀, v₂, rfl, rfl,
        (H.mem_evalFrom_singleton_cons u₀ v₂ a w).mpr ⟨u₂, by cases a <;> exact hxz, hv₂⟩⟩
@[simp] theorem mem_language_disjointUnion (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (w : List (DirArrow C)) : w ∈ (G ⊔dg H).language ↔ w ∈ G.language ∨ w ∈ H.language := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun hw ↦ (inlHom G H).language_subset hw)
    (fun hw ↦ (inrHom G H).language_subset hw)⟩
  obtain ⟨x, y, hxy⟩ := (G ⊔dg H).mem_language_iff.mp hw
  rcases mem_evalFrom_disjointUnion G H hxy with ⟨u, v, _, _, huv⟩ | ⟨u, v, _, _, huv⟩ <;>
    [exact Or.inl (G.mem_language_iff.mpr ⟨u, v, huv⟩);
      exact Or.inr (H.mem_language_iff.mpr ⟨u, v, huv⟩)]
theorem language_disjointUnion (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    (G ⊔dg H).language = G.language ⊔ H.language := Set.ext (mem_language_disjointUnion G H)
@[simp] theorem mem_language_tensorProd (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (w : List (DirArrow C)) : w ∈ (G ×dg H).language ↔ w ∈ G.language ∧ w ∈ H.language := by
  rw [mem_language_iff_nonempty_hom_pathGraph, G.mem_language_iff_nonempty_hom_pathGraph,
    H.mem_language_iff_nonempty_hom_pathGraph]
  exact ⟨fun ⟨f⟩ ↦ ⟨⟨(fstHom G H).comp f⟩, ⟨(sndHom G H).comp f⟩⟩, fun ⟨⟨f⟩, ⟨g⟩⟩ ↦ ⟨prodHom f g⟩⟩
theorem language_tensorProd (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    (G ×dg H).language = G.language ⊓ H.language := Set.ext (mem_language_tensorProd G H)
private theorem Hom.IsCoveringMap.lift_evalFrom {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    {f : G →dg H} (hf : f.IsCoveringMap) (u : V₁) {v' : V₂} {w : List (DirArrow C)}
    (h : v' ∈ H.toNFA.evalFrom {f u} w) : ∃ v : V₁, v ∈ G.toNFA.evalFrom {u} w ∧ f v = v' := by
  induction w generalizing u with
  | nil => simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h; exact ⟨u, by simp, h.symm⟩
  | cons a w ih =>
    obtain ⟨x', hx', hv'⟩ := (H.mem_evalFrom_singleton_cons (f u) v' a w).mp h
    obtain ⟨x, hux, rfl⟩ : ∃ x : V₁, x ∈ G.toNFA.step u a ∧ f x = x' := by
      cases a <;> [exact (hf.existsUnique_out u hx').exists;
        exact (hf.existsUnique_in u hx').exists]
    obtain ⟨v, hxv, hfv⟩ := ih x hv'
    exact ⟨v, (G.mem_evalFrom_singleton_cons u v a w).mpr ⟨x, hux, hxv⟩, hfv⟩
theorem Hom.IsCoveringMap.language_eq {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    {f : G →dg H} (hf : f.IsCoveringMap) : G.language = H.language := by
  refine le_antisymm f.language_subset (fun w hw ↦ ?_)
  obtain ⟨u', v', huv'⟩ := H.mem_language_iff.mp hw; obtain ⟨u, rfl⟩ := hf.surjective u'
  obtain ⟨v, huv, _⟩ := hf.lift_evalFrom u huv'; exact G.mem_language_iff.mpr ⟨u, v, huv⟩
theorem IsCover.language_eq {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    (h : G.IsCover H) : G.language = H.language := let ⟨_, hf⟩ := h; hf.language_eq
/-! ### Proposition 4 and Corollary 5: Universal Languages and Cycles -/
private theorem exists_walk_of_evalFrom (G : DecoratedGraph V C) :
    ∀ (l : List C) {u v : V}, v ∈ G.toNFA.evalFrom {u} (l.map .fwd) →
      ∃ g : ℕ → V, g 0 = u ∧ ∀ (t : ℕ) (ht : t < l.length), G.adj (g t) (g (t + 1)) l[t]
  | [], u, _, _ => ⟨fun _ ↦ u, rfl, fun _ ht ↦ by simp at ht⟩
  | c :: l, u, v, h => by
    obtain ⟨x, hux, hxv⟩ := (G.mem_evalFrom_singleton_cons u v (.fwd c) (l.map .fwd)).mp h
    obtain ⟨g', rfl, hg'⟩ := exists_walk_of_evalFrom G l hxv
    refine ⟨fun | 0 => u | t + 1 => g' t, rfl, fun t ht ↦ ?_⟩
    cases t <;> [exact hux; exact hg' _ (by simp only [List.length_cons] at ht; omega)]
/-- An uncolored oriented graph `G` contains a simple directed cycle of positive length `k`. -/
def HasDirectedCycle (G : DecoratedGraph V Unit) : Prop :=
  ∃ (k : ℕ) (hk : 0 < k) (f : Fin k → V),
    Function.Injective f ∧ ∀ i : Fin k, G.adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩) ()
private theorem exists_evalFrom_of_directedCycle {G : DecoratedGraph V Unit}
    (hC : G.HasDirectedCycle) : ∃ u : V, ∀ w, ∃ v : V, v ∈ G.toNFA.evalFrom {u} w := by
  obtain ⟨k, hk, f, _, hadj⟩ := hC
  have hstep (i : Fin k) (a : DirArrow Unit) : ∃ j : Fin k, f j ∈ G.toNFA.step (f i) a := by
    cases a with
    | fwd _ => exact ⟨⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩, hadj i⟩
    | bwd _ =>
      let j : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk⟩
      have hj : (⟨(j.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = i := (by
        apply Fin.ext; dsimp [j]; rw [Nat.mod_add_mod]
        rw [(by omega : i.1 + k - 1 + 1 = i.1 + k), Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
      have hstep_j := hadj j; rw [hj] at hstep_j; exact ⟨j, hstep_j⟩
  have hwalk (w : List (DirArrow Unit)) (i : Fin k) : ∃ v : V, v ∈ G.toNFA.evalFrom {f i} w := by
    induction w generalizing i with | nil => exact ⟨f i, by simp⟩ | cons a w ih =>
      obtain ⟨j, hj⟩ := hstep i a; obtain ⟨v, hv⟩ := ih j
      exact ⟨v, (G.mem_evalFrom_singleton_cons (f i) v a w).mpr ⟨f j, hj, hv⟩⟩
  exact ⟨f ⟨0, hk⟩, fun w ↦ hwalk w ⟨0, hk⟩⟩
theorem uncolored_language_eq_top_iff_hasDirectedCycle [Finite V]
    (G : DecoratedGraph V Unit) : G.language = ⊤ ↔ G.HasDirectedCycle := by
  refine ⟨fun htop ↦ ?_, fun hC ↦ ?_⟩
  · cases nonempty_fintype V; let n := Fintype.card V; let l := List.replicate n ()
    obtain ⟨u, v, huv⟩ := G.mem_language_iff.mp (by rw [htop]; trivial : l.map .fwd ∈ G.language)
    obtain ⟨g₀, _, hg₀⟩ := exists_walk_of_evalFrom G l huv
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ g₀ i.1) (by simp [n])
    have hex : ∃ m : ℕ, 0 < m ∧ ∃ g : ℕ → V, g 0 = g m ∧ ∀ t < m, G.adj (g t) (g (t + 1)) () := (by
      have hshift {a b : Fin (n + 1)} (hlt : a.1 < b.1) (hab : g₀ a.1 = g₀ b.1) :
          ∃ m, 0 < m ∧ ∃ g : ℕ → V, g 0 = g m ∧ ∀ t < m, G.adj (g t) (g (t + 1)) () :=
        ⟨b.1 - a.1, by omega, fun t ↦ g₀ (a.1 + t), by
          dsimp; rwa [Nat.add_sub_cancel' (le_of_lt hlt)],
          fun t ht ↦ by simpa [Nat.add_assoc] using hg₀ (a.1 + t) (by simp [l]; omega)⟩
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt <;>
        [exact hshift hlt heq; exact hshift hlt heq.symm]); classical
    let m := Nat.find hex; obtain ⟨hm, g, hg0, hgad⟩ := Nat.find_spec hex
    have hsub {a b : ℕ} (hlt : a < b) (hbm : b < m) (hab : g a = g b) : False :=
      Nat.find_min hex (m := b - a) (by omega) ⟨by omega, fun t ↦ g (a + t),
        by dsimp; rwa [Nat.add_sub_cancel' (le_of_lt hlt)],
        fun t ht ↦ by simpa [Nat.add_assoc] using hgad (a + t) (by omega)⟩
    refine ⟨m, hm, fun i : Fin m ↦ g i.1, fun a b hab ↦ ?_, fun i ↦ ?_⟩
    · by_contra hne; rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;>
        [exact hsub hlt b.2 hab; exact hsub hlt a.2 hab.symm]
    · by_cases hlast : i.1 + 1 < m
      · simp [Nat.mod_eq_of_lt hlast, hgad i.1 i.2]
      · have hi : i.1 + 1 = m := by omega
        have hstep := hgad i.1 i.2; rw [hi, ← hg0] at hstep; simpa [hi] using hstep
  · obtain ⟨u, hu⟩ := exists_evalFrom_of_directedCycle hC
    exact Set.eq_univ_of_forall fun w ↦ let ⟨v, hv⟩ := hu w; G.mem_language_iff.mpr ⟨u, v, hv⟩
theorem exists_vertex_evalFrom_eq_top_of_uncolored_language_eq_top [Finite V]
    {G : DecoratedGraph V Unit} (h : G.language = ⊤) :
    ∃ u : V, ∀ w, ∃ v, v ∈ G.toNFA.evalFrom {u} w :=
  exists_evalFrom_of_directedCycle ((G.uncolored_language_eq_top_iff_hasDirectedCycle).mp h)
/-- A 2-edge-colored graph `G` has a nonempty vertex subset where every vertex is incident to both
colors `true` and `false`. -/
def HasBiColoredSubgraph (G : DecoratedGraph V Bool) : Prop :=
  ∃ S : Set V, S.Nonempty ∧ ∀ u ∈ S, (∃ v ∈ S, G.adj u v true) ∧ (∃ v ∈ S, G.adj u v false)
/-- A 2-edge-colored graph `G` contains a color-alternating closed walk of positive even length
with distinct `(vertex, parity)` states. -/
def HasAlternatingClosedWalk (G : DecoratedGraph V Bool) : Prop :=
  ∃ (k : ℕ) (hk : 0 < k) (f : Fin (2 * k) → V),
    Function.Injective (fun i : Fin (2 * k) ↦ (f i, i.1 % 2 == 0)) ∧
      ∀ i : Fin (2 * k),
        G.adj (f i) (f ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) (i.1 % 2 == 0)
/-- A 2-edge-colored graph `G` contains a simple color-alternating cycle of positive even length. -/
def HasAlternatingSimpleCycle (G : DecoratedGraph V Bool) : Prop :=
  ∃ (k : ℕ) (hk : 0 < k) (f : Fin (2 * k) → V), Function.Injective f ∧
    ∀ i : Fin (2 * k),
      G.adj (f i) (f ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) (i.1 % 2 == 0)
theorem HasAlternatingSimpleCycle.toHasAlternatingClosedWalk {G : DecoratedGraph V Bool}
    (h : G.HasAlternatingSimpleCycle) : G.HasAlternatingClosedWalk :=
  let ⟨k, hk, f, hinj, hadj⟩ := h; ⟨k, hk, f, fun _ _ hij ↦ hinj (congrArg Prod.fst hij), hadj⟩
theorem HasAlternatingClosedWalk.toHasBiColoredSubgraph {G : DecoratedGraph V Bool}
    (hSym : G.IsSymmetric) (h : G.HasAlternatingClosedWalk) : G.HasBiColoredSubgraph := by
  obtain ⟨k, hk, f, _, hadj⟩ := h
  refine ⟨Set.range f, ⟨f ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩, ?_⟩; rintro _ ⟨i, rfl⟩
  let inext : Fin (2 * k) := ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let iprev : Fin (2 * k) := ⟨(i.1 + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hprev_succ : (⟨(iprev.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i := (by
    apply Fin.ext; dsimp [iprev]; rw [Nat.mod_add_mod]
    rw [(by omega : i.1 + 2 * k - 1 + 1 = i.1 + 2 * k), Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  have hprev_adj : G.adj (f i) (f iprev) (iprev.1 % 2 == 0) :=
    hSym.symm (by simpa [hprev_succ] using hadj iprev)
  have hnext_adj : G.adj (f i) (f inext) (i.1 % 2 == 0) := hadj i
  have hmod : iprev.1 % 2 = (i.1 + 1) % 2 := (by
    dsimp [iprev]; rw [Nat.mod_mod_of_dvd _ ⟨k, rfl⟩]; omega)
  rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi
  · rw [congrArg (· == 0) (by omega : iprev.1 % 2 = 1)] at hprev_adj; simp only [hi] at hnext_adj
    exact ⟨⟨f inext, ⟨inext, rfl⟩, hnext_adj⟩, ⟨f iprev, ⟨iprev, rfl⟩, hprev_adj⟩⟩
  · rw [congrArg (· == 0) (by omega : iprev.1 % 2 = 0)] at hprev_adj; simp only [hi] at hnext_adj
    exact ⟨⟨f iprev, ⟨iprev, rfl⟩, hprev_adj⟩, ⟨f inext, ⟨inext, rfl⟩, hnext_adj⟩⟩
private theorem exists_evalFrom_of_hasBiColoredSubgraph {G : DecoratedGraph V Bool}
    (hSym : G.IsSymmetric) (hB : G.HasBiColoredSubgraph) :
    ∃ u : V, ∀ w : List (DirArrow Bool), ∃ v : V, v ∈ G.toNFA.evalFrom {u} w := by
  obtain ⟨S, ⟨u₀, hu₀⟩, hS⟩ := hB
  have hstep : ∀ u ∈ S, ∀ a : DirArrow Bool, ∃ v ∈ S, v ∈ G.toNFA.step u a := fun u hu a ↦ (by
    rcases hS u hu with ⟨⟨vt, hvt, hadjt⟩, ⟨vf, hvf, hadjf⟩⟩
    cases a with
    | fwd c => cases c <;> [exact ⟨vf, hvf, hadjf⟩; exact ⟨vt, hvt, hadjt⟩]
    | bwd c => cases c <;> [exact ⟨vf, hvf, hSym.symm hadjf⟩; exact ⟨vt, hvt, hSym.symm hadjt⟩])
  have hwalk (w : List (DirArrow Bool)) (u : V) (hu : u ∈ S) :
      ∃ v : V, v ∈ G.toNFA.evalFrom {u} w := by
    induction w generalizing u with | nil => exact ⟨u, by simp⟩ | cons a w ih =>
      obtain ⟨x, hxS, hux⟩ := hstep u hu a; obtain ⟨v, hv⟩ := ih x hxS
      exact ⟨v, (G.mem_evalFrom_singleton_cons u v a w).mpr ⟨x, hux, hv⟩⟩
  exact ⟨u₀, fun w ↦ hwalk w u₀ hu₀⟩
private theorem hasAlternatingClosedWalk_of_language_eq_top [Finite V]
    {G : DecoratedGraph V Bool} (hSym : G.IsSymmetric) (htop : G.language = ⊤) :
    G.HasAlternatingClosedWalk := by
  cases nonempty_fintype V; let n := Fintype.card V
  let l : List Bool := (List.range (2 * n)).map fun t ↦ t % 2 == 0
  obtain ⟨u, v, huv⟩ := G.mem_language_iff.mp (by rw [htop]; trivial : l.map .fwd ∈ G.language)
  obtain ⟨g₀, _, hg₀⟩ := exists_walk_of_evalFrom G l huv
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ g₀ (2 * i.1)) (by simp [n])
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ g : ℕ → V,
      g 0 = g (2 * m) ∧ ∀ t < 2 * m, G.adj (g t) (g (t + 1)) (t % 2 == 0) := (by
    have hshift {a b : Fin (n + 1)} (hlt : a.1 < b.1) (hab : g₀ (2 * a.1) = g₀ (2 * b.1)) :
        ∃ m, 0 < m ∧ ∃ g : ℕ → V,
          g 0 = g (2 * m) ∧ ∀ t < 2 * m, G.adj (g t) (g (t + 1)) (t % 2 == 0) :=
      ⟨b.1 - a.1, by omega, fun t ↦ g₀ (2 * a.1 + t),
        by dsimp; rwa [(by omega : 2 * a.1 + 2 * (b.1 - a.1) = 2 * b.1)], fun t ht ↦ by
        have ht' : 2 * a.1 + t < l.length := by simp [l]; omega
        have hstep := hg₀ (2 * a.1 + t) ht'
        have hl : l[2 * a.1 + t]'ht' = (t % 2 == 0) := by simp [l, Nat.add_mod]
        rw [hl] at hstep; simpa [Nat.add_assoc] using hstep⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt <;>
      [exact hshift hlt heq; exact hshift hlt heq.symm]); classical
  let m := Nat.find hex; obtain ⟨hm, g, hg0, hgad⟩ := Nat.find_spec hex
  have hsub {a b : ℕ} (hlt : a < b) (hbm : b < 2 * m) (hmod : a % 2 = b % 2)
      (hfst : g a = g b) : False := (by
    let m' := (b - a) / 2; rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · refine Nat.find_min hex (m := m') (by omega) ⟨by omega, fun t ↦ g (a + t),
        by dsimp; rwa [(by omega : a + 2 * m' = b)], fun t ht ↦ ?_⟩
      have hpar : ((a + t) % 2 == 0) = (t % 2 == 0) := by
        rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod]
      have hstep := hgad (a + t) (by omega); rw [hpar] at hstep; simpa [Nat.add_assoc] using hstep
    · refine Nat.find_min hex (m := m') (by omega) ⟨by omega, fun t ↦ g (b - t),
        by dsimp; simpa [(by omega : b - 2 * m' = a)] using hfst.symm, fun t ht ↦ ?_⟩
      have hpar : ((b - (t + 1)) % 2 == 0) = (t % 2 == 0) := congrArg (· == 0) (by omega)
      have hstep := hSym.symm (hgad (b - (t + 1)) (by omega))
      rwa [(by omega : b - (t + 1) + 1 = b - t), hpar] at hstep)
  refine ⟨m, hm, fun i : Fin (2 * m) ↦ g i.1, fun a b hab ↦ ?_, fun i ↦ ?_⟩
  · have hfst : g a.1 = g b.1 := congrArg Prod.fst hab
    have hsnd : (a.1 % 2 == 0) = (b.1 % 2 == 0) := congrArg Prod.snd hab
    have hmod : a.1 % 2 = b.1 % 2 := (by
      rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b.1 with hb | hb <;> simp_all); by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;>
      [exact hsub hlt b.2 hmod hfst; exact hsub hlt a.2 hmod.symm hfst.symm]
  · by_cases hlast : i.1 + 1 < 2 * m
    · simp [Nat.mod_eq_of_lt hlast, hgad i.1 i.2]
    · have hi : i.1 + 1 = 2 * m := by omega
      have hstep := hgad i.1 i.2; rw [hi, ← hg0] at hstep; simpa [hi] using hstep
theorem twoColored_language_eq_top_iff_hasBiColoredSubgraph [Finite V]
    {G : DecoratedGraph V Bool} (hSym : G.IsSymmetric) :
    G.language = ⊤ ↔ G.HasBiColoredSubgraph := by
  refine ⟨fun htop ↦ (hasAlternatingClosedWalk_of_language_eq_top hSym htop).toHasBiColoredSubgraph
    hSym, fun hB ↦ ?_⟩; obtain ⟨u, hu⟩ := exists_evalFrom_of_hasBiColoredSubgraph hSym hB
  exact Set.eq_univ_of_forall fun w ↦ let ⟨v, hv⟩ := hu w; G.mem_language_iff.mpr ⟨u, v, hv⟩
theorem twoColored_language_eq_top_iff_hasAlternatingClosedWalk [Finite V]
    {G : DecoratedGraph V Bool} (hSym : G.IsSymmetric) :
    G.language = ⊤ ↔ G.HasAlternatingClosedWalk :=
  ⟨hasAlternatingClosedWalk_of_language_eq_top hSym, fun hW ↦
    (G.twoColored_language_eq_top_iff_hasBiColoredSubgraph hSym).mpr
      (hW.toHasBiColoredSubgraph hSym)⟩
theorem twoColored_language_eq_top_of_hasAlternatingSimpleCycle
    {G : DecoratedGraph V Bool} (hSym : G.IsSymmetric) (hC : G.HasAlternatingSimpleCycle) :
    G.language = ⊤ := by
  obtain ⟨u, hu⟩ := exists_evalFrom_of_hasBiColoredSubgraph hSym
    (hC.toHasAlternatingClosedWalk.toHasBiColoredSubgraph hSym)
  exact Set.eq_univ_of_forall fun w ↦ let ⟨v, hv⟩ := hu w; G.mem_language_iff.mpr ⟨u, v, hv⟩
theorem exists_vertex_evalFrom_eq_top_of_twoColored_language_eq_top [Finite V]
    {G : DecoratedGraph V Bool} (hSym : G.IsSymmetric) (h : G.language = ⊤) :
    ∃ u : V, ∀ w, ∃ v, v ∈ G.toNFA.evalFrom {u} w :=
  exists_evalFrom_of_hasBiColoredSubgraph hSym
    ((G.twoColored_language_eq_top_iff_hasBiColoredSubgraph hSym).mp h)
/-! ### Proposition 6: Union Irreducibility for Connected Decorated Graphs -/
private theorem exists_evalFrom_of_isConnected {G : DecoratedGraph V C}
    (hConn : G.IsConnected) (u v : V) : ∃ w : List (DirArrow C), v ∈ G.toNFA.evalFrom {u} w := by
  obtain ⟨p⟩ := hConn.preconnected u v
  induction p with
  | nil => exact ⟨[], by simp⟩
  | @cons u x v hadj _ ih =>
    obtain ⟨w, hw⟩ := ih; rcases hadj with ⟨_, c, hux | hxu⟩ <;>
      [exact ⟨.fwd c :: w, (G.mem_evalFrom_singleton_cons u v (.fwd c) w).mpr ⟨x, hux, hw⟩⟩;
        exact ⟨.bwd c :: w, (G.mem_evalFrom_singleton_cons u v (.bwd c) w).mpr ⟨x, hxu, hw⟩⟩]
theorem language_eq_or_eq_of_sup_eq_of_isConnected {G : DecoratedGraph V C}
    (hConn : G.IsConnected) {L₁ L₂ : Language (DirArrow C)}
    (hF₁ : ∀ x u y, x ++ u ++ y ∈ L₁ → u ∈ L₁) (hF₂ : ∀ x u y, x ++ u ++ y ∈ L₂ → u ∈ L₂)
    (hU : L₁ ⊔ L₂ = G.language) : L₁ = G.language ∨ L₂ = G.language := by
  by_contra! hne
  obtain ⟨w₁, hw₁G, hw₁L⟩ := Set.not_subset.mp fun h ↦ hne.1 (le_antisymm (hU ▸ le_sup_left) h)
  obtain ⟨w₂, hw₂G, hw₂L⟩ := Set.not_subset.mp fun h ↦ hne.2 (le_antisymm (hU ▸ le_sup_right) h)
  obtain ⟨u₁, v₁, huv₁⟩ := G.mem_language_iff.mp hw₁G
  obtain ⟨u₂, v₂, huv₂⟩ := G.mem_language_iff.mp hw₂G
  obtain ⟨w₃, hvw₃⟩ := exists_evalFrom_of_isConnected hConn v₁ u₂
  have h13 := (G.mem_evalFrom_singleton_append u₁ u₂ w₁ w₃).mpr ⟨v₁, huv₁, hvw₃⟩
  have h132 := (G.mem_evalFrom_singleton_append u₁ v₂ (w₁ ++ w₃) w₂).mpr ⟨u₂, h13, huv₂⟩
  rcases (hU.symm ▸ G.mem_language_iff.mpr ⟨u₁, v₂, h132⟩ : w₁ ++ w₃ ++ w₂ ∈ L₁ ⊔ L₂) with h₁ | h₂
  · exact hw₁L (hF₁ [] w₁ (w₃ ++ w₂) (by rw [List.nil_append, ← List.append_assoc]; exact h₁))
  · exact hw₂L (hF₂ (w₁ ++ w₃) w₂ [] (by rw [List.append_nil]; exact h₂))
theorem language_eq_or_eq_of_language_sup_eq_of_isConnected {G : DecoratedGraph V C}
    (hConn : G.IsConnected) (H₁ : DecoratedGraph V₁ C) (H₂ : DecoratedGraph V₂ C)
    (hU : H₁.language ⊔ H₂.language = G.language) :
    H₁.language = G.language ∨ H₂.language = G.language :=
  G.language_eq_or_eq_of_sup_eq_of_isConnected hConn
    (fun _ _ _ ↦ H₁.language_factor) (fun _ _ _ ↦ H₂.language_factor) hU
end DecoratedGraph
/-! ### Counterexamples: Dumbbell Graph and Rainbow Triangle -/
/-- The 6-vertex loopless 2-edge-colored undirected dumbbell graph counterexample
(`README.md#formalization-notes` #1):
two triangles `{0,1,2}` and `{3,4,5}` connected by a `true`-colored bridge `{0,3}`. -/
def dumbbellGraph : DecoratedGraph (Fin 6) Bool where
  adj u v c := match c with
    | true => (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
    | false => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)
instance instDecidableRelDumbbellAdj (c : Bool) : DecidableRel (dumbbellGraph.adj · · c) :=
  fun u v ↦ by unfold dumbbellGraph; cases c <;> dsimp <;> infer_instance
theorem dumbbellGraph_isSymmetric : dumbbellGraph.IsSymmetric := by
  rw [DecoratedGraph.isSymmetric_iff]; decide
theorem dumbbellGraph_loopless (u : Fin 6) (c : Bool) : ¬ dumbbellGraph.adj u u c := by
  revert u c; decide
theorem dumbbellGraph_toSimpleGraph_loopless : Std.Irrefl dumbbellGraph.toSimpleGraph.Adj :=
  dumbbellGraph.toSimpleGraph.loopless
theorem dumbbellGraph_hasBiColoredSubgraph : dumbbellGraph.HasBiColoredSubgraph := by
  refine ⟨Set.univ, ⟨0, trivial⟩, fun u _ ↦ ?_⟩
  have h : (∃ v : Fin 6, dumbbellGraph.adj u v true) ∧
      (∃ v : Fin 6, dumbbellGraph.adj u v false) := by revert u; decide
  exact ⟨let ⟨v, hv⟩ := h.1; ⟨v, trivial, hv⟩, let ⟨v, hv⟩ := h.2; ⟨v, trivial, hv⟩⟩
theorem dumbbellGraph_language_eq_top : dumbbellGraph.language = ⊤ :=
  (dumbbellGraph.twoColored_language_eq_top_iff_hasBiColoredSubgraph
    dumbbellGraph_isSymmetric).mpr dumbbellGraph_hasBiColoredSubgraph
theorem not_dumbbellGraph_hasAlternatingSimpleCycle :
    ¬ dumbbellGraph.HasAlternatingSimpleCycle := by
  rintro ⟨k, hk, f, hinj, hadj⟩
  have hk3 : k ≤ 3 := by have := Fintype.card_le_of_injective f hinj; simp at this; omega
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · have h0 : dumbbellGraph.adj (f 0) (f 1) true := hadj 0
    have h1 : dumbbellGraph.adj (f 1) (f 0) false := hadj 1
    revert h0 h1; generalize f 0 = v0; generalize f 1 = v1; revert v0 v1; decide
  · have h0 : dumbbellGraph.adj (f 0) (f 1) true := hadj 0
    have h1 : dumbbellGraph.adj (f 1) (f 2) false := hadj 1
    have h2 : dumbbellGraph.adj (f 2) (f 3) true := hadj 2
    have h3 : dumbbellGraph.adj (f 3) (f 0) false := hadj 3; revert h0 h1 h2 h3
    generalize f 0 = v0; generalize f 1 = v1; generalize f 2 = v2; generalize f 3 = v3
    revert v0 v1 v2 v3; decide
  · have h0 : dumbbellGraph.adj (f 0) (f 1) true := hadj 0
    have h1 : dumbbellGraph.adj (f 1) (f 2) false := hadj 1
    have h2 : dumbbellGraph.adj (f 2) (f 3) true := hadj 2
    have h3 : dumbbellGraph.adj (f 3) (f 4) false := hadj 3
    have h4 : dumbbellGraph.adj (f 4) (f 5) true := hadj 4
    have h5 : dumbbellGraph.adj (f 5) (f 0) false := hadj 5
    have h02 : f 0 ≠ f 2 := hinj.ne (by decide); have h13 : f 1 ≠ f 3 := hinj.ne (by decide)
    have h24 : f 2 ≠ f 4 := hinj.ne (by decide); have h35 : f 3 ≠ f 5 := hinj.ne (by decide)
    have h40 : f 4 ≠ f 0 := hinj.ne (by decide); have h51 : f 5 ≠ f 1 := hinj.ne (by decide)
    revert h0 h1 h2 h3 h4 h5 h02 h13 h24 h35 h40 h51
    generalize f 0 = v0; generalize f 1 = v1; generalize f 2 = v2
    generalize f 3 = v3; generalize f 4 = v4; generalize f 5 = v5; revert v0 v1 v2 v3 v4 v5; decide
/-- The 3-edge-colored rainbow triangle with endpoint self-loops from Figure 3
(`fig:rainbow_triangle`), whose language is `⊤` although no single vertex accepts `⊤`. -/
def rainbowTriangle : DecoratedGraph (Fin 3) (Fin 3) where
  adj u v c := (c = 0 ∧ (u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)) ∨
    (c = 1 ∧ (u = 1 ∨ u = 2) ∧ (v = 1 ∨ v = 2)) ∨ (c = 2 ∧ (u = 2 ∨ u = 0) ∧ (v = 2 ∨ v = 0))
instance instDecidableRelRainbowAdj (c : Fin 3) : DecidableRel (rainbowTriangle.adj · · c) :=
  fun u v ↦ by unfold rainbowTriangle; dsimp; infer_instance
instance instDecidableMemRainbowStep (u : Fin 3) (a : DirArrow (Fin 3)) :
    DecidablePred (· ∈ rainbowTriangle.toNFA.step u a) := fun v ↦ by
  cases a <;> simp only [DecoratedGraph.mem_toNFA_step_fwd,
    DecoratedGraph.mem_toNFA_step_bwd] <;> infer_instance
theorem rainbowTriangle_isSymmetric : rainbowTriangle.IsSymmetric := by
  rw [DecoratedGraph.isSymmetric_iff]; decide
theorem rainbowTriangle_language_eq_top : rainbowTriangle.language = ⊤ := by
  refine Set.eq_univ_of_forall fun w ↦ rainbowTriangle.mem_language_iff.mpr ?_
  cases w with | nil => exact ⟨0, 0, by simp⟩ | cons a l =>
    have hall : ∀ (l : List (DirArrow (Fin 3))) (a : DirArrow (Fin 3)) (u₀ : Fin 3),
        u₀ ≠ a.color + 2 → ∃ v : Fin 3, v ∈ rainbowTriangle.toNFA.evalFrom {u₀} (a :: l) := (by
      intro l; induction l with
      | nil =>
        intro a u₀ hu₀; have hv : u₀ ∈ rainbowTriangle.toNFA.step u₀ a := by
          rcases a with c | c <;> revert c u₀ hu₀ <;> decide
        exact ⟨u₀, (rainbowTriangle.mem_evalFrom_singleton_cons u₀ u₀ a []).mpr ⟨u₀, hv, by simp⟩⟩
      | cons b l ih =>
        intro a u₀ hu₀
        have hex : ∃ u₁ : Fin 3, u₁ ≠ b.color + 2 ∧ u₁ ∈ rainbowTriangle.toNFA.step u₀ a := (by
          clear ih l; rcases a with ca | ca <;> rcases b with cb | cb <;>
            revert ca cb u₀ hu₀ <;> decide)
        obtain ⟨u₁, hu₁, hstep⟩ := hex; obtain ⟨v, hv⟩ := ih b u₁ hu₁
        exact ⟨v,
          (rainbowTriangle.mem_evalFrom_singleton_cons u₀ v a (b :: l)).mpr ⟨u₁, hstep, hv⟩⟩)
    have hne : a.color ≠ a.color + 2 := by rcases a with c | c <;> revert c <;> decide
    obtain ⟨v, hv⟩ := hall l a a.color hne; exact ⟨a.color, v, hv⟩
theorem rainbowTriangle_evalFrom_missing_color_eq_empty (u : Fin 3) (a : DirArrow (Fin 3))
    (ha : a.color = u + 1) (w : List (DirArrow (Fin 3))) :
    rainbowTriangle.toNFA.evalFrom {u} (a :: w) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
  obtain ⟨x, hx, hvw⟩ := (rainbowTriangle.mem_evalFrom_singleton_cons u v a w).mp hv
  clear hv hvw v w; rcases a with c | c <;> revert u c ha x hx <;> decide
theorem not_exists_vertex_rainbowTriangle_evalFrom_eq_top :
    ¬ ∃ u : Fin 3, ∀ w : List (DirArrow (Fin 3)),
      ∃ v : Fin 3, v ∈ rainbowTriangle.toNFA.evalFrom {u} w := by
  rintro ⟨u, hu⟩; obtain ⟨v, hv⟩ := hu [.fwd (u + 1)]
  rw [rainbowTriangle_evalFrom_missing_color_eq_empty u (.fwd (u + 1)) rfl []] at hv
  exact Set.notMem_empty v hv
/-! ### Proposition 7: 4-Color Encoding of Regular Languages up to Transduction -/
/-- The 4-element edge-color alphabet `{$, a, b, #}` used in Proposition 7. -/
inductive TransducerColor : Type | dollar | a | b | hash deriving DecidableEq, Repr
private abbrev repAB (m : ℕ) : List TransducerColor := (List.replicate m [.a, .b]).flatten
private theorem len_repAB (m : ℕ) : (repAB m).length = 2 * m := by
  simp [repAB, List.length_flatten, List.map_replicate, List.sum_replicate]; omega
/-- Encoding `(ab)^i (abbb) (ab)^{n-1-i}` of the `i`-th alphabet symbol `i : Fin n` (Proposition 7).
-/
def encodeLetter (n : ℕ) (i : Fin n) : List TransducerColor :=
  (List.replicate i.1 [.a, .b]).flatten ++ [.a, .b, .b, .b] ++
    (List.replicate (n - 1 - i.1) [.a, .b]).flatten
theorem length_encodeLetter (n : ℕ) (i : Fin n) : (encodeLetter n i).length = 2 * n + 2 := by
  change (repAB i.1 ++ [TransducerColor.a, .b, .b, .b] ++ repAB (n - 1 - i.1)).length = 2 * n + 2
  rw [List.length_append, List.length_append, len_repAB, len_repAB]; have := i.2
  change 2 * i.1 + 4 + 2 * (n - 1 - i.1) = 2 * n + 2; omega
private theorem flatten_replicate_append_comm (m : ℕ) (x : List TransducerColor) :
    (List.replicate m x).flatten ++ x = x ++ (List.replicate m x).flatten := by
  induction m with | zero => simp | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc, ih]
private theorem encodeLetter_decomp (n : ℕ) (c : Fin n) :
    encodeLetter n c = [.a, .b] ++ repAB c.1 ++ [.b, .b] ++ repAB (n - 1 - c.1) := by
  rw [encodeLetter]; have h1 : [TransducerColor.a, .b, .b, .b] = [.a, .b] ++ [.b, .b] := rfl
  rw [h1, ← List.append_assoc (repAB c.1), flatten_replicate_append_comm]
private theorem getElem_repAB (m k : ℕ) (hk : k < 2 * m) :
    (repAB m)[k]'(by rw [len_repAB]; exact hk) = if k % 2 = 0 then .a else .b := by
  induction m generalizing k with | zero => omega | succ m ih =>
    simp only [repAB, List.replicate_succ, List.flatten_cons]; rcases k with _ | _ | k
    · rfl
    · rfl
    · have hidx : ([TransducerColor.a, .b] ++ repAB m)[k + 2]'(by
          rw [List.length_append, len_repAB]; simp; omega) =
          (repAB m)[k]'(by rw [len_repAB]; omega) := by
        rw [List.getElem_append_right (by simp)]; rfl
      rw [hidx, ih k (by omega), Nat.add_mod_right k 2]
private theorem getElem_encodeLetter (n : ℕ) (c : Fin n) (k : ℕ)
    (hk : k < (encodeLetter n c).length) : (encodeLetter n c)[k]'hk =
      if k = 2 * c.1 + 2 then .b else if k % 2 = 0 then .a else .b := by
  have hk2n : k < 2 * n + 2 := by rwa [length_encodeLetter] at hk
  dsimp [encodeLetter] at hk ⊢; have hlen1 : (repAB c.1).length = 2 * c.1 := len_repAB c.1
  have hlen2 : (repAB c.1 ++ [TransducerColor.a, .b, .b, .b]).length = 2 * c.1 + 4 := by
    rw [List.length_append, hlen1]; rfl
  by_cases hk1 : k < 2 * c.1
  · rw [List.getElem_append_left (by rw [hlen2]; omega),
      List.getElem_append_left (by rw [hlen1]; omega), getElem_repAB c.1 k hk1]
    split_ifs <;> first | rfl | omega
  · by_cases hk2 : k < 2 * c.1 + 4
    · rw [List.getElem_append_left (by rw [hlen2]; omega),
        List.getElem_append_right (by rw [hlen1]; omega)]
      rcases (by omega : k - 2 * c.1 = 0 ∨ k - 2 * c.1 = 1 ∨
          k - 2 * c.1 = 2 ∨ k - 2 * c.1 = 3) with h | h | h | h <;>
        (simp only [hlen1, h]; split_ifs <;> first | rfl | omega)
    · rw [List.getElem_append_right (by rw [hlen2]; omega)]; simp only [hlen2]
      rw [getElem_repAB (n - 1 - c.1) (k - (2 * c.1 + 4)) (by have := c.2; omega)]
      split_ifs <;> first | rfl | omega
theorem encodeLetter_injective (n : ℕ) : Function.Injective (encodeLetter n) := fun i j hij ↦ by
  have h : (encodeLetter n i)[2 * i.1 + 2]'(by rw [length_encodeLetter]; omega) =
      (encodeLetter n j)[2 * i.1 + 2]'(by rw [length_encodeLetter]; omega) := by simp [hij]
  rw [getElem_encodeLetter, getElem_encodeLetter] at h
  split_ifs at h <;> first | contradiction | exact Fin.ext (by omega)
/-- Prefix of length `t` of the encoded block `encodeLetter n c`. -/
def encodePrefix (n : ℕ) (c : Fin n) (t : Fin (2 * n + 2)) : List TransducerColor :=
  (encodeLetter n c).take t.1
theorem encodePrefix_self (n : ℕ) (c : Fin n) :
    (encodeLetter n c).take (2 * n + 2) = encodeLetter n c :=
  List.take_of_length_le (by rw [length_encodeLetter])
/-- Encoded color sequence `$ ++ encodeLetter(u_1) ++ ... ++ encodeLetter(u_m) ++ #` for `u`. -/
def encodeColors (n : ℕ) (u : List (Fin n)) : List TransducerColor :=
  .dollar :: (u.map (encodeLetter n)).flatten ++ [.hash]
/-- Directed-arrow word encoding of `u : List (Fin n)` with forward steps of `encodeColors n u`. -/
def encodeWord (n : ℕ) (u : List (Fin n)) : List (DirArrow TransducerColor) :=
  (encodeColors n u).map .fwd
@[simp] theorem map_color_encodeWord (n : ℕ) (u : List (Fin n)) :
    (encodeWord n u).map DirArrow.color = encodeColors n u := by
  simp [encodeWord, List.map_map, Function.comp_def]
/-- Block-by-block decoder extracting letters of `Fin n` from a list of `TransducerColor`. -/
def extractLetters (n : ℕ) : ℕ → List TransducerColor → List (Fin n)
  | 0, _ => []
  | fuel + 1, l =>
    match (List.finRange n).find? (fun i ↦ encodeLetter n i == l.take (2 * n + 2)) with
    | some i => i :: extractLetters n fuel (l.drop (2 * n + 2)) | none => []
private theorem find?_encodeLetter_self (n : ℕ) (i : Fin n) :
    (List.finRange n).find? (fun j ↦ encodeLetter n j == encodeLetter n i) = some i := by
  rw [List.find?_eq_some_iff_append]
  obtain ⟨xs, ys, hxy⟩ := List.append_of_mem (List.mem_finRange i)
  refine ⟨by simp, xs, ys, hxy, fun j hj ↦ ?_⟩; have hnd := List.nodup_finRange n; rw [hxy] at hnd
  have hne : j ≠ i := (List.nodup_append.mp hnd).2.2 j hj i List.mem_cons_self
  simp [(encodeLetter_injective n).eq_iff, hne]
private theorem extractLetters_encodeColors (n : ℕ) (u : List (Fin n)) :
    ∀ fuel, u.length < fuel →
      extractLetters n fuel ((u.map (encodeLetter n)).flatten ++ [TransducerColor.hash]) = u := by
  induction u with
  | nil =>
    intro fuel hfuel; cases fuel with | zero => omega | succ fuel =>
      simp only [extractLetters, List.map_nil, List.flatten_nil, List.nil_append]
      have hnone : (List.finRange n).find?
          (fun i ↦ encodeLetter n i == [TransducerColor.hash].take (2 * n + 2)) = none := (by
        rw [List.find?_eq_none]; intro i _ h
        have := congrArg List.length (beq_iff_eq.mp h)
        rw [length_encodeLetter, List.length_take] at this; simp at this)
      rw [hnone]
  | cons i u ih =>
    intro fuel hfuel; cases fuel with | zero => omega | succ fuel =>
      dsimp [extractLetters]; simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      rw [List.take_append_of_le_length (by rw [length_encodeLetter]), encodePrefix_self,
        find?_encodeLetter_self]; dsimp
      rw [List.drop_append_of_le_length (by rw [length_encodeLetter]),
        List.drop_eq_nil_of_le (by rw [length_encodeLetter]), List.nil_append,
        ih fuel (by simp at hfuel; omega)]
theorem encodeColors_injective (n : ℕ) : Function.Injective (encodeColors n) := fun u v h ↦ by
  have h1 : (u.map (encodeLetter n)).flatten ++ [TransducerColor.hash] =
      (v.map (encodeLetter n)).flatten ++ [TransducerColor.hash] := by
    dsimp [encodeColors] at h; injection h
  have := congrArg (extractLetters n (u.length + v.length + 1)) h1
  rwa [extractLetters_encodeColors n u _ (by omega),
    extractLetters_encodeColors n v _ (by omega)] at this
/-- Partial rational transduction `τ` decoding a word over `DirArrow TransducerColor` into
`Option (List (Fin n))` (Proposition 7). -/
def transduceWord (n : ℕ) (w : List (DirArrow TransducerColor)) : Option (List (Fin n)) :=
  let u := extractLetters n w.length ((w.drop 1).map DirArrow.color)
  if w = encodeWord n u then some u else none
private theorem length_lt_length_encodeWord (n : ℕ) (u : List (Fin n)) :
    u.length < (encodeWord n u).length := by
  dsimp [encodeWord, encodeColors]; rw [List.length_map, List.length_cons, List.length_append]
  have hle : u.length ≤ (u.map (encodeLetter n)).flatten.length := (by
    induction u with | nil => simp | cons c u ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, length_encodeLetter,
        List.length_cons]; omega)
  change u.length < (u.map (encodeLetter n)).flatten.length + 1 + 1; omega
theorem transduceWord_eq_some_iff (n : ℕ) (w : List (DirArrow TransducerColor))
    (u : List (Fin n)) : transduceWord n w = some u ↔ w = encodeWord n u := by
  have hrec (hw : w = encodeWord n u) :
      extractLetters n w.length ((w.drop 1).map DirArrow.color) = u := (by
    have hlen : u.length < w.length := hw ▸ length_lt_length_encodeWord n u
    have hdrop : (w.drop 1).map DirArrow.color =
        (u.map (encodeLetter n)).flatten ++ [TransducerColor.hash] := by
      rw [hw]; dsimp [encodeWord, encodeColors]; simp [List.map_map, Function.comp_def]
    rw [hdrop, extractLetters_encodeColors n u w.length hlen])
  dsimp [transduceWord]; split_ifs with h
  · simp only [Option.some.injEq]; exact ⟨fun hu ↦ hu ▸ h, fun hw ↦ hrec hw⟩
  · exact ⟨fun hnone ↦ (nomatch hnone), fun hw ↦ False.elim (h (by rwa [hrec hw]))⟩
@[simp] theorem transduceWord_encodeWord (n : ℕ) (u : List (Fin n)) :
    transduceWord n (encodeWord n u) = some u :=
  (transduceWord_eq_some_iff n (encodeWord n u) u).mpr rfl
variable {n : ℕ} {Q : Type*} {M : NFA (Fin n) Q}
/-- A transition `src --sym--> dst` of an NFA `M : NFA (Fin n) Q`. -/
structure NFATransition (M : NFA (Fin n) Q) where
  /-- Source state of the transition. -/
  src : Q
  /-- Transition input symbol. -/
  sym : Fin n
  /-- Destination state of the transition. -/
  dst : Q
  /-- Proof that `dst ∈ M.step src sym`. -/
  mem_step : dst ∈ M.step src sym
instance instFiniteNFATransition [Finite Q] (M : NFA (Fin n) Q) : Finite (NFATransition M) :=
  Finite.of_injective (fun e : NFATransition M ↦ (e.src, e.sym, e.dst)) fun e₁ e₂ h ↦ by
    cases e₁; cases e₂; cases h; rfl
/-- Vertex type of the subdivided 4-color graph `encodeNFA M` in Proposition 7. -/
inductive EncodeVertex (M : NFA (Fin n) Q)
  | state (q : Q) | inner (e : NFATransition M) (k : Fin (2 * n + 1))
instance instFiniteEncodeVertex [Finite Q] (M : NFA (Fin n) Q) : Finite (EncodeVertex M) := by
  cases nonempty_fintype Q
  cases nonempty_fintype (NFATransition M)
  exact Finite.of_injective
    (fun (v : EncodeVertex M) ↦ match v with
      | .state q => (Sum.inl q : Q ⊕ (NFATransition M × Fin (2 * n + 1)))
      | .inner e k => Sum.inr (e, k))
    fun v₁ v₂ h ↦ by
      cases v₁ <;> cases v₂ <;> cases h <;> rfl
/-- The `t`-th vertex along the subdivided path of length `2 * n + 2` for transition `e`. -/
def blockNode (e : NFATransition M) (t : Fin (2 * n + 3)) : EncodeVertex M :=
  if h0 : t.1 = 0 then .state e.src
  else if hlast : t.1 = 2 * n + 2 then .state e.dst else .inner e ⟨t.1 - 1, by omega⟩
private theorem blockNode_congr (e : NFATransition M) {i j : Fin (2 * n + 3)} (h : i.1 = j.1) :
    blockNode e i = blockNode e j := congrArg (blockNode e) (Fin.ext h)
private theorem blockNode_zero (e : NFATransition M) (t : Fin (2 * n + 3)) (h0 : t.1 = 0) :
    blockNode e t = .state e.src := by simp [blockNode, h0]
private theorem blockNode_last (e : NFATransition M) (t : Fin (2 * n + 3))
    (hlast : t.1 = 2 * n + 2) : blockNode e t = .state e.dst := by
  dsimp [blockNode]; split_ifs <;> first | rfl | omega
private theorem blockNode_inner (e : NFATransition M) (t : Fin (2 * n + 3)) (h0 : t.1 ≠ 0)
    (hlast : t.1 ≠ 2 * n + 2) : blockNode e t = .inner e ⟨t.1 - 1, by omega⟩ := by
  dsimp [blockNode]; split_ifs <;> first | rfl | omega
/-- Forward adjacency relation before symmetrization in the 4-color graph `encodeNFA M`. -/
def encodeNFAFwd (M : NFA (Fin n) Q) (u v : EncodeVertex M) (c : TransducerColor) : Prop :=
  (c = .dollar ∧ ∃ q ∈ M.start, u = .state q ∧ v = .state q) ∨
  (c = .hash ∧ ∃ q ∈ M.accept, u = .state q ∧ v = .state q) ∨
  (∃ (e : NFATransition M) (t : Fin (2 * n + 2)), u = blockNode e t.castSucc ∧
    v = blockNode e t.succ ∧
      (encodeLetter n e.sym)[t.1]'(by rw [length_encodeLetter]; exact t.2) = c)
/-- The symmetric 4-edge-colored graph encoding an NFA `M` up to rational transduction
(Proposition 7). -/
def encodeNFA (M : NFA (Fin n) Q) : DecoratedGraph (EncodeVertex M) TransducerColor where
  adj u v c := encodeNFAFwd M u v c ∨ encodeNFAFwd M v u c
theorem encodeNFA_isSymmetric (M : NFA (Fin n) Q) :
    (encodeNFA M).IsSymmetric := fun _ _ _ ↦ Or.comm
private theorem enc_cons {u v : EncodeVertex M} {a w} :
    v ∈ (encodeNFA M).toNFA.evalFrom {u} (a :: w) ↔
      ∃ x ∈ (encodeNFA M).toNFA.step u a, v ∈ (encodeNFA M).toNFA.evalFrom {x} w :=
  (encodeNFA M).mem_evalFrom_singleton_cons u v a w
private theorem enc_app {u v : EncodeVertex M} {w₁ w₂} :
    v ∈ (encodeNFA M).toNFA.evalFrom {u} (w₁ ++ w₂) ↔
      ∃ x ∈ (encodeNFA M).toNFA.evalFrom {u} w₁, v ∈ (encodeNFA M).toNFA.evalFrom {x} w₂ :=
  (encodeNFA M).mem_evalFrom_singleton_append u v w₁ w₂
private theorem encodeLetter_ne_dollar (n : ℕ) (c : Fin n) (t : Fin (2 * n + 2)) :
    (encodeLetter n c)[t.1]'(by rw [length_encodeLetter]; exact t.2) ≠ .dollar := by
  rw [getElem_encodeLetter]; split_ifs <;> decide
private theorem encodeLetter_ne_hash (n : ℕ) (c : Fin n) (t : Fin (2 * n + 2)) :
    (encodeLetter n c)[t.1]'(by rw [length_encodeLetter]; exact t.2) ≠ .hash := by
  rw [getElem_encodeLetter]; split_ifs <;> decide
private theorem encodeLetter_even_eq_a_iff (n : ℕ) (c : Fin n) (p : ℕ) (hp : p ≤ n) :
    (encodeLetter n c)[2 * p]'(by rw [length_encodeLetter]; omega) = .a ↔ p ≠ c.1 + 1 := by
  rw [getElem_encodeLetter]; split_ifs with h1 h2
  · exact ⟨fun h ↦ (nomatch h), fun hne ↦ False.elim (hne (by omega))⟩
  · exact ⟨fun _ hne ↦ h1 (by omega), fun _ ↦ rfl⟩
  · omega
private theorem encodeLetter_even_eq_b_iff (n : ℕ) (c : Fin n) (k : ℕ) (hk : k < 2 * n + 2)
    (heven : k % 2 = 0) :
    (encodeLetter n c)[k]'(by rw [length_encodeLetter]; exact hk) = .b ↔ k = 2 * c.1 + 2 := by
  rw [getElem_encodeLetter]; simp only [heven, ↓reduceIte]; split_ifs with h1
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (nomatch h), fun heq ↦ False.elim (h1 heq)⟩
private theorem encodeLetter_odd_eq_b (n : ℕ) (c : Fin n) (k : ℕ) (hk : k < 2 * n + 2)
    (hodd : k % 2 = 1) :
    (encodeLetter n c)[k]'(by rw [length_encodeLetter]; exact hk) = .b := by
  rw [getElem_encodeLetter]; split_ifs <;> first | rfl | omega
private theorem encodeNFA_step_dollar {u v : EncodeVertex M} (h : (encodeNFA M).adj u v .dollar) :
    ∃ q ∈ M.start, u = .state q ∧ v = .state q := by
  rcases h with (⟨_, q, hq, hu, hv⟩ | ⟨h, _⟩ | ⟨e, t, _, _, hc⟩) |
      (⟨_, q, hq, hv, hu⟩ | ⟨h, _⟩ | ⟨e, t, _, _, hc⟩) <;>
    first | exact ⟨q, hq, hu, hv⟩ | nomatch h | exact (encodeLetter_ne_dollar n e.sym t hc).elim
private theorem encodeNFA_step_hash {u v : EncodeVertex M} (h : (encodeNFA M).adj u v .hash) :
    ∃ q ∈ M.accept, u = .state q ∧ v = .state q := by
  rcases h with (⟨h, _⟩ | ⟨_, q, hq, hu, hv⟩ | ⟨e, t, _, _, hc⟩) |
      (⟨h, _⟩ | ⟨_, q, hq, hv, hu⟩ | ⟨e, t, _, _, hc⟩) <;>
    first | exact ⟨q, hq, hu, hv⟩ | nomatch h | exact (encodeLetter_ne_hash n e.sym t hc).elim
private theorem blockNode_walk_forward (e : NFATransition M) (k : ℕ) (hk : k ≤ 2 * n + 2) :
    blockNode e ⟨k, by omega⟩ ∈ (encodeNFA M).toNFA.evalFrom {.state e.src}
      (((encodeLetter n e.sym).take k).map .fwd) := by
  induction k with | zero => simp [blockNode] | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by rw [length_encodeLetter]; omega),
      List.map_append, List.map_singleton, enc_app]
    refine ⟨blockNode e ⟨k, by omega⟩, ih (by omega), enc_cons.mpr ?_⟩
    exact ⟨blockNode e ⟨k + 1, by omega⟩,
      Or.inl (Or.inr (Or.inr ⟨e, ⟨k, by omega⟩, rfl, rfl, rfl⟩)), by simp⟩
private theorem state_step_encodeLetter {q q' : Q} {c : Fin n} (hstep : q' ∈ M.step q c) :
    EncodeVertex.state q' ∈ (encodeNFA M).toNFA.evalFrom {.state q}
      ((encodeLetter n c).map .fwd) := by
  let e : NFATransition M := ⟨q, c, q', hstep⟩
  have h := blockNode_walk_forward e (2 * n + 2) (le_refl _)
  rw [encodePrefix_self, blockNode_last e _ rfl] at h; exact h
private theorem evalFrom_encodeColors_of_accepts {u : List (Fin n)} (hu : u ∈ M.accepts) :
    encodeWord n u ∈ (encodeNFA M).language := by
  rw [NFA.mem_accepts] at hu; obtain ⟨q_acc, hacc, heval0⟩ := hu
  obtain ⟨q_start, hstart, heval⟩ := NFA.mem_evalFrom_iff_exists.mp heval0
  have hwalk : ∀ (w : List (Fin n)) (q₁ q₂ : Q), q₂ ∈ M.evalFrom {q₁} w →
      EncodeVertex.state q₂ ∈ (encodeNFA M).toNFA.evalFrom {.state q₁}
        (((w.map (encodeLetter n)).flatten).map .fwd) := (by
    intro w; induction w with
    | nil =>
      intro q₁ q₂ h; simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h; subst h; simp
    | cons c w ih =>
      intro q₁ q₂ h; rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at h
      obtain ⟨q_mid, hstep, hrest⟩ := h
      simp only [List.map_cons, List.flatten_cons, List.map_append, enc_app]
      exact ⟨.state q_mid, state_step_encodeLetter hstep, ih q_mid q₂ hrest⟩)
  rw [(encodeNFA M).mem_language_iff]; refine ⟨.state q_start, .state q_acc, ?_⟩
  dsimp [encodeWord, encodeColors]; rw [List.map_cons, List.map_append, enc_cons]
  refine ⟨.state q_start, Or.inl (Or.inl ⟨rfl, q_start, hstart, rfl, rfl⟩), enc_app.mpr ?_⟩
  refine ⟨.state q_acc, hwalk u q_start q_acc heval, ?_⟩; rw [List.map_singleton, enc_cons]
  exact ⟨.state q_acc, Or.inl (Or.inr (Or.inl ⟨rfl, q_acc, hacc, rfl, rfl⟩)), by simp⟩
private theorem encodeNFAFwd_of_ab {u v : EncodeVertex M} {c : TransducerColor}
    (hc : c = .a ∨ c = .b) (h : encodeNFAFwd M u v c) :
    ∃ (e : NFATransition M) (t : Fin (2 * n + 2)), u = blockNode e t.castSucc ∧
      v = blockNode e t.succ ∧
        (encodeLetter n e.sym)[t.1]'(by rw [length_encodeLetter]; exact t.2) = c := by
  rcases h with ⟨hd, _⟩ | ⟨hh, _⟩ | h; · rcases hc with rfl | rfl <;> nomatch hd
  · rcases hc with rfl | rfl <;> nomatch hh
  · exact h
private theorem encodeNFA_adj_from_state_a {q : Q} {v : EncodeVertex M}
    (h : (encodeNFA M).adj (.state q) v .a) :
    ∃ e : NFATransition M, e.src = q ∧ v = blockNode e ⟨1, by omega⟩ := by
  rcases h with h | h
  · obtain ⟨e, t, hu, hv, _⟩ := encodeNFAFwd_of_ab (Or.inl rfl) h
    by_cases ht0 : (t.castSucc).1 = 0
    · rw [blockNode_zero e t.castSucc ht0] at hu; injection hu with hq
      refine ⟨e, hq.symm, ?_⟩; rw [hv]; exact blockNode_congr e (by simpa using ht0)
    · rw [blockNode_inner e t.castSucc ht0 (by simp; omega)] at hu; cases hu
  · obtain ⟨e, t, hv, hu, hcol⟩ := encodeNFAFwd_of_ab (Or.inl rfl) h; exfalso
    by_cases htlast : (t.succ).1 = 2 * n + 2
    · rw [encodeLetter_odd_eq_b n e.sym t.1 t.2 (by simp at htlast; omega)] at hcol; nomatch hcol
    · rw [blockNode_inner e t.succ (by simp) htlast] at hu; cases hu
private theorem encodeNFA_adj_from_inner (e : NFATransition M) (pos : ℕ) (h1 : 1 ≤ pos)
    (h2 : pos ≤ 2 * n + 1) {v : EncodeVertex M} {c : TransducerColor} (hc : c = .a ∨ c = .b)
    (h : (encodeNFA M).adj (blockNode e ⟨pos, by omega⟩) v c) :
    (v = blockNode e ⟨pos + 1, by omega⟩ ∧
      (encodeLetter n e.sym)[pos]'(by rw [length_encodeLetter]; omega) = c) ∨
    (v = blockNode e ⟨pos - 1, by omega⟩ ∧
      (encodeLetter n e.sym)[pos - 1]'(by rw [length_encodeLetter]; omega) = c) := by
  rw [blockNode_inner e ⟨pos, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at h
  rcases h with h | h
  · obtain ⟨e', t, hu, hv, hcol⟩ := encodeNFAFwd_of_ab hc h
    by_cases ht0 : (t.castSucc).1 = 0
    · rw [blockNode_zero e' t.castSucc ht0] at hu; cases hu
    · rw [blockNode_inner e' t.castSucc ht0 (by simp; omega)] at hu
      injection hu with he hk; subst he
      have htk : t.1 = pos := by
        have := Fin.mk.inj_iff.mp hk; simp only [Fin.val_castSucc] at ht0 this; omega
      refine Or.inl ⟨hv.trans (blockNode_congr e (by dsimp; omega)), by rw [← hcol]; congr 1; omega⟩
  · obtain ⟨e', t, hv, hu, hcol⟩ := encodeNFAFwd_of_ab hc h
    by_cases htlast : (t.succ).1 = 2 * n + 2
    · rw [blockNode_last e' t.succ htlast] at hu; cases hu
    · rw [blockNode_inner e' t.succ (by simp) htlast] at hu
      injection hu with he hk; subst he
      have htk : t.1 = pos - 1 := by have := Fin.mk.inj_iff.mp hk; simp at this; omega
      refine Or.inr ⟨hv.trans (blockNode_congr e (by dsimp; omega)), by rw [← hcol]; congr 1; omega⟩
private theorem step_pair_zero_ab {q : Q} {v : EncodeVertex M}
    (h : v ∈ (encodeNFA M).toNFA.evalFrom {.state q} [.fwd .a, .fwd .b]) :
    ∃ e : NFATransition M, e.src = q ∧ v = blockNode e ⟨2, by omega⟩ := by
  obtain ⟨v₁, h1, h2⟩ := enc_cons.mp h; obtain ⟨e, rfl, rfl⟩ := encodeNFA_adj_from_state_a h1
  obtain ⟨v₂, h2', h3⟩ := enc_cons.mp h2
  simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h3; subst h3
  rcases encodeNFA_adj_from_inner e 1 (le_refl _) (by omega) (Or.inr rfl) h2' with
    ⟨rfl, _⟩ | ⟨_, hcol⟩
  · exact ⟨e, rfl, rfl⟩
  · rw [getElem_encodeLetter] at hcol; simp at hcol
private theorem step_pair_ab (e : NFATransition M) (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ n)
    {v : EncodeVertex M}
    (h : v ∈ (encodeNFA M).toNFA.evalFrom {blockNode e ⟨2 * p, by omega⟩} [.fwd .a, .fwd .b]) :
    p ≠ e.sym.1 + 1 ∧ v = blockNode e ⟨2 * (p + 1), by omega⟩ := by
  obtain ⟨v₁, h1, h2⟩ := enc_cons.mp h; obtain ⟨v₂, h2', h3⟩ := enc_cons.mp h2
  simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h3; subst h3
  rcases encodeNFA_adj_from_inner e (2 * p) (by omega) (by omega) (Or.inl rfl) h1 with
    ⟨rfl, hcol1⟩ | ⟨_, hcol1⟩
  · have hp_ne : p ≠ e.sym.1 + 1 := (encodeLetter_even_eq_a_iff n e.sym p hp2).mp hcol1
    rcases encodeNFA_adj_from_inner e (2 * p + 1) (by omega) (by omega) (Or.inr rfl) h2' with
      ⟨rfl, _⟩ | ⟨_, hcol2⟩
    · exact ⟨hp_ne, rfl⟩
    · have := (encodeLetter_even_eq_b_iff n e.sym (2 * p) (by omega) (by omega)).mp hcol2; omega
  · rw [encodeLetter_odd_eq_b n e.sym (2 * p - 1) (by omega) (by omega)] at hcol1; nomatch hcol1
private theorem step_replicate_ab (e : NFATransition M) (k p : ℕ) (hp : 1 ≤ p)
    (hpk : p + k ≤ n + 1) {v : EncodeVertex M}
    (h : v ∈ (encodeNFA M).toNFA.evalFrom {blockNode e ⟨2 * p, by omega⟩} ((repAB k).map .fwd)) :
    (∀ j < k, p + j ≠ e.sym.1 + 1) ∧ v = blockNode e ⟨2 * (p + k), by omega⟩ := by
  induction k generalizing p with
  | zero =>
    simp only [repAB, List.replicate_zero, List.flatten_nil, List.map_nil, NFA.evalFrom_nil,
      Set.mem_singleton_iff] at h; exact ⟨fun _ hj ↦ by omega, by simpa using h⟩
  | succ k ih =>
    simp only [repAB, List.replicate_succ, List.flatten_cons, List.map_append] at h
    obtain ⟨v_mid, h1, h2⟩ := enc_app.mp h; obtain ⟨hp_ne, rfl⟩ := step_pair_ab e p hp (by omega) h1
    obtain ⟨hrest, rfl⟩ := ih (p + 1) (by omega) (by omega) h2
    refine ⟨fun j hj ↦ ?_, blockNode_congr e (by dsimp; omega)⟩; rcases j with _ | j <;>
      [simpa using hp_ne; simpa [Nat.add_assoc, Nat.add_comm 1 _] using hrest _ (by omega)]
private theorem step_pair_bb (e : NFATransition M) (c : Fin n) (hle : c.1 ≤ e.sym.1)
    {v : EncodeVertex M}
    (h : v ∈ (encodeNFA M).toNFA.evalFrom {blockNode e ⟨2 * (c.1 + 1), by omega⟩}
      [.fwd .b, .fwd .b]) :
    v = blockNode e ⟨2 * (c.1 + 1), by omega⟩ ∨
      (e.sym = c ∧ v = blockNode e ⟨2 * (c.1 + 2), by omega⟩) := by
  obtain ⟨v₁, h1, h2⟩ := enc_cons.mp h; obtain ⟨v₂, h2', h3⟩ := enc_cons.mp h2
  simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h3; subst h3; have hc2 := c.2
  rcases encodeNFA_adj_from_inner e (2 * (c.1 + 1)) (by omega) (by omega) (Or.inr rfl) h1 with
    ⟨rfl, hcol1⟩ | ⟨rfl, _⟩
  · have := (encodeLetter_even_eq_b_iff n e.sym (2 * (c.1 + 1)) (by omega) (by omega)).mp hcol1
    have hsym : e.sym = c := Fin.ext (by omega)
    rcases encodeNFA_adj_from_inner e (2 * (c.1 + 1) + 1) (by omega) (by omega)
        (Or.inr rfl) h2' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      [exact Or.inr ⟨hsym, by congr 1⟩; exact Or.inl (by congr 1)]
  · rcases encodeNFA_adj_from_inner e (2 * (c.1 + 1) - 1) (by omega) (by omega)
        (Or.inr rfl) h2' with ⟨rfl, _⟩ | ⟨_, hcol2⟩
    · exact Or.inl (by congr 1)
    · have := (encodeLetter_even_eq_b_iff n e.sym (2 * (c.1 + 1) - 1 - 1)
        (by omega) (by omega)).mp hcol2; omega
private theorem encodeNFA_not_adj_special_of_ne_b (e : NFATransition M) {v : EncodeVertex M}
    {c : TransducerColor} (hc : c ≠ .b) :
    ¬ (encodeNFA M).adj (blockNode e ⟨2 * e.sym.1 + 2, by have := e.sym.2; omega⟩) v c := by
  intro hadj; have := e.sym.2; rcases c with _ | _ | _ | _
  · obtain ⟨_, _, h1, _⟩ := encodeNFA_step_dollar hadj
    rw [blockNode_inner e _ (by dsimp; omega) (by dsimp; omega)] at h1; cases h1
  · rcases encodeNFA_adj_from_inner e (2 * e.sym.1 + 2) (by omega) (by omega) (Or.inl rfl) hadj
      with ⟨_, hcol⟩ | ⟨_, hcol⟩
    · rw [getElem_encodeLetter] at hcol; simp at hcol
    · rw [encodeLetter_odd_eq_b n e.sym (2 * e.sym.1 + 2 - 1) (by omega) (by omega)] at hcol
      nomatch hcol
  · exact hc rfl
  · obtain ⟨_, _, h1, _⟩ := encodeNFA_step_hash hadj
    rw [blockNode_inner e _ (by dsimp; omega) (by dsimp; omega)] at h1; cases h1
private theorem encodeNFA_block_forced {q : Q} {c : Fin n} {next : TransducerColor}
    (hnext : next ≠ .b) {w_rest : List (DirArrow TransducerColor)} {v_end : EncodeVertex M}
    (h : v_end ∈ (encodeNFA M).toNFA.evalFrom {.state q}
      ((encodeLetter n c).map .fwd ++ (.fwd next :: w_rest))) :
    ∃ q' ∈ M.step q c, v_end ∈ (encodeNFA M).toNFA.evalFrom {.state q'} (.fwd next :: w_rest) := by
  obtain ⟨v_blk, hblk, hnext_step⟩ := enc_app.mp h
  rw [encodeLetter_decomp, List.map_append, List.map_append, List.map_append] at hblk
  obtain ⟨v₃, h123, h4⟩ := enc_app.mp hblk; obtain ⟨v₂, h12, h3⟩ := enc_app.mp h123
  obtain ⟨v₁, h1, h2⟩ := enc_app.mp h12; obtain ⟨e, rfl, rfl⟩ := step_pair_zero_ab h1
  have hc2 := c.2; have he2 := e.sym.2
  obtain ⟨h2_ne, rfl⟩ := step_replicate_ab e c.1 1 (le_refl _) (by omega) h2
  have hle : c.1 ≤ e.sym.1 := by by_contra! hlt; exact h2_ne e.sym.1 hlt (by omega)
  rw [blockNode_congr e (j := ⟨2 * (c.1 + 1), by omega⟩) (by dsimp; omega)] at h3
  rcases step_pair_bb e c hle h3 with rfl | ⟨hsym, rfl⟩
  · obtain ⟨h4_ne, rfl⟩ := step_replicate_ab e (n - 1 - c.1) (c.1 + 1) (by omega) (by omega) h4
    have he_last : e.sym.1 = n - 1 := by
      by_contra hne; exact h4_ne (e.sym.1 - c.1) (by omega) (by omega)
    obtain ⟨v_after, hadj_next, _⟩ := enc_cons.mp hnext_step
    rw [blockNode_congr e (j := ⟨2 * e.sym.1 + 2, by omega⟩) (by dsimp; omega)] at hadj_next
    exact False.elim (encodeNFA_not_adj_special_of_ne_b e hnext hadj_next)
  · obtain ⟨_, rfl⟩ := step_replicate_ab e (n - 1 - c.1) (c.1 + 2) (by omega) (by omega) h4
    rw [blockNode_last e _ (by dsimp; omega)] at hnext_step
    exact ⟨e.dst, hsym ▸ e.mem_step, hnext_step⟩
theorem encodeWord_mem_encodeNFA_language_iff {n : ℕ} {Q : Type*} (M : NFA (Fin n) Q)
    (u : List (Fin n)) : encodeWord n u ∈ (encodeNFA M).language ↔ u ∈ M.accepts := by
  refine ⟨fun h ↦ ?_, evalFrom_encodeColors_of_accepts⟩
  obtain ⟨v_start, v_end, heval⟩ := (encodeNFA M).mem_language_iff.mp h
  dsimp [encodeWord, encodeColors] at heval; rw [List.map_cons, enc_cons] at heval
  obtain ⟨v₀, hdollar, hrest⟩ := heval; obtain ⟨q₀, hq₀, _, rfl⟩ := encodeNFA_step_dollar hdollar
  have hwalk : ∀ (w : List (Fin n)) (q : Q),
      v_end ∈ (encodeNFA M).toNFA.evalFrom {.state q}
        ((((w.map (encodeLetter n)).flatten) ++ [TransducerColor.hash]).map .fwd) →
      ∃ q_acc ∈ M.accept, q_acc ∈ M.evalFrom {q} w := (by
    intro w; induction w with
    | nil =>
      intro q hw
      simp only [List.map_nil, List.flatten_nil, List.nil_append, List.map_singleton,
        enc_cons, NFA.evalFrom_nil, Set.mem_singleton_iff] at hw
      obtain ⟨v', hhash, rfl⟩ := hw; obtain ⟨q_acc, hacc, hstate, _⟩ := encodeNFA_step_hash hhash
      injection hstate with hq; subst hq; exact ⟨q, hacc, by simp⟩
    | cons c w ih =>
      intro q hw; rw [List.map_cons, List.flatten_cons, List.append_assoc, List.map_append] at hw
      have htail_head : ∃ next rest,
          (((w.map (encodeLetter n)).flatten ++ [TransducerColor.hash]).map DirArrow.fwd) =
            .fwd next :: rest ∧ next ≠ .b := (by
        cases w with
        | nil => exact ⟨.hash, [], rfl, by decide⟩
        | cons d w' =>
          rw [List.map_cons, List.flatten_cons, encodeLetter_decomp]; exact ⟨.a, _, rfl, by decide⟩)
      obtain ⟨next, rest, htail_eq, hnext_ne⟩ := htail_head; rw [htail_eq] at hw
      obtain ⟨q', hstep, hnext⟩ := encodeNFA_block_forced hnext_ne hw; rw [← htail_eq] at hnext
      obtain ⟨q_acc, hacc, heval'⟩ := ih q' hnext; refine ⟨q_acc, hacc, ?_⟩
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
      exact ⟨q', hstep, heval'⟩)
  obtain ⟨q_acc, hacc, heval'⟩ := hwalk u q₀ hrest
  rw [NFA.mem_accepts]; exact ⟨q_acc, hacc, NFA.mem_evalFrom_iff_exists.mpr ⟨q₀, hq₀, heval'⟩⟩
theorem mem_encodeNFA_language_iff_of_transduceWord {n : ℕ} {Q : Type*} (M : NFA (Fin n) Q)
    {w : List (DirArrow TransducerColor)} {u : List (Fin n)} (h : transduceWord n w = some u) :
    w ∈ (encodeNFA M).language ↔ u ∈ M.accepts := by
  rw [(transduceWord_eq_some_iff n w u).mp h, encodeWord_mem_encodeNFA_language_iff]
theorem transducerImage_encodeNFA_language {n : ℕ} {Q : Type*} (M : NFA (Fin n) Q) :
    {u : List (Fin n) | ∃ w ∈ (encodeNFA M).language, transduceWord n w = some u} = M.accepts := by
  ext u; exact ⟨fun ⟨w, hw, htrans⟩ ↦ (mem_encodeNFA_language_iff_of_transduceWord M htrans).mp hw,
    fun hu ↦ ⟨encodeWord n u, (encodeWord_mem_encodeNFA_language_iff M u).mpr hu,
      transduceWord_encodeWord n u⟩⟩
/-- The regular framing language $\$\{a, b\}^*\#$ of forward-oriented words starting with `$`,
followed by colors in `{a, b}`, and ending with `#` (Proposition 7, line 272). -/
def dollarABStarHashLanguage : Language (DirArrow TransducerColor) :=
  {w | ∃ m : List TransducerColor,
    (∀ c ∈ m, c = .a ∨ c = .b) ∧
      w = (TransducerColor.dollar :: m ++ [TransducerColor.hash]).map .fwd}
theorem encodeWord_mem_dollarABStarHashLanguage (n : ℕ) (u : List (Fin n)) :
    encodeWord n u ∈ dollarABStarHashLanguage := by
  refine ⟨(u.map (encodeLetter n)).flatten, fun c hc ↦ ?_, rfl⟩
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcl
  rw [getElem_encodeLetter]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inr rfl]
/-- **Proposition 7 (`graph_automata.tex:271-274`, explicit $\$\{a,b\}^*\#$ intersection)**:
For any NFA `M` over `Fin n`, $\tau(L(\mathrm{encodeNFA}(M)) \cap \$\{a,b\}^*\#) = L(M)$. -/
theorem transducerImage_encodeNFA_inter_dollarABStarHashLanguage {n : ℕ} {Q : Type*}
    (M : NFA (Fin n) Q) :
    {u : List (Fin n) |
      ∃ w ∈ (encodeNFA M).language ⊓ dollarABStarHashLanguage,
        transduceWord n w = some u} = M.accepts := by
  ext u
  refine ⟨fun ⟨w, ⟨hw, _⟩, htrans⟩ ↦ (mem_encodeNFA_language_iff_of_transduceWord M htrans).mp hw,
    fun hu ↦ ⟨encodeWord n u,
      ⟨(encodeWord_mem_encodeNFA_language_iff M u).mpr hu,
        encodeWord_mem_dollarABStarHashLanguage n u⟩,
      transduceWord_encodeWord n u⟩⟩
/-- **Proposition 7 (`graph_automata.tex:271-274`, regular language form)**: For any regular
language `L` over `Fin n`, there exists a finite 4-edge-colored undirected (symmetric) graph `G`
such that $\tau(L(G) \cap \$\{a,b\}^*\#) = L$. -/
theorem exists_finite_fourColor_graph_of_isRegular {n : ℕ} {L : Language (Fin n)}
    (hReg : L.IsRegular) :
    ∃ (V : Type) (_ : Finite V) (G : DecoratedGraph V TransducerColor),
      G.IsSymmetric ∧
      {u : List (Fin n) |
        ∃ w ∈ G.language ⊓ dollarABStarHashLanguage,
          transduceWord n w = some u} = L := by
  obtain ⟨σ, hfin, D, rfl⟩ := Language.isRegular_iff.mp hReg
  refine ⟨EncodeVertex D.toNFA, inferInstance, encodeNFA D.toNFA, encodeNFA_isSymmetric D.toNFA, ?_⟩
  rw [transducerImage_encodeNFA_inter_dollarABStarHashLanguage, DFA.toNFA_correct]
/-! ### Proposition 8: Layered Graph Construction for Fixed-Length Words -/
/-- Forward adjacency relation before symmetrization in the `k`-layered graph `layeredNFA M k`. -/
def layeredNFAFwd {α Q : Type*} (M : NFA α Q) (k : ℕ)
    (u v : Q × Fin (k + 1)) (c : Option (Option α)) : Prop :=
  match c with
  | none => u.1 ∈ M.start ∧ u.2 = 0 ∧ v = u
  | some none => u.1 ∈ M.accept ∧ u.2 = Fin.last k ∧ v = u
  | some (some a) => v.1 ∈ M.step u.1 a ∧ v.2.1 = u.2.1 + 1
/-- The symmetric `(k + 1)`-layered decorated graph recognizing `$w#` for words `w ∈ M.accepts` of
length `k` (Proposition 8). -/
def layeredNFA {α Q : Type*} (M : NFA α Q) (k : ℕ) :
    DecoratedGraph (Q × Fin (k + 1)) (Option (Option α)) where
  adj u v c := layeredNFAFwd M k u v c ∨ layeredNFAFwd M k v u c
theorem layeredNFA_isSymmetric {α Q : Type*} (M : NFA α Q) (k : ℕ) :
    (layeredNFA M k).IsSymmetric := fun _ _ _ ↦ Or.comm
/-- The framed word `$w#` over `DirArrow (Option (Option α))` corresponding to `w : List α`. -/
def layeredWord {α : Type*} (w : List α) : List (DirArrow (Option (Option α))) :=
  .fwd none :: (w.map fun a ↦ .fwd (some (some a))) ++ [.fwd (some none)]
private theorem layeredNFA_walk_bound {α Q : Type*} (M : NFA α Q) (k : ℕ) :
    ∀ (l : List α) (u v : Q × Fin (k + 1)),
      v ∈ (layeredNFA M k).toNFA.evalFrom {u} (l.map fun a ↦ .fwd (some (some a))) →
      v.2.1 ≤ u.2.1 + l.length ∧ (v.2.1 = u.2.1 + l.length → v.1 ∈ M.evalFrom {u.1} l)
  | [], u, v, h => by
    simp only [List.map_nil, NFA.evalFrom_nil, Set.mem_singleton_iff] at h; subst h; simp
  | a :: l, u, v, h => by
    obtain ⟨x, hux, hxv⟩ := ((layeredNFA M k).mem_evalFrom_singleton_cons _ _ _ _).mp h
    obtain ⟨hbound, heval⟩ := layeredNFA_walk_bound M k l x v hxv
    rcases hux with ⟨hstep, hx2⟩ | ⟨_, hu2⟩
    · refine ⟨by simp [List.length_cons]; omega, fun heq ↦ ?_⟩
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
      exact ⟨x.1, hstep, heval (by simp [List.length_cons] at heq; omega)⟩
    · exact ⟨by simp [List.length_cons]; omega, fun heq ↦ by simp [List.length_cons] at heq; omega⟩
theorem mem_layeredNFA_language_iff {α Q : Type*} (M : NFA α Q) (k : ℕ)
    {w : List α} (hw : w.length = k) :
    layeredWord w ∈ (layeredNFA M k).language ↔ w ∈ M.accepts := by
  constructor
  · intro h; obtain ⟨u, v, heval⟩ := (layeredNFA M k).mem_language_iff.mp h
    rw [layeredWord, List.cons_append] at heval
    obtain ⟨u₀, hdollar, hrest⟩ := ((layeredNFA M k).mem_evalFrom_singleton_cons _ _ _ _).mp heval
    have ⟨hstart, hu0, hu_eq⟩ : u.1 ∈ M.start ∧ u.2 = 0 ∧ u₀ = u := by
      rcases hdollar with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> exact ⟨h1, h2, rfl⟩
    rw [hu_eq] at hrest
    obtain ⟨v₀, hmid, hhash⟩ := ((layeredNFA M k).mem_evalFrom_singleton_append _ _ _ _).mp hrest
    obtain ⟨v₁, hhash', _⟩ := ((layeredNFA M k).mem_evalFrom_singleton_cons _ _ _ _).mp hhash
    have ⟨hacc, hvlast⟩ : v₀.1 ∈ M.accept ∧ v₀.2 = Fin.last k := by
      rcases hhash' with ⟨h1, h2, _⟩ | ⟨h1, h2, rfl⟩ <;> exact ⟨h1, h2⟩
    obtain ⟨_, hevalM⟩ := layeredNFA_walk_bound M k w u v₀ hmid
    have hlen_eq : v₀.2.1 = u.2.1 + w.length := by rw [hu0, hvlast]; simp [Fin.last, hw]
    rw [NFA.mem_accepts]
    exact ⟨v₀.1, hacc, NFA.mem_evalFrom_iff_exists.mpr ⟨u.1, hstart, hevalM hlen_eq⟩⟩
  · intro hw_acc; rw [NFA.mem_accepts] at hw_acc; obtain ⟨q_acc, hacc, heval0⟩ := hw_acc
    obtain ⟨q_start, hstart, heval⟩ := NFA.mem_evalFrom_iff_exists.mp heval0
    have hwalk : ∀ (l : List α) (i : ℕ) (hi : i + l.length ≤ k) (q₁ q₂ : Q),
        q₂ ∈ M.evalFrom {q₁} l → (q₂, (⟨i + l.length, by omega⟩ : Fin (k + 1))) ∈
          (layeredNFA M k).toNFA.evalFrom {(q₁, ⟨i, by omega⟩)}
            (l.map fun a ↦ .fwd (some (some a))) := (by
      intro l; induction l with
      | nil =>
        intro i hi q₁ q₂ h; simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h; subst h; simp
      | cons a l ih =>
        intro i hi q₁ q₂ h; simp only [List.length_cons] at hi
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at h
        obtain ⟨q_mid, hstep, hrest⟩ := h
        rw [List.map_cons, (layeredNFA M k).mem_evalFrom_singleton_cons]
        refine ⟨(q_mid, ⟨i + 1, by omega⟩), Or.inl ⟨hstep, rfl⟩, ?_⟩
        have hrec := ih (i + 1) (by omega) q_mid q₂ hrest
        convert hrec using 2; ext; simp [Nat.add_assoc, Nat.add_comm 1 l.length])
    rw [(layeredNFA M k).mem_language_iff]; refine ⟨(q_start, 0), (q_acc, Fin.last k), ?_⟩
    rw [layeredWord, List.cons_append, (layeredNFA M k).mem_evalFrom_singleton_cons]
    refine ⟨(q_start, 0), Or.inl ⟨hstart, rfl, rfl⟩, ?_⟩
    rw [(layeredNFA M k).mem_evalFrom_singleton_append]
    have hmid := hwalk w 0 (by omega) q_start q_acc heval
    have hfin : (⟨0 + w.length, by omega⟩ : Fin (k + 1)) = Fin.last k := by
      ext; simp [Fin.last, hw]
    rw [hfin] at hmid; refine ⟨(q_acc, Fin.last k), hmid, ?_⟩
    rw [(layeredNFA M k).mem_evalFrom_singleton_cons]
    exact ⟨(q_acc, Fin.last k), Or.inl ⟨hacc, rfl, rfl⟩, by simp⟩
/-- **Proposition 8 (`graph_automata.tex:295-297`)**: For any regular language `L` over an
alphabet `α` and any `k : ℕ`, there exists a finite symmetric `Option (Option α)`-edge-colored
graph `G` such that `{w | layeredWord w ∈ G.language ∧ w.length = k} = {w ∈ L | w.length = k}`. -/
theorem exists_finite_layered_graph_of_isRegular {α : Type*} {L : Language α}
    (hReg : L.IsRegular) (k : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : DecoratedGraph V (Option (Option α))),
      G.IsSymmetric ∧
      {w : List α | layeredWord w ∈ G.language ∧ w.length = k} = {w ∈ L | w.length = k} := by
  obtain ⟨σ, hfin, D, rfl⟩ := Language.isRegular_iff.mp hReg
  refine ⟨σ × Fin (k + 1), inferInstance, layeredNFA D.toNFA k, layeredNFA_isSymmetric D.toNFA k,
    ?_⟩
  ext w
  simp only [Set.mem_ofPred_eq, and_congr_left_iff]
  intro hw
  rw [mem_layeredNFA_language_iff D.toNFA k hw, DFA.toNFA_correct]
end Papers.arxiv_2609_08843

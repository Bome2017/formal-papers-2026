module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.Direachability
public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.Nat.Log

/-!
# General-Graph Reduction via SCC Condensation and Intra-SCC BFS

This module formalizes the "Handling General Graphs" section of Shimon Kogan and Merav Parter,
*Multi-Source Reachability in Near-Optimal Time* (`arXiv:2606.25612`, `main.tex:636-640`):

* `sccList`, `sccIndex`, `condensationDigraph`, and `reachable_iff_condensation`: contracting
  strongly connected components via `Cslib.Algorithms.Lean.DFS.sccs` produces a topologically
  ordered condensation DAG `G'` capturing cross-SCC reachability, together with `sccHasInternalEdge`
  capturing same-SCC non-reflexive reachability.
* `bfsAux` and `sccPredFrom`: incoming and outgoing BFS trees rooted at each SCC representative
  `v_{i, 1}` (`sccRoot`), yielding an intra-SCC acyclic predecessor table `P̂`.
* `generalMultiSourceReachability` and `generalMultiSourceReachability_correct`: full exact
  non-reflexive reachability matrix `R` and acyclic path-recovering predecessor matrix `P` for
  arbitrary finite digraphs `G`.
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.Algorithms.Lean.DFS

/-! ### Reusable `recoverPathAux` properties -/

/-- Any list returned by `recoverPathAux` has length at least `2`. -/
private theorem recoverPathAux_length_ge_two {n : ℕ} (pred : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (f : ℕ) (v : Fin n) (q : List (Fin n)),
      recoverPathAux pred s f v = some q → 2 ≤ q.length
  | 0, _, _, h => by simp [recoverPathAux] at h
  | f + 1, v, q, h => by
    simp only [recoverPathAux] at h
    cases hp : pred v with
    | none => simp [hp] at h
    | some w =>
      simp only [hp] at h
      split_ifs at h with hws
      · simp only [Option.some.injEq] at h; subst h; simp
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨q', hq', rfl⟩ := h
        have := recoverPathAux_length_ge_two pred s f w q' hq'
        simp; omega

/-- Any list returned by `recoverPathAux` ends at the queried target vertex `v`. -/
private theorem recoverPathAux_getLast? {n : ℕ} (pred : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (f : ℕ) (v : Fin n) (q : List (Fin n)),
      recoverPathAux pred s f v = some q → q.getLast? = some v
  | 0, _, _, h => by simp [recoverPathAux] at h
  | f + 1, v, q, h => by
    simp only [recoverPathAux] at h
    cases hp : pred v with
    | none => simp [hp] at h
    | some w =>
      simp only [hp] at h
      split_ifs at h with hws
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]; rfl

/-- Monotonicity of `recoverPathAux` in the fuel parameter. -/
private theorem recoverPathAux_mono_fuel {n : ℕ} (pred : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (f₁ f₂ : ℕ) (v : Fin n) (q : List (Fin n)),
      f₁ ≤ f₂ → recoverPathAux pred s f₁ v = some q → recoverPathAux pred s f₂ v = some q
  | 0, _, _, _, _, h => by simp [recoverPathAux] at h
  | f₁ + 1, 0, _, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, v, q, hle, h => by
    simp only [recoverPathAux] at h ⊢
    cases hp : pred v with
    | none => simp [hp] at h
    | some w =>
      simp only [hp] at h ⊢
      split_ifs at h ⊢ with hws
      · exact h
      · simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨q', hq', rfl⟩ := h
        exact ⟨q', recoverPathAux_mono_fuel pred s f₁ f₂ w q' (by omega) hq', rfl⟩

/-- Fuel-shrinking lemma: if `recoverPathAux` returns `some q` with `q.length ≤ f₂ + 1`, then fuel
`f₂` already suffices to return `some q`. -/
private theorem recoverPathAux_fuel_shrink {n : ℕ} (pred : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (f₁ f₂ : ℕ) (v : Fin n) (q : List (Fin n)),
      recoverPathAux pred s f₁ v = some q → q.length ≤ f₂ + 1 →
      recoverPathAux pred s f₂ v = some q
  | 0, _, _, _, h, _ => by simp [recoverPathAux_zero] at h
  | f₁ + 1, f₂, v, q, h, hlen => by
    rw [recoverPathAux_succ] at h
    cases hp : pred v with
    | none => simp [hp] at h
    | some w =>
      simp only [hp] at h
      by_cases hws : w = s
      · simp only [hws, ite_true, Option.some.injEq] at h
        subst h
        cases f₂ with
        | zero => simp at hlen
        | succ f₂' => simp [recoverPathAux_succ, hp, hws]
      · simp only [hws, ite_false, Option.map_eq_some_iff] at h
        obtain ⟨q', hq', rfl⟩ := h
        have hq'len := recoverPathAux_length_ge_two pred s f₁ w q' hq'
        cases f₂ with
        | zero => rw [List.length_append, List.length_singleton] at hlen; omega
        | succ f₂' =>
          simp only [recoverPathAux_succ, hp, hws, ite_false, Option.map_eq_some_iff]
          exact ⟨q', recoverPathAux_fuel_shrink pred s f₁ f₂' w q' hq'
            (by rw [List.length_append, List.length_singleton] at hlen; omega), rfl⟩

/-! ### SCC condensation via `Cslib.Algorithms.Lean.DFS.sccs` -/

/-- Convert a decidable `Digraph (Fin n)` to successor lists for `Cslib.Algorithms.Lean.DFS`. -/
@[expose] def adjListOfDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → List (Fin n) :=
  fun u ↦ (List.finRange n).filter fun v ↦ decide (G.Adj u v)

/-- Entry characterization of `adjListOfDigraph` as filtered `List.finRange`. -/
theorem adjListOfDigraph_apply {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    adjListOfDigraph G u = (List.finRange n).filter fun v ↦ decide (G.Adj u v) := rfl

/-- `Edge (adjListOfDigraph G)` agrees identically with `G.Adj`. -/
theorem edge_adjListOfDigraph_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    Edge (adjListOfDigraph G) u v ↔ G.Adj u v := by
  simp [Edge, adjListOfDigraph]

/-- `ReflTransGen (Edge (adjListOfDigraph G))` agrees identically with `ReflTransGen G.Adj`. -/
theorem reflTransGen_adjListOfDigraph_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    Relation.ReflTransGen (Edge (adjListOfDigraph G)) u v ↔ Relation.ReflTransGen G.Adj u v := by
  have hrel : Edge (adjListOfDigraph G) = G.Adj :=
    funext fun a ↦ funext fun b ↦ propext (edge_adjListOfDigraph_iff G a b)
  rw [hrel]

/-- Kosaraju SCC list of `G` via `Cslib.Algorithms.Lean.DFS.sccs`. -/
@[expose] def sccList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] : List (List (Fin n)) :=
  sccs (adjListOfDigraph G) (List.finRange n)

/-- `sccList G` is a valid topological SCC condensation of `G`. -/
theorem isSCCCondensation_sccList {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    IsSCCCondensation (adjListOfDigraph G) (sccList G) :=
  isSCCCondensation_sccs List.mem_finRange

/-- Map each vertex `v : Fin n` to its topological SCC index in `Fin (sccList G).length`. -/
@[expose] def sccIndex {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Fin (sccList G).length :=
  ⟨indexComponents (sccList G) v, (isSCCCondensation_sccList G).indexComponents_lt v⟩

/-- The condensation DAG `G'` on `Fin (sccList G).length` (`main.tex:636`): an edge `c₁ → c₂`
exists iff `c₁ < c₂` and some `G`-edge crosses from SCC `c₁` to SCC `c₂`. -/
@[expose] def condensationDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    Digraph (Fin (sccList G).length) where
  Adj c₁ c₂ := c₁ < c₂ ∧ ∃ u v : Fin n, sccIndex G u = c₁ ∧ sccIndex G v = c₂ ∧ G.Adj u v

/-- Adjacency characterization of `condensationDigraph`. -/
theorem condensationDigraph_adj_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (c₁ c₂ : Fin (sccList G).length) :
    (condensationDigraph G).Adj c₁ c₂ ↔
      c₁ < c₂ ∧ ∃ u v : Fin n, sccIndex G u = c₁ ∧ sccIndex G v = c₂ ∧ G.Adj u v :=
  Iff.rfl

/-- `condensationDigraph G` is topologically ordered (hence a DAG). -/
theorem isTopoOrdered_condensationDigraph {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    IsTopoOrdered (condensationDigraph G) :=
  fun _ _ h ↦ h.1

/-- Whether SCC `c` contains at least one internal edge (equivalently `|C_c| ≥ 2` or the unique
vertex of `C_c` has a self-loop). -/
@[expose] def sccHasInternalEdge {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin (sccList G).length) : Prop :=
  ∃ u v : Fin n, sccIndex G u = c ∧ sccIndex G v = c ∧ G.Adj u v

/-- Characterization of `sccHasInternalEdge`. -/
theorem sccHasInternalEdge_iff {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin (sccList G).length) :
    sccHasInternalEdge G c ↔ ∃ u v : Fin n, sccIndex G u = c ∧ sccIndex G v = c ∧ G.Adj u v :=
  Iff.rfl

/-- **General-graph reachability characterization via SCC condensation**:
`Reachable G u v` holds iff either `sccIndex G u ≠ sccIndex G v` and
`Reachable (condensationDigraph G) (sccIndex G u) (sccIndex G v)`, or
`sccIndex G u = sccIndex G v` and `sccHasInternalEdge G (sccIndex G u)`. -/
theorem reachable_iff_condensation {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    Reachable G u v ↔
      (sccIndex G u ≠ sccIndex G v ∧
        Reachable (condensationDigraph G) (sccIndex G u) (sccIndex G v)) ∨
      (sccIndex G u = sccIndex G v ∧ sccHasInternalEdge G (sccIndex G u)) := by
  have hcond := isSCCCondensation_sccList G
  have hsame : ∀ x y : Fin n, sccIndex G x = sccIndex G y ↔
      Relation.ReflTransGen G.Adj x y ∧ Relation.ReflTransGen G.Adj y x := fun x y ↦ by
    rw [Fin.ext_iff, sccIndex, sccIndex, hcond.indexComponents_eq_iff, StronglyConnected,
      reflTransGen_adjListOfDigraph_iff, reflTransGen_adjListOfDigraph_iff]
  have hle : ∀ x y : Fin n, G.Adj x y → sccIndex G x ≤ sccIndex G y := fun x y h ↦
    hcond.indexComponents_le_of_edge ((edge_adjListOfDigraph_iff G x y).mpr h)
  constructor
  · intro hr
    by_cases heq : sccIndex G u = sccIndex G v
    · right
      refine ⟨heq, ?_⟩
      cases hr with
      | single hadj => exact ⟨u, v, rfl, heq.symm, hadj⟩
      | @tail w _ h₁ hadj =>
        have hle1 : sccIndex G u ≤ sccIndex G w :=
          hcond.indexComponents_le_of_reach
            ((reflTransGen_adjListOfDigraph_iff G u w).mpr (Relation.TransGen.to_reflTransGen h₁))
        have hle2 : sccIndex G w ≤ sccIndex G v := hle w v hadj
        have hweq : sccIndex G w = sccIndex G u := le_antisymm (heq ▸ hle2) hle1
        exact ⟨w, v, hweq, heq.symm, hadj⟩
    · left
      refine ⟨heq, ?_⟩
      induction hr with
      | @single y hadj =>
        exact Reachable.single ⟨lt_of_le_of_ne (hle u y hadj) heq, u, y, rfl, rfl, hadj⟩
      | @tail w y h₁ hadj ih =>
        by_cases hwu : sccIndex G u = sccIndex G w
        · have hne : sccIndex G w ≠ sccIndex G y := by rwa [← hwu]
          rw [hwu]
          exact Reachable.single ⟨lt_of_le_of_ne (hle w y hadj) hne, w, y, rfl, rfl, hadj⟩
        · by_cases hwy : sccIndex G w = sccIndex G y
          · rw [← hwy]; exact ih hwu
          · exact Reachable.tail (ih hwu)
              ⟨lt_of_le_of_ne (hle w y hadj) hwy, w, y, rfl, rfl, hadj⟩
  · rintro (⟨_, hrc⟩ | ⟨heq, x, y, hxu, hyv, hxy⟩)
    · suffices ∀ c₁ c₂, Reachable (condensationDigraph G) c₁ c₂ →
          ∀ a b : Fin n, sccIndex G a = c₁ → sccIndex G b = c₂ → Reachable G a b from
        this _ _ hrc u v rfl rfl
      intro c₁ c₂ hrc'
      induction hrc' with
      | @single c₂ hadj =>
        intro a b ha hb
        obtain ⟨_, x, y, hx, hy, hxy⟩ := hadj
        have hax : Relation.ReflTransGen G.Adj a x := ((hsame a x).mp (ha.trans hx.symm)).1
        have hyb : Relation.ReflTransGen G.Adj y b := ((hsame y b).mp (hy.trans hb.symm)).1
        exact Relation.TransGen.trans_left
          (Relation.TransGen.trans_right hax (Reachable.single hxy)) hyb
      | @tail c₂ c₃ h₁ hadj ih =>
        intro a b ha hb
        obtain ⟨_, x, y, hx, hy, hxy⟩ := hadj
        have hax : Reachable G a x := ih a x ha hx
        have hyb : Relation.ReflTransGen G.Adj y b := ((hsame y b).mp (hy.trans hb.symm)).1
        exact Relation.TransGen.trans_left (Reachable.tail hax hxy) hyb
    · have hux : Relation.ReflTransGen G.Adj u x := ((hsame u x).mp hxu.symm).1
      have hyv' : Relation.ReflTransGen G.Adj y v := ((hsame y v).mp (hyv.trans heq)).1
      exact Relation.TransGen.trans_left
        (Relation.TransGen.trans_right hux (Reachable.single hxy)) hyv'

/-! ### Intra-SCC BFS trees and acyclic predecessor lifting (`main.tex:637-639`) -/

/-- One BFS relaxation layer inside vertex predicate `P` on a decidable digraph `H`. -/
@[expose] def bfsLayer {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (P : Fin n → Bool) (layer : ℕ)
    (st : (Fin n → Option ℕ) × (Fin n → Option (Fin n))) :
    (Fin n → Option ℕ) × (Fin n → Option (Fin n)) :=
  (fun v ↦
      match st.1 v with
      | some d => some d
      | none =>
        if P v = true ∧ ∃ u : Fin n, st.1 u = some layer ∧ H.Adj u v then some (layer + 1)
        else none,
   fun v ↦
      match st.1 v with
      | some _ => st.2 v
      | none =>
        if P v = true then
          (List.finRange n).find? fun u ↦ decide (st.1 u = some layer ∧ H.Adj u v)
        else none)

/-- Run `steps` BFS layers from `root` inside subset `P`. -/
@[expose] def bfsAux {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (P : Fin n → Bool) (root : Fin n) :
    ℕ → (Fin n → Option ℕ) × (Fin n → Option (Fin n))
  | 0 => (fun v ↦ if v = root then some 0 else none, fun _ ↦ none)
  | steps + 1 => bfsLayer H P steps (bfsAux H P root steps)

/-- BFS soundness invariant. -/
theorem bfsAux_sound {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (P : Fin n → Bool) (root : Fin n) (hroot : P root = true) :
    ∀ steps : ℕ,
      let st := bfsAux H P root steps
      st.1 root = some 0 ∧
      (∀ v d, st.1 v = some d →
        d ≤ steps ∧ P v = true ∧
        (d = 0 → v = root) ∧
        (0 < d → ∃ u, st.2 v = some u ∧ st.1 u = some (d - 1) ∧ H.Adj u v))
  | 0 => by
    refine ⟨by simp [bfsAux], fun v d hd ↦ ?_⟩
    simp only [bfsAux] at hd
    split_ifs at hd with hv
    · subst hv
      simp only [Option.some.injEq] at hd
      subst hd
      exact ⟨le_rfl, hroot, fun _ ↦ rfl, fun h ↦ by omega⟩
  | steps + 1 => by
    obtain ⟨hroot0, hprev⟩ := bfsAux_sound H P root hroot steps
    set st := bfsAux H P root steps
    have hmon : ∀ v d, st.1 v = some d → (bfsLayer H P steps st).1 v = some d ∧
        (bfsLayer H P steps st).2 v = st.2 v := fun v d hd ↦ by
      simp [bfsLayer, hd]
    refine ⟨(hmon root 0 hroot0).1, fun v d hd ↦ ?_⟩
    change (bfsLayer H P steps st).1 v = some d at hd
    unfold bfsLayer at hd
    cases hst : st.1 v with
    | some d₀ =>
      simp only [hst, Option.some.injEq] at hd
      subst hd
      obtain ⟨hle, hPv, h0, hpos⟩ := hprev v d₀ hst
      refine ⟨by omega, hPv, h0, fun hd0 ↦ ?_⟩
      obtain ⟨u, hpu, hdu, hadj⟩ := hpos hd0
      exact ⟨u, (hmon v d₀ hst).2.trans hpu, (hmon u (d₀ - 1) hdu).1, hadj⟩
    | none =>
      simp only [hst] at hd
      split_ifs at hd with hcond
      · simp only [Option.some.injEq] at hd
        subst hd
        obtain ⟨hPv, u₀, hu₀, hadj₀⟩ := hcond
        refine ⟨le_rfl, hPv, fun h ↦ by omega, fun _ ↦ ?_⟩
        have hex : ((List.finRange n).find? fun u ↦
            decide (st.1 u = some steps ∧ H.Adj u v)).isSome = true := by
          rw [List.find?_isSome]
          exact ⟨u₀, List.mem_finRange u₀, decide_eq_true ⟨hu₀, hadj₀⟩⟩
        obtain ⟨u, hfind⟩ := Option.isSome_iff_exists.mp hex
        have hspec : st.1 u = some steps ∧ H.Adj u v := by simpa using List.find?_some hfind
        refine ⟨u, ?_, (hmon u steps hspec.1).1, hspec.2⟩
        change (bfsLayer H P steps st).2 v = some u
        simp only [bfsLayer, hst, hPv, ite_true, hfind]

/-- Monotonicity of `bfsAux` in the number of layers. -/
theorem bfsAux_mono {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (P : Fin n → Bool) (root : Fin n) {s t : ℕ} (hst : s ≤ t) {v : Fin n} {d : ℕ}
    (h : (bfsAux H P root s).1 v = some d) : (bfsAux H P root t).1 v = some d := by
  induction hst with
  | refl => exact h
  | step _ ih => simp [bfsAux, bfsLayer, ih]

/-- Every vertex with `(bfsAux H P root s).1 v = some d` already had distance `some d` at step
`d`. -/
theorem bfsAux_at_dist {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (P : Fin n → Bool) (root : Fin n) :
    ∀ (s : ℕ) (v : Fin n) (d : ℕ), (bfsAux H P root s).1 v = some d →
      (bfsAux H P root d).1 v = some d
  | 0, v, d, h => by
    simp only [bfsAux] at h
    split_ifs at h with hv
    · subst hv; simp only [Option.some.injEq] at h; subst h; simp [bfsAux]
  | s + 1, v, d, h => by
    unfold bfsAux bfsLayer at h
    cases hv : (bfsAux H P root s).1 v with
    | some d₀ =>
      simp only [hv, Option.some.injEq] at h
      subst h
      exact bfsAux_at_dist H P root s v d₀ hv
    | none =>
      simp only [hv] at h
      split_ifs at h with hcond
      · simp only [Option.some.injEq] at h
        subst h
        unfold bfsAux bfsLayer
        simp [hv, hcond]

/-- Clean BFS completeness: every vertex reachable in `k` steps inside `P` is reached by
`bfsAux H P root k` with distance `≤ k`. -/
theorem bfsAux_complete {n : ℕ} (H : Digraph (Fin n)) [DecidableRel H.Adj]
    (P : Fin n → Bool) (root : Fin n) (hroot : P root = true) :
    ∀ (k : ℕ) (v : Fin n),
      Relation.RelatesInSteps (fun x y ↦ P x = true ∧ P y = true ∧ H.Adj x y) root v k →
      ∃ d ≤ k, (bfsAux H P root k).1 v = some d
  | 0, v, h => by
    cases h
    exact ⟨0, le_rfl, (bfsAux_sound H P root hroot 0).1⟩
  | k + 1, v, h => by
    cases h with
    | tail =>
      rename_i w h₂ h₁
      obtain ⟨d, hdk, hwd⟩ := bfsAux_complete H P root hroot k w h₁
      have hwd_d : (bfsAux H P root d).1 w = some d := bfsAux_at_dist H P root k w d hwd
      have hreach_d : ∃ d' ≤ d + 1, (bfsAux H P root (d + 1)).1 v = some d' := by
        cases hv : (bfsAux H P root d).1 v with
        | some d' =>
          have hd'le := ((bfsAux_sound H P root hroot d).2 v d' hv).1
          exact ⟨d', by omega, bfsAux_mono H P root (Nat.le_succ d) hv⟩
        | none =>
          refine ⟨d + 1, le_rfl, ?_⟩
          unfold bfsAux bfsLayer
          simp only [hv, h₂.2.1, true_and, ite_eq_left_iff, not_exists, not_and]
          intro hno
          exact absurd h₂.2.2 (hno w hwd_d)
      obtain ⟨d', hd', hv'⟩ := hreach_d
      exact ⟨d', by omega, bfsAux_mono H P root (by omega) hv'⟩

/-- Any reachable vertex in a finite graph on `Fin n` is reachable in at most `n` steps. -/
theorem exists_relatesInSteps_le_of_reflTransGen {n : ℕ} {R : Fin n → Fin n → Prop} {u v : Fin n}
    (h : Relation.ReflTransGen R u v) :
    ∃ k ≤ n, Relation.RelatesInSteps R u v k := by
  obtain ⟨k, hk, hlt⟩ := h.relatesInSteps_lt_encard
  have hle : ({x : Fin n | Relation.ReflTransGen R u x}).encard ≤ (n : ℕ∞) := by
    calc ({x : Fin n | Relation.ReflTransGen R u x}).encard
        ≤ (Set.univ : Set (Fin n)).encard := Set.encard_le_encard (Set.subset_univ _)
      _ = (n : ℕ∞) := by simp
  have hkn : k < n := by exact_mod_cast lt_of_lt_of_le hlt hle
  exact ⟨k, le_of_lt hkn, hk⟩

/-- Reversed digraph `Gᵀ` (`Adj u v ↔ G.Adj v u`). -/
@[expose] def reverseDigraph {V : Type*} (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

instance instDecidableRelReverseDigraph {V : Type*} (G : Digraph V) [DecidableRel G.Adj] :
    DecidableRel (reverseDigraph G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj v u))

/-- Representative root vertex `v_{c, 1}` of SCC `c` (`main.tex:637`). -/
@[expose] def sccRoot {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin (sccList G).length) : Fin n :=
  let comp := (sccList G)[c.val]'c.isLt
  comp.head ((isSCCCondensation_sccList G).ne_nil comp (List.getElem_mem c.isLt))

/-- `sccRoot G c` belongs to SCC `c`. -/
theorem sccIndex_sccRoot {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin (sccList G).length) : sccIndex G (sccRoot G c) = c := by
  have hcond := isSCCCondensation_sccList G
  ext
  exact indexComponents_eq_of_mem hcond.nodup_flatten c.isLt (List.head_mem _)

/-- Follow the incoming BFS tree `inNext` from `b` toward `root` for up to `fuel` steps. -/
@[expose] def inTreePath {n : ℕ} (inNext : Fin n → Option (Fin n)) (root : Fin n) :
    ℕ → Fin n → List (Fin n × Fin n)
  | 0, _ => []
  | fuel + 1, cur =>
    if cur = root then []
    else
      match inNext cur with
      | none => []
      | some nxt => (cur, nxt) :: inTreePath inNext root fuel nxt

/-- Intra-SCC predecessor map from entry vertex `b` in SCC `c` (`main.tex:637-638`). -/
@[expose] def sccPredFrom {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin (sccList G).length) (b : Fin n) (y : Fin n) : Option (Fin n) :=
  let P : Fin n → Bool := fun v ↦ decide (sccIndex G v = c)
  let root := sccRoot G c
  let outBfs := bfsAux G P root n
  let inBfs := bfsAux (reverseDigraph G) P root n
  let path := inTreePath inBfs.2 root n b
  if y = b then none
  else
    match path.find? fun e ↦ decide (e.2 = y) with
    | some e => some e.1
    | none => outBfs.2 y

/-- Two vertices in the same SCC are reachable from each other via edges staying inside SCC `c`. -/
theorem reflTransGen_within_scc {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {c : Fin (sccList G).length} {u v : Fin n} (hu : sccIndex G u = c) (hv : sccIndex G v = c) :
    Relation.ReflTransGen
      (fun x y ↦ decide (sccIndex G x = c) = true ∧ decide (sccIndex G y = c) = true ∧ G.Adj x y)
      u v := by
  have hcond := isSCCCondensation_sccList G
  have hreach : Relation.ReflTransGen G.Adj u v := by
    have hsc := (hcond.indexComponents_eq_iff u v).mp (congrArg Fin.val (hu.trans hv.symm))
    exact (reflTransGen_adjListOfDigraph_iff G u v).mp hsc.1
  have hle_back : ∀ x : Fin n, Relation.ReflTransGen G.Adj u x →
      Relation.ReflTransGen G.Adj x v → sccIndex G x = c := by
    intro x hux hxv
    have h1 : sccIndex G u ≤ sccIndex G x :=
      hcond.indexComponents_le_of_reach ((reflTransGen_adjListOfDigraph_iff G u x).mpr hux)
    have h2 : sccIndex G x ≤ sccIndex G v :=
      hcond.indexComponents_le_of_reach ((reflTransGen_adjListOfDigraph_iff G x v).mpr hxv)
    exact le_antisymm (hv ▸ h2) (hu ▸ h1)
  suffices ∀ x, Relation.ReflTransGen G.Adj u x → Relation.ReflTransGen G.Adj x v →
      Relation.ReflTransGen
        (fun a b ↦ decide (sccIndex G a = c) = true ∧ decide (sccIndex G b = c) = true ∧ G.Adj a b)
        u x from this v hreach .refl
  intro x hux hxv
  induction hux with
  | refl => exact .refl
  | @tail w z h₁ h₂ ih =>
    have hwv : Relation.ReflTransGen G.Adj w v := Relation.ReflTransGen.head h₂ hxv
    have hwc : sccIndex G w = c := hle_back w h₁ hwv
    have hzc : sccIndex G z = c := hle_back z (Relation.ReflTransGen.tail h₁ h₂) hxv
    exact Relation.ReflTransGen.tail (ih hwv) ⟨decide_eq_true hwc, decide_eq_true hzc, h₂⟩

/-- Every vertex `v` in SCC `c` is discovered by both outgoing and incoming BFS
from `sccRoot G c`. -/
theorem bfs_scc_reaches {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {c : Fin (sccList G).length} {v : Fin n} (hv : sccIndex G v = c) :
    let P : Fin n → Bool := fun x ↦ decide (sccIndex G x = c)
    (∃ d ≤ n, (bfsAux G P (sccRoot G c) n).1 v = some d) ∧
    (∃ d ≤ n, (bfsAux (reverseDigraph G) P (sccRoot G c) n).1 v = some d) := by
  intro P
  have hroot : P (sccRoot G c) = true := decide_eq_true (sccIndex_sccRoot G c)
  have hout := reflTransGen_within_scc G (sccIndex_sccRoot G c) hv
  obtain ⟨k₁, hk₁, hsteps₁⟩ := exists_relatesInSteps_le_of_reflTransGen hout
  obtain ⟨d₁, hd₁, hbfs₁⟩ := bfsAux_complete G P (sccRoot G c) hroot k₁ v hsteps₁
  have hin_fwd := reflTransGen_within_scc G hv (sccIndex_sccRoot G c)
  have hin : ∀ x : Fin n, Relation.ReflTransGen
      (fun a b ↦ P a = true ∧ P b = true ∧ G.Adj a b) x (sccRoot G c) →
      Relation.ReflTransGen
        (fun a b ↦ P a = true ∧ P b = true ∧ (reverseDigraph G).Adj a b) (sccRoot G c) x := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h₁ _ ih => exact Relation.ReflTransGen.tail ih ⟨h₁.2.1, h₁.1, h₁.2.2⟩
  obtain ⟨k₂, hk₂, hsteps₂⟩ := exists_relatesInSteps_le_of_reflTransGen (hin v hin_fwd)
  obtain ⟨d₂, hd₂, hbfs₂⟩ := bfsAux_complete (reverseDigraph G) P (sccRoot G c) hroot k₂ v hsteps₂
  exact ⟨⟨d₁, by omega, bfsAux_mono G P (sccRoot G c) hk₁ hbfs₁⟩,
    ⟨d₂, by omega, bfsAux_mono (reverseDigraph G) P (sccRoot G c) hk₂ hbfs₂⟩⟩

/-- Properties of `inTreePath`: edges follow strictly decreasing `inBfs.1` distances, reach `root`,
and form a linked chain back to `cur`. -/
private theorem inTreePath_props {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin (sccList G).length) :
    let P : Fin n → Bool := fun x ↦ decide (sccIndex G x = c)
    let root := sccRoot G c
    let inBfs := bfsAux (reverseDigraph G) P root n
    ∀ (fuel : ℕ) (cur : Fin n) (d : ℕ), inBfs.1 cur = some d → d ≤ fuel →
      (∀ e ∈ inTreePath inBfs.2 root fuel cur,
        G.Adj e.1 e.2 ∧ sccIndex G e.1 = c ∧ sccIndex G e.2 = c ∧
        ∃ d₁ d₂, inBfs.1 e.1 = some d₁ ∧ inBfs.1 e.2 = some d₂ ∧ d₂ + 1 = d₁ ∧ d₁ ≤ d) ∧
      (cur ≠ root → ∃ e ∈ inTreePath inBfs.2 root fuel cur, e.2 = root) ∧
      (∀ e ∈ inTreePath inBfs.2 root fuel cur,
        e.1 = cur ∨ ∃ e' ∈ inTreePath inBfs.2 root fuel cur, e'.2 = e.1) := by
  intro P root inBfs fuel
  have hrootP : P root = true := decide_eq_true (sccIndex_sccRoot G c)
  have hinSound := bfsAux_sound (reverseDigraph G) P root hrootP n
  induction fuel with
  | zero =>
    intro cur d hcur hd
    have hd0 : d = 0 := by omega
    subst hd0
    have hcr : cur = root := (hinSound.2 cur 0 hcur).2.2.1 rfl
    simp [inTreePath, hcr]
  | succ fuel ih =>
    intro cur d hcur hd
    by_cases hcr : cur = root
    · simp [inTreePath, hcr]
    · have hdpos : 0 < d := by
        by_contra h0
        exact hcr ((hinSound.2 cur 0 ((by omega : d = 0) ▸ hcur)).2.2.1 rfl)
      obtain ⟨nxt, hnxt_eq, hnxt_d, hadj_rev⟩ := (hinSound.2 cur d hcur).2.2.2 hdpos
      have hnxt_eq' : inBfs.2 cur = some nxt := hnxt_eq
      have hcur_c : sccIndex G cur = c := of_decide_eq_true (hinSound.2 cur d hcur).2.1
      have hnxt_c : sccIndex G nxt = c := of_decide_eq_true (hinSound.2 nxt (d - 1) hnxt_d).2.1
      obtain ⟨hsub_e, hsub_r, hsub_c⟩ := ih nxt (d - 1) hnxt_d (by omega)
      have hunf : inTreePath inBfs.2 root (fuel + 1) cur =
          (cur, nxt) :: inTreePath inBfs.2 root fuel nxt := by
        simp [inTreePath, hcr, hnxt_eq']
      rw [hunf]
      refine ⟨fun e he ↦ ?_, fun _ ↦ ?_, fun e he ↦ ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨hadj_rev, hcur_c, hnxt_c, d, d - 1, hcur, hnxt_d, by omega, le_rfl⟩
        · obtain ⟨h1, h2, h3, d₁, d₂, hd₁, hd₂, hstep, hle⟩ := hsub_e e he'
          exact ⟨h1, h2, h3, d₁, d₂, hd₁, hd₂, hstep, by omega⟩
      · by_cases hnr : nxt = root
        · exact ⟨(cur, nxt), List.mem_cons_self, hnr⟩
        · obtain ⟨e, he, her⟩ := hsub_r hnr
          exact ⟨e, List.mem_cons_of_mem _ he, her⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · exact Or.inl rfl
        · rcases hsub_c e he' with hcur' | ⟨e', he', hlink⟩
          · exact Or.inr ⟨(cur, nxt), List.mem_cons_self, hcur'.symm⟩
          · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hlink⟩

/-- Complete intra-SCC path recovery via `sccPredFrom` with fuel `n` (`main.tex:637-638`). -/
theorem sccPredFrom_recoverPath_spec {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {c : Fin (sccList G).length} {b y : Fin n} (hb : sccIndex G b = c) (hy : sccIndex G y = c)
    (hyb : y ≠ b) :
    ∃ path, recoverPathAux (sccPredFrom G c b) b n y = some path ∧
      IsDipath G b y path ∧ path.Nodup ∧ ∀ z ∈ path, sccIndex G z = c := by
  set P : Fin n → Bool := fun x ↦ decide (sccIndex G x = c)
  set root := sccRoot G c
  have hrootP : P root = true := decide_eq_true (sccIndex_sccRoot G c)
  set outBfs := bfsAux G P root n
  set inBfs := bfsAux (reverseDigraph G) P root n
  have houtSound := bfsAux_sound G P root hrootP n
  obtain ⟨db, hdb_le, hdb⟩ := (bfs_scc_reaches G hb).2
  obtain ⟨hpath_e, hpath_r, hpath_c⟩ := inTreePath_props G c n b db hdb hdb_le
  set path := inTreePath inBfs.2 root n b
  have hon_path : ∀ (m : ℕ) (v : Fin n) (dv : ℕ),
      (∃ e ∈ path, e.2 = v) → inBfs.1 v = some dv → db - dv ≤ m →
      ∃ p, recoverPathAux (sccPredFrom G c b) b m v = some p ∧
        IsDipath G b v p ∧ p.Nodup ∧
        (∀ z ∈ p, (z = b ∨ ∃ e ∈ path, e.2 = z) ∧
          ∃ dz, inBfs.1 z = some dz ∧ dv ≤ dz ∧ dz ≤ db) ∧
        (∀ z ∈ p, sccIndex G z = c) := by
    intro m
    induction m with
    | zero =>
      intro v dv ⟨e, he, hev⟩ hdv hle
      obtain ⟨_, _, _, d₁, d₂, _, hd₂, _, _⟩ := hpath_e e he
      rw [hev, hdv] at hd₂; simp only [Option.some.injEq] at hd₂; omega
    | succ m ih =>
      intro v dv ⟨e, he, hev⟩ hdv hle
      have hvb : v ≠ b := by
        intro heqb
        obtain ⟨_, _, _, d₁, d₂, _, hd₂, _, _⟩ := hpath_e e he
        rw [hev, heqb, hdb] at hd₂; simp only [Option.some.injEq] at hd₂; omega
      have hfind_some : (path.find? fun e' ↦ decide (e'.2 = v)).isSome = true := by
        rw [List.find?_isSome]; exact ⟨e, he, decide_eq_true hev⟩
      obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.mp hfind_some
      have he₀_mem : e₀ ∈ path := List.mem_of_find?_eq_some he₀
      have he₀_snd : e₀.2 = v := by simpa using List.find?_some he₀
      obtain ⟨hadj, _, hc2, d₁, d₂, hd₁, hd₂, hstep, hd₁le⟩ := hpath_e e₀ he₀_mem
      rw [he₀_snd, hdv] at hd₂; simp only [Option.some.injEq] at hd₂
      have hpred : sccPredFrom G c b v = some e₀.1 := by
        simp [sccPredFrom, P, root, inBfs, path, hvb, he₀]
      simp only [recoverPathAux_succ, hpred]
      by_cases he1b : e₀.1 = b
      · subst he1b
        refine ⟨[e₀.1, v], by simp, ⟨rfl, rfl, le_rfl, by simp [he₀_snd ▸ hadj]⟩,
          by simp [Ne.symm hvb], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨Or.inl rfl, db, hdb, by omega, le_rfl⟩
          · rw [List.mem_singleton.mp hz']
            exact ⟨Or.inr ⟨e₀, he₀_mem, he₀_snd⟩, dv, hdv, le_rfl, by omega⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact hb
          · rw [List.mem_singleton.mp hz']; exact he₀_snd ▸ hc2
      · have hex_prev : ∃ e' ∈ path, e'.2 = e₀.1 := (hpath_c e₀ he₀_mem).resolve_left he1b
        obtain ⟨p, hrec, hdip, hnd, hmem, hscc⟩ := ih e₀.1 d₁ hex_prev hd₁ (by omega)
        have hnotmem : v ∉ p := by
          intro hvp
          obtain ⟨_, dz, hdz, hge, _⟩ := hmem v hvp
          rw [hdv] at hdz; simp only [Option.some.injEq] at hdz; omega
        refine ⟨p ++ [v], by simp [he1b, hrec], hdip.append_singleton (he₀_snd ▸ hadj),
          List.Nodup.append hnd (List.nodup_singleton v) (fun a ha ha' ↦
            hnotmem (List.mem_singleton.mp ha' ▸ ha)),
          fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · rcases List.mem_append.mp hz with hzp | hzv
          · obtain ⟨hloc, dz, hdz, hge, hle'⟩ := hmem z hzp
            exact ⟨hloc, dz, hdz, by omega, hle'⟩
          · rw [List.mem_singleton.mp hzv]
            exact ⟨Or.inr ⟨e₀, he₀_mem, he₀_snd⟩, dv, hdv, le_rfl, by omega⟩
        · rcases List.mem_append.mp hz with hzp | hzv
          · exact hscc z hzp
          · rw [List.mem_singleton.mp hzv]; exact he₀_snd ▸ hc2
  have hgen : ∀ (m : ℕ) (v : Fin n) (dv : ℕ),
      sccIndex G v = c → v ≠ b → outBfs.1 v = some dv → db + dv + 1 ≤ m →
      ∃ p, recoverPathAux (sccPredFrom G c b) b m v = some p ∧
        IsDipath G b v p ∧ p.Nodup ∧
        (∀ z ∈ p, z = b ∨ (∃ e ∈ path, e.2 = z) ∨ ∃ dz ≤ dv, outBfs.1 z = some dz) ∧
        (∀ z ∈ p, sccIndex G z = c) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ hle; omega
    | succ m ih =>
      intro v dv hvc hvb hdv hle
      by_cases hon : ∃ e ∈ path, e.2 = v
      · obtain ⟨dvin, _, hdvin⟩ := (bfs_scc_reaches G hvc).2
        obtain ⟨e, he, hev⟩ := hon
        obtain ⟨_, _, _, d₁, d₂, _, hd₂, _, _⟩ := hpath_e e he
        rw [hev, hdvin] at hd₂; simp only [Option.some.injEq] at hd₂
        obtain ⟨p, hrec, hdip, hnd, hmem, hscc⟩ :=
          hon_path (m + 1) v dvin ⟨e, he, hev⟩ hdvin (by omega)
        exact ⟨p, hrec, hdip, hnd, fun z hz ↦
          (hmem z hz).1.elim Or.inl (fun h ↦ Or.inr (Or.inl h)), hscc⟩
      · have hfind_none : path.find? (fun e' ↦ decide (e'.2 = v)) = none := by
          rw [List.find?_eq_none]
          intro e he hdec; exact hon ⟨e, he, of_decide_eq_true hdec⟩
        have hv_ne_root : v ≠ root := by
          intro hvr; subst hvr; exact hon (hpath_r (Ne.symm hvb))
        have hdv_pos : 0 < dv := by
          by_contra h0
          exact hv_ne_root ((houtSound.2 v 0 ((by omega : dv = 0) ▸ hdv)).2.2.1 rfl)
        obtain ⟨u, hu_par, hu_d, hadj⟩ := (houtSound.2 v dv hdv).2.2.2 hdv_pos
        have huc : sccIndex G u = c := of_decide_eq_true (houtSound.2 u (dv - 1) hu_d).2.1
        have hpred : sccPredFrom G c b v = some u := by
          simp [sccPredFrom, P, root, inBfs, path, hvb, hfind_none, hu_par]
        simp only [recoverPathAux_succ, hpred]
        by_cases hub : u = b
        · subst hub
          refine ⟨[u, v], by simp, ⟨rfl, rfl, le_rfl, by simp [hadj]⟩,
            by simp [Ne.symm hvb], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inl rfl
            · rw [List.mem_singleton.mp hz']; exact Or.inr (Or.inr ⟨dv, le_rfl, hdv⟩)
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact hb
            · rw [List.mem_singleton.mp hz']; exact hvc
        · obtain ⟨p, hrec, hdip, hnd, hmem, hscc⟩ := ih u (dv - 1) huc hub hu_d (by omega)
          have hnotmem : v ∉ p := by
            intro hvp
            rcases hmem v hvp with rfl | honv | ⟨dz, hdzle, hdz⟩
            · exact hvb rfl
            · exact hon honv
            · rw [hdv] at hdz; simp only [Option.some.injEq] at hdz; omega
          refine ⟨p ++ [v], by simp [hub, hrec], hdip.append_singleton hadj,
            List.Nodup.append hnd (List.nodup_singleton v) (fun a ha ha' ↦
              hnotmem (List.mem_singleton.mp ha' ▸ ha)),
            fun z hz ↦ ?_, fun z hz ↦ ?_⟩
          · rcases List.mem_append.mp hz with hzp | hzv
            · rcases hmem z hzp with h | h | ⟨dz, hdzle, hdz⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨dz, by omega, hdz⟩)
            · rw [List.mem_singleton.mp hzv]; exact Or.inr (Or.inr ⟨dv, le_rfl, hdv⟩)
          · rcases List.mem_append.mp hz with hzp | hzv
            · exact hscc z hzp
            · rw [List.mem_singleton.mp hzv]; exact hvc
  obtain ⟨dy, _, hdy⟩ := (bfs_scc_reaches G hy).1
  obtain ⟨p, hrec_big, hdip, hnd, _, hscc⟩ := hgen (db + dy + 1) y dy hy hyb hdy le_rfl
  have hplen : p.length ≤ n := by
    have := List.Nodup.length_le_card hnd
    simpa using this
  exact ⟨p, recoverPathAux_fuel_shrink (sccPredFrom G c b) b (db + dy + 1) n y p hrec_big
    (by omega), hdip, hnd, hscc⟩

/-- Extract the immediate predecessor step from a successful `sccPredFrom_recoverPath_spec`. -/
private theorem sccPredFrom_step {n : ℕ} (G : Digraph (Fin n)) [DecidableRel G.Adj]
    {c : Fin (sccList G).length} {b v : Fin n} (hb : sccIndex G b = c) (hv : sccIndex G v = c)
    (hvb : v ≠ b) :
    ∃ w : Fin n, sccPredFrom G c b v = some w ∧ G.Adj w v ∧ sccIndex G w = c := by
  obtain ⟨p, hrec, hdip, _, hscc⟩ := sccPredFrom_recoverPath_spec G hb hv hvb
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact Fin.elim0 v)
  have hrec' : recoverPathAux (sccPredFrom G c b) b (n' + 1) v = some p := by rwa [← hn']
  rw [recoverPathAux_succ] at hrec'
  cases hp : sccPredFrom G c b v with
  | none => simp [hp] at hrec'
  | some w =>
    simp only [hp] at hrec'
    by_cases hwb : w = b
    · simp only [hwb, ite_true, Option.some.injEq] at hrec'
      subst hrec'
      exact ⟨w, rfl, by simpa [hwb] using hdip.2.2.2, hwb ▸ hb⟩
    · simp only [hwb, ite_false, Option.map_eq_some_iff] at hrec'
      obtain ⟨q, hq, rfl⟩ := hrec'
      have hqlast := recoverPathAux_getLast? (sccPredFrom G c b) b n' w q hq
      have hadj := (List.isChain_append.mp hdip.2.2.2).2.2 w (by simp [hqlast]) v (by simp)
      have hwc := hscc w (List.mem_append_left [v] (List.mem_of_getLast? hqlast))
      exact ⟨w, rfl, hadj, hwc⟩

/-! ### Full general-graph multi-source reachability (`main.tex:636-640`) -/

/-- Full general-graph multi-source reachability and predecessor matrix (`main.tex:636-640`):
1. Compute Kosaraju SCC condensation `G'` via `Cslib.Algorithms.Lean.DFS.sccs`.
2. Pad `G'` to `2 ^ Nat.clog 2 m` vertices and invoke `direachability witMul`.
3. Lift `(R', P')` back to `G` via cross-SCC edges and intra-SCC BFS predecessor maps
   `sccPredFrom` (including same-SCC reachability when `sccHasInternalEdge` holds). -/
@[expose] noncomputable def generalMultiSourceReachability (witMul : WitnessMulFn) {n a : ℕ}
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (S : Fin a → Fin n) :
    Matrix (Fin a) (Fin n) Bool × Matrix (Fin a) (Fin n) (Option (Fin n)) :=
  by
    classical
    let m := (sccList G).length
    by_cases hm : m = 0
    · exact (Matrix.of fun _ _ ↦ false, Matrix.of fun _ _ ↦ none)
    · let k := Nat.clog 2 m
      have hm_le : m ≤ 2 ^ k := Nat.le_pow_clog (by decide) m
      let G' := padDigraph (2 ^ k) hm_le (condensationDigraph G)
      let S' : Fin a → Fin (2 ^ k) := fun i ↦ Fin.castLE hm_le (sccIndex G (S i))
      let res' := direachability witMul G' S' k 0 (by simp)
      let R' := res'.1
      let P' := res'.2
      let R : Matrix (Fin a) (Fin n) Bool := Matrix.of fun i v ↦
        if sccIndex G (S i) = sccIndex G v then
          decide (sccHasInternalEdge G (sccIndex G (S i)))
        else
          R' i (Fin.castLE hm_le (sccIndex G v))
      let P : Matrix (Fin a) (Fin n) (Option (Fin n)) := Matrix.of fun i v ↦
        if sccIndex G (S i) = sccIndex G v then
          if sccHasInternalEdge G (sccIndex G (S i)) then
            if v = S i then
              (List.finRange n).find? fun u ↦
                decide (sccIndex G u = sccIndex G (S i) ∧ G.Adj u (S i))
            else
              sccPredFrom G (sccIndex G (S i)) (S i) v
          else none
        else
          if R' i (Fin.castLE hm_le (sccIndex G v)) = true then
            match P' i (Fin.castLE hm_le (sccIndex G v)) with
            | none => none
            | some kpad =>
              if hk : kpad.val < m then
                let c_prev : Fin m := ⟨kpad.val, hk⟩
                let c_v : Fin m := sccIndex G v
                match (List.finRange n).find? fun x ↦
                    decide (sccIndex G x = c_prev ∧
                      ∃ y : Fin n, sccIndex G y = c_v ∧ G.Adj x y) with
                | none => none
                | some x =>
                  match (List.finRange n).find? fun y ↦
                      decide (sccIndex G y = c_v ∧ G.Adj x y) with
                  | none => none
                  | some y =>
                    if v = y then some x else sccPredFrom G c_v y v
              else none
          else none
      exact (R, P)

/-- **Correctness of the general-graph multi-source reachability reduction (`main.tex:636-640`)**:
for any finite digraph `G` on `Fin n`, any source list `S : Fin a → Fin n`, and any valid witness
multiplication routine `witMul`, `generalMultiSourceReachability witMul G S` outputs:
1. the exact non-reflexive reachability matrix `R` (`R i v = true ↔ Reachable G (S i) v`), and
2. an acyclic path-recovering predecessor matrix `P` for `R` (`IsAcyclicPredecessorMatrix`). -/
theorem generalMultiSourceReachability_correct {witMul : WitnessMulFn}
    (hWit : IsValidWitnessMul witMul) {n a : ℕ}
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (S : Fin a → Fin n) :
    let res := generalMultiSourceReachability witMul G S
    (∀ i v, res.1 i v = true ↔ Reachable G (S i) v) ∧
    IsAcyclicPredecessorMatrix G S res.1 res.2 := by
  classical
  intro res
  set m := (sccList G).length
  by_cases hm : m = 0
  · have hn0 : ∀ v : Fin n, False := fun v ↦ by have := (sccIndex G v).isLt; omega
    exact ⟨fun _ v ↦ (hn0 v).elim, ⟨fun _ v ↦ (hn0 v).elim, fun _ v ↦ (hn0 v).elim⟩⟩
  · set k := Nat.clog 2 m
    have hm_le : m ≤ 2 ^ k := Nat.le_pow_clog (by decide) m
    set G' := padDigraph (2 ^ k) hm_le (condensationDigraph G)
    have hG' : IsTopoOrdered G' :=
      isTopoOrdered_padDigraph hm_le (isTopoOrdered_condensationDigraph G)
    set S' : Fin a → Fin (2 ^ k) := fun i ↦ Fin.castLE hm_le (sccIndex G (S i))
    obtain ⟨hR', hP'_acyc⟩ := lem_reachability_correctness hWit hG' S'
    set res' := direachability witMul G' S' k 0 (by simp)
    set R' := res'.1
    set P' := res'.2
    have hR_cond : ∀ (i : Fin a) (c : Fin m),
        R' i (Fin.castLE hm_le c) = true ↔
          Reachable (condensationDigraph G) (sccIndex G (S i)) c := fun i c ↦ by
      rw [hR' i (Fin.castLE hm_le c), reachable_padDigraph_iff hm_le]
    have hres1 : ∀ i v, res.1 i v =
        (if sccIndex G (S i) = sccIndex G v then
          decide (sccHasInternalEdge G (sccIndex G (S i)))
        else R' i (Fin.castLE hm_le (sccIndex G v))) := fun i v ↦ by
      simp [res, generalMultiSourceReachability, hm, m, k, G', S', R', res']
    have hR_spec : ∀ i v, res.1 i v = true ↔ Reachable G (S i) v := by
      intro i v
      rw [reachable_iff_condensation, hres1 i v]
      split_ifs with hsame
      · simp [hsame]
      · simp [hsame, hR_cond]
    have hex_in_scc : ∀ {c : Fin m} {s : Fin n}, sccIndex G s = c → sccHasInternalEdge G c →
        ∃ u : Fin n, sccIndex G u = c ∧ G.Adj u s := by
      intro c s hs hInt
      have hrs : Reachable G s s :=
        (reachable_iff_condensation G s s).mpr (Or.inr ⟨rfl, hs ▸ hInt⟩)
      cases hrs with
      | single hadj => exact ⟨s, hs, hadj⟩
      | @tail u _ h₁ hadj =>
        have hcond := isSCCCondensation_sccList G
        have h1 : sccIndex G s ≤ sccIndex G u :=
          hcond.indexComponents_le_of_reach
            ((reflTransGen_adjListOfDigraph_iff G s u).mpr (Relation.TransGen.to_reflTransGen h₁))
        have h2 : sccIndex G u ≤ sccIndex G s :=
          hcond.indexComponents_le_of_edge ((edge_adjListOfDigraph_iff G u s).mpr hadj)
        exact ⟨u, (le_antisymm h2 h1).trans hs, hadj⟩
    have hP_eq : ∀ i v, res.2 i v =
        (if sccIndex G (S i) = sccIndex G v then
          if sccHasInternalEdge G (sccIndex G (S i)) then
            if v = S i then
              (List.finRange n).find? fun u ↦
                decide (sccIndex G u = sccIndex G (S i) ∧ G.Adj u (S i))
            else
              sccPredFrom G (sccIndex G (S i)) (S i) v
          else none
        else
          if R' i (Fin.castLE hm_le (sccIndex G v)) = true then
            match P' i (Fin.castLE hm_le (sccIndex G v)) with
            | none => none
            | some kpad =>
              if hk : kpad.val < m then
                let c_prev : Fin m := ⟨kpad.val, hk⟩
                let c_v : Fin m := sccIndex G v
                match (List.finRange n).find? fun x ↦
                    decide (sccIndex G x = c_prev ∧
                      ∃ y : Fin n, sccIndex G y = c_v ∧ G.Adj x y) with
                | none => none
                | some x =>
                  match (List.finRange n).find? fun y ↦
                      decide (sccIndex G y = c_v ∧ G.Adj x y) with
                  | none => none
                  | some y =>
                    if v = y then some x else sccPredFrom G c_v y v
              else none
          else none) := fun i v ↦ by
      simp [res, generalMultiSourceReachability, hm, m, k, G', S', R', P', res']
    have hP_same_true : ∀ (i : Fin a) (v : Fin n),
        sccIndex G (S i) = sccIndex G v → sccHasInternalEdge G (sccIndex G (S i)) →
        res.2 i v =
          if v = S i then
            (List.finRange n).find? fun u ↦
              decide (sccIndex G u = sccIndex G (S i) ∧ G.Adj u (S i))
          else sccPredFrom G (sccIndex G (S i)) (S i) v := by
      intro i v hsame hInt
      have h := hP_eq i v
      split at h
      · exact h
      · contradiction
    have hP_same_false : ∀ (i : Fin a) (v : Fin n),
        sccIndex G (S i) = sccIndex G v → ¬ sccHasInternalEdge G (sccIndex G (S i)) →
        res.2 i v = none := by
      intro i v hsame hnotInt
      have h := hP_eq i v
      split at h
      · exact h
      · contradiction
    have hP_diff_false : ∀ (i : Fin a) (v : Fin n),
        sccIndex G (S i) ≠ sccIndex G v → R' i (Fin.castLE hm_le (sccIndex G v)) = false →
        res.2 i v = none := by
      intro i v hne hRfalse
      have h := hP_eq i v
      split at h
      · contradiction
      · split at h
        · rename_i hR
          rw [hRfalse] at hR
          exact absurd hR Bool.false_ne_true
        · exact h
    have hP_diff_true : ∀ (i : Fin a) (v : Fin n),
        sccIndex G (S i) ≠ sccIndex G v → R' i (Fin.castLE hm_le (sccIndex G v)) = true →
        res.2 i v =
          match P' i (Fin.castLE hm_le (sccIndex G v)) with
          | none => none
          | some kpad =>
            if hk : kpad.val < m then
              let c_prev : Fin m := ⟨kpad.val, hk⟩
              let c_v := sccIndex G v
              match (List.finRange n).find? fun x ↦
                  decide (sccIndex G x = c_prev ∧
                    ∃ y : Fin n, sccIndex G y = c_v ∧ G.Adj x y) with
              | none => none
              | some x =>
                match (List.finRange n).find? fun y ↦
                    decide (sccIndex G y = c_v ∧ G.Adj x y) with
                | none => none
                | some y =>
                  if v = y then some x else sccPredFrom G c_v y v
            else none := by
      intro i v hne hRtrue
      have h := hP_eq i v
      split at h
      · contradiction
      · exact h
    have hcross : ∀ (i : Fin a) (c_v : Fin m),
        sccIndex G (S i) ≠ c_v → R' i (Fin.castLE hm_le c_v) = true →
        ∃ (c_prev : Fin m) (x y : Fin n),
          P' i (Fin.castLE hm_le c_v) = some (Fin.castLE hm_le c_prev) ∧
          c_prev < c_v ∧
          (c_prev = sccIndex G (S i) ∨ R' i (Fin.castLE hm_le c_prev) = true) ∧
          sccIndex G x = c_prev ∧ sccIndex G y = c_v ∧ G.Adj x y ∧
          (∀ v : Fin n, sccIndex G v = c_v →
            res.2 i v = if v = y then some x else sccPredFrom G c_v y v) := by
      intro i c_v hne hRc
      obtain ⟨kpad, hPk, hadj', hkor⟩ := (hP'_acyc.1 i (Fin.castLE hm_le c_v)).2 hRc
      obtain ⟨hk, _, hcond_adj⟩ := hadj'
      set c_prev : Fin m := ⟨kpad.val, hk⟩
      have hkpad_eq : kpad = Fin.castLE hm_le c_prev := Fin.ext rfl
      obtain ⟨hclt, x₀, y₀, hx₀, hy₀, hxy₀⟩ := hcond_adj
      have hx_some : ((List.finRange n).find? fun x ↦
          decide (sccIndex G x = c_prev ∧ ∃ y : Fin n, sccIndex G y = c_v ∧ G.Adj x y)).isSome =
          true := by
        rw [List.find?_isSome]
        exact ⟨x₀, List.mem_finRange x₀, decide_eq_true ⟨hx₀, y₀, hy₀, hxy₀⟩⟩
      obtain ⟨x, hx_find⟩ := Option.isSome_iff_exists.mp hx_some
      have hx_spec : sccIndex G x = c_prev ∧ ∃ y : Fin n, sccIndex G y = c_v ∧ G.Adj x y := by
        simpa using List.find?_some hx_find
      obtain ⟨hx_c, y₁, hy₁_c, hxy₁⟩ := hx_spec
      have hy_some : ((List.finRange n).find? fun y ↦
          decide (sccIndex G y = c_v ∧ G.Adj x y)).isSome = true := by
        rw [List.find?_isSome]
        exact ⟨y₁, List.mem_finRange y₁, decide_eq_true ⟨hy₁_c, hxy₁⟩⟩
      obtain ⟨y, hy_find⟩ := Option.isSome_iff_exists.mp hy_some
      have hy_spec : sccIndex G y = c_v ∧ G.Adj x y := by simpa using List.find?_some hy_find
      obtain ⟨hy_c, hxy⟩ := hy_spec
      refine ⟨c_prev, x, y, hkpad_eq ▸ hPk, hclt, ?_, hx_c, hy_c, hxy, fun v hv ↦ ?_⟩
      · rcases hkor with h | h
        · left
          have hval : kpad.val = (S' i).val := congrArg Fin.val h
          exact Fin.ext hval
        · right; rwa [← hkpad_eq]
      · have hne' : sccIndex G (S i) ≠ sccIndex G v := hv.symm ▸ hne
        have h := hP_diff_true i v hne' (hv.symm ▸ hRc)
        rw [hv, hPk] at h
        simp only [hk, dite_true] at h
        change res.2 i v = (match (List.finRange n).find? (fun x ↦
            decide (sccIndex G x = c_prev ∧ ∃ y, sccIndex G y = c_v ∧ G.Adj x y)) with
          | none => none
          | some x =>
            match (List.finRange n).find? (fun y ↦ decide (sccIndex G y = c_v ∧ G.Adj x y)) with
            | none => none
            | some y => if v = y then some x else sccPredFrom G c_v y v) at h
        simp only [hx_find, hy_find] at h
        exact h
    have hPredec : IsPredecessorMatrix G S res.1 res.2 := by
      intro i v
      constructor
      · intro hfalse
        rw [hres1 i v] at hfalse
        split_ifs at hfalse with hsame
        · exact hP_same_false i v hsame (by simpa using hfalse)
        · exact hP_diff_false i v hsame hfalse
      · intro htrue
        by_cases hsame : sccIndex G (S i) = sccIndex G v
        · have hInt : sccHasInternalEdge G (sccIndex G (S i)) := by
            have := (hR_spec i v).mp htrue
            rcases (reachable_iff_condensation G (S i) v).mp this with ⟨hne, _⟩ | ⟨_, h⟩
            · exact absurd hsame hne
            · exact h
          rw [hP_same_true i v hsame hInt]
          by_cases hvs : v = S i
          · subst hvs
            simp only [ite_true]
            obtain ⟨u₀, hu₀c, hu₀adj⟩ := hex_in_scc rfl hInt
            have hsome : ((List.finRange n).find? fun u ↦
                decide (sccIndex G u = sccIndex G (S i) ∧ G.Adj u (S i))).isSome = true := by
              rw [List.find?_isSome]
              exact ⟨u₀, List.mem_finRange u₀, decide_eq_true ⟨hu₀c, hu₀adj⟩⟩
            obtain ⟨u, hufind⟩ := Option.isSome_iff_exists.mp hsome
            have hu_spec : sccIndex G u = sccIndex G (S i) ∧ G.Adj u (S i) := by
              simpa using List.find?_some hufind
            obtain ⟨huc, huadj⟩ := hu_spec
            refine ⟨u, hufind, huadj, Or.inr ((hR_spec i u).mpr ?_)⟩
            exact (reachable_iff_condensation G (S i) u).mpr (Or.inr ⟨huc.symm, hInt⟩)
          · simp only [hvs, ite_false]
            obtain ⟨w, hpw, hadjw, hwc⟩ := sccPredFrom_step G rfl hsame.symm hvs
            refine ⟨w, hpw, hadjw, Or.inr ((hR_spec i w).mpr ?_)⟩
            exact (reachable_iff_condensation G (S i) w).mpr (Or.inr ⟨hwc.symm, hInt⟩)
        · have hRc : R' i (Fin.castLE hm_le (sccIndex G v)) = true := by
            have h1 := (hR_spec i v).mp htrue
            rcases (reachable_iff_condensation G (S i) v).mp h1 with ⟨_, hrc⟩ | ⟨heq, _⟩
            · exact (hR_cond i (sccIndex G v)).mpr hrc
            · exact absurd heq hsame
          obtain ⟨c_prev, x, y, _, _, hkor, hx_c, hy_c, hxy, hPv_eq⟩ :=
            hcross i (sccIndex G v) hsame hRc
          rw [hPv_eq v rfl]
          by_cases hvy : v = y
          · subst hvy
            simp only [ite_true]
            refine ⟨x, rfl, hxy, ?_⟩
            by_cases hxs : x = S i
            · exact Or.inl hxs
            · right
              rw [hR_spec i x, reachable_iff_condensation]
              rcases hkor with heq | hRprev
              · right
                refine ⟨(hx_c.trans heq).symm, ?_⟩
                have hr := reflTransGen_within_scc G (c := c_prev) heq.symm hx_c
                cases hr with
                | refl => exact absurd rfl hxs
                | tail _ hstep =>
                  exact ⟨_, _, (of_decide_eq_true hstep.1).trans heq,
                    (of_decide_eq_true hstep.2.1).trans heq, hstep.2.2⟩
              · left
                have hne_prev : sccIndex G (S i) ≠ c_prev := by
                  intro heq
                  have hr := (hR_cond i c_prev).mp hRprev
                  rw [heq] at hr
                  exact (isTopoOrdered_condensationDigraph G).not_reachable_self c_prev hr
                exact ⟨hx_c.symm ▸ hne_prev, hx_c.symm ▸ (hR_cond i c_prev).mp hRprev⟩
          · simp only [hvy, ite_false]
            obtain ⟨w, hpw, hadjw, hwc⟩ := sccPredFrom_step G hy_c rfl hvy
            refine ⟨w, hpw, hadjw, Or.inr ((hR_spec i w).mpr ?_)⟩
            rw [reachable_iff_condensation]
            left
            exact ⟨hwc.symm ▸ hsame, hwc.symm ▸ (hR_cond i (sccIndex G v)).mp hRc⟩
    have hAcyclic : ∀ i v, res.1 i v = true →
        ∃ path, recoverPath S res.2 i v = some path ∧ IsDipath G (S i) v path := by
      intro i
      have hlift_scc : ∀ (c : Fin m) (y : Fin n),
          sccIndex G (S i) ≠ c →
          (∀ z : Fin n, sccIndex G z = c → z ≠ y → res.2 i z = sccPredFrom G c y z) →
          ∀ (p_y : List (Fin n)) (f_y : ℕ),
            recoverPathAux (res.2 i) (S i) f_y y = some p_y →
            ∀ (f_scc : ℕ) (v : Fin n) (p_scc : List (Fin n)),
              sccIndex G v = c → v ≠ y →
              recoverPathAux (sccPredFrom G c y) y f_scc v = some p_scc →
              (∀ z ∈ p_scc, sccIndex G z = c) →
              recoverPathAux (res.2 i) (S i) (f_y + f_scc) v = some (p_y ++ p_scc.tail) := by
        intro c y hne hagree p_y f_y hrec_y f_scc
        induction f_scc with
        | zero => intro _ _ _ _ h _; simp [recoverPathAux_zero] at h
        | succ f_scc ih =>
          intro v p_scc hvc hvy hrec_scc hscc
          rw [recoverPathAux_succ] at hrec_scc
          cases hp : sccPredFrom G c y v with
          | none => simp [hp] at hrec_scc
          | some w =>
            simp only [hp] at hrec_scc
            have hres_v : res.2 i v = some w := (hagree v hvc hvy).trans hp
            have hadd : f_y + (f_scc + 1) = (f_y + f_scc) + 1 := by omega
            rw [hadd]
            simp only [recoverPathAux_succ, hres_v]
            by_cases hwy : w = y
            · subst hwy
              simp only [ite_true, Option.some.injEq] at hrec_scc
              subst hrec_scc
              have hws : w ≠ S i := fun h ↦ hne (h ▸ (hscc w (by simp)))
              simp only [hws, ite_false]
              rw [recoverPathAux_mono_fuel (res.2 i) (S i) f_y (f_y + f_scc) w p_y
                (Nat.le_add_right _ _) hrec_y]
              simp
            · simp only [hwy, ite_false, Option.map_eq_some_iff] at hrec_scc
              obtain ⟨q, hq, rfl⟩ := hrec_scc
              have hqlen := recoverPathAux_length_ge_two (sccPredFrom G c y) y f_scc w q hq
              have hqne : q ≠ [] := by intro h; simp [h] at hqlen
              have hqlast := recoverPathAux_getLast? (sccPredFrom G c y) y f_scc w q hq
              have hwc : sccIndex G w = c :=
                hscc w (List.mem_append_left [v] (List.mem_of_getLast? hqlast))
              have hws : w ≠ S i := fun h ↦ hne (h ▸ hwc)
              simp only [hws, ite_false]
              rw [ih w q hwc hwy hq (fun z hz ↦ hscc z (List.mem_append_left [v] hz))]
              simp [List.tail_append_of_ne_nil hqne]
      have hmain : ∀ (idx : ℕ) (v : Fin n), (sccIndex G v).val = idx → res.1 i v = true →
          ∃ (f : ℕ) (p : List (Fin n)),
            recoverPathAux (res.2 i) (S i) f v = some p ∧
            IsDipath G (S i) v p ∧
            p.tail.Nodup ∧ (∀ z ∈ p, (sccIndex G z).val ≤ idx) := by
        intro idx
        induction idx using Nat.strong_induction_on with
        | ind idx ih =>
          intro v hvidx hRv
          by_cases hsame : sccIndex G (S i) = sccIndex G v
          · have hInt : sccHasInternalEdge G (sccIndex G (S i)) := by
              have h1 := (hR_spec i v).mp hRv
              rcases (reachable_iff_condensation G (S i) v).mp h1 with ⟨hne, _⟩ | ⟨_, h⟩
              · exact absurd hsame hne
              · exact h
            have hsame_lift : ∀ (f : ℕ) (z : Fin n) (p : List (Fin n)),
                sccIndex G z = sccIndex G (S i) → z ≠ S i →
                recoverPathAux (sccPredFrom G (sccIndex G (S i)) (S i)) (S i) f z = some p →
                (∀ w ∈ p, sccIndex G w = sccIndex G (S i)) →
                recoverPathAux (res.2 i) (S i) f z = some p := by
              intro f
              induction f with
              | zero => intro _ _ _ _ h _; simp [recoverPathAux_zero] at h
              | succ f ihf =>
                intro z p hzc hzs hrec hscc
                simp only [recoverPathAux_succ] at hrec ⊢
                cases hp : sccPredFrom G (sccIndex G (S i)) (S i) z with
                | none => simp [hp] at hrec
                | some w =>
                  simp only [hp] at hrec
                  have hrz : res.2 i z = some w := by
                    rw [hP_same_true i z hzc.symm hInt]
                    simp only [hzs, ite_false, hp]
                  rw [hrz]
                  by_cases hws : w = S i
                  · simpa [hws] using hrec
                  · simp only [hws, ite_false, Option.map_eq_some_iff] at hrec ⊢
                    obtain ⟨q, hq, rfl⟩ := hrec
                    have hqlast := recoverPathAux_getLast?
                      (sccPredFrom G (sccIndex G (S i)) (S i)) (S i) f w q hq
                    have hwc : sccIndex G w = sccIndex G (S i) :=
                      hscc w (List.mem_append_left [z] (List.mem_of_getLast? hqlast))
                    exact ⟨q, ihf w q hwc hws hq
                      (fun x hx ↦ hscc x (List.mem_append_left [z] hx)), rfl⟩
            by_cases hvs : v = S i
            · subst hvs
              obtain ⟨u₀, hu₀c, hu₀adj⟩ := hex_in_scc rfl hInt
              have hsome : ((List.finRange n).find? fun u ↦
                  decide (sccIndex G u = sccIndex G (S i) ∧ G.Adj u (S i))).isSome = true := by
                rw [List.find?_isSome]
                exact ⟨u₀, List.mem_finRange u₀, decide_eq_true ⟨hu₀c, hu₀adj⟩⟩
              obtain ⟨u, hufind⟩ := Option.isSome_iff_exists.mp hsome
              have hu_spec : sccIndex G u = sccIndex G (S i) ∧ G.Adj u (S i) := by
                simpa using List.find?_some hufind
              obtain ⟨huc, huadj⟩ := hu_spec
              have hres_s : res.2 i (S i) = some u := by
                rw [hP_same_true i (S i) rfl hInt]
                simp only [ite_true, hufind]
              by_cases hus : u = S i
              · subst hus
                refine ⟨1, [S i, S i], by simp [recoverPathAux_succ, hres_s],
                  ⟨rfl, rfl, le_rfl, by simp [huadj]⟩, by simp, fun z hz ↦ ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl <;> omega
              · obtain ⟨q, hqrec, hqdip, hqnd, hqscc⟩ :=
                  sccPredFrom_recoverPath_spec G rfl huc hus
                have hqrec' := hsame_lift n u q huc hus hqrec hqscc
                have hqne : q ≠ [] := hqdip.ne_nil
                have hqtail_notmem : S i ∉ q.tail := by
                  cases q with
                  | nil => exact absurd rfl hqne
                  | cons hd tl =>
                    have hhd : hd = S i := by simpa using hqdip.1
                    rw [hhd] at hqnd
                    exact (List.nodup_cons.mp hqnd).1
                refine ⟨n + 1, q ++ [S i], by simp [recoverPathAux_succ, hres_s, hus, hqrec'],
                  hqdip.append_singleton huadj, ?_, fun z hz ↦ ?_⟩
                · rw [List.tail_append_of_ne_nil hqne]
                  exact List.Nodup.append hqnd.tail (List.nodup_singleton (S i))
                    fun a ha ha' ↦ hqtail_notmem (List.mem_singleton.mp ha' ▸ ha)
                · rcases List.mem_append.mp hz with hzq | hzs
                  · rw [hqscc z hzq]; omega
                  · rw [List.mem_singleton.mp hzs]; omega
            · obtain ⟨p, hrec, hdip, hnd, hscc⟩ :=
                sccPredFrom_recoverPath_spec G rfl hsame.symm hvs
              exact ⟨n, p, hsame_lift n v p hsame.symm hvs hrec hscc, hdip, hnd.tail,
                fun z hz ↦ by rw [hscc z hz, hsame]; omega⟩
          · have hRc : R' i (Fin.castLE hm_le (sccIndex G v)) = true := by
              have h1 := (hR_spec i v).mp hRv
              rcases (reachable_iff_condensation G (S i) v).mp h1 with ⟨_, hrc⟩ | ⟨heq, _⟩
              · exact (hR_cond i (sccIndex G v)).mpr hrc
              · exact absurd heq hsame
            obtain ⟨c_prev, x, y, _, hclt, _, hx_c, hy_c, hxy, hPv_eq⟩ :=
              hcross i (sccIndex G v) hsame hRc
            have hres_y : res.2 i y = some x := by rw [hPv_eq y hy_c]; simp
            have hpy : ∃ (f_y : ℕ) (p_y : List (Fin n)),
                recoverPathAux (res.2 i) (S i) f_y y = some p_y ∧
                IsDipath G (S i) y p_y ∧ p_y.tail.Nodup ∧
                (∀ z ∈ p_y, z = y ∨ (sccIndex G z).val < idx) := by
              by_cases hxs : x = S i
              · subst hxs
                have hs_lt : (sccIndex G (S i)).val < idx := by
                  rw [← hvidx]; exact hx_c.symm ▸ hclt
                refine ⟨1, [S i, y], by simp [recoverPathAux_succ, hres_y],
                  ⟨rfl, rfl, le_rfl, by simp [hxy]⟩, by simp, fun z hz ↦ ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact Or.inr hs_lt
                · exact Or.inl rfl
              · have hRx : res.1 i x = true := by
                  obtain ⟨w, hPw, _, hwor⟩ := (hPredec i y).2 (by
                    rw [hR_spec i y, reachable_iff_condensation]
                    left
                    exact ⟨hy_c.symm ▸ hsame, hy_c.symm ▸ (hR_cond i (sccIndex G v)).mp hRc⟩)
                  rw [hres_y, Option.some.injEq] at hPw
                  subst hPw
                  exact hwor.resolve_left hxs
                have hx_lt : (sccIndex G x).val < idx := by
                  rw [← hvidx, hx_c]; exact hclt
                obtain ⟨fx, px, hrecx, hdipx, hndx, hle_x⟩ :=
                  ih (sccIndex G x).val hx_lt x rfl hRx
                have hpx_ne : px ≠ [] := hdipx.ne_nil
                have hy_notmem : y ∉ px := by
                  intro hyp
                  have := hle_x y hyp
                  rw [hy_c, hvidx] at this
                  omega
                refine ⟨fx + 1, px ++ [y], by simp [recoverPathAux_succ, hres_y, hxs, hrecx],
                  hdipx.append_singleton hxy, ?_, fun z hz ↦ ?_⟩
                · rw [List.tail_append_of_ne_nil hpx_ne]
                  exact List.Nodup.append hndx (List.nodup_singleton y) fun a ha ha' ↦
                    hy_notmem (List.mem_singleton.mp ha' ▸ List.mem_of_mem_tail ha)
                · rcases List.mem_append.mp hz with hzp | hzy
                  · exact Or.inr (lt_of_le_of_lt (hle_x z hzp) hx_lt)
                  · exact Or.inl (List.mem_singleton.mp hzy)
            obtain ⟨f_y, p_y, hrec_y, hdipy, hndy, hle_y⟩ := hpy
            by_cases hvy : v = y
            · subst hvy
              exact ⟨f_y, p_y, hrec_y, hdipy, hndy, fun z hz ↦
                (hle_y z hz).elim (fun h ↦ by rw [h, hy_c, hvidx]) (fun h ↦ le_of_lt h)⟩
            · obtain ⟨p_scc, hrec_scc, hdips, hnds, hsccs⟩ :=
                sccPredFrom_recoverPath_spec G hy_c rfl hvy
              have hrec_full := hlift_scc (sccIndex G v) y hsame
                (fun z hzc hzy ↦ by rw [hPv_eq z hzc]; simp [hzy]) p_y f_y hrec_y n v p_scc
                rfl hvy hrec_scc hsccs
              cases p_scc with
              | nil => exact absurd rfl hdips.ne_nil
              | cons hd tl =>
                have hhd : hd = y := by simpa using hdips.1
                subst hd
                have htl_ne : tl ≠ [] := hdips.tail_ne_nil
                have hpy_ne : p_y ≠ [] := hdipy.ne_nil
                have htl_last : tl.getLast? = some v := by
                  cases htl : tl with
                  | nil => exact absurd htl htl_ne
                  | cons t₁ ts => simpa [htl] using hdips.2.1
                have hdip_comb : IsDipath G (S i) v (p_y ++ tl) := by
                  refine ⟨by rw [List.head?_append_of_ne_nil _ hpy_ne]; exact hdipy.1,
                    by rw [List.getLast?_append_of_ne_nil _ htl_ne]; exact htl_last,
                    by simp; have := hdipy.2.2.1; omega, ?_⟩
                  rw [List.isChain_append]
                  refine ⟨hdipy.2.2.2, (List.isChain_cons.mp hdips.2.2.2).2, ?_⟩
                  intro a ha b' hb'
                  rw [hdipy.2.1, Option.mem_def, Option.some.injEq] at ha
                  subst ha
                  exact (List.isChain_cons.mp hdips.2.2.2).1 b' hb'
                have hdisj : ∀ z ∈ p_y.tail, z ∉ tl := by
                  intro z hz hztl
                  have hzy : z ≠ y := fun h ↦ (List.nodup_cons.mp hnds).1 (h ▸ hztl)
                  have hz_lt : (sccIndex G z).val < idx :=
                    (hle_y z (List.mem_of_mem_tail hz)).resolve_left hzy
                  have hz_eq : sccIndex G z = sccIndex G v := hsccs z (List.mem_cons_of_mem _ hztl)
                  rw [hz_eq, hvidx] at hz_lt
                  omega
                refine ⟨f_y + n, p_y ++ tl, by simpa using hrec_full, hdip_comb, ?_, fun z hz ↦ ?_⟩
                · rw [List.tail_append_of_ne_nil hpy_ne]
                  exact List.Nodup.append hndy (List.nodup_cons.mp hnds).2
                    fun a ha ha' ↦ hdisj a ha ha'
                · rcases List.mem_append.mp hz with hzp | hztl
                  · exact (hle_y z hzp).elim (fun h ↦ by rw [h, hy_c, hvidx]) le_of_lt
                  · rw [hsccs z (List.mem_cons_of_mem _ hztl), hvidx]
      intro v hRv
      obtain ⟨f, p, hrec, hdip, hnd_tail, _⟩ := hmain (sccIndex G v).val v rfl hRv
      have hplen : p.length ≤ n + 1 := by
        cases p with
        | nil => exact absurd rfl hdip.ne_nil
        | cons _ tl =>
          have := List.Nodup.length_le_card hnd_tail
          simp at this ⊢
          omega
      exact ⟨p, recoverPathAux_fuel_shrink (res.2 i) (S i) f n v p hrec hplen, hdip⟩
    exact ⟨hR_spec, hPredec, hAcyclic⟩

end Papers.arxiv_2606_25612

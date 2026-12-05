module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.ExampleInstance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Label-Setting Dynamic Programming, Feasibility Pruning, and Dominance

Formalizes the monodirectional label-setting pricing algorithm for LCPCCP from Section 2.1 of
Ghannam, Gleixner, Mexi, and Lam,
`arXiv:2607.15837v1`, including path labels, feasibility pruning, Lemma 1, and unreachable-node
enrichment, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Concrete Examples 2–4 are formalized in
`Papers.arxiv_2607_15837.PricingExamples`.

## Main declarations

- `Papers.arxiv_2607_15837.walkTime`, `PathLabel`, `initialLabel`, `singletonLabel`,
  `extendLabel`, `extendWalk`, `ValidLabel`, `ValidLabel.toPreCycle`,
  `ValidLabel.toElementaryCycle`, `exists_validLabel_of_elementaryCycle`.
- `Papers.arxiv_2607_15837.feasibility_pruning`, `Dominates`, `minCrit_ge_of_subset`,
  `dominate_sound`, `unreachableNeighbors`, `direct_step_unreachable_infeasible`,
  `PathLowerBound`, `EnrichedDominates`, `enriched_dominate_sound`,
  `nonMetric_enrichment_blocks_optimal`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`, lines 258–374):
- Lines 280–301: `PathLabel`, `initialLabel`, `singletonLabel`, `extendLabel`, `ValidLabel`,
  `ValidLabel.toElementaryCycle`, `exists_validLabel_of_elementaryCycle`.
- Lines 329–333: `feasibility_pruning`.
- Lemma 1 (`\label{lemma:dominate}`, lines 341–356): `Dominates`, `minCrit_ge_of_subset`,
  `dominate_sound`.
- Lines 370–373: `unreachableNeighbors`, `direct_step_unreachable_infeasible`,
  `enriched_dominate_sound`, `nonMetric_enrichment_blocks_optimal`.
-/

public section

namespace Papers.arxiv_2607_15837

open scoped List

/-! ### 1. Walk Travel Times, `PathLabel`, and Closed Cycle Equivalence -/

section WalkHelpers
variable {V : Type*}

private lemma getLastD_eq_getLast {α : Type*} :
    ∀ (l : List α) (d : α) (hne : l ≠ []), l.getLastD d = l.getLast hne
  | [], _, hne => absurd rfl hne
  | [_], _, _ => rfl
  | _ :: b :: r, d, _ => by
    have hne' := List.cons_ne_nil b r
    simp [List.getLastD, List.getLast_cons hne']

private lemma finset_inf'_congr {α : Type*} {s₁ s₂ : Finset α} (h : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (f : α → ℝ) : s₁.inf' h₁ f = s₂.inf' h₂ f := by
  subst h; rfl

private lemma finset_inf'_mono' {α : Type*} {s₁ s₂ : Finset α} (h : s₁ ⊆ s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (f : α → ℝ) : s₂.inf' h₂ f ≤ s₁.inf' h₁ f := by
  rw [Finset.le_inf'_iff]; exact fun x hx ↦ Finset.inf'_le f (h hx)

/-- Accumulated travel time along a vertex sequence `[i_0, i_1, ..., i_K]`. -/
def walkTime (t : V → V → ℝ) : List V → ℝ
  | [] | [_] => 0
  | u :: v :: rest => t u v + walkTime t (v :: rest)

@[grind =] lemma walkTime_nil (t : V → V → ℝ) : walkTime t [] = 0 := by rfl
@[grind =] lemma walkTime_singleton (t : V → V → ℝ) (u : V) : walkTime t [u] = 0 := by rfl
@[grind =] lemma walkTime_cons_cons (t : V → V → ℝ) (u v : V) (rest : List V) :
    walkTime t (u :: v :: rest) = t u v + walkTime t (v :: rest) := by rfl

lemma walkTime_append_cons (t : V → V → ℝ) :
    ∀ (p₁ : List V) (v : V) (p₂ : List V),
      walkTime t (p₁ ++ v :: p₂) = walkTime t (p₁ ++ [v]) + walkTime t (v :: p₂)
  | [], _, _ => by rw [List.nil_append, List.nil_append, walkTime_singleton, zero_add]
  | [a], v, p₂ => by simp [walkTime_cons_cons, walkTime_singleton]
  | a :: b :: r, v, p₂ => by
    have ih := walkTime_append_cons t (b :: r) v p₂
    simp only [List.cons_append] at ih ⊢
    rw [walkTime_cons_cons, walkTime_cons_cons, ih, add_assoc]

lemma walkTime_reverse (t : V → V → ℝ) (ht : ∀ u v, t u v = t v u) (p : List V) :
    walkTime t p.reverse = walkTime t p := by
  induction p with
  | nil => rfl
  | cons u r ih => cases r with
    | nil => simp [walkTime_singleton]
    | cons v rest =>
      have hr : (u :: v :: rest).reverse = (v :: rest).reverse ++ [u] := by simp
      have hvr : (v :: rest).reverse = rest.reverse ++ [v] := by simp
      rw [hr, hvr, List.append_assoc, List.singleton_append, walkTime_append_cons, ← hvr, ih,
        walkTime_cons_cons, walkTime_cons_cons, walkTime_singleton, ht v u]; ring

lemma walkTime_nonneg {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, G.Adj u v → 0 ≤ t u v) {p : List V} (hp : p.IsChain G.Adj) :
    0 ≤ walkTime t p := by
  induction p with
  | nil => rw [walkTime_nil]
  | cons u r ih => cases r with
    | nil => rw [walkTime_singleton]
    | cons v rest =>
      rw [List.isChain_cons_cons] at hp; rw [walkTime_cons_cons]
      exact add_nonneg (ht u v hp.1) (ih hp.2)

lemma walkTime_pos_of_two_le {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, G.Adj u v → 0 < t u v) {p : List V} (hp : p.IsChain G.Adj)
    (h2 : 2 ≤ p.length) : 0 < walkTime t p := by
  match p with
  | [] | [_] => simp at h2
  | u :: v :: rest =>
    rw [List.isChain_cons_cons] at hp; rw [walkTime_cons_cons]
    linarith [ht u v hp.1, walkTime_nonneg (fun a b h ↦ (ht a b h).le) hp.2]

private lemma walkTime_append_singleton_eq_sum (t : V → V → ℝ) (x : V) :
    ∀ (l : List V), walkTime t (l ++ [x]) =
      ∑ k : Fin l.length, t l[k.1] (if _ : k.1 + 1 < l.length then l[k.1 + 1] else x)
  | [] => by simp [walkTime_singleton]
  | [a] => by simp [walkTime_cons_cons, walkTime_singleton]
  | a :: b :: r => by
    have ih := walkTime_append_singleton_eq_sum t x (b :: r)
    rw [List.cons_append, List.cons_append, walkTime_cons_cons, ← List.cons_append, ih]
    change t a b + _ = ∑ k : Fin ((b :: r).length + 1), _
    rw [Fin.sum_univ_succ]; simp

/-- Under symmetric travel times, the travel time of `ElementaryCycle.mk c` (length `≥ 2`) equals
the walk time along `c.verts ++ [c.verts[0]]`. -/
lemma symmTravelTime_mk_eq_walkTime {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, t u v = t v u) (c : PreCycle G) (h2 : 2 ≤ c.verts.length) :
    (ElementaryCycle.mk c).travelTime t = walkTime t (c.verts ++ [c.verts[0]'(by omega)]) := by
  rw [ElementaryCycle.travelTime_mk_of_symm ht c, ite_eq_right_iff.mpr (by omega),
    walkTime_append_singleton_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 + 1 < c.verts.length
  · simp [hk, Nat.mod_eq_of_lt hk]
  · have heq : k.1 + 1 = c.verts.length := by omega
    simp [heq]

/-- Construct a `PreCycle G` from a nonempty nodup vertex list whose closed walk is a `G.Adj`
chain. -/
def preCycleOfChain {G : SimpleGraph V} {verts : List V} (hne : verts ≠ [])
    (hnd : verts.Nodup) (hchain : 2 ≤ verts.length →
      (verts ++ [verts[0]'(List.length_pos_iff.mpr hne)]).IsChain G.Adj) : PreCycle G where
  verts := verts; verts_ne_nil := hne; nodup := hnd
  adj_cyclic h2 := fun ⟨k, hk⟩ ↦ by
    have hc := (List.isChain_iff_getElem).mp (hchain h2) k (by simp; omega)
    rw [List.getElem_append_left hk] at hc
    by_cases hk1 : k + 1 < verts.length
    · rw [List.getElem_append_left hk1] at hc; simpa only [Nat.mod_eq_of_lt hk1] using hc
    · have heq : k + 1 = verts.length := by omega
      rw [List.getElem_append_right (by omega)] at hc
      simpa [heq, show (k + 1) % verts.length = 0 by rw [heq, Nat.mod_self]] using hc

@[simp, grind =] lemma preCycleOfChain_verts {G : SimpleGraph V} {verts : List V}
    (hne : verts ≠ []) (hnd : verts.Nodup) (hchain : 2 ≤ verts.length →
      (verts ++ [verts[0]'(List.length_pos_iff.mpr hne)]).IsChain G.Adj) :
    (preCycleOfChain hne hnd hchain).verts = verts := by rfl

/-- Travel time of `ElementaryCycle.mk (preCycleOfChain ...)` under symmetric `t`. -/
lemma symmTravelTime_mk_preCycleOfChain {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, t u v = t v u) {verts : List V} (hne : verts ≠ []) (hnd : verts.Nodup)
    (hchain : 2 ≤ verts.length →
      (verts ++ [verts[0]'(List.length_pos_iff.mpr hne)]).IsChain G.Adj)
    (h2 : 2 ≤ verts.length) :
    (ElementaryCycle.mk (preCycleOfChain hne hnd hchain)).travelTime t =
      walkTime t (verts ++ [verts[0]'(by omega)]) :=
  symmTravelTime_mk_eq_walkTime ht (preCycleOfChain hne hnd hchain) h2

/-- Prefix monotonicity of `walkTime` along a `G.Adj` chain with nonnegative edge times. -/
lemma walkTime_take_le {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, G.Adj u v → 0 ≤ t u v) (s : V) (w suf : List V)
    (hchain : (s :: (w ++ suf)).IsChain G.Adj) :
    walkTime t (s :: w) ≤ walkTime t (s :: (w ++ suf)) := by
  induction w generalizing s with
  | nil => rw [walkTime_singleton]; exact walkTime_nonneg ht hchain
  | cons a r ih =>
    have h1 : s :: (a :: r ++ suf) = s :: a :: (r ++ suf) := rfl
    rw [h1] at hchain ⊢; rw [walkTime_cons_cons, walkTime_cons_cons]
    rw [List.isChain_cons_cons] at hchain; linarith [ih a hchain.2]

end WalkHelpers

/-- Path label $\ell = (\mathscr{N}, v, \overline{c}, t, q)$ with recorded suffix `tail`
`[i_1, ..., i_K]` excluding the fixed start node `s`. -/
@[ext]
structure PathLabel (V : Type*) where
  /-- Sequence of visited suffix vertices `[i_1, ..., i_K]` excluding the start vertex `s`. -/
  tail : List V
  /-- Finite set `𝒩` of visited vertices excluding the start vertex `s`. -/
  nodes : Finset V
  /-- Terminal vertex `v` of the partial path. -/
  last : V
  /-- Accumulated reduced cost `c̄` of the partial path. -/
  redCost : ℝ
  /-- Accumulated travel time `t` along the partial path. -/
  time : ℝ
  /-- Minimum critical time `q` over the start vertex and all vertices in `nodes`. -/
  minCrit : ℝ

section LabelOps
variable {V : Type*} {t : V → V → ℝ} {q π : V → ℝ} {s : V} {ℓ : PathLabel V} {j : V}

/-- Initial label $\ell_s = (\emptyset, s, 1, 0, q_s)$ at start node `s`. -/
def initialLabel (q : V → ℝ) (s : V) : PathLabel V := ⟨[], ∅, s, 1, 0, q s⟩

lemma initialLabel_def (q : V → ℝ) (s : V) :
    initialLabel q s = ⟨[], ∅, s, 1, 0, q s⟩ := by rfl

@[simp, grind =] lemma initialLabel_tail : (initialLabel q s).tail = [] := by rfl
@[simp, grind =] lemma initialLabel_nodes : (initialLabel q s).nodes = ∅ := by rfl
@[simp, grind =] lemma initialLabel_last : (initialLabel q s).last = s := by rfl
@[simp, grind =] lemma initialLabel_redCost : (initialLabel q s).redCost = 1 := by rfl
@[simp, grind =] lemma initialLabel_time : (initialLabel q s).time = 0 := by rfl
@[simp, grind =] lemma initialLabel_minCrit : (initialLabel q s).minCrit = q s := by rfl

/-- Singleton loop label $(\{s\}, s, 1 - \pi_s, 0, q_s)$ representing `(s)`. -/
def singletonLabel (q π : V → ℝ) (s : V) : PathLabel V := ⟨[s], {s}, s, 1 - π s, 0, q s⟩

lemma singletonLabel_def (q π : V → ℝ) (s : V) :
    singletonLabel q π s = ⟨[s], {s}, s, 1 - π s, 0, q s⟩ := by rfl

@[simp, grind =] lemma singletonLabel_tail : (singletonLabel q π s).tail = [s] := by rfl
@[simp, grind =] lemma singletonLabel_nodes : (singletonLabel q π s).nodes = {s} := by rfl
@[simp, grind =] lemma singletonLabel_last : (singletonLabel q π s).last = s := by rfl
@[simp, grind =] lemma singletonLabel_redCost : (singletonLabel q π s).redCost = 1 - π s := by rfl
@[simp, grind =] lemma singletonLabel_time : (singletonLabel q π s).time = 0 := by rfl
@[simp, grind =] lemma singletonLabel_minCrit : (singletonLabel q π s).minCrit = q s := by rfl

section DecLabels
variable [DecidableEq V]

/-- One-step extension $\ell^+$ of `ℓ` to vertex `j` (`main.tex:294–295`). -/
def extendLabel (t : V → V → ℝ) (q π : V → ℝ) (ℓ : PathLabel V) (j : V) : PathLabel V :=
  ⟨ℓ.tail ++ [j], insert j ℓ.nodes, j, ℓ.redCost - π j, ℓ.time + t ℓ.last j, min ℓ.minCrit (q j)⟩

lemma extendLabel_def (t : V → V → ℝ) (q π : V → ℝ) (ℓ : PathLabel V) (j : V) :
    extendLabel t q π ℓ j = ⟨ℓ.tail ++ [j], insert j ℓ.nodes, j, ℓ.redCost - π j,
      ℓ.time + t ℓ.last j, min ℓ.minCrit (q j)⟩ := by rfl

@[simp, grind =] lemma extendLabel_tail : (extendLabel t q π ℓ j).tail = ℓ.tail ++ [j] := by rfl
@[simp, grind =] lemma extendLabel_nodes :
    (extendLabel t q π ℓ j).nodes = insert j ℓ.nodes := by rfl
@[simp, grind =] lemma extendLabel_last : (extendLabel t q π ℓ j).last = j := by rfl
@[simp, grind =] lemma extendLabel_redCost :
    (extendLabel t q π ℓ j).redCost = ℓ.redCost - π j := by rfl
@[simp, grind =] lemma extendLabel_time :
    (extendLabel t q π ℓ j).time = ℓ.time + t ℓ.last j := by rfl
@[simp, grind =] lemma extendLabel_minCrit :
    (extendLabel t q π ℓ j).minCrit = min ℓ.minCrit (q j) := by rfl

/-- Iterated label extension along a sequence of vertices `w`. -/
def extendWalk (t : V → V → ℝ) (q π : V → ℝ) (ℓ : PathLabel V) (w : List V) : PathLabel V :=
  w.foldl (extendLabel t q π) ℓ

lemma extendWalk_def (t : V → V → ℝ) (q π : V → ℝ) (ℓ : PathLabel V) (w : List V) :
    extendWalk t q π ℓ w = w.foldl (extendLabel t q π) ℓ := by rfl

@[simp, grind =] lemma extendWalk_nil : extendWalk t q π ℓ [] = ℓ := by rfl
@[simp, grind =] lemma extendWalk_cons (x : V) (w : List V) :
    extendWalk t q π ℓ (x :: w) = extendWalk t q π (extendLabel t q π ℓ x) w := by rfl

lemma extendWalk_append (w₁ w₂ : List V) :
    extendWalk t q π ℓ (w₁ ++ w₂) = extendWalk t q π (extendWalk t q π ℓ w₁) w₂ := by
  rw [extendWalk_def, extendWalk_def, extendWalk_def, List.foldl_append]

@[simp, grind =] lemma extendWalk_tail (w : List V) :
    (extendWalk t q π ℓ w).tail = ℓ.tail ++ w := by
  induction w generalizing ℓ with | nil => simp | cons x xs ih => simp [ih]

@[simp, grind =] lemma extendWalk_nodes (w : List V) :
    (extendWalk t q π ℓ w).nodes = ℓ.nodes ∪ w.toFinset := by
  induction w generalizing ℓ with
  | nil => simp
  | cons x xs ih =>
    rw [extendWalk_cons, ih, extendLabel_nodes, List.toFinset_cons]
    ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto

@[simp, grind =] lemma extendWalk_last (w : List V) :
    (extendWalk t q π ℓ w).last = w.getLastD ℓ.last := by
  induction w generalizing ℓ with
  | nil => simp
  | cons x xs ih =>
    rw [extendWalk_cons, ih, extendLabel_last]
    cases xs with | nil => rfl | cons y ys => simp [List.getLastD]

@[simp, grind =] lemma extendWalk_redCost (w : List V) :
    (extendWalk t q π ℓ w).redCost = ℓ.redCost - (w.map π).sum := by
  induction w generalizing ℓ with | nil => simp | cons x xs ih => simp [ih]; ring

@[simp, grind =] lemma extendWalk_time (w : List V) :
    (extendWalk t q π ℓ w).time = ℓ.time + walkTime t (ℓ.last :: w) := by
  induction w generalizing ℓ with
  | nil => simp [walkTime_singleton]
  | cons x xs ih =>
    rw [extendWalk_cons, ih, extendLabel_time, extendLabel_last, walkTime_cons_cons, add_assoc]

lemma extendWalk_minCrit {w : List V} (hne : w ≠ []) :
    (extendWalk t q π ℓ w).minCrit =
      min ℓ.minCrit
        (w.toFinset.inf' ⟨w.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩ q) := by
  induction w generalizing ℓ with
  | nil => exact absurd rfl hne
  | cons x xs ih => cases xs with
    | nil => simp
    | cons y ys =>
      rw [extendWalk_cons, ih (List.cons_ne_nil y ys), extendLabel_minCrit, min_assoc]
      congr 1; simp [List.toFinset_cons, Finset.inf'_insert]

/-- Structural invariant characterizing well-formed standard path labels starting at `s`. -/
structure ValidLabel (G : SimpleGraph V) (t : V → V → ℝ) (q π : V → ℝ) (s : V)
    (ℓ : PathLabel V) : Prop where
  tail_nodup : ℓ.tail.Nodup
  start_notMem_dropLast : s ∉ ℓ.tail.dropLast
  walk_or_singleton : ℓ.tail = [s] ∨ (s :: ℓ.tail).IsChain G.Adj
  nodes_eq : ℓ.nodes = ℓ.tail.toFinset
  last_eq : ℓ.last = ℓ.tail.getLastD s
  redCost_eq : ℓ.redCost = 1 - ∑ i ∈ ℓ.tail.toFinset, π i
  time_eq : ℓ.time = if ℓ.tail = [s] then 0 else walkTime t (s :: ℓ.tail)
  minCrit_eq :
    ℓ.minCrit = (insert s ℓ.tail.toFinset).inf' (Finset.insert_nonempty _ _) q

lemma validLabel_initialLabel (G : SimpleGraph V) :
    ValidLabel G t q π s (initialLabel q s) :=
  ⟨List.nodup_nil, by simp, Or.inr (List.isChain_singleton s), by simp, by simp, by simp,
    by simp [walkTime_singleton], by simp⟩

lemma validLabel_singletonLabel (G : SimpleGraph V) :
    ValidLabel G t q π s (singletonLabel q π s) :=
  ⟨List.nodup_singleton s, by simp, Or.inl rfl, by simp, by simp, by simp, by simp, by simp⟩

lemma ValidLabel.start_notMem_tail_of_last_ne {G : SimpleGraph V}
    (hv : ValidLabel G t q π s ℓ) (hne : ℓ.last ≠ s) : s ∉ ℓ.tail := by
  intro hs; cases htail : ℓ.tail with
  | nil => simp [htail] at hs
  | cons a r =>
    have hnt : ℓ.tail ≠ [] := by simp [htail]
    have hlast : ℓ.tail.getLast hnt = ℓ.last := by rw [hv.last_eq, getLastD_eq_getLast _ s hnt]
    rw [← List.dropLast_append_getLast hnt, List.mem_append, List.mem_singleton, hlast] at hs
    exact hs.elim hv.start_notMem_dropLast hne.symm

lemma ValidLabel.isChain_of_last_ne {G : SimpleGraph V}
    (hv : ValidLabel G t q π s ℓ) (hne : ℓ.last ≠ s) : (s :: ℓ.tail).IsChain G.Adj :=
  hv.walk_or_singleton.elim (fun h1 ↦ absurd (by rw [hv.last_eq, h1]; rfl) hne) id

lemma validLabel_extendLabel {G : SimpleGraph V} (hv : ValidLabel G t q π s ℓ)
    (hopen : s ∉ ℓ.nodes) (hadj : G.Adj ℓ.last j) (hj : j ∉ ℓ.nodes) :
    ValidLabel G t q π s (extendLabel t q π ℓ j) := by
  have hne_single : ℓ.tail ≠ [s] := fun h1 ↦ hopen (hv.nodes_eq ▸ by simp [h1])
  have hne_ext : ℓ.tail ++ [j] ≠ [s] := fun h1 ↦ by
    cases ht : ℓ.tail with
    | nil =>
      have : j = s := by simpa [ht] using h1
      have : ℓ.last = s := by rw [hv.last_eq, ht]; rfl
      exact G.ne_of_adj hadj (by simp_all)
    | cons a r => simp [ht] at h1
  have hlast_eq : (s :: ℓ.tail).getLast (List.cons_ne_nil _ _) = ℓ.last := by
    rw [hv.last_eq]; cases h : ℓ.tail with
    | nil => rfl
    | cons a r => rw [List.getLast_cons (List.cons_ne_nil a r),
        getLastD_eq_getLast (a :: r) s (List.cons_ne_nil a r)]
  refine
    { tail_nodup := by
        rw [extendLabel_tail, List.nodup_append]
        refine ⟨hv.tail_nodup, List.nodup_singleton j, fun x hx1 y hy1 ↦ ?_⟩
        simp only [List.mem_singleton] at hy1; subst hy1
        exact fun hxy ↦ hj (hv.nodes_eq ▸ List.mem_toFinset.mpr (hxy ▸ hx1))
      start_notMem_dropLast := by
        rw [extendLabel_tail, List.dropLast_concat]
        exact fun hs ↦ hopen (hv.nodes_eq ▸ List.mem_toFinset.mpr hs)
      walk_or_singleton := by
        right; rw [extendLabel_tail, ← List.cons_append]
        refine (hv.walk_or_singleton.elim (fun h1 ↦ absurd h1 hne_single) id).append
          (List.isChain_singleton j) fun x hx y hy ↦ ?_
        simp only [List.head?_singleton, Option.mem_some_iff] at hy; subst hy
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
        exact (hx ▸ hlast_eq) ▸ hadj
      nodes_eq := by rw [extendLabel_nodes, extendLabel_tail, hv.nodes_eq]; simp
      last_eq := by simp
      redCost_eq := by
        rw [extendLabel_redCost, extendLabel_tail, hv.redCost_eq]
        have hj' : j ∉ ℓ.tail.toFinset := by rwa [← hv.nodes_eq]
        simp [Finset.sum_insert hj']; ring
      time_eq := by
        rw [extendLabel_time, extendLabel_tail, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ext),
          hv.time_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_single), ← List.cons_append]
        have h1 : s :: ℓ.tail = (s :: ℓ.tail).dropLast ++ [ℓ.last] := by
          conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil s ℓ.tail), hlast_eq]
        have h2 : (s :: ℓ.tail) ++ [j] = (s :: ℓ.tail).dropLast ++ [ℓ.last, j] := by
          conv_lhs => rw [h1]; simp
        rw [h2, walkTime_append_cons, ← h1]; simp [walkTime_cons_cons, walkTime_singleton]
      minCrit_eq := by
        rw [extendLabel_minCrit, extendLabel_tail, hv.minCrit_eq]
        have heq : insert s (ℓ.tail ++ [j]).toFinset = insert j (insert s ℓ.tail.toFinset) := by
          ext x; simp [Finset.mem_insert, List.mem_toFinset]; tauto
        have hc := finset_inf'_congr heq (Finset.insert_nonempty _ _)
          (Finset.insert_nonempty _ _) q
        rw [hc, Finset.inf'_insert (Finset.insert_nonempty _ _), min_comm] }

lemma validLabel_extendWalk {G : SimpleGraph V} (hv : ValidLabel G t q π s ℓ) {w : List V}
    (hopen : s ∉ ℓ.nodes) (hnd : w.Nodup) (hdisj : Disjoint w.toFinset ℓ.nodes)
    (hs_drop : s ∉ w.dropLast) (hchain : (ℓ.last :: w).IsChain G.Adj) :
    ValidLabel G t q π s (extendWalk t q π ℓ w) := by
  induction w generalizing ℓ with
  | nil => simpa using hv
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; rw [List.isChain_cons_cons] at hchain
    have hv' := validLabel_extendLabel hv hopen hchain.1 (Finset.disjoint_left.mp hdisj (by simp))
    cases xs with
    | nil => simpa using hv'
    | cons y ys =>
      have hx_ne_s : x ≠ s := fun hxs' ↦ hs_drop (by simp [hxs'])
      have hopen' : s ∉ (extendLabel t q π ℓ x).nodes := by
        rw [extendLabel_nodes, Finset.mem_insert]; exact not_or.mpr ⟨hx_ne_s.symm, hopen⟩
      have hdisj' : Disjoint (y :: ys).toFinset (extendLabel t q π ℓ x).nodes := by
        rw [extendLabel_nodes, Finset.disjoint_insert_right]
        exact ⟨by simpa using hnd.1, Finset.disjoint_left.mpr fun z hz ↦
          Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr
            (List.mem_cons_of_mem x (List.mem_toFinset.mp hz)))⟩
      have hs_drop' : s ∉ (y :: ys).dropLast := fun hs' ↦ hs_drop (by
        simp only [List.dropLast_cons_cons, List.mem_cons] at hs' ⊢; exact Or.inr hs')
      simpa [extendWalk_cons] using ih hv' hopen' hnd.2 hdisj' hs_drop' hchain.2

private lemma ValidLabel.tail_split_last {G : SimpleGraph V} (hv : ValidLabel G t q π s ℓ)
    (hne : ℓ.tail ≠ []) (hlast : ℓ.last = s) : ℓ.tail = ℓ.tail.dropLast ++ [s] := by
  have hl : ℓ.tail.getLast hne = s := by rwa [hv.last_eq, getLastD_eq_getLast _ s hne] at hlast
  conv_lhs => rw [← List.dropLast_append_getLast hne, hl]

/-- Convert a closed valid label (`ℓ.tail ≠ []` and `ℓ.last = s`) to a rooted `PreCycle G`. -/
def ValidLabel.toPreCycle {G : SimpleGraph V} (hv : ValidLabel G t q π s ℓ)
    (hne : ℓ.tail ≠ []) (hlast : ℓ.last = s) : PreCycle G :=
  if h1 : ℓ.tail = [s] then PreCycle.singleton G s
  else preCycleOfChain (List.cons_ne_nil s ℓ.tail.dropLast)
    (List.nodup_cons.mpr ⟨hv.start_notMem_dropLast,
      hv.tail_nodup.sublist (List.dropLast_prefix _).sublist⟩)
    fun _ ↦ by
      have htail_eq := hv.tail_split_last hne hlast
      simpa [List.cons_append, ← htail_eq] using
        hv.walk_or_singleton.elim (fun h ↦ absurd h h1) id

/-- Convert a closed valid label into its undirected `ElementaryCycle G`. -/
def ValidLabel.toElementaryCycle {G : SimpleGraph V} (hv : ValidLabel G t q π s ℓ)
    (hne : ℓ.tail ≠ []) (hlast : ℓ.last = s) : ElementaryCycle G :=
  ElementaryCycle.mk (hv.toPreCycle hne hlast)

lemma ValidLabel.nodes_toElementaryCycle {G : SimpleGraph V} (hv : ValidLabel G t q π s ℓ)
    (hne : ℓ.tail ≠ []) (hlast : ℓ.last = s) :
    (hv.toElementaryCycle hne hlast).nodes = ℓ.nodes := by
  rw [ValidLabel.toElementaryCycle, ElementaryCycle.nodes_mk, ValidLabel.toPreCycle, hv.nodes_eq]
  split_ifs with h1
  · simp [h1]
  · have htail_eq := hv.tail_split_last hne hlast
    rw [preCycleOfChain_verts]; conv_rhs => rw [htail_eq]
    ext x; simp [Finset.mem_insert, List.mem_toFinset]

lemma ValidLabel.travelTime_toElementaryCycle {G : SimpleGraph V} (ht : ∀ u v, t u v = t v u)
    (hv : ValidLabel G t q π s ℓ) (hne : ℓ.tail ≠ []) (hlast : ℓ.last = s) :
    (hv.toElementaryCycle hne hlast).travelTime t = ℓ.time := by
  rw [ValidLabel.toElementaryCycle, ValidLabel.toPreCycle, hv.time_eq]
  split_ifs with h1
  · simp
  · have h2 : 2 ≤ ℓ.tail.length := by
      cases htl : ℓ.tail with
      | nil => exact absurd htl hne
      | cons a r => cases r with
        | nil => exfalso; apply h1; simp [htl, show a = s by simpa [hv.last_eq, htl] using hlast]
        | cons b r' => simp
    have htail_eq := hv.tail_split_last hne hlast
    rw [symmTravelTime_mk_eq_walkTime ht _ (by rw [preCycleOfChain_verts]; simp; omega)]
    change walkTime t ((s :: ℓ.tail.dropLast) ++ [(s :: ℓ.tail.dropLast)[0]'(by simp)]) =
      walkTime t (s :: ℓ.tail)
    rw [List.getElem_cons_zero, List.cons_append, ← htail_eq]

lemma ValidLabel.critTime_toElementaryCycle {G : SimpleGraph V} (hv : ValidLabel G t q π s ℓ)
    (hne : ℓ.tail ≠ []) (hlast : ℓ.last = s) :
    (hv.toElementaryCycle hne hlast).critTime q = ℓ.minCrit := by
  rw [ElementaryCycle.critTime_def, hv.minCrit_eq]
  have hs : s ∈ ℓ.tail.toFinset := by
    rw [List.mem_toFinset]
    have hl : ℓ.tail.getLast hne = s := by rwa [hv.last_eq, getLastD_eq_getLast _ s hne] at hlast
    exact hl ▸ List.getLast_mem hne
  exact finset_inf'_congr ((hv.nodes_toElementaryCycle hne hlast).trans
    (hv.nodes_eq.trans (Finset.insert_eq_of_mem hs).symm)) _ _ q

lemma ValidLabel.reducedCost_toElementaryCycle {G : SimpleGraph V} (hv : ValidLabel G t q π s ℓ)
    (hne : ℓ.tail ≠ []) (hlast : ℓ.last = s) :
    reducedCost π (hv.toElementaryCycle hne hlast) = ℓ.redCost := by
  rw [reducedCost_apply, hv.nodes_toElementaryCycle hne hlast, hv.nodes_eq, hv.redCost_eq]

lemma ValidLabel.isLengthFeasible_toElementaryCycle {G : SimpleGraph V}
    (ht : ∀ u v, t u v = t v u) (hv : ValidLabel G t q π s ℓ) (hne : ℓ.tail ≠ [])
    (hlast : ℓ.last = s) :
    (hv.toElementaryCycle hne hlast).IsLengthFeasible t q ↔ ℓ.time ≤ ℓ.minCrit := by
  rw [ElementaryCycle.isLengthFeasible_iff, hv.travelTime_toElementaryCycle ht hne hlast,
    hv.critTime_toElementaryCycle hne hlast]

/-- Root an undirected cycle `C` of cardinality `≥ 2` at any `s ∈ C.nodes`, producing a nonempty
vertex suffix `rest` realizing `C.nodes`, `C.travelTime t`, `C.critTime q`, and `reducedCost π C`.
-/
lemma exists_rooted_cycle_list {G : SimpleGraph V} (ht : ∀ u v, t u v = t v u)
    (q π : V → ℝ) (C : ElementaryCycle G) (h2 : 2 ≤ C.nodes.card) (hs : s ∈ C.nodes) :
    ∃ rest : List V, rest ≠ [] ∧ (s :: rest).Nodup ∧ ((s :: rest) ++ [s]).IsChain G.Adj ∧
      C.nodes = insert s rest.toFinset ∧ C.travelTime t = walkTime t ((s :: rest) ++ [s]) ∧
      C.critTime q = (insert s rest.toFinset).inf' (Finset.insert_nonempty _ _) q ∧
      reducedCost π C = 1 - (π s + ∑ i ∈ rest.toFinset, π i) := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  have hc_len : 2 ≤ c.verts.length := by rwa [← ElementaryCycle.card_nodes_mk]
  obtain ⟨idx, hidx, ha_eq⟩ := List.mem_iff_getElem.mp (ElementaryCycle.mem_nodes_mk.mp hs)
  let l : List V := c.verts.rotate idx
  have hl_rot : c.verts ~r l := ⟨idx, rfl⟩
  have hl_len : l.length = c.verts.length := List.length_rotate c.verts idx
  have hl_ne : l ≠ [] := by rw [← List.length_pos_iff]; omega
  have hl0 : l[0]'(by omega) = s := by simp [l, List.getElem_rotate, Nat.mod_eq_of_lt hidx, ha_eq]
  have hl_nodup : l.Nodup := (List.IsRotated.nodup_iff hl_rot).mp c.nodup
  have hl_eq : l = s :: l.tail := by
    cases h : l with | nil => exact absurd h hl_ne | cons a r => simp [h] at hl0; simp [hl0]
  have htail_ne : l.tail ≠ [] := fun ht0 ↦ by
    have h1 : l.length = 1 := by rw [hl_eq, ht0]; simp
    omega
  have hl_adj : ∀ (i : ℕ) (hi : i < l.length),
      G.Adj (l[i]'hi) (l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := fun i hi ↦ by
    have hpos : 0 < c.verts.length := by omega
    have h1 : l[i]'hi = c.verts[(i + idx) % c.verts.length]'(Nat.mod_lt _ hpos) := by
      simp [l, List.getElem_rotate]
    have h2' : l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) =
        c.verts[((i + idx) % c.verts.length + 1) % c.verts.length]'(Nat.mod_lt _ hpos) := by
      simp only [l, List.getElem_rotate, hl_len]
      congr 1; rw [Nat.mod_add_mod, show i + 1 + idx = i + idx + 1 by omega, ← Nat.mod_add_mod]
    rw [h1, h2']; exact c.adj_cyclic hc_len ⟨(i + idx) % c.verts.length, Nat.mod_lt _ hpos⟩
  have hchain : (l ++ [s]).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]; intro k hk
    have hk' : k < l.length := by simp at hk; omega
    have hl1 : (l ++ [s])[k]'hk.le = l[k]'hk' := List.getElem_append_left hk'
    have hl2 : (l ++ [s])[k + 1]'hk = l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
      by_cases hk1 : k + 1 < l.length
      · rw [List.getElem_append_left hk1]; congr 1; exact (Nat.mod_eq_of_lt hk1).symm
      · have heq : k + 1 = l.length := by omega
        rw [List.getElem_append_right (by omega)]; simp [heq, hl0]
    rw [hl1, hl2]; exact hl_adj k hk'
  let c' : PreCycle G := preCycleOfChain hl_ne hl_nodup fun _ ↦ hl0 ▸ hchain
  have heq_cyc : ElementaryCycle.mk c = ElementaryCycle.mk c' :=
    ElementaryCycle.mk_eq_mk_iff.mpr (PreCycle.dihedralEquiv_iff.mpr (Or.inl hl_rot))
  have hnodes : (ElementaryCycle.mk c).nodes = insert s l.tail.toFinset := by
    rw [heq_cyc, ElementaryCycle.nodes_mk]; dsimp [c']; rw [preCycleOfChain_verts]
    conv_lhs => rw [hl_eq, List.toFinset_cons]
  refine ⟨l.tail, htail_ne, hl_eq ▸ hl_nodup, hl_eq ▸ hchain, hnodes, ?_, ?_, ?_⟩
  · rw [heq_cyc, symmTravelTime_mk_eq_walkTime ht c' (by change 2 ≤ l.length; omega)]
    change walkTime t (l ++ [l[0]'(by omega)]) = walkTime t ((s :: l.tail) ++ [s])
    rw [hl0]; exact congrArg (fun x ↦ walkTime t (x ++ [s])) hl_eq
  · rw [ElementaryCycle.critTime_def]; exact finset_inf'_congr hnodes _ _ q
  · rw [reducedCost_apply, hnodes, Finset.sum_insert]
    simpa using (List.nodup_cons.mp (hl_eq ▸ hl_nodup)).1

/-- Converse cycle equivalence: every `C : ElementaryCycle G` with `s ∈ C.nodes` is realized by a
valid closed `PathLabel` starting at `s` (`singletonLabel` for `{s}`, or `extendWalk` for `2 ≤`). -/
theorem exists_validLabel_of_elementaryCycle {G : SimpleGraph V} (ht : ∀ u v, t u v = t v u)
    (q π : V → ℝ) (C : ElementaryCycle G) (hs : s ∈ C.nodes) :
    ∃ ℓ : PathLabel V, ValidLabel G t q π s ℓ ∧ ℓ.tail ≠ [] ∧ ℓ.last = s ∧
      ℓ.nodes = C.nodes ∧ ℓ.time = C.travelTime t ∧ ℓ.minCrit = C.critTime q ∧
      ℓ.redCost = reducedCost π C := by
  by_cases h2 : 2 ≤ C.nodes.card
  · obtain ⟨rest, hne, hnd, hch, hnodes, htime, hcrit, hrc⟩ :=
      exists_rooted_cycle_list ht q π C h2 hs
    let ℓ := extendWalk t q π (initialLabel q s) (rest ++ [s])
    have hv : ValidLabel G t q π s ℓ := validLabel_extendWalk (validLabel_initialLabel G) (by simp)
      (List.nodup_append.mpr ⟨(List.nodup_cons.mp hnd).2, List.nodup_singleton s,
        fun x hx y hy ↦ by simp only [List.mem_singleton] at hy; subst hy
                           exact fun hxs ↦ (List.nodup_cons.mp hnd).1 (hxs ▸ hx)⟩)
      (by simp) (by simp [(List.nodup_cons.mp hnd).1]) (by simpa using hch)
    have hset : (rest ++ [s]).toFinset = insert s rest.toFinset := by
      ext x; simp [Finset.mem_insert, List.mem_toFinset]
    refine ⟨ℓ, hv, by simp [ℓ], by simp [ℓ], ?_, ?_, ?_, ?_⟩
    · rw [hv.nodes_eq, show ℓ.tail = rest ++ [s] by simp [ℓ], hset, hnodes]
    · rw [hv.time_eq, ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [ℓ] using h) hne)]
      simp [ℓ, htime]
    · have h_idem := finset_inf'_congr (Finset.insert_idem s rest.toFinset)
        (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) q
      rw [hv.minCrit_eq, show ℓ.tail = rest ++ [s] by simp [ℓ], hset, h_idem, hcrit]
    · rw [hv.redCost_eq, show ℓ.tail = rest ++ [s] by simp [ℓ], hset,
        Finset.sum_insert (by simpa using (List.nodup_cons.mp hnd).1), hrc]
  · obtain ⟨c, rfl⟩ := C.exists_rep
    have hlen : c.verts.length = 1 := by
      have := c.length_pos; rw [ElementaryCycle.card_nodes_mk] at h2; omega
    obtain ⟨v, hv_eq⟩ := List.length_eq_one_iff.mp hlen
    rw [ElementaryCycle.mem_nodes_mk, hv_eq, List.mem_singleton] at hs; subst hs
    have hC : ElementaryCycle.mk c = ElementaryCycle.singleton G s := by
      rw [ElementaryCycle.singleton_def, ElementaryCycle.mk_eq_mk_iff, PreCycle.dihedralEquiv_iff]
      exact Or.inl (by rw [hv_eq, PreCycle.singleton_verts])
    refine ⟨singletonLabel q π s, validLabel_singletonLabel G, by simp, rfl,
      by simp [hC], by simp [hC], by simp [hC], by simp [hC, reducedCost_apply]⟩

end DecLabels
end LabelOps

/-! ### 2. Feasibility Pruning, Dominance (`lemma:dominate`), and Unreachable Enrichment -/

section PruningAndDominance
variable {V : Type*}

lemma extendWalk_time_ge [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, G.Adj u v → 0 ≤ t u v) (q π : V → ℝ) (ℓ : PathLabel V) {w : List V}
    (hchain : (ℓ.last :: w).IsChain G.Adj) : ℓ.time ≤ (extendWalk t q π ℓ w).time := by
  rw [extendWalk_time]; linarith [walkTime_nonneg ht hchain]

/-- Feasibility pruning (`main.tex:329–333`): if `ℓ.time > ℓ.minCrit`, no iterated extension of
`ℓ` is length-feasible under nonnegative travel times. -/
theorem feasibility_pruning [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, G.Adj u v → 0 ≤ t u v) (q π : V → ℝ) {ℓ : PathLabel V}
    (hinf : ℓ.minCrit < ℓ.time) {w : List V} (hchain : (ℓ.last :: w).IsChain G.Adj) :
    (extendWalk t q π ℓ w).minCrit < (extendWalk t q π ℓ w).time := by
  have htime := extendWalk_time_ge ht q π ℓ hchain
  have hcrit : (extendWalk t q π ℓ w).minCrit ≤ ℓ.minCrit := by
    cases w with
    | nil => simp
    | cons x xs => rw [extendWalk_minCrit (by simp)]; exact min_le_left _ _
  linarith

/-- Label dominance relation (`lemma:dominate`, `L342–349`): `ℓ_a` dominates `ℓ_b`. -/
def Dominates (ℓ_a ℓ_b : PathLabel V) : Prop :=
  ℓ_a.last = ℓ_b.last ∧ ℓ_a.redCost ≤ ℓ_b.redCost ∧
    ℓ_a.time ≤ ℓ_b.time ∧ ℓ_a.nodes ⊆ ℓ_b.nodes

@[simp, grind =] lemma dominates_iff {ℓ_a ℓ_b : PathLabel V} :
    Dominates ℓ_a ℓ_b ↔ ℓ_a.last = ℓ_b.last ∧ ℓ_a.redCost ≤ ℓ_b.redCost ∧
      ℓ_a.time ≤ ℓ_b.time ∧ ℓ_a.nodes ⊆ ℓ_b.nodes := by rfl

theorem Dominates.refl (ℓ : PathLabel V) : Dominates ℓ ℓ :=
  ⟨rfl, le_rfl, le_rfl, Finset.Subset.rfl⟩

theorem Dominates.trans {ℓ₁ ℓ₂ ℓ₃ : PathLabel V} (h₁₂ : Dominates ℓ₁ ℓ₂)
    (h₂₃ : Dominates ℓ₂ ℓ₃) : Dominates ℓ₁ ℓ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1,
    h₁₂.2.2.2.trans h₂₃.2.2.2⟩

theorem dominates_extendLabel [DecidableEq V] (t : V → V → ℝ) (q π : V → ℝ)
    {ℓ_a ℓ_b : PathLabel V} (j : V) (hdom : Dominates ℓ_a ℓ_b) :
    Dominates (extendLabel t q π ℓ_a j) (extendLabel t q π ℓ_b j) := by
  rcases hdom with ⟨hlast, hrc, htime, hsub⟩
  exact ⟨rfl, by simp [hrc], by simp [hlast, htime], by simp [Finset.insert_subset_insert, hsub]⟩

theorem dominates_extendWalk [DecidableEq V] (t : V → V → ℝ) (q π : V → ℝ)
    {ℓ_a ℓ_b : PathLabel V} (w : List V) (hdom : Dominates ℓ_a ℓ_b) :
    Dominates (extendWalk t q π ℓ_a w) (extendWalk t q π ℓ_b w) := by
  induction w generalizing ℓ_a ℓ_b with
  | nil => simpa using hdom
  | cons x xs ih => simpa [extendWalk_cons] using ih (dominates_extendLabel t q π x hdom)

/-- Critical-time monotonicity from `ℓ_a.nodes ⊆ ℓ_b.nodes` (`L354`) for valid labels. -/
theorem minCrit_ge_of_subset [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ}
    {s : V} {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a)
    (hvb : ValidLabel G t q π s ℓ_b) (hsub : ℓ_a.nodes ⊆ ℓ_b.nodes) :
    ℓ_b.minCrit ≤ ℓ_a.minCrit := by
  rw [hva.minCrit_eq, hvb.minCrit_eq]
  refine finset_inf'_mono' ?_ _ _ q
  rw [← hva.nodes_eq, ← hvb.nodes_eq]; exact Finset.insert_subset_insert s hsub

/-- **Lemma 1 (`lemma:dominate`, `main.tex:341–356`)**: if `Dominates ℓ_a ℓ_b`, every feasible
vertex-disjoint closing suffix `w` for `ℓ_b` validly closes `ℓ_a` into a length-feasible cycle
with reduced cost at most that of `ℓ_b` extended by `w`. -/
theorem dominate_sound [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, t u v = t v u) {q π : V → ℝ} {s : V} {ℓ_a ℓ_b : PathLabel V}
    (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hdom : Dominates ℓ_a ℓ_b) {w : List V} (hw_ne : w ≠ []) (hw_nd : w.Nodup)
    (hw_disj : Disjoint w.toFinset ℓ_b.nodes) (hw_last : w.getLastD ℓ_b.last = s)
    (hw_drop : s ∉ w.dropLast) (hw_chain : (ℓ_b.last :: w).IsChain G.Adj)
    (hfeas_b : (extendWalk t q π ℓ_b w).time ≤ (extendWalk t q π ℓ_b w).minCrit) :
    ∃ (C_a : FeasibleCycle G t q), reducedCost π C_a.1 ≤ (extendWalk t q π ℓ_b w).redCost := by
  have hs_w : s ∈ w := by
    have hl : w.getLast hw_ne = s := by rwa [← getLastD_eq_getLast w ℓ_b.last hw_ne]
    exact hl ▸ List.getLast_mem hw_ne
  have hs_a : s ∉ ℓ_a.nodes := fun hs ↦
    Finset.disjoint_left.mp hw_disj (List.mem_toFinset.mpr hs_w) (hdom.2.2.2 hs)
  have hva' := validLabel_extendWalk hva hs_a hw_nd
    (Finset.disjoint_of_subset_right hdom.2.2.2 hw_disj) hw_drop (hdom.1 ▸ hw_chain)
  have hdom' := dominates_extendWalk t q π w hdom
  have hcrit : (extendWalk t q π ℓ_b w).minCrit ≤ (extendWalk t q π ℓ_a w).minCrit := by
    rw [extendWalk_minCrit hw_ne, extendWalk_minCrit hw_ne]
    exact min_le_min (minCrit_ge_of_subset hva hvb hdom.2.2.2) le_rfl
  have hne_a : (extendWalk t q π ℓ_a w).tail ≠ [] := by simp [hw_ne]
  have hlast_a : (extendWalk t q π ℓ_a w).last = s := by simpa [hdom.1] using hw_last
  refine ⟨⟨hva'.toElementaryCycle hne_a hlast_a,
    (hva'.isLengthFeasible_toElementaryCycle ht hne_a hlast_a).mpr
      (hdom'.2.2.1.trans (hfeas_b.trans hcrit))⟩, ?_⟩
  rw [hva'.reducedCost_toElementaryCycle hne_a hlast_a]; exact hdom'.2.1

/-- Unreachable nodes (`main.tex:371`): `ℓ.time + t ℓ.last u > ℓ.minCrit`. -/
noncomputable def unreachableNeighbors [Fintype V] (t : V → V → ℝ) (ℓ : PathLabel V) :
    Finset V :=
  by classical exact Finset.univ.filter fun u ↦ ℓ.minCrit < ℓ.time + t ℓ.last u

lemma mem_unreachableNeighbors_iff [Fintype V] {t : V → V → ℝ} {ℓ : PathLabel V} {u : V} :
    u ∈ unreachableNeighbors t ℓ ↔ ℓ.minCrit < ℓ.time + t ℓ.last u := by
  classical simp [unreachableNeighbors]

/-- Unconditional direct-step unreachability (`L370–373`). -/
theorem direct_step_unreachable_infeasible [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} (ht : ∀ u v, G.Adj u v → 0 ≤ t u v) (q π : V → ℝ) {ℓ : PathLabel V}
    {u : V} (hu : u ∈ unreachableNeighbors t ℓ) {w : List V} (hchain : (u :: w).IsChain G.Adj) :
    let ℓ' := extendLabel t q π ℓ u
    (extendWalk t q π ℓ' w).minCrit < (extendWalk t q π ℓ' w).time := by
  have hstep : (extendLabel t q π ℓ u).minCrit < (extendLabel t q π ℓ u).time := by
    simp only [extendLabel_minCrit, extendLabel_time]
    exact lt_of_le_of_lt (min_le_left _ _) (mem_unreachableNeighbors_iff.mp hu)
  exact feasibility_pruning ht q π hstep (by simpa using hchain)

/-- Shortest-path / metric lower bound on travel times along walks in `G`. -/
def PathLowerBound (G : SimpleGraph V) (t : V → V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄ ⦃p : List V⦄, (u :: p ++ [v]).IsChain G.Adj → t u v ≤ walkTime t (u :: p ++ [v])

/-- Generalized dominance for enriched visited sets, adding `ℓ_b.minCrit ≤ ℓ_a.minCrit`. -/
def EnrichedDominates (ℓ_a ℓ_b : PathLabel V) : Prop :=
  Dominates ℓ_a ℓ_b ∧ ℓ_b.minCrit ≤ ℓ_a.minCrit

@[simp, grind =] lemma enrichedDominates_iff {ℓ_a ℓ_b : PathLabel V} :
    EnrichedDominates ℓ_a ℓ_b ↔ Dominates ℓ_a ℓ_b ∧ ℓ_b.minCrit ≤ ℓ_a.minCrit := by rfl

/-- Under `PathLowerBound G t`, no `u ∈ unreachableNeighbors t ℓ` appears in any feasible walk
extending `ℓ`. -/
theorem unreachable_notMem_feasible_suffix [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} (hplb : PathLowerBound G t) (ht : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (q π : V → ℝ) {ℓ : PathLabel V} {u : V} (hu : u ∈ unreachableNeighbors t ℓ)
    {w : List V} (hchain : (ℓ.last :: w).IsChain G.Adj) (huw : u ∈ w) :
    (extendWalk t q π ℓ w).minCrit < (extendWalk t q π ℓ w).time := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem huw
  have hsp : ((ℓ.last :: p₁) ++ [u]).IsChain G.Adj ∧ (u :: p₂).IsChain G.Adj := by
    rw [← List.cons_append] at hchain
    exact List.isChain_split.mp (by simpa [List.append_assoc] using hchain)
  have hwalk : walkTime t (ℓ.last :: (p₁ ++ u :: p₂)) =
      walkTime t ((ℓ.last :: p₁) ++ [u]) + walkTime t (u :: p₂) := by
    rw [← List.cons_append]; exact walkTime_append_cons t (ℓ.last :: p₁) u p₂
  have hlb := hplb (by simpa [List.cons_append] using hsp.1)
  have hnonneg2 := walkTime_nonneg ht hsp.2
  have hgt := mem_unreachableNeighbors_iff.mp hu
  have hne : p₁ ++ u :: p₂ ≠ [] := by simp
  rw [extendWalk_minCrit hne, extendWalk_time, hwalk]
  linarith [min_le_left ℓ.minCrit
    ((p₁ ++ u :: p₂).toFinset.inf' ⟨(p₁ ++ u :: p₂).head hne,
      List.mem_toFinset.mpr (List.head_mem hne)⟩ q)]

/-- Enriched dominance soundness (`L370–373`). -/
theorem enriched_dominate_sound [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, t u v = t v u) {q π : V → ℝ} {s : V} {ℓ_a ℓ_b : PathLabel V}
    (ha_nd : ℓ_a.tail.Nodup) (ha_drop : s ∉ ℓ_a.tail.dropLast)
    (ha_walk : ℓ_a.tail = [s] ∨ (s :: ℓ_a.tail).IsChain G.Adj)
    (ha_sub : ℓ_a.tail.toFinset ⊆ ℓ_a.nodes) (ha_last : ℓ_a.last = ℓ_a.tail.getLastD s)
    (ha_rc : ℓ_a.redCost = 1 - ∑ i ∈ ℓ_a.tail.toFinset, π i)
    (ha_time : ℓ_a.time = if ℓ_a.tail = [s] then 0 else walkTime t (s :: ℓ_a.tail))
    (ha_crit : ℓ_a.minCrit = (insert s ℓ_a.tail.toFinset).inf' (Finset.insert_nonempty _ _) q)
    (hdom : EnrichedDominates ℓ_a ℓ_b) {w : List V} (hw_ne : w ≠ []) (hw_nd : w.Nodup)
    (hw_disj : Disjoint w.toFinset ℓ_b.nodes) (hw_last : w.getLastD ℓ_b.last = s)
    (hw_drop : s ∉ w.dropLast) (hw_chain : (ℓ_b.last :: w).IsChain G.Adj)
    (hfeas_b : (extendWalk t q π ℓ_b w).time ≤ (extendWalk t q π ℓ_b w).minCrit) :
    ∃ (C_a : FeasibleCycle G t q), reducedCost π C_a.1 ≤ (extendWalk t q π ℓ_b w).redCost := by
  let ℓ_std : PathLabel V :=
    ⟨ℓ_a.tail, ℓ_a.tail.toFinset, ℓ_a.last, ℓ_a.redCost, ℓ_a.time, ℓ_a.minCrit⟩
  have hva_std : ValidLabel G t q π s ℓ_std :=
    ⟨ha_nd, ha_drop, ha_walk, rfl, ha_last, ha_rc, ha_time, ha_crit⟩
  have hdom_std : EnrichedDominates ℓ_std ℓ_b :=
    ⟨⟨hdom.1.1, hdom.1.2.1, hdom.1.2.2.1, ha_sub.trans hdom.1.2.2.2⟩, hdom.2⟩
  have hs_w : s ∈ w := by
    have hl : w.getLast hw_ne = s := by rwa [← getLastD_eq_getLast w ℓ_b.last hw_ne]
    exact hl ▸ List.getLast_mem hw_ne
  have hs_std : s ∉ ℓ_std.nodes := fun hs ↦
    Finset.disjoint_left.mp hw_disj (List.mem_toFinset.mpr hs_w) (hdom_std.1.2.2.2 hs)
  have hvalid' := validLabel_extendWalk hva_std hs_std hw_nd
    (Finset.disjoint_of_subset_right hdom_std.1.2.2.2 hw_disj) hw_drop (hdom_std.1.1 ▸ hw_chain)
  have hdom' := dominates_extendWalk t q π w hdom_std.1
  have hcrit : (extendWalk t q π ℓ_b w).minCrit ≤ (extendWalk t q π ℓ_std w).minCrit := by
    rw [extendWalk_minCrit hw_ne, extendWalk_minCrit hw_ne]
    exact min_le_min hdom_std.2 le_rfl
  have hne' : (extendWalk t q π ℓ_std w).tail ≠ [] := by simp [hw_ne]
  have hlast' : (extendWalk t q π ℓ_std w).last = s := by simpa [hdom_std.1.1] using hw_last
  refine ⟨⟨hvalid'.toElementaryCycle hne' hlast',
    (hvalid'.isLengthFeasible_toElementaryCycle ht hne' hlast').mpr
      (hdom'.2.2.1.trans (hfeas_b.trans hcrit))⟩, ?_⟩
  rw [hvalid'.reducedCost_toElementaryCycle hne' hlast']; exact hdom'.2.1

/-- Non-metric counterexample to `L371–373` visited-set enrichment (`4`-node graph). -/
theorem nonMetric_enrichment_blocks_optimal :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (t : V → V → ℝ)
      (q π : V → ℝ) (s b d : V) (C : FeasibleCycle G t q),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      G.Adj s b ∧ G.Adj b d ∧ d ∈ unreachableNeighbors t (extendLabel t q π (initialLabel q s) b) ∧
      d ∈ C.1.nodes ∧ s ∈ C.1.nodes := by
  let t : Fin 4 → Fin 4 → ℝ := fun u v ↦
    if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 10 else if u = v then 0 else 1
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u ≠ v ∧ ¬ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (by omega)⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  let q : Fin 4 → ℝ := fun _ ↦ 5; let π : Fin 4 → ℝ := fun _ ↦ 0.5
  let pc : PreCycle G := ⟨[0, 1, 2, 3], by simp, by decide, fun _ ⟨k, hk⟩ ↦ by
    match k with | 0 | 1 | 2 | 3 => simp [G] | k + 4 => simp at hk⟩
  have hfeas : (ElementaryCycle.mk pc).IsLengthFeasible t q := by
    rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_mk_of_symm
      (fun u v ↦ by dsimp [t]; split_ifs <;> first | rfl | omega)]
    rw [ite_eq_right_iff.mpr (by decide)]; dsimp [pc]; rw [Fin.sum_univ_four]
    have hq4 : (ElementaryCycle.mk pc).critTime q = 5 := by
      apply le_antisymm
        ((ElementaryCycle.critTime_le_of_mem q (i := 0) (by simp [pc])).trans_eq rfl)
      rw [ElementaryCycle.le_critTime_iff]; intro x _; rfl
    rw [hq4]; norm_num [t]
  refine ⟨Fin 4, inferInstance, inferInstance, G, t, q, π, 0, 1, 3,
    ⟨ElementaryCycle.mk pc, hfeas⟩,
    (fun u v ↦ by dsimp [t]; split_ifs <;> first | rfl | omega),
    (fun u v _ ↦ by dsimp [t]; split_ifs <;> norm_num), (fun _ ↦ by norm_num [q]),
    (by simp [G]), (by simp [G]), ?_, (by simp [pc]), (by simp [pc])⟩
  rw [mem_unreachableNeighbors_iff]; norm_num [initialLabel, extendLabel, q, t]

end PruningAndDominance

end Papers.arxiv_2607_15837

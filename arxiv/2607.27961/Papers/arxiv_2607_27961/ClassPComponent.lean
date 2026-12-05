module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27961.GridEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Port Lookup and Component-Wise Propagation for `#EO(𝒫)`

This module provides the discrete half-edge port lookup `portEdge` (shared by both `#EO(𝒫)` and
`#EO(𝒜)` evaluators) and the polynomial-time connected-component label-propagation evaluator
`compWeight` for binary edge-parity constraint systems with unary Gaussian-rational weights.

## Main definitions

- `Papers.arxiv_2607_27961.portEdge`: maps a vertex port `(v, i)` to its edge index and
  orientation parity `(e, flip)`.
- `Papers.arxiv_2607_27961.propagate`, `consistentComp`, `branchWeight`, `compWeight`:
  breadth-first connected-component assignment propagation and exact branch aggregation.

## Main results

- `Papers.arxiv_2607_27961.portEdge_spec`,
  `Papers.arxiv_2607_27961.computableInPolyTime_portEdge`.
- `Papers.arxiv_2607_27961.sum_validEdgeAssign_eq_prod_compWeight`: exactness of the component
  factorization over all Boolean edge assignments.
- `Papers.arxiv_2607_27961.computableInPolyTime_compWeight`.
-/

public section

namespace Papers.arxiv_2607_27961

open Finset Cslib Turing.MultiTapeTM ComputableInPolyTime


/-! ### Part 1: Port-to-edge lookup -/

/-- Map a vertex port `(v, i)` to `(e, flip)` where `e` is the incident edge index and
`flip = false` if `(v, i)` is endpoint `0` of `e`, or `flip = true` if endpoint `1`. -/
def portEdge (G : EncodedEOGrid) (v i : ℕ) : ℕ × Bool :=
  match (List.range G.2.1.length).find? fun e ↦
      let ep := G.2.1.getD e ((0, 0), (0, 0))
      (decide (ep.1.1 = v) && decide (ep.1.2 = i)) ||
        (decide (ep.2.1 = v) && decide (ep.2.2 = i)) with
  | some e =>
    let ep := G.2.1.getD e ((0, 0), (0, 0))
    (e, !(decide (ep.1.1 = v) && decide (ep.1.2 = i)))
  | none => (0, false)


/-! ### Part 2: Component-wise label propagation and `evalClassP` -/

/-- One breadth-first relaxation step propagating partial edge assignments across `links`. -/
def propagateStep (m : ℕ) (links : List ((ℕ × ℕ) × Bool))
    (assign : List (Option Bool)) : List (Option Bool) :=
  (List.range m).map fun u ↦
    (assign.getD u none).elim
      ((links.find? fun l ↦
          (decide (l.1.1 = u) && (assign.getD l.1.2 none).isSome) ||
          (decide (l.1.2 = u) && (assign.getD l.1.1 none).isSome)).elim
        none
        fun l ↦
          if decide (l.1.1 = u) then
            (assign.getD l.1.2 none).map fun b ↦ b ^^ l.2
          else
            (assign.getD l.1.1 none).map fun b ↦ b ^^ l.2)
      some

/-- Initial partial assignment setting edge `s` to `some b₀` and all other edges `< m` to `none`. -/
def propagateInit (m s : ℕ) (b₀ : Bool) : List (Option Bool) :=
  (List.range m).map fun u ↦ if decide (u = s) then some b₀ else none

/-- Run `m` propagation rounds from seed `(s, b₀)` across `links`. -/
def propagate (m : ℕ) (links : List ((ℕ × ℕ) × Bool)) (s : ℕ) (b₀ : Bool) : List (Option Bool) :=
  (propagateStep m links)^[m] (propagateInit m s b₀)

/-- Check whether a partial assignment `assign` on a component is consistent with all `fixed`
constraints and all `links`. -/
def consistentComp (fixed : List (ℕ × Bool)) (links : List ((ℕ × ℕ) × Bool))
    (assign : List (Option Bool)) : Bool :=
  (fixed.all fun c ↦ (assign.getD c.1 none).elim true fun b ↦ b == c.2) &&
  (links.all fun l ↦
    (assign.getD l.1.1 none).elim true fun b1 ↦
      (assign.getD l.1.2 none).elim true fun b2 ↦ (b1 ^^ b2) == l.2)

/-- Weight of a single component branch `assign`, or `(0, 0)` if inconsistent. -/
def branchWeight (fixed : List (ℕ × Bool)) (links : List ((ℕ × ℕ) × Bool))
    (uweights : List ((ℕ × Bool) × GaussRat)) (assign : List (Option Bool)) : GaussRat :=
  if consistentComp fixed links assign then
    grProd (uweights.map fun uw ↦
      (assign.getD uw.1.1 none).elim (1, 0) fun b ↦ if b == uw.1.2 then uw.2 else (1, 0))
  else
    (0, 0)

/-- Component contribution for edge index `s`: `val_0 + val_1` if `s` is the minimum index in its
connected component, else `(1, 0)`. -/
def compWeight (m : ℕ) (fixed : List (ℕ × Bool)) (links : List ((ℕ × ℕ) × Bool))
    (uweights : List ((ℕ × Bool) × GaussRat)) (s : ℕ) : GaussRat :=
  let a0 := propagate m links s false
  if (List.range s).all fun u ↦ !(a0.getD u none).isSome then
    let a1 := propagate m links s true
    grAdd (branchWeight fixed links uweights a0) (branchWeight fixed links uweights a1)
  else
    (1, 0)


/-! ### Part 3: Exactness of component-wise label propagation and port lookup -/

section ComponentCorrectness

private def LinkAdj (m : ℕ) (links : List ((ℕ × ℕ) × Bool)) (u v : Fin m) : Prop :=
  ∃ l ∈ links, (l.1.1 = u.1 ∧ l.1.2 = v.1) ∨ (l.1.1 = v.1 ∧ l.1.2 = u.1)

private lemma linkAdj_symm {m : ℕ} {links : List ((ℕ × ℕ) × Bool)} {u v : Fin m}
    (h : LinkAdj m links u v) : LinkAdj m links v u := by
  obtain ⟨l, hl, h1 | h2⟩ := h
  · exact ⟨l, hl, Or.inr h1⟩
  · exact ⟨l, hl, Or.inl h2⟩

private lemma linkAdj_reflTransGen_symm {m : ℕ} {links : List ((ℕ × ℕ) × Bool)} {u v : Fin m}
    (h : Relation.ReflTransGen (LinkAdj m links) u v) :
    Relation.ReflTransGen (LinkAdj m links) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (linkAdj_symm hstep) ih

private lemma propagateStep_length (m : ℕ) (links : List ((ℕ × ℕ) × Bool))
    (assign : List (Option Bool)) :
    (propagateStep m links assign).length = m := by
  simp [propagateStep]

private lemma propagateInit_length (m s : ℕ) (b₀ : Bool) :
    (propagateInit m s b₀).length = m := by
  simp [propagateInit]

private lemma propagate_iter_length (m s : ℕ) (links : List ((ℕ × ℕ) × Bool)) (b₀ : Bool)
    (k : ℕ) : ((propagateStep m links)^[k] (propagateInit m s b₀)).length = m := by
  induction k with
  | zero => exact propagateInit_length m s b₀
  | succ k _ => rw [Function.iterate_succ_apply']; exact propagateStep_length m links _

private lemma propagateStep_mono {m : ℕ} {links : List ((ℕ × ℕ) × Bool)}
    {assign : List (Option Bool)} {u : Fin m} {b : Bool}
    (h : assign.getD u.1 none = some b) :
    (propagateStep m links assign).getD u.1 none = some b := by
  rw [list_getD_eq_getElem _ _ (by rw [propagateStep_length]; exact u.2)]
  simp only [propagateStep, List.getElem_map, List.getElem_range, h, Option.elim_some]

private lemma propagate_iter_seed {m : ℕ} (links : List ((ℕ × ℕ) × Bool))
    (s : Fin m) (b₀ : Bool) (k : ℕ) :
    ((propagateStep m links)^[k] (propagateInit m s.1 b₀)).getD s.1 none = some b₀ := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply,
      list_getD_eq_getElem _ _ (by rw [propagateInit_length]; exact s.2)]
    simp [propagateInit]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact propagateStep_mono ih

private lemma propagate_iter_isSome_step {m : ℕ} (links : List ((ℕ × ℕ) × Bool))
    (assign : List (Option Bool)) (_hlen : assign.length = m)
    (hlinks_wf : ∀ l ∈ links, l.1.1 < m ∧ l.1.2 < m) (u : Fin m) :
    ((propagateStep m links assign).getD u.1 none).isSome = true ↔
      (assign.getD u.1 none).isSome = true ∨
      ∃ v : Fin m, LinkAdj m links u v ∧ (assign.getD v.1 none).isSome = true := by
  rw [list_getD_eq_getElem _ _ (by rw [propagateStep_length]; exact u.2)]
  simp only [propagateStep, List.getElem_map, List.getElem_range]
  cases ha : assign.getD u.1 none with
  | some b => simp
  | none =>
    simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, false_or]
    cases hf : links.find? fun l ↦
        (decide (l.1.1 = u.1) && (assign.getD l.1.2 none).isSome) ||
        (decide (l.1.2 = u.1) && (assign.getD l.1.1 none).isSome) with
    | none =>
      simp only [Option.elim_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists,
        not_and]
      rintro v ⟨l, hl, h1 | h2⟩ hvs
      · have hnone := List.find?_eq_none.mp hf l hl
        simp only [h1.1, h1.2, decide_true, Bool.true_and, hvs, Bool.true_or] at hnone
        exact hnone trivial
      · have hnone := List.find?_eq_none.mp hf l hl
        simp only [h2.1, h2.2, decide_true, Bool.true_and, hvs, Bool.or_true] at hnone
        exact hnone trivial
    | some l =>
      have hl_mem := List.mem_of_find?_eq_some hf
      have hl_pred := List.find?_some hf
      simp only [Option.elim_some, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hl_pred ⊢
      rcases hl_pred with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, ↓reduceIte, Option.isSome_map, h2, true_iff]
        exact ⟨⟨l.1.2, (hlinks_wf l hl_mem).2⟩, ⟨l, hl_mem, Or.inl ⟨h1, rfl⟩⟩, h2⟩
      · by_cases heq : l.1.1 = u.1
        · have : (assign.getD u.1 none).isSome = true := by rwa [← heq]
          rw [ha] at this; simp at this
        · simp only [heq, ↓reduceIte, Option.isSome_map, h2, true_iff]
          exact ⟨⟨l.1.1, (hlinks_wf l hl_mem).1⟩, ⟨l, hl_mem, Or.inr ⟨rfl, h1⟩⟩, h2⟩

private lemma propagate_isSome_iff {m : ℕ} (links : List ((ℕ × ℕ) × Bool))
    (hlinks_wf : ∀ l ∈ links, l.1.1 < m ∧ l.1.2 < m) (s u : Fin m) (b₀ : Bool) :
    ((propagate m links s.1 b₀).getD u.1 none).isSome = true ↔
      Relation.ReflTransGen (LinkAdj m links) s u := by
  have hdist : ∀ k (v : Fin m),
      (((propagateStep m links)^[k] (propagateInit m s.1 b₀)).getD v.1 none).isSome = true →
      Relation.ReflTransGen (LinkAdj m links) s v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      rw [Function.iterate_zero_apply,
        list_getD_eq_getElem _ _ (by rw [propagateInit_length]; exact v.2)] at hv
      simp only [propagateInit, List.getElem_map, List.getElem_range] at hv
      split_ifs at hv with heq
      · have : v = s := Fin.ext (of_decide_eq_true heq); subst this; exact .refl
      · simp at hv
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply'] at hv
      rw [propagate_iter_isSome_step links _
        (propagate_iter_length m s.1 links b₀ k) hlinks_wf] at hv
      rcases hv with h1 | ⟨w, hvw, hw⟩
      · exact ih v h1
      · exact (ih w hw).tail (linkAdj_symm hvw)
  constructor
  · exact hdist m u
  · intro hrel
    let R : ℕ → Finset (Fin m) := fun k ↦
      Finset.univ.filter fun v ↦
        (((propagateStep m links)^[k] (propagateInit m s.1 b₀)).getD v.1 none).isSome = true
    have hR_mono : ∀ k, R k ⊆ R (k + 1) := by
      intro k v hv
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Function.iterate_succ_apply',
        propagate_iter_isSome_step links _ (propagate_iter_length m s.1 links b₀ k) hlinks_wf]
      exact Or.inl hv
    have hR_step : ∀ k (a b : Fin m), a ∈ R k → LinkAdj m links a b → b ∈ R (k + 1) := by
      intro k a b ha hab
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [Function.iterate_succ_apply',
        propagate_iter_isSome_step links _ (propagate_iter_length m s.1 links b₀ k) hlinks_wf]
      exact Or.inr ⟨a, linkAdj_symm hab, ha⟩
    have hs0 : s ∈ R 0 := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, propagate_iter_seed,
        Option.isSome_some]
    have hstab : ∃ k < m, R k = R (k + 1) := by
      by_contra hall
      push Not at hall
      have hcard_lt : ∀ k < m, (R k).card < (R (k + 1)).card := fun k hk ↦
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR_mono k, hall k hk⟩)
      have hcard_ge : ∀ k ≤ m, k + 1 ≤ (R k).card := by
        intro k
        induction k with
        | zero => intro _; exact Finset.card_pos.mpr ⟨s, hs0⟩
        | succ k ih =>
          intro hkm
          have h1 := ih (by omega)
          have h2 := hcard_lt k (by omega)
          omega
      have hm1 := hcard_ge m le_rfl
      have hm2 : (R m).card ≤ m := by
        calc (R m).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := Fintype.card_fin m
      omega
    obtain ⟨k, hkm, hk_eq⟩ := hstab
    have hclosed : ∀ v, Relation.ReflTransGen (LinkAdj m links) s v → v ∈ R k := by
      intro v hv
      induction hv with
      | refl =>
        have h0k : R 0 ⊆ R k := by
          clear hk_eq hkm
          induction k with
          | zero => exact Subset.rfl
          | succ j ih => exact ih.trans (hR_mono j)
        exact h0k hs0
      | tail _ hstep ih =>
        rw [hk_eq]
        exact hR_step k _ _ ih hstep
    have hkm_sub : R k ⊆ R m := by
      have hgen : ∀ d, R k ⊆ R (k + d) := by
        intro d
        induction d with
        | zero => exact Subset.rfl
        | succ d ih => exact ih.trans (hR_mono (k + d))
      simpa [Nat.add_sub_of_le hkm.le] using hgen (m - k)
    have hum : u ∈ R m := hkm_sub (hclosed u hrel)
    exact (Finset.mem_filter.mp hum).2


/-- Exactness of component-wise label propagation over all Boolean edge assignments. -/
theorem sum_validEdgeAssign_eq_prod_compWeight (m : ℕ)
    (fixed : List (ℕ × Bool)) (links : List ((ℕ × ℕ) × Bool))
    (uweights : List ((ℕ × Bool) × GaussRat))
    (hfixed_wf : ∀ c ∈ fixed, c.1 < m)
    (hlinks_wf : ∀ l ∈ links, l.1.1 < m ∧ l.1.2 < m)
    (huw_wf : ∀ uw ∈ uweights, uw.1.1 < m) :
    (∑ σ : Fin m → Bool,
      if (fixed.all fun c ↦ (List.ofFn σ).getD c.1 false == c.2) &&
         (links.all fun l ↦
           ((List.ofFn σ).getD l.1.1 false ^^ (List.ofFn σ).getD l.1.2 false) == l.2) then
        (uweights.map fun uw ↦
          if (List.ofFn σ).getD uw.1.1 false == uw.1.2 then grToComplex uw.2 else 1).prod
      else 0) =
    grToComplex (grProd ((List.range m).map (compWeight m fixed links uweights))) := by
  classical
  let eqv := Relation.ReflTransGen (LinkAdj m links)
  have heqv_symm : ∀ {a b}, eqv a b → eqv b a := linkAdj_reflTransGen_symm
  let comp (u : Fin m) : Finset (Fin m) := Finset.univ.filter fun v ↦ eqv u v
  have hcomp_ne : ∀ u : Fin m, (comp u).Nonempty := fun u ↦
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl⟩⟩
  let rep (u : Fin m) : Fin m := (comp u).min' (hcomp_ne u)
  have hrep_eqv : ∀ u : Fin m, eqv u (rep u) := fun u ↦
    (Finset.mem_filter.mp (Finset.min'_mem (comp u) (hcomp_ne u))).2
  have hrep_le : ∀ {u v : Fin m}, eqv u v → rep u ≤ v := fun {u v} huv ↦
    Finset.min'_le (comp u) v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩)
  have hrep_congr : ∀ {u v : Fin m}, eqv u v → rep u = rep v := fun {u v} huv ↦
    le_antisymm (hrep_le (huv.trans (hrep_eqv v)))
      (hrep_le ((heqv_symm huv).trans (hrep_eqv u)))
  have hrep_idem : ∀ u : Fin m, rep (rep u) = rep u := fun u ↦
    (hrep_congr (hrep_eqv u)).symm
  let MinReps : Finset (Fin m) := Finset.univ.filter fun s ↦ rep s = s
  have hrep_mem_min : ∀ u : Fin m, rep u ∈ MinReps := fun u ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_idem u⟩
  have hisMin_iff : ∀ s : Fin m,
      ((List.range s.1).all fun u ↦ !((propagate m links s.1 false).getD u none).isSome) = true ↔
        s ∈ MinReps := by
    intro s
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, MinReps, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hle : s ≤ rep s := by
        by_contra hlt
        push Not at hlt
        have hreach := (propagate_isSome_iff links hlinks_wf s (rep s) false).mpr (hrep_eqv s)
        exact h (rep s).1 hlt hreach
      exact le_antisymm (hrep_le .refl) hle
    · intro hrep_s u hu hsome
      have hreach : eqv s ⟨u, lt_trans hu s.2⟩ :=
        (propagate_isSome_iff links hlinks_wf s ⟨u, lt_trans hu s.2⟩ false).mp hsome
      have hle : rep s ≤ ⟨u, lt_trans hu s.2⟩ := hrep_le hreach
      rw [hrep_s] at hle
      exact Nat.not_lt.mpr hle hu
  -- Equivalence decomposing `σ : Fin m → Bool` into independent component assignments.
  let ePart : (Fin m → Bool) ≃ ((s : MinReps) → ({u : Fin m // rep u = s.1} → Bool)) :=
    { toFun := fun σ s u ↦ σ u.1
      invFun := fun τ u ↦ τ ⟨rep u, hrep_mem_min u⟩ ⟨u, rfl⟩
      left_inv := fun σ ↦ by funext u; rfl
      right_inv := fun τ ↦ by
        funext s u
        rcases u with ⟨u, hu⟩
        dsimp only
        have hs : (⟨rep u, hrep_mem_min u⟩ : MinReps) = s := Subtype.ext hu
        cases hs
        rfl }
  -- Local validity predicate and weight product for a single component `s : MinReps`.
  let localValid (s : MinReps) (τ : {u : Fin m // rep u = s.1} → Bool) : Prop :=
    (∀ (c : ℕ × Bool) (hc_mem : c ∈ fixed) (hc : rep ⟨c.1, hfixed_wf c hc_mem⟩ = s.1),
      τ ⟨⟨c.1, hfixed_wf c hc_mem⟩, hc⟩ = c.2) ∧
    (∀ (l : (ℕ × ℕ) × Bool) (hl_mem : l ∈ links)
      (h1 : rep ⟨l.1.1, (hlinks_wf l hl_mem).1⟩ = s.1)
      (h2 : rep ⟨l.1.2, (hlinks_wf l hl_mem).2⟩ = s.1),
      (τ ⟨⟨l.1.1, (hlinks_wf l hl_mem).1⟩, h1⟩ ^^ τ ⟨⟨l.1.2, (hlinks_wf l hl_mem).2⟩, h2⟩) = l.2)
  let localWeight (s : MinReps) (τ : {u : Fin m // rep u = s.1} → Bool) : ℂ :=
    if localValid s τ then
      (uweights.map fun uw ↦
        if h : ∃ hwf : uw.1.1 < m, rep ⟨uw.1.1, hwf⟩ = s.1 then
          if τ ⟨⟨uw.1.1, h.1⟩, h.2⟩ = uw.1.2 then grToComplex uw.2 else 1
        else 1).prod
    else 0
  -- Rewrite LHS as `∑ σ, ∏ s : MinReps, localWeight s (ePart σ s)`.
  have hfactor : ∀ σ : Fin m → Bool,
      (if (fixed.all fun c ↦ (List.ofFn σ).getD c.1 false == c.2) &&
          (links.all fun l ↦
            ((List.ofFn σ).getD l.1.1 false ^^ (List.ofFn σ).getD l.1.2 false) == l.2) then
        (uweights.map fun uw ↦
          if (List.ofFn σ).getD uw.1.1 false == uw.1.2 then grToComplex uw.2 else 1).prod
      else 0) =
      ∏ s : MinReps, localWeight s (ePart σ s) := by
    intro σ
    have hget : ∀ (k : ℕ) (hk : k < m), (List.ofFn σ).getD k false = σ ⟨k, hk⟩ := fun k hk ↦ by
      rw [list_getD_eq_getElem _ _ (by simp [hk])]; simp
    have hvalid_iff :
        ((fixed.all fun c ↦ (List.ofFn σ).getD c.1 false == c.2) &&
         (links.all fun l ↦
           ((List.ofFn σ).getD l.1.1 false ^^ (List.ofFn σ).getD l.1.2 false) == l.2)) = true ↔
        ∀ s : MinReps, localValid s (ePart σ s) := by
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hf, hl⟩ s
        refine ⟨fun c hc _ ↦ ?_, fun l hl' _ _ ↦ ?_⟩
        · have h1 := hf c hc
          rw [hget c.1 (hfixed_wf c hc)] at h1
          exact h1
        · have h1 := hl l hl'
          rw [hget l.1.1 (hlinks_wf l hl').1, hget l.1.2 (hlinks_wf l hl').2] at h1
          exact h1
      · intro h
        refine ⟨fun c hc ↦ ?_, fun l hl' ↦ ?_⟩
        · have hwf := hfixed_wf c hc
          rw [hget c.1 hwf]
          exact (h ⟨rep ⟨c.1, hwf⟩, hrep_mem_min _⟩).1 c hc rfl
        · have hwf := hlinks_wf l hl'
          have hlink_eqv : eqv ⟨l.1.1, hwf.1⟩ ⟨l.1.2, hwf.2⟩ :=
            Relation.ReflTransGen.single ⟨l, hl', Or.inl ⟨rfl, rfl⟩⟩
          have hrep12 : rep ⟨l.1.2, hwf.2⟩ = rep ⟨l.1.1, hwf.1⟩ := (hrep_congr hlink_eqv).symm
          rw [hget l.1.1 hwf.1, hget l.1.2 hwf.2]
          exact (h ⟨rep ⟨l.1.1, hwf.1⟩, hrep_mem_min _⟩).2 l hl' rfl hrep12
    by_cases hv : ∀ s : MinReps, localValid s (ePart σ s)
    · rw [ite_eq_left (hvalid_iff.mpr hv)]
      have hprod_each : ∀ s : MinReps,
          localWeight s (ePart σ s) =
            (uweights.map fun uw ↦
              if h : ∃ hwf : uw.1.1 < m, rep ⟨uw.1.1, hwf⟩ = s.1 then
                if σ ⟨uw.1.1, h.1⟩ = uw.1.2 then grToComplex uw.2 else 1
              else 1).prod := fun s ↦ by
        simp only [localWeight, ite_eq_left (hv s)]; rfl
      simp_rw [hprod_each]
      -- Swap `∏ s : MinReps` and `(uweights.map ...).prod`.
      have hswap : ∀ l : List ((ℕ × Bool) × GaussRat), (∀ uw ∈ l, uw.1.1 < m) →
          (l.map fun uw ↦
            if (List.ofFn σ).getD uw.1.1 false == uw.1.2 then grToComplex uw.2 else 1).prod =
          ∏ s : MinReps,
            (l.map fun uw ↦
              if h : ∃ hwf : uw.1.1 < m, rep ⟨uw.1.1, hwf⟩ = s.1 then
                if σ ⟨uw.1.1, h.1⟩ = uw.1.2 then grToComplex uw.2 else 1
              else 1).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons uw uws ih =>
          simp only [List.map_cons, List.prod_cons, Finset.prod_mul_distrib]
          congr 1
          · have hwf := hl uw (List.mem_cons_self ..)
            let s₀ : MinReps := ⟨rep ⟨uw.1.1, hwf⟩, hrep_mem_min _⟩
            rw [Finset.prod_eq_single s₀]
            · rw [hget uw.1.1 hwf]
              have hex : ∃ h : uw.1.1 < m, rep ⟨uw.1.1, h⟩ = s₀.1 := ⟨hwf, rfl⟩
              simp [hex, beq_iff_eq]
            · intro s _ hne
              have hnex : ¬∃ h : uw.1.1 < m, rep ⟨uw.1.1, h⟩ = s.1 := by
                rintro ⟨h, hr⟩
                exact hne (Subtype.ext hr.symm)
              simp [hnex]
            · intro h; exact absurd (Finset.mem_univ _) h
          · exact ih (fun uw' huw' ↦ hl uw' (List.mem_cons_of_mem _ huw'))
      exact hswap uweights huw_wf
    · rw [ite_eq_right (fun h ↦ hv (hvalid_iff.mp h))]
      push Not at hv
      obtain ⟨s, hs⟩ := hv
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [localWeight, hs])
  -- Evaluate each single component `s : MinReps`.
  have hcomp_eval : ∀ s : MinReps,
      (∑ τ : {u : Fin m // rep u = s.1} → Bool, localWeight s τ) =
        grToComplex (compWeight m fixed links uweights s.1.1) := by
    intro s
    have hs_min : ((List.range s.1.1).all fun u ↦
        !((propagate m links s.1.1 false).getD u none).isSome) = true :=
      (hisMin_iff s.1).mpr s.2
    unfold compWeight
    simp only [hs_min, ↓reduceIte, grToComplex_grAdd]
    -- Split sum over `τ` by `τ ⟨s.1, ...⟩ = false` vs `true`.
    have hs_rep : rep s.1 = s.1 := (Finset.mem_filter.mp s.2).2
    let sIdx : {u : Fin m // rep u = s.1} := ⟨s.1, hs_rep⟩
    have hsplit : (∑ τ : {u : Fin m // rep u = s.1} → Bool, localWeight s τ) =
        (∑ τ ∈ Finset.univ.filter fun τ : {u : Fin m // rep u = s.1} → Bool ↦ τ sIdx = false,
          localWeight s τ) +
        (∑ τ ∈ Finset.univ.filter fun τ : {u : Fin m // rep u = s.1} → Bool ↦ τ sIdx = true,
          localWeight s τ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ ↦ τ sIdx = false)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases τ sIdx <;> decide
    rw [hsplit]
    -- Each branch `b₀ ∈ {false, true}` matches `branchWeight ... (propagate m links s.1.1 b₀)`.
    have hbranch : ∀ b₀ : Bool,
        (∑ τ ∈ Finset.univ.filter fun τ : {u : Fin m // rep u = s.1} → Bool ↦ τ sIdx = b₀,
          localWeight s τ) =
        grToComplex (branchWeight fixed links uweights (propagate m links s.1.1 b₀)) := by
      intro b₀
      set assign := propagate m links s.1.1 b₀
      have hdom : ∀ u : Fin m, (assign.getD u.1 none).isSome = true ↔ rep u = s.1 := fun u ↦ by
        rw [propagate_isSome_iff links hlinks_wf s.1 u b₀]
        constructor
        · intro hsu; rw [← hrep_congr hsu, hs_rep]
        · intro hru
          have h1 := hrep_eqv u
          rw [hru] at h1
          exact heqv_symm h1
      -- Define candidate assignment `τ_cand` read directly from `assign`.
      let τcand : {u : Fin m // rep u = s.1} → Bool := fun u ↦ (assign.getD u.1.1 none).getD false
      have hassign_eq : ∀ u : {u : Fin m // rep u = s.1},
          assign.getD u.1.1 none = some (τcand u) := fun u ↦ by
        have hs' : (assign.getD u.1.1 none).isSome = true := (hdom u.1).mpr u.2
        cases h : assign.getD u.1.1 none with
        | none => rw [h] at hs'; simp at hs'
        | some b => simp only [τcand, h, Option.getD_some]
      have hτcand_seed : τcand sIdx = b₀ := by
        have hseed := propagate_iter_seed links s.1 b₀ m
        change assign.getD s.1.1 none = some b₀ at hseed
        simp only [τcand, sIdx, hseed, Option.getD_some]
      -- Uniqueness: any valid `τ` with `τ sIdx = b₀` must equal `τcand`!
      have huniq : ∀ τ : {u : Fin m // rep u = s.1} → Bool,
          τ sIdx = b₀ → localValid s τ → τ = τcand := by
        intro τ hτ0 hval
        have hsound_k : ∀ k (u : {u : Fin m // rep u = s.1}) (b : Bool),
            ((propagateStep m links)^[k] (propagateInit m s.1.1 b₀)).getD u.1.1 none = some b →
            τ u = b := by
          intro k
          induction k with
          | zero =>
            intro u b h
            rw [Function.iterate_zero_apply,
              list_getD_eq_getElem _ _ (by rw [propagateInit_length]; exact u.1.2)] at h
            simp only [propagateInit, List.getElem_map, List.getElem_range] at h
            split_ifs at h with heq
            · have hu : u = sIdx := Subtype.ext (Fin.ext (of_decide_eq_true heq))
              subst hu; rw [hτ0]; exact Option.some.inj h
          | succ k ih =>
            intro u b h
            rw [Function.iterate_succ_apply',
              list_getD_eq_getElem _ _ (by rw [propagateStep_length]; exact u.1.2)] at h
            simp only [propagateStep, List.getElem_map, List.getElem_range] at h
            set prev := (propagateStep m links)^[k] (propagateInit m s.1.1 b₀)
            cases hp : prev.getD u.1.1 none with
            | some b' =>
              rw [hp] at h; simp only [Option.elim_some] at h
              exact (ih u b' hp).trans (Option.some.inj h)
            | none =>
              rw [hp] at h; simp only [Option.elim_none] at h
              cases hf : links.find? fun l ↦
                  (decide (l.1.1 = u.1.1) && (prev.getD l.1.2 none).isSome) ||
                  (decide (l.1.2 = u.1.1) && (prev.getD l.1.1 none).isSome) with
              | none => rw [hf] at h; simp at h
              | some l =>
                rw [hf] at h; simp only [Option.elim_some] at h
                have hl_mem := List.mem_of_find?_eq_some hf
                have hl_pred := List.find?_some hf
                have hwf := hlinks_wf l hl_mem
                have hlink_eqv : eqv ⟨l.1.1, hwf.1⟩ ⟨l.1.2, hwf.2⟩ :=
                  Relation.ReflTransGen.single ⟨l, hl_mem, Or.inl ⟨rfl, rfl⟩⟩
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl_pred
                split_ifs at h with h1
                · have h1' : l.1.1 = u.1.1 := of_decide_eq_true h1
                  have hr1 : rep ⟨l.1.1, hwf.1⟩ = s.1 := by
                    have : (⟨l.1.1, hwf.1⟩ : Fin m) = u.1 := Fin.ext h1'
                    rw [this]; exact u.2
                  have hr2 : rep ⟨l.1.2, hwf.2⟩ = s.1 := (hrep_congr hlink_eqv).symm.trans hr1
                  cases h2 : prev.getD l.1.2 none with
                  | none => rw [h2] at h; simp at h
                  | some b2 =>
                    rw [h2] at h; simp only [Option.map_some, Option.some.injEq] at h
                    have hτ2 := ih ⟨⟨l.1.2, hwf.2⟩, hr2⟩ b2 h2
                    have hlval := hval.2 l hl_mem hr1 hr2
                    have hu_eq : (⟨⟨l.1.1, hwf.1⟩, hr1⟩ : {u : Fin m // rep u = s.1}) = u :=
                      Subtype.ext (Fin.ext h1')
                    rw [hu_eq, hτ2] at hlval
                    rw [← h, ← hlval]; cases τ u <;> cases b2 <;> decide
                · have hl2 : l.1.2 = u.1.1 := by
                    rcases hl_pred with ⟨ha, _⟩ | ⟨hb, _⟩
                    · exact absurd (decide_eq_true ha) h1
                    · exact hb
                  have hr2 : rep ⟨l.1.2, hwf.2⟩ = s.1 := by
                    have : (⟨l.1.2, hwf.2⟩ : Fin m) = u.1 := Fin.ext hl2
                    rw [this]; exact u.2
                  have hr1 : rep ⟨l.1.1, hwf.1⟩ = s.1 := (hrep_congr hlink_eqv).trans hr2
                  cases h2 : prev.getD l.1.1 none with
                  | none => rw [h2] at h; simp at h
                  | some b1 =>
                    rw [h2] at h; simp only [Option.map_some, Option.some.injEq] at h
                    have hτ1 := ih ⟨⟨l.1.1, hwf.1⟩, hr1⟩ b1 h2
                    have hlval := hval.2 l hl_mem hr1 hr2
                    have hu_eq : (⟨⟨l.1.2, hwf.2⟩, hr2⟩ : {u : Fin m // rep u = s.1}) = u :=
                      Subtype.ext (Fin.ext hl2)
                    rw [hu_eq, hτ1] at hlval
                    rw [← h, ← hlval]; cases τ u <;> cases b1 <;> decide
        funext u
        exact hsound_k m u (τcand u) (hassign_eq u)
      -- Equivalence between `consistentComp fixed links assign = true` and `localValid s τcand`!
      have hcons_iff : consistentComp fixed links assign = true ↔ localValid s τcand := by
        simp only [consistentComp, Bool.and_eq_true, List.all_eq_true]
        constructor
        · rintro ⟨hf, hl⟩
          refine ⟨fun c hc hrep_c ↦ ?_, fun l hl' hr1 hr2 ↦ ?_⟩
          · have h1 := hf c hc
            rw [hassign_eq ⟨⟨c.1, hfixed_wf c hc⟩, hrep_c⟩] at h1
            simpa using h1
          · have h1 := hl l hl'
            rw [hassign_eq ⟨⟨l.1.1, (hlinks_wf l hl').1⟩, hr1⟩,
              hassign_eq ⟨⟨l.1.2, (hlinks_wf l hl').2⟩, hr2⟩] at h1
            simpa using h1
        · rintro ⟨hf, hl⟩
          refine ⟨fun c hc ↦ ?_, fun l hl' ↦ ?_⟩
          · have hwf := hfixed_wf c hc
            by_cases hr : rep ⟨c.1, hwf⟩ = s.1
            · rw [hassign_eq ⟨⟨c.1, hwf⟩, hr⟩]
              simp [hf c hc hr]
            · have hnone : assign.getD c.1 none = none := by
                cases h : assign.getD c.1 none with
                | none => rfl
                | some b =>
                  have hs' : (assign.getD c.1 none).isSome = true := by rw [h]; rfl
                  exact absurd ((hdom ⟨c.1, hwf⟩).mp hs') hr
              rw [hnone]; rfl
          · have hwf := hlinks_wf l hl'
            by_cases hr1 : rep ⟨l.1.1, hwf.1⟩ = s.1
            · have hlink_eqv : eqv ⟨l.1.1, hwf.1⟩ ⟨l.1.2, hwf.2⟩ :=
                Relation.ReflTransGen.single ⟨l, hl', Or.inl ⟨rfl, rfl⟩⟩
              have hr2 : rep ⟨l.1.2, hwf.2⟩ = s.1 := (hrep_congr hlink_eqv).symm.trans hr1
              rw [hassign_eq ⟨⟨l.1.1, hwf.1⟩, hr1⟩, hassign_eq ⟨⟨l.1.2, hwf.2⟩, hr2⟩]
              simp [hl l hl' hr1 hr2]
            · have hnone : assign.getD l.1.1 none = none := by
                cases h : assign.getD l.1.1 none with
                | none => rfl
                | some b =>
                  have hs' : (assign.getD l.1.1 none).isSome = true := by rw [h]; rfl
                  exact absurd ((hdom ⟨l.1.1, hwf.1⟩).mp hs') hr1
              rw [hnone]; rfl
      -- Compute the sum over `τ` with `τ sIdx = b₀`.
      rw [Finset.sum_eq_single τcand]
      · unfold branchWeight
        by_cases hval : localValid s τcand
        · rw [ite_eq_left (hcons_iff.mpr hval), grToComplex_grProd, List.map_map]
          simp only [localWeight, ite_eq_left hval]
          congr 1
          refine List.map_congr_left fun uw huw ↦ ?_
          have hwf := huw_wf uw huw
          by_cases hr : rep ⟨uw.1.1, hwf⟩ = s.1
          · have hex : ∃ h : uw.1.1 < m, rep ⟨uw.1.1, h⟩ = s.1 := ⟨hwf, hr⟩
            simp only [Function.comp_apply, hassign_eq ⟨⟨uw.1.1, hwf⟩, hr⟩, Option.elim_some,
              beq_iff_eq, dite_eq_left hex]
            split_ifs <;> simp [grToComplex_one]
          · have hnex : ¬∃ h : uw.1.1 < m, rep ⟨uw.1.1, h⟩ = s.1 := by
              rintro ⟨_, hr'⟩; exact hr hr'
            have hnone : assign.getD uw.1.1 none = none := by
              cases h : assign.getD uw.1.1 none with
              | none => rfl
              | some b =>
                have hs' : (assign.getD uw.1.1 none).isSome = true := by rw [h]; rfl
                exact absurd ((hdom ⟨uw.1.1, hwf⟩).mp hs') hr
            simp only [Function.comp_apply, hnone, Option.elim_none, dite_eq_right hnex,
              grToComplex_one]
        · rw [ite_eq_right (fun hc ↦ hval (hcons_iff.mp hc)), grToComplex_zero]
          simp [localWeight, hval]
      · intro τ hτ hne
        have hτ0 : τ sIdx = b₀ := (Finset.mem_filter.mp hτ).2
        have hnv : ¬localValid s τ := fun hv ↦ hne (huniq τ hτ0 hv)
        simp [localWeight, hnv]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ τcand, hτcand_seed⟩) hnot
    rw [hbranch false, hbranch true]
  -- Assemble the full product over `Fin m`.
  calc (∑ σ : Fin m → Bool,
        if (fixed.all fun c ↦ (List.ofFn σ).getD c.1 false == c.2) &&
           (links.all fun l ↦
             ((List.ofFn σ).getD l.1.1 false ^^ (List.ofFn σ).getD l.1.2 false) == l.2) then
          (uweights.map fun uw ↦
            if (List.ofFn σ).getD uw.1.1 false == uw.1.2 then grToComplex uw.2 else 1).prod
        else 0)
      = ∑ σ : Fin m → Bool, ∏ s : MinReps, localWeight s (ePart σ s) :=
        Finset.sum_congr rfl fun σ _ ↦ hfactor σ
    _ = ∑ τ : ((s : MinReps) → ({u : Fin m // rep u = s.1} → Bool)),
          ∏ s : MinReps, localWeight s (τ s) :=
        Fintype.sum_equiv ePart _ _ (fun _ ↦ rfl)
    _ = ∏ s : MinReps, ∑ τ : {u : Fin m // rep u = s.1} → Bool, localWeight s τ :=
        (Fintype.prod_sum localWeight).symm
    _ = ∏ s : MinReps, grToComplex (compWeight m fixed links uweights s.1.1) :=
        Finset.prod_congr rfl fun s _ ↦ hcomp_eval s
    _ = ∏ s ∈ MinReps, grToComplex (compWeight m fixed links uweights s.1) :=
        Finset.prod_coe_sort MinReps (fun s ↦ grToComplex (compWeight m fixed links uweights s.1))
    _ = ∏ s : Fin m, grToComplex (compWeight m fixed links uweights s.1) := by
        refine Finset.prod_subset (Finset.subset_univ MinReps) fun s _ hs_not ↦ ?_
        have hfalse : ((List.range s.1).all fun u ↦
            !((propagate m links s.1 false).getD u none).isSome) ≠ true := fun ht ↦
          hs_not ((hisMin_iff s).mp ht)
        unfold compWeight
        simp only [ite_eq_right hfalse, grToComplex_one]
    _ = grToComplex (grProd ((List.range m).map (compWeight m fixed links uweights))) := by
        rw [grToComplex_grProd, List.map_map, ← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun k h1 h2 ↦ by simp

/-- Specification of `portEdge` on any represented grid `G.Represents Ω`. -/
theorem portEdge_spec {G : EncodedEOGrid} {n m : ℕ} {Ω : SignatureGrid (Fin n) (Fin m)}
    (hG : G.Represents Ω) (v : Fin n) (i : Fin (2 * Ω.halfArity v)) :
    let eb := Ω.halfEdgeEquiv.symm ⟨v, i⟩
    portEdge G v.1 i.1 = (eb.1.1, decide (eb.2 = 1)) := by
  dsimp only
  set eb := Ω.halfEdgeEquiv.symm ⟨v, i⟩
  have hhe : Ω.halfEdgeEquiv eb = ⟨v, i⟩ := Ω.halfEdgeEquiv.apply_symm_apply ⟨v, i⟩
  have hpred_iff : ∀ e : Fin m,
      (let ep := G.2.1.getD e.1 ((0, 0), (0, 0))
       ((decide (ep.1.1 = v.1) && decide (ep.1.2 = i.1)) ||
        (decide (ep.2.1 = v.1) && decide (ep.2.2 = i.1)))) = true ↔ e = eb.1 := by
    intro e
    rw [hG.edgePort_eq e]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hsig : Ω.halfEdgeEquiv (e, 0) = ⟨v, i⟩ := by
          refine Sigma.ext (Fin.ext h1) ?_
          have hv : (Ω.halfEdgeEquiv (e, 0)).1 = v := Fin.ext h1
          cases hv; exact heq_of_eq (Fin.ext h2)
        have hpair : (e, (0 : Fin 2)) = eb := by
          apply Ω.halfEdgeEquiv.injective; rw [hsig, hhe]
        exact congrArg Prod.fst hpair
      · have hsig : Ω.halfEdgeEquiv (e, 1) = ⟨v, i⟩ := by
          refine Sigma.ext (Fin.ext h1) ?_
          have hv : (Ω.halfEdgeEquiv (e, 1)).1 = v := Fin.ext h1
          cases hv; exact heq_of_eq (Fin.ext h2)
        have hpair : (e, (1 : Fin 2)) = eb := by
          apply Ω.halfEdgeEquiv.injective; rw [hsig, hhe]
        exact congrArg Prod.fst hpair
    · rintro rfl
      rcases eb with ⟨e, b⟩
      fin_cases b
      · left; exact ⟨congrArg (fun x ↦ x.1.1) hhe, congrArg (fun x ↦ x.2.1) hhe⟩
      · right; exact ⟨congrArg (fun x ↦ x.1.1) hhe, congrArg (fun x ↦ x.2.1) hhe⟩
  have hfind_some :
      ((List.range G.2.1.length).find? fun e ↦
        let ep := G.2.1.getD e ((0, 0), (0, 0))
        (decide (ep.1.1 = v.1) && decide (ep.1.2 = i.1)) ||
          (decide (ep.2.1 = v.1) && decide (ep.2.2 = i.1))) = some eb.1.1 := by
    cases hf : (List.range G.2.1.length).find? fun e ↦
        let ep := G.2.1.getD e ((0, 0), (0, 0))
        (decide (ep.1.1 = v.1) && decide (ep.1.2 = i.1)) ||
          (decide (ep.2.1 = v.1) && decide (ep.2.2 = i.1)) with
    | none =>
      have hm : eb.1.1 ∈ List.range G.2.1.length := by
        rw [List.mem_range, hG.edgePorts_length]; exact eb.1.2
      have hfalse := List.find?_eq_none.mp hf eb.1.1 hm
      exact absurd ((hpred_iff eb.1).mpr rfl) hfalse
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf
      have he_lt : e < m := by rw [List.mem_range, hG.edgePorts_length] at he_mem; exact he_mem
      have he_pred := List.find?_some hf
      have he_eq : (⟨e, he_lt⟩ : Fin m) = eb.1 := (hpred_iff ⟨e, he_lt⟩).mp he_pred
      exact congrArg some (congrArg Fin.val he_eq)
  unfold portEdge
  rw [hfind_some]
  dsimp only
  rw [hG.edgePort_eq eb.1]
  congr 1
  rcases eb with ⟨e, b⟩
  fin_cases b
  · have hhe0 : Ω.halfEdgeEquiv (e, 0) = ⟨v, i⟩ := hhe
    rw [hhe0]
    simp
  · have hne : Ω.halfEdgeEquiv (e, 0) ≠ ⟨v, i⟩ := by
      intro h0
      have hinj := Ω.halfEdgeEquiv.injective (h0.trans hhe.symm)
      have hb : (0 : Fin 2) = 1 := congrArg Prod.snd hinj
      exact absurd hb (by decide)
    have hfalse : (decide ((Ω.halfEdgeEquiv (e, 0)).1.1 = v.1) &&
        decide ((Ω.halfEdgeEquiv (e, 0)).2.1 = i.1)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      apply hne
      refine Sigma.ext (Fin.ext ht.1) ?_
      have hv : (Ω.halfEdgeEquiv (e, 0)).1 = v := Fin.ext ht.1
      cases hv; exact heq_of_eq (Fin.ext ht.2)
    simp [hfalse]


end ComponentCorrectness

/-! ### Part 4: Polynomial-time computability of port lookup and component propagation -/

section PolyTimeComponent

/-- Encoding of a binary edge-parity link `((e₁, e₂), rhs)`. -/
abbrev encLink : ((ℕ × ℕ) × Bool) ↪ List Bool :=
  encPair (encPair encUnary encUnary) encBool

/-- Encoding of a unary edge weight `((e, targetVal), w)`. -/
abbrev encUWeight : ((ℕ × Bool) × GaussRat) ↪ List Bool :=
  encPair (encPair encUnary encBool) encGaussRat

/-- Encoding of a fixed-edge constraint `(e, val)`. -/
abbrev encFixed : (ℕ × Bool) ↪ List Bool :=
  encPair encUnary encBool

/-- Decidable equality of computed unary natural numbers in polynomial time. -/
theorem unary_decEq' {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a ↦ decide (f a = g a)) encIn encBool :=
  (unary_beq hf hg).of_enc_eq fun a ↦ congrArg encBool (by
    by_cases h : f a = g a <;> simp [h])

/-- Port-to-edge lookup `portEdge` runs in polynomial time. -/
theorem computableInPolyTime_portEdge :
    ComputableInPolyTime (fun p : (EncodedEOGrid × ℕ) × ℕ ↦ portEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encEncodedEOGrid encUnary) encUnary) (encPair encUnary encBool) := by
  let encIn := encPair (encPair encEncodedEOGrid encUnary) encUnary
  have hG := (fst (encPair encEncodedEOGrid encUnary) encUnary).fst'
  have hv := (fst (encPair encEncodedEOGrid encUnary) encUnary).snd'
  have hi := snd (encPair encEncodedEOGrid encUnary) encUnary
  have hfind : ComputableInPolyTime (fun p : (EncodedEOGrid × ℕ) × ℕ ↦
      (List.range p.1.1.2.1.length).find? fun e ↦
        let ep := p.1.1.2.1.getD e ((0, 0), (0, 0))
        (decide (ep.1.1 = p.1.2) && decide (ep.1.2 = p.2)) ||
          (decide (ep.2.1 = p.1.2) && decide (ep.2.2 = p.2)))
      encIn (encOption encUnary) := by
    apply findWithInput (range.comp ((length_list encEdgePort).comp hG.snd'.fst'))
    have hp := fst encIn encUnary
    have he := snd encIn encUnary
    have hep := listGetDWithInput ((hG.comp hp).snd'.fst') he ((0, 0), (0, 0))
    have hc1 := bool_and' (unary_decEq' hep.fst'.fst' (hv.comp hp))
      (unary_decEq' hep.fst'.snd' (hi.comp hp))
    have hc2 := bool_and' (unary_decEq' hep.snd'.fst' (hv.comp hp))
      (unary_decEq' hep.snd'.snd' (hi.comp hp))
    exact bool_or' hc1 hc2
  have hbody : ComputableInPolyTime (fun q : ((EncodedEOGrid × ℕ) × ℕ) × ℕ ↦
      let ep := q.1.1.1.2.1.getD q.2 ((0, 0), (0, 0))
      (q.2, !(decide (ep.1.1 = q.1.1.2) && decide (ep.1.2 = q.1.2))))
      (encPair encIn encUnary) (encPair encUnary encBool) := by
    have hp := fst encIn encUnary
    have he := snd encIn encUnary
    have hep := listGetDWithInput ((hG.comp hp).snd'.fst') he ((0, 0), (0, 0))
    have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
    exact he.prod (hnot.comp (bool_and' (unary_decEq' hep.fst'.fst' (hv.comp hp))
      (unary_decEq' hep.fst'.snd' (hi.comp hp))))
  refine (optionElimWithInput hfind (const (0, false)) (body := fun p e ↦
    let ep := p.1.1.2.1.getD e ((0, 0), (0, 0))
    (e, !(decide (ep.1.1 = p.1.2) && decide (ep.1.2 = p.2)))) hbody).of_enc_eq fun p ↦ ?_
  exact congrArg (encPair encUnary encBool) (by unfold portEdge; cases h : List.find? _ _ <;> rfl)


private lemma computableInPolyTime_propagateStep :
    ComputableInPolyTime (fun p : (ℕ × List ((ℕ × ℕ) × Bool)) × List (Option Bool) ↦
      propagateStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encLink)) (encList (encOption encBool)))
      (encList (encOption encBool)) := by
  let encIn := encPair (encPair encUnary (encList encLink)) (encList (encOption encBool))
  unfold propagateStep
  apply mapWithInput (range.comp (fst _ _).fst')
  let encU := encPair encIn encUnary
  have hp := fst encIn encUnary
  have hu := snd encIn encUnary
  have hlinks := hp.fst'.snd'
  have hass := hp.snd'
  have hcur := listGetDWithInput hass hu none
  have hfind : ComputableInPolyTime
      (fun q : ((ℕ × List ((ℕ × ℕ) × Bool)) × List (Option Bool)) × ℕ ↦
      q.1.1.2.find? fun l ↦
        (decide (l.1.1 = q.2) && (q.1.2.getD l.1.2 none).isSome) ||
        (decide (l.1.2 = q.2) && (q.1.2.getD l.1.1 none).isSome))
      encU (encOption encLink) := by
    apply findWithInput hlinks
    have hq := fst encU encLink
    have hl := snd encU encLink
    have h1 := bool_and' (unary_decEq' hl.fst'.fst' (hu.comp hq))
      (optionIsSome (listGetDWithInput (hass.comp hq) hl.fst'.snd' none))
    have h2 := bool_and' (unary_decEq' hl.fst'.snd' (hu.comp hq))
      (optionIsSome (listGetDWithInput (hass.comp hq) hl.fst'.fst' none))
    exact bool_or' h1 h2
  have hbodyL : ComputableInPolyTime
      (fun r : (((ℕ × List ((ℕ × ℕ) × Bool)) × List (Option Bool)) × ℕ) × ((ℕ × ℕ) × Bool) ↦
        if decide (r.2.1.1 = r.1.2) then
          (r.1.1.2.getD r.2.1.2 none).map fun b ↦ b ^^ r.2.2
        else
          (r.1.1.2.getD r.2.1.1 none).map fun b ↦ b ^^ r.2.2)
      (encPair encU encLink) (encOption encBool) := by
    have hq := fst encU encLink
    have hl := snd encU encLink
    have hbx : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 ^^ p.2)
        (encPair encBool encBool) encBool := by fun_prop
    have hxor : ComputableInPolyTime
        (fun p : ((((ℕ × List ((ℕ × ℕ) × Bool)) × List (Option Bool)) × ℕ) ×
            ((ℕ × ℕ) × Bool)) × Bool ↦ p.2 ^^ p.1.2.2)
        (encPair (encPair encU encLink) encBool) encBool :=
      (hbx.comp ((snd (encPair encU encLink) encBool).prod
        (hl.snd'.comp (fst (encPair encU encLink) encBool)))).of_enc_eq fun _ ↦ rfl
    have hm1 := optionMapWithInput (f := fun r b ↦ b ^^ r.2.2)
      (listGetDWithInput (hass.comp hq) hl.fst'.snd' none) hxor
    have hm2 := optionMapWithInput (f := fun r b ↦ b ^^ r.2.2)
      (listGetDWithInput (hass.comp hq) hl.fst'.fst' none) hxor
    exact (unary_decEq' hl.fst'.fst' (hu.comp hq)).ite' hm1 hm2
  have hnone := optionElimWithInput hfind (const none) (body := fun q l ↦
    if decide (l.1.1 = q.2) then
      (q.1.2.getD l.1.2 none).map fun b ↦ b ^^ l.2
    else
      (q.1.2.getD l.1.1 none).map fun b ↦ b ^^ l.2) hbodyL
  exact optionElimWithInput hcur hnone (body := fun _ b ↦ some b)
    ((optionSome encBool).comp (snd encU encBool))

private lemma length_encOptionBool_le (o : Option Bool) : (encOption encBool o).length ≤ 3 := by
  cases o with
  | none => decide
  | some b => cases b <;> decide

private lemma computableInPolyTime_propagate :
    ComputableInPolyTime (fun p : ((ℕ × List ((ℕ × ℕ) × Bool)) × ℕ) × Bool ↦
      propagate p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encLink)) encUnary) encBool)
      (encList (encOption encBool)) := by
  let encIn := encPair (encPair (encPair encUnary (encList encLink)) encUnary) encBool
  have hpar := (fst (encPair (encPair encUnary (encList encLink)) encUnary) encBool).fst'
  have hm := hpar.fst'
  have hs := (fst (encPair (encPair encUnary (encList encLink)) encUnary) encBool).snd'
  have hb := snd (encPair (encPair encUnary (encList encLink)) encUnary) encBool
  have hinit : ComputableInPolyTime (fun p : ((ℕ × List ((ℕ × ℕ) × Bool)) × ℕ) × Bool ↦
      propagateInit p.1.1.1 p.1.2 p.2) encIn (encList (encOption encBool)) := by
    unfold propagateInit
    apply mapWithInput (range.comp hm)
    have hp := fst encIn encUnary
    have hu := snd encIn encUnary
    exact (unary_decEq' hu (hs.comp hp)).ite' ((optionSome encBool).comp (hb.comp hp)) (const none)
  have hsize : ComputableInPolyTime (fun p : ((ℕ × List ((ℕ × ℕ) × Bool)) × ℕ) × Bool ↦
      7 * p.1.1.1) encIn encUnary := unary_mul' (const 7) hm
  have hiter := (iterateWith_spec
    (par := fun p : ((ℕ × List ((ℕ × ℕ) × Bool)) × ℕ) × Bool ↦ p.1.1)
    (count := fun p ↦ p.1.1.1)
    (init := fun p ↦ propagateInit p.1.1.1 p.1.2 p.2)
    (step := fun par st ↦ propagateStep par.1 par.2 st)
    hpar hm hinit computableInPolyTime_propagateStep
    (fun p _ st ↦ st.length = p.1.1.1)
    (fun p ↦ propagateInit_length p.1.1.1 p.1.2 p.2)
    (fun p _ st _ _ ↦ propagateStep_length p.1.1.1 p.1.1.2 st)
    hsize.polyBounded
    (fun p _ st _ hlen ↦ by
      have h1 := length_encList_le (encOption encBool) st (fun o _ ↦ length_encOptionBool_le o)
      rw [hlen] at h1
      omega)).1
  exact hiter.of_enc_eq fun p ↦ congrArg (encList (encOption encBool)) (by unfold propagate; rfl)

private lemma computableInPolyTime_consistentComp :
    ComputableInPolyTime (fun p : (List (ℕ × Bool) × List ((ℕ × ℕ) × Bool)) × List (Option Bool) ↦
      consistentComp p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encFixed) (encList encLink)) (encList (encOption encBool)))
      encBool := by
  let encIn := encPair (encPair (encList encFixed) (encList encLink)) (encList (encOption encBool))
  have hfix :=
    (fst (encPair (encList encFixed) (encList encLink)) (encList (encOption encBool))).fst'
  have hlinks :=
    (fst (encPair (encList encFixed) (encList encLink)) (encList (encOption encBool))).snd'
  have hass := snd (encPair (encList encFixed) (encList encLink)) (encList (encOption encBool))
  have hbe : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 == p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hbx : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 ^^ p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hc1 : ComputableInPolyTime (fun p : (List (ℕ × Bool) × List ((ℕ × ℕ) × Bool)) ×
        List (Option Bool) ↦
      p.1.1.all fun c ↦ (p.2.getD c.1 none).elim true fun b ↦ b == c.2) encIn encBool := by
    apply allWithInput hfix
    have hp := fst encIn encFixed
    have hc := snd encIn encFixed
    exact optionElimWithInput (listGetDWithInput (hass.comp hp) hc.fst' none) (const true)
      (body := fun q b ↦ b == q.2.2) (hbe.comp ((snd _ _).prod (hc.snd'.comp (fst _ _))))
  have hc2 : ComputableInPolyTime (fun p : (List (ℕ × Bool) × List ((ℕ × ℕ) × Bool)) ×
        List (Option Bool) ↦
      p.1.2.all fun l ↦
        (p.2.getD l.1.1 none).elim true fun b1 ↦
          (p.2.getD l.1.2 none).elim true fun b2 ↦ (b1 ^^ b2) == l.2) encIn encBool := by
    apply allWithInput hlinks
    have hp := fst encIn encLink
    have hl := snd encIn encLink
    apply optionElimWithInput (listGetDWithInput (hass.comp hp) hl.fst'.fst' none) (const true)
      (body := fun q b1 ↦ (q.1.2.getD q.2.1.2 none).elim true fun b2 ↦ (b1 ^^ b2) == q.2.2)
    have hq := fst (encPair encIn encLink) encBool
    have hb1 := snd (encPair encIn encLink) encBool
    exact optionElimWithInput (listGetDWithInput ((hass.comp hp).comp hq)
        ((hl.fst'.snd').comp hq) none) (const true)
      (body := fun r b2 ↦ (r.2 ^^ b2) == r.1.2.2)
      (hbe.comp ((hbx.comp ((hb1.comp (fst _ _)).prod (snd _ _))).prod
        (((hl.snd').comp hq).comp (fst _ _))))
  unfold consistentComp
  exact bool_and' hc1 hc2

private lemma computableInPolyTime_branchWeight :
    ComputableInPolyTime
      (fun p : ((List (ℕ × Bool) × List ((ℕ × ℕ) × Bool)) × List ((ℕ × Bool) × GaussRat)) ×
          List (Option Bool) ↦
        branchWeight p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encFixed) (encList encLink)) (encList encUWeight))
        (encList (encOption encBool)))
      encGaussRat := by
  let encIn :=
    encPair (encPair (encPair (encList encFixed) (encList encLink)) (encList encUWeight))
      (encList (encOption encBool))
  let encFLU := encPair (encPair (encList encFixed) (encList encLink)) (encList encUWeight)
  have hfl := (fst encFLU (encList (encOption encBool))).fst'
  have huw := (fst encFLU (encList (encOption encBool))).snd'
  have hass := snd encFLU (encList (encOption encBool))
  have hcond := computableInPolyTime_consistentComp.comp (hfl.prod hass)
  have hbe : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 == p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hmap : ComputableInPolyTime (fun p :
        ((List (ℕ × Bool) × List ((ℕ × ℕ) × Bool)) × List ((ℕ × Bool) × GaussRat)) ×
          List (Option Bool) ↦
      p.1.2.map fun uw ↦
        (p.2.getD uw.1.1 none).elim (1, 0) fun b ↦ if b == uw.1.2 then uw.2 else (1, 0))
      encIn (encList encGaussRat) := by
    apply mapWithInput huw
    have hp := fst encIn encUWeight
    have hw := snd encIn encUWeight
    apply optionElimWithInput (listGetDWithInput (hass.comp hp) hw.fst'.fst' none)
      (const (encOut := encGaussRat) (1, 0))
      (body := fun q b ↦ if b == q.2.1.2 then q.2.2 else (1, 0))
    have hq := fst (encPair encIn encUWeight) encBool
    have hb := snd (encPair encIn encUWeight) encBool
    exact (hbe.comp (hb.prod (hw.fst'.snd'.comp hq))).ite' (hw.snd'.comp hq)
      (const (encOut := encGaussRat) (1, 0))
  have h :=
    hcond.ite' (computableInPolyTime_grProd.comp hmap) (const (encOut := encGaussRat) (0, 0))
  exact h.of_enc_eq fun p ↦ congrArg encGaussRat (by unfold branchWeight; rfl)

/-- Component weight evaluation `compWeight` runs in polynomial time. -/
theorem computableInPolyTime_compWeight :
    ComputableInPolyTime
      (fun p : (ℕ × ((List (ℕ × Bool) × List ((ℕ × ℕ) × Bool)) ×
          List ((ℕ × Bool) × GaussRat))) × ℕ ↦
        compWeight p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      (encPair (encPair encUnary
        (encPair (encPair (encList encFixed) (encList encLink)) (encList encUWeight))) encUnary)
      encGaussRat := by
  let encCfg :=
    encPair encUnary (encPair (encPair (encList encFixed) (encList encLink)) (encList encUWeight))
  let encIn := encPair encCfg encUnary
  have hm := (fst encCfg encUnary).fst'
  have hflu := (fst encCfg encUnary).snd'
  have hlinks := hflu.fst'.snd'
  have hs := snd encCfg encUnary
  have ha0 := computableInPolyTime_propagate.comp (((hm.prod hlinks).prod hs).prod (const false))
  have ha1 := computableInPolyTime_propagate.comp (((hm.prod hlinks).prod hs).prod (const true))
  have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := by fun_prop
  have hmin : ComputableInPolyTime (fun p :
        (ℕ × ((List (ℕ × Bool) × List ((ℕ × ℕ) × Bool)) × List ((ℕ × Bool) × GaussRat))) × ℕ ↦
      (List.range p.2).all fun u ↦ !((propagate p.1.1 p.1.2.1.2 p.2 false).getD u none).isSome)
      encIn encBool := by
    apply allWithInput (range.comp hs)
    have hp := fst encIn encUnary
    have hu := snd encIn encUnary
    exact hnot.comp (optionIsSome (listGetDWithInput (ha0.comp hp) hu none))
  have hb0 := computableInPolyTime_branchWeight.comp (hflu.prod ha0)
  have hb1 := computableInPolyTime_branchWeight.comp (hflu.prod ha1)
  have hadd := (computableInPolyTime_grAdd.comp (hb0.prod hb1)).of_enc_eq fun p ↦
    congrArg encGaussRat rfl
  have h := hmin.ite' hadd (const (encOut := encGaussRat) (1, 0))
  exact h.of_enc_eq fun p ↦ congrArg encGaussRat (by unfold compWeight; rfl)


end PolyTimeComponent

end Papers.arxiv_2607_27961

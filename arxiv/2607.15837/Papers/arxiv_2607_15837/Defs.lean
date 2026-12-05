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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.List.Rotate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Length-Constrained Cycle Partition Problem: Cycles, Partitions, and Pricing Objective

Foundational undirected cycle carriers, length-feasibility predicates, combinatorial cycle
partitions, and pricing reduced costs from Section 1 and Section 2 of Mohammed Ghannam, Ambros
Gleixner, Gioni Mexi, and Edward Lam, *"A Numerically-safe Branch-Price-and-Cut Algorithm for the
Length-Constrained Cycle Partition Problem"*, `arXiv:2607.15837v1`, formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). The motivating 5-node instance (Example 1)
is formalized in `Papers.arxiv_2607_15837.ExampleInstance`.

## Main declarations

- `Papers.arxiv_2607_15837.PreCycle`, `Papers.arxiv_2607_15837.ElementaryCycle`: rooted and
  dihedral-quotiented undirected elementary cycles (singleton loops, 2-cycles, and simple cycles).
- `Papers.arxiv_2607_15837.ElementaryCycle.nodes`, `.edgeSet`, `.travelTime`, `.critTime`,
  `.IsLengthFeasible`, `Papers.arxiv_2607_15837.FeasibleCycle`, `cycleIncidence`, `cycleWeight`,
  `reducedCost`, `IsPricingOptimal`.
- `Papers.arxiv_2607_15837.IsCyclePartition`, `singletonCyclePartition`,
  `exists_isCyclePartition`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`):
- `\label{sec:intro}` (lines 90–103) and Section 2.1 (lines 298–299), `\label{eq:lc}`:
  `PreCycle`, `ElementaryCycle`, `ElementaryCycle.travelTime`, `ElementaryCycle.critTime`,
  `ElementaryCycle.IsLengthFeasible`, `FeasibleCycle`.
- `\label{prob:imp}` (`(SP)`, lines 163–173) and `\label{prob:pp}` (lines 188–196, 237–240):
  `cycleIncidence`, `cycleWeight`, `reducedCost`, `IsPricingOptimal`, `IsCyclePartition`,
  `exists_isCyclePartition`.

## Formalization notes

None in Section 1 or Section 2.0.
-/

public section

namespace Papers.arxiv_2607_15837

open scoped List

/-! ### 1. Rooted Cycles (`PreCycle`) and Undirected Elementary Cycles (`ElementaryCycle`) -/

/-- Rooted representation of an elementary cycle in `G`, allowing singleton loops (`length = 1`),
2-node cycles (`length = 2`), and simple cycles (`3 ≤ length`). -/
structure PreCycle {V : Type*} (G : SimpleGraph V) where
  /-- Ordered list of distinct vertices around the cycle. -/
  verts : List V
  /-- Every cycle contains at least one vertex. -/
  verts_ne_nil : verts ≠ []
  /-- The vertices in `verts` are pairwise distinct. -/
  nodup : verts.Nodup
  /-- Every cyclic step along a cycle of length at least `2` traverses an edge of `G`. -/
  adj_cyclic :
    2 ≤ verts.length →
      ∀ k : Fin verts.length,
        G.Adj (verts[k.1])
          (verts[(k.1 + 1) % verts.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr verts_ne_nil)))

section CyclicStepsHelper
variable {V β : Type*}

private def cyclicSteps (w : V → V → β) (l : List V) : List β :=
  if hl : l.length ≤ 1 then []
  else List.ofFn fun k : Fin l.length ↦
    w (l[k.1]) (l[(k.1 + 1) % l.length]'(Nat.mod_lt _ (by omega)))

private lemma getElem_congr_idx {α : Type*} (l : List α) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hab : a = b) :
    l[a]'ha = l[b]'hb := by
  subst hab; rfl

private lemma ofFn_comp_equiv_perm {n : ℕ} (f : Fin n → β) (e : Fin n ≃ Fin n) :
    List.ofFn (f ∘ e) ~ List.ofFn f := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  refine List.Perm.map f ?_
  exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.injective)
    (List.nodup_finRange n)).mpr fun x ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨e.symm x, e.apply_symm_apply x⟩

private lemma cyclicSteps_rotate_perm {w : V → V → β} (l : List V) (n : ℕ) :
    cyclicSteps w (l.rotate n) ~ cyclicSteps w l := by
  have hlen : (l.rotate n).length = l.length := List.length_rotate l n
  unfold cyclicSteps
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · have hpos : 0 < l.length := by omega
    let r := n % l.length
    have hr : r < l.length := Nat.mod_lt n hpos
    let f : Fin l.length → β := fun j ↦
      w (l[j.1]) (l[(j.1 + 1) % l.length]'(Nat.mod_lt _ hpos))
    let rotEquiv : Fin l.length ≃ Fin l.length :=
      { toFun := fun k ↦ ⟨(k.1 + r) % l.length, Nat.mod_lt _ hpos⟩
        invFun := fun k ↦ ⟨(k.1 + (l.length - r)) % l.length, Nat.mod_lt _ hpos⟩
        left_inv := fun ⟨k, hk⟩ ↦ by
          ext; dsimp
          rw [Nat.mod_add_mod, show k + r + (l.length - r) = k + l.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        right_inv := fun ⟨k, hk⟩ ↦ by
          ext; dsimp
          rw [Nat.mod_add_mod, show k + (l.length - r) + r = k + l.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk] }
    have hcast :
        (List.ofFn fun k : Fin (l.rotate n).length ↦
          w ((l.rotate n)[k.1])
            ((l.rotate n)[(k.1 + 1) % (l.rotate n).length]'(Nat.mod_lt _ (by omega)))) =
        List.ofFn (f ∘ rotEquiv) := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ ?_
      have hi_rot : i < (l.rotate n).length := by simpa using hi1
      have hi1_rot : (i + 1) % (l.rotate n).length < (l.rotate n).length :=
        Nat.mod_lt _ (by omega)
      simp only [List.getElem_ofFn, Function.comp_apply, f, rotEquiv, Equiv.coe_fn_mk]
      rw [List.getElem_rotate l n i hi_rot, List.getElem_rotate l n _ hi1_rot]
      have hmod1 : (i + n) % l.length = (i + r) % l.length := by
        rw [Nat.add_mod, show n % l.length = r from rfl, Nat.mod_add_mod]
      have hmod2 : ((i + 1) % (l.rotate n).length + n) % l.length =
          ((i + r) % l.length + 1) % l.length := by
        rw [hlen, Nat.mod_add_mod, show i + 1 + n = (i + n) + 1 by omega,
          ← Nat.mod_add_mod (i + n) l.length 1, hmod1]
      rw [getElem_congr_idx l _ _ hmod1, getElem_congr_idx l _ _ hmod2]
    rw [hcast]
    exact ofFn_comp_equiv_perm f rotEquiv

private lemma cyclicSteps_reverse_perm {w : V → V → β} (hw : ∀ u v, w u v = w v u) (l : List V) :
    cyclicSteps w l.reverse ~ cyclicSteps w l := by
  have hlen : l.reverse.length = l.length := List.length_reverse
  unfold cyclicSteps
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · have hpos : 0 < l.length := by omega
    let f : Fin l.length → β := fun j ↦
      w (l[j.1]) (l[(j.1 + 1) % l.length]'(Nat.mod_lt _ hpos))
    let revIdx : Fin l.length → Fin l.length := fun ⟨k, hk⟩ ↦
      if h : k + 1 = l.length then ⟨l.length - 1, by omega⟩ else ⟨l.length - 2 - k, by omega⟩
    have hrev_val : ∀ k : Fin l.length,
        (revIdx k).1 = if k.1 + 1 = l.length then l.length - 1 else l.length - 2 - k.1 := by
      rintro ⟨k, hk⟩; dsimp only [revIdx]; split_ifs <;> rfl
    have hrev_inv : ∀ k : Fin l.length, revIdx (revIdx k) = k := fun k ↦ by
      ext; rw [hrev_val, hrev_val]; split_ifs <;> omega
    let revEquiv : Fin l.length ≃ Fin l.length :=
      { toFun := revIdx, invFun := revIdx, left_inv := hrev_inv, right_inv := hrev_inv }
    have hcast :
        (List.ofFn fun k : Fin l.reverse.length ↦
          w (l.reverse[k.1])
            (l.reverse[(k.1 + 1) % l.reverse.length]'(Nat.mod_lt _ (by omega)))) =
        List.ofFn (f ∘ revEquiv) := by
      refine List.ext_getElem (by simp [hlen]) fun i _ hi2 ↦ ?_
      have hi : i < l.length := by simpa using hi2
      simp only [List.getElem_ofFn, Function.comp_apply, f, revEquiv, Equiv.coe_fn_mk]
      rw [List.getElem_reverse, List.getElem_reverse, hw]
      by_cases hi_last : i + 1 = l.length
      · have hrev_i : revIdx ⟨i, hi⟩ = ⟨l.length - 1, by omega⟩ := by simp [revIdx, hi_last]
        have ha : l.length - 1 - (i + 1) % l.reverse.length = l.length - 1 := by
          rw [hlen, hi_last, Nat.mod_self]; omega
        have hb : l.length - 1 - i = ((revIdx ⟨i, hi⟩).1 + 1) % l.length := by
          rw [hrev_i]; dsimp
          rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]; omega
        have ha' : l.length - 1 - (i + 1) % l.reverse.length = (revIdx ⟨i, hi⟩).1 := by
          rw [ha, hrev_i]
        rw [getElem_congr_idx l _ _ ha', getElem_congr_idx l _ _ hb]
      · have hi_lt : i + 1 < l.length := by omega
        have hrev_i : revIdx ⟨i, hi⟩ = ⟨l.length - 2 - i, by omega⟩ := by simp [revIdx, hi_last]
        have ha : l.length - 1 - (i + 1) % l.reverse.length = (revIdx ⟨i, hi⟩).1 := by
          rw [hlen, Nat.mod_eq_of_lt hi_lt, hrev_i]; dsimp; omega
        have hb : l.length - 1 - i = ((revIdx ⟨i, hi⟩).1 + 1) % l.length := by
          rw [hrev_i]; dsimp
          rw [show l.length - 2 - i + 1 = l.length - 1 - i by omega,
            Nat.mod_eq_of_lt (by omega)]
        rw [getElem_congr_idx l _ _ ha, getElem_congr_idx l _ _ hb]
    rw [hcast]
    exact ofFn_comp_equiv_perm f revEquiv

private lemma cyclicSteps_perm_of_dihedral (w : V → V → β) (hw : ∀ u v, w u v = w v u)
    {l₁ l₂ : List V} (h : l₁ ~r l₂ ∨ l₁.reverse ~r l₂) :
    cyclicSteps w l₁ ~ cyclicSteps w l₂ := by
  rcases h with hrot | hrev
  · obtain ⟨n, _, rfl⟩ := List.isRotated_iff_mod.mp hrot
    exact (cyclicSteps_rotate_perm l₁ n).symm
  · obtain ⟨n, _, rfl⟩ := List.isRotated_iff_mod.mp hrev
    exact (cyclicSteps_reverse_perm hw l₁).symm.trans (cyclicSteps_rotate_perm l₁.reverse n).symm

end CyclicStepsHelper

namespace PreCycle
variable {V : Type*} {G : SimpleGraph V}

@[ext] theorem ext {c₁ c₂ : PreCycle G} (h : c₁.verts = c₂.verts) : c₁ = c₂ := by
  cases c₁; cases c₂; cases h; rfl

/-- Every `PreCycle` vertex list has positive length. -/
theorem length_pos (c : PreCycle G) : 0 < c.verts.length := List.length_pos_iff.mpr c.verts_ne_nil

/-- Singleton loop `(s)` on a single vertex `s`. -/
def singleton (G : SimpleGraph V) (s : V) : PreCycle G :=
  ⟨[s], List.cons_ne_nil _ _, List.nodup_singleton s, fun h ↦ absurd h (by simp)⟩

@[simp, grind =] lemma singleton_verts (G : SimpleGraph V) (s : V) :
    (singleton G s).verts = [s] := by rfl

/-- Two-node cycle `(u, v, u)` traversing an edge `G.Adj u v`. -/
def twoCycle {u v : V} (hadj : G.Adj u v) : PreCycle G where
  verts := [u, v]
  verts_ne_nil := List.cons_ne_nil _ _
  nodup := by simp [hadj.ne]
  adj_cyclic _ := fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 => simpa using hadj
    | 1 => simpa using hadj.symm
    | k + 2 => simp at hk

@[simp, grind =] lemma twoCycle_verts {u v : V} (hadj : G.Adj u v) :
    (twoCycle hadj).verts = [u, v] := by rfl

/-- Rooted `PreCycle` associated with a closed simple walk `p` satisfying `p.IsCycle`. -/
def ofWalkCycle {s : V} {p : G.Walk s s} (hp : p.IsCycle) : PreCycle G where
  verts := p.support.dropLast
  verts_ne_nil := by
    rw [← List.length_pos_iff, List.length_dropLast, SimpleGraph.Walk.length_support]
    have := hp.three_le_length; omega
  nodup := hp.nodup_dropLast_support
  adj_cyclic _ := fun ⟨k, hk⟩ ↦ by
    have hlen : p.support.dropLast.length = p.length := by
      rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
    have hk' : k < p.length := hlen ▸ hk
    have hget : ∀ (i : ℕ) (hi : i < p.support.dropLast.length),
        p.support.dropLast[i]'hi = p.getVert i := fun i hi ↦ by
      rw [List.getElem_dropLast, SimpleGraph.Walk.getVert_eq_support_getElem]
      rw [hlen] at hi; omega
    rw [hget k hk, hget ((k + 1) % p.support.dropLast.length) _]
    by_cases hk1 : k + 1 < p.length
    · rw [hlen, Nat.mod_eq_of_lt hk1]; exact p.adj_getVert_succ hk'
    · have hk_eq : k + 1 = p.length := by omega
      rw [hlen, hk_eq, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
      have hadj := p.adj_getVert_succ hk'
      rwa [hk_eq, p.getVert_length] at hadj

@[simp, grind =] lemma ofWalkCycle_verts {s : V} {p : G.Walk s s} (hp : p.IsCycle) :
    (ofWalkCycle hp).verts = p.support.dropLast := by rfl

private def buildWalkFrom (c : PreCycle G) (h2 : 2 ≤ c.verts.length) :
    (m : ℕ) → (hm : m ≤ c.verts.length) →
      G.Walk (c.verts[m % c.verts.length]'(Nat.mod_lt _ c.length_pos)) (c.verts[0]'c.length_pos)
  | m, _ =>
    if hlt : m < c.verts.length then
      have hm_mod : m % c.verts.length = m := Nat.mod_eq_of_lt hlt
      have hadj : G.Adj (c.verts[m % c.verts.length]'(Nat.mod_lt _ c.length_pos))
          (c.verts[(m + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
        simpa only [hm_mod] using c.adj_cyclic h2 ⟨m, hlt⟩
      SimpleGraph.Walk.cons hadj (buildWalkFrom c h2 (m + 1) hlt)
    else
      have hmod0 : m % c.verts.length = 0 := by rw [show m = c.verts.length by omega, Nat.mod_self]
      (SimpleGraph.Walk.nil : G.Walk (c.verts[0]'c.length_pos) (c.verts[0]'c.length_pos)).copy
        (by simp [hmod0]) rfl
termination_by m _ => c.verts.length - m

private lemma support_buildWalkFrom (c : PreCycle G) (h2 : 2 ≤ c.verts.length)
    (m : ℕ) (hm : m ≤ c.verts.length) :
    (buildWalkFrom c h2 m hm).support = c.verts.drop m ++ [c.verts[0]'c.length_pos] := by
  unfold buildWalkFrom; split_ifs with hlt
  · rw [SimpleGraph.Walk.support_cons, support_buildWalkFrom c h2 (m + 1) hlt]
    simp only [Nat.mod_eq_of_lt hlt]; rw [← List.cons_append, List.drop_eq_getElem_cons hlt]
  · obtain rfl : m = c.verts.length := by omega
    simp

/-- Every `PreCycle` with `3 ≤ c.verts.length` comes from a closed walk satisfying `IsCycle`. -/
theorem exists_walk_isCycle (c : PreCycle G) (h3 : 3 ≤ c.verts.length) :
    ∃ (s : V) (p : G.Walk s s) (hp : p.IsCycle), ofWalkCycle hp = c := by
  have h2 : 2 ≤ c.verts.length := by omega
  let s : V := c.verts[0]'c.length_pos
  let w0 := buildWalkFrom c h2 0 (Nat.zero_le _)
  have hs0 : c.verts[0 % c.verts.length]'(Nat.mod_lt _ c.length_pos) = s := by simp [s]
  let p : G.Walk s s := w0.copy hs0 rfl
  have hsupp : p.support = c.verts ++ [s] := by
    rw [SimpleGraph.Walk.support_copy w0 hs0 rfl, support_buildWalkFrom]; simp [s]
  have hlen : p.length = c.verts.length := by
    have hs := SimpleGraph.Walk.length_support p
    rw [hsupp, List.length_append, List.length_singleton] at hs; omega
  have hnotnil : ¬ p.Nil := by rw [← SimpleGraph.Walk.length_eq_zero_iff]; omega
  have hp : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length]
    refine ⟨?_, by omega⟩
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_dropLast hnotnil, hsupp,
      List.dropLast_concat]
    exact c.nodup
  exact ⟨s, p, hp, ext (by rw [ofWalkCycle_verts, hsupp, List.dropLast_concat])⟩

/-- Dihedral equivalence of rooted cycles up to cyclic rotation and reversal. -/
def DihedralEquiv (c₁ c₂ : PreCycle G) : Prop :=
  c₁.verts ~r c₂.verts ∨ c₁.verts.reverse ~r c₂.verts

lemma dihedralEquiv_def (c₁ c₂ : PreCycle G) :
    DihedralEquiv c₁ c₂ = (c₁.verts ~r c₂.verts ∨ c₁.verts.reverse ~r c₂.verts) := by rfl

@[simp, grind =] lemma dihedralEquiv_iff {c₁ c₂ : PreCycle G} :
    DihedralEquiv c₁ c₂ ↔ c₁.verts ~r c₂.verts ∨ c₁.verts.reverse ~r c₂.verts := by rfl

theorem DihedralEquiv.refl (c : PreCycle G) : DihedralEquiv c c :=
  Or.inl (List.IsRotated.refl c.verts)

theorem DihedralEquiv.symm {c₁ c₂ : PreCycle G} (h : DihedralEquiv c₁ c₂) :
    DihedralEquiv c₂ c₁ :=
  h.elim (fun hr ↦ Or.inl hr.symm) fun hr ↦ Or.inr (List.isRotated_reverse_comm_iff.mp hr).symm

theorem DihedralEquiv.trans {c₁ c₂ c₃ : PreCycle G} (h₁₂ : DihedralEquiv c₁ c₂)
    (h₂₃ : DihedralEquiv c₂ c₃) : DihedralEquiv c₁ c₃ := by
  rcases h₁₂ with h₁₂ | h₁₂ <;> rcases h₂₃ with h₂₃ | h₂₃
  · exact Or.inl (h₁₂.trans h₂₃)
  · exact Or.inr ((List.isRotated_reverse_iff.mpr h₁₂).trans h₂₃)
  · exact Or.inr (h₁₂.trans h₂₃)
  · exact Or.inl ((List.isRotated_reverse_comm_iff.mp h₁₂).trans h₂₃)

/-- Setoid identifying `PreCycle`s up to cyclic rotation and reversal. -/
instance dihedralSetoid (G : SimpleGraph V) : Setoid (PreCycle G) where
  r := DihedralEquiv
  iseqv := ⟨DihedralEquiv.refl, DihedralEquiv.symm, DihedralEquiv.trans⟩

@[simp, grind =] lemma equiv_iff_dihedralEquiv {c₁ c₂ : PreCycle G} :
    (c₁ ≈ c₂) ↔ DihedralEquiv c₁ c₂ := by rfl

/-- Computable equality decision procedure on `PreCycle G`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (PreCycle G) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.verts = c₂.verts) PreCycle.ext_iff.symm

/-- Computable decision procedure for `DihedralEquiv`. -/
instance instDecidableDihedralEquiv [DecidableEq V] (c₁ c₂ : PreCycle G) :
    Decidable (DihedralEquiv c₁ c₂) :=
  decidable_of_iff _ dihedralEquiv_iff.symm

/-- Computable decision procedure for `dihedralSetoid` equivalence. -/
instance instDecidableEquiv [DecidableEq V] (c₁ c₂ : PreCycle G) : Decidable (c₁ ≈ c₂) :=
  decidable_of_iff (DihedralEquiv c₁ c₂) equiv_iff_dihedralEquiv.symm

/-- Computable `Fintype` instance on `PreCycle G` for a finite graph `G`. -/
instance instFintype [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Fintype (PreCycle G) :=
  let validLists :=
    ((Finset.univ : Finset (Sigma fun k : Fin (Fintype.card V + 1) ↦ Fin k.1 → V)).image
      fun p ↦ List.ofFn p.2).filter fun l ↦
      ∃ hne : l ≠ [], l.Nodup ∧ (2 ≤ l.length → ∀ k : Fin l.length,
        G.Adj (l[k.1]) (l[(k.1 + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))))
  { elems := validLists.attach.image fun ⟨l, hl⟩ ↦
      let hv := (Finset.mem_filter.mp hl).2; ⟨l, hv.1, hv.2.1, hv.2.2⟩
    complete := fun c ↦ by
      rw [Finset.mem_image]
      have hmem : c.verts ∈ validLists := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨⟨⟨c.verts.length, Nat.lt_succ_of_le c.nodup.length_le_card⟩,
          fun i ↦ c.verts[i.1]⟩, Finset.mem_univ _, List.ofFn_getElem⟩,
          ⟨c.verts_ne_nil, c.nodup, c.adj_cyclic⟩⟩
      exact ⟨⟨c.verts, hmem⟩, Finset.mem_attach _ _, PreCycle.ext rfl⟩ }

/-- Finite set of undirected edges traversed by a rooted cycle `c`. -/
def edgeFinset [DecidableEq V] (c : PreCycle G) : Finset (Sym2 V) :=
  if c.verts.length ≤ 1 then ∅
  else (List.ofFn fun k : Fin c.verts.length ↦
    s(c.verts[k.1], c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))).toFinset

lemma edgeFinset_def [DecidableEq V] (c : PreCycle G) :
    c.edgeFinset = if c.verts.length ≤ 1 then ∅ else (List.ofFn fun k : Fin c.verts.length ↦
      s(c.verts[k.1],
        c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))).toFinset := by rfl

/-- Dihedrally equivalent `PreCycle`s visit the same vertex `Finset`. -/
theorem toFinset_eq_of_equiv [DecidableEq V] {c₁ c₂ : PreCycle G} (h : c₁ ≈ c₂) :
    c₁.verts.toFinset = c₂.verts.toFinset := by
  ext x; rw [List.mem_toFinset, List.mem_toFinset]
  exact (equiv_iff_dihedralEquiv.mp h).elim (·.mem_iff) fun hr ↦ by simpa using hr.mem_iff

/-- Dihedrally equivalent `PreCycle`s traverse the same undirected `edgeFinset`. -/
theorem edgeFinset_eq_of_equiv [DecidableEq V] {c₁ c₂ : PreCycle G} (h : c₁ ≈ c₂) :
    c₁.edgeFinset = c₂.edgeFinset := by
  have hcs : ∀ c : PreCycle G,
      c.edgeFinset = (cyclicSteps (fun u v : V ↦ s(u, v)) c.verts).toFinset := fun c ↦ by
    rw [edgeFinset_def]; unfold cyclicSteps; split_ifs <;> simp
  rw [hcs c₁, hcs c₂]
  have hp := cyclicSteps_perm_of_dihedral (fun u v : V ↦ s(u, v)) (fun _ _ ↦ Sym2.eq_swap)
    (equiv_iff_dihedralEquiv.mp h)
  ext e; simp [hp.mem_iff]

/-- Symmetrized travel time of a rooted cycle `c`, invariant under dihedral equivalence. -/
noncomputable def symmTravelTime (t : V → V → ℝ) (c : PreCycle G) : ℝ :=
  if c.verts.length ≤ 1 then 0
  else ∑ k : Fin c.verts.length,
    (t (c.verts[k.1]) (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) +
      t (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) (c.verts[k.1])) / 2

lemma symmTravelTime_def (t : V → V → ℝ) (c : PreCycle G) :
    c.symmTravelTime t = if c.verts.length ≤ 1 then 0 else ∑ k : Fin c.verts.length,
      (t (c.verts[k.1]) (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) +
        t (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))
          (c.verts[k.1])) / 2 := by rfl

@[simp, grind =] lemma symmTravelTime_singleton (t : V → V → ℝ) (G : SimpleGraph V) (s : V) :
    (singleton G s).symmTravelTime t = 0 := by simp [symmTravelTime, singleton]

@[simp, grind =] lemma symmTravelTime_twoCycle (t : V → V → ℝ) {u v : V} (hadj : G.Adj u v) :
    (twoCycle hadj).symmTravelTime t = t u v + t v u := by
  rw [symmTravelTime_def, ite_eq_right_iff.mpr (by simp [twoCycle]), ← List.sum_ofFn]
  have hof : (List.ofFn fun k : Fin (twoCycle hadj).verts.length ↦
      (t ((twoCycle hadj).verts[k.1])
        ((twoCycle hadj).verts[(k.1 + 1) % (twoCycle hadj).verts.length]'(Nat.mod_lt _
          (twoCycle hadj).length_pos)) +
        t ((twoCycle hadj).verts[(k.1 + 1) % (twoCycle hadj).verts.length]'(Nat.mod_lt _
          (twoCycle hadj).length_pos))
          ((twoCycle hadj).verts[k.1])) / 2) = [(t u v + t v u) / 2, (t v u + t u v) / 2] := by
    refine List.ext_getElem (by simp [twoCycle]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn, twoCycle_verts]
    rcases i with _ | _ | _ <;> [simp; simp; exact absurd hi2 (by simp)]
  rw [hof]
  simp
  ring

/-- Dihedrally equivalent `PreCycle`s have identical symmetrized travel time. -/
theorem symmTravelTime_eq_of_equiv (t : V → V → ℝ) {c₁ c₂ : PreCycle G} (h : c₁ ≈ c₂) :
    c₁.symmTravelTime t = c₂.symmTravelTime t := by
  have hcs : ∀ c : PreCycle G, c.symmTravelTime t =
      (cyclicSteps (fun u v : V ↦ (t u v + t v u) / 2) c.verts).sum := fun c ↦ by
    rw [symmTravelTime_def]; unfold cyclicSteps; split_ifs
    · simp
    · exact List.sum_ofFn.symm
  rw [hcs c₁, hcs c₂]
  exact (cyclicSteps_perm_of_dihedral (fun u v : V ↦ (t u v + t v u) / 2) (fun _ _ ↦ by ring)
    (equiv_iff_dihedralEquiv.mp h)).sum_eq

end PreCycle

/-- Undirected elementary cycle in `G`, quotienting `PreCycle G` by dihedral rotation and
reversal (supporting singleton loops, 2-cycles, and simple cycles of length at least `3`). -/
@[expose] def ElementaryCycle {V : Type*} (G : SimpleGraph V) : Type _ :=
  Quotient (PreCycle.dihedralSetoid G)

namespace ElementaryCycle
variable {V : Type*} {G : SimpleGraph V}

/-- Quotient projection sending a rooted `PreCycle G` to its undirected `ElementaryCycle G`. -/
def mk (c : PreCycle G) : ElementaryCycle G := Quotient.mk (PreCycle.dihedralSetoid G) c

lemma mk_def (c : PreCycle G) : mk c = Quotient.mk (PreCycle.dihedralSetoid G) c := by rfl

/-- Two rooted `PreCycle`s induce the same `ElementaryCycle` iff dihedrally equivalent. -/
@[simp, grind =] theorem mk_eq_mk_iff {c₁ c₂ : PreCycle G} :
    mk c₁ = mk c₂ ↔ c₁.DihedralEquiv c₂ :=
  Quotient.eq (r := PreCycle.dihedralSetoid G)

/-- Surjectivity eliminator representing any `C : ElementaryCycle G` as `mk c`. -/
theorem exists_rep (C : ElementaryCycle G) : ∃ c : PreCycle G, mk c = C := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep C; exact ⟨c, rfl⟩

/-- Singleton (loop) undirected cycle `(s)` on vertex `s`. -/
def singleton (G : SimpleGraph V) (s : V) : ElementaryCycle G := mk (PreCycle.singleton G s)

lemma singleton_def (G : SimpleGraph V) (s : V) :
    singleton G s = mk (PreCycle.singleton G s) := by rfl

/-- Two-node undirected cycle `(u, v, u)` along an edge `G.Adj u v`. -/
def twoCycle {u v : V} (hadj : G.Adj u v) : ElementaryCycle G := mk (PreCycle.twoCycle hadj)

lemma twoCycle_def {u v : V} (hadj : G.Adj u v) :
    twoCycle hadj = mk (PreCycle.twoCycle hadj) := by rfl

/-- Orientation reversal of a 2-node cycle yields the same undirected `ElementaryCycle`. -/
theorem twoCycle_comm {u v : V} (hadj : G.Adj u v) : twoCycle hadj = twoCycle hadj.symm := by
  rw [twoCycle_def, twoCycle_def, mk_eq_mk_iff, PreCycle.dihedralEquiv_iff]
  exact Or.inr (by simpa using List.IsRotated.refl [v, u])

/-- Undirected `ElementaryCycle` induced by a closed simple walk `p` with `p.IsCycle`. -/
def ofWalkCycle {s : V} {p : G.Walk s s} (hp : p.IsCycle) : ElementaryCycle G :=
  mk (PreCycle.ofWalkCycle hp)

lemma ofWalkCycle_def {s : V} {p : G.Walk s s} (hp : p.IsCycle) :
    ofWalkCycle hp = mk (PreCycle.ofWalkCycle hp) := by rfl

/-- Computable `DecidableEq` instance on `ElementaryCycle G`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (ElementaryCycle G) :=
  inferInstanceAs (DecidableEq (Quotient (PreCycle.dihedralSetoid G)))

/-- Computable `Fintype` instance on `ElementaryCycle G` for a finite graph `G`. -/
instance instFintype [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Fintype (ElementaryCycle G) :=
  inferInstanceAs (Fintype (Quotient (PreCycle.dihedralSetoid G)))

/-- Finite set of vertices visited by an undirected elementary cycle `C`. -/
def nodes [DecidableEq V] (C : ElementaryCycle G) : Finset V :=
  Quotient.liftOn C (fun c ↦ c.verts.toFinset) fun _ _ h ↦ PreCycle.toFinset_eq_of_equiv h

lemma nodes_def [DecidableEq V] (C : ElementaryCycle G) :
    C.nodes = Quotient.liftOn C (fun c ↦ c.verts.toFinset)
      (fun _ _ h ↦ PreCycle.toFinset_eq_of_equiv h) := by rfl

@[simp, grind =] lemma nodes_mk [DecidableEq V] (c : PreCycle G) :
    (mk c).nodes = c.verts.toFinset := by rw [nodes_def, mk_def]; rfl

@[grind =] lemma mem_nodes_mk [DecidableEq V] {v : V} {c : PreCycle G} :
    v ∈ (mk c).nodes ↔ v ∈ c.verts := by rw [nodes_mk, List.mem_toFinset]

@[grind =] lemma card_nodes_mk [DecidableEq V] (c : PreCycle G) :
    (mk c).nodes.card = c.verts.length := by rw [nodes_mk, List.toFinset_card_of_nodup c.nodup]

@[simp, grind =] lemma nodes_singleton [DecidableEq V] (G : SimpleGraph V) (s : V) :
    (singleton G s).nodes = {s} := by rw [singleton_def, nodes_mk, PreCycle.singleton_verts]; simp

@[simp, grind =] lemma nodes_twoCycle [DecidableEq V] {u v : V} (hadj : G.Adj u v) :
    (twoCycle hadj).nodes = {u, v} := by
  rw [twoCycle_def, nodes_mk, PreCycle.twoCycle_verts]; ext x; simp

@[simp, grind =] lemma nodes_ofWalkCycle [DecidableEq V] {s : V} {p : G.Walk s s}
    (hp : p.IsCycle) : (ofWalkCycle hp).nodes = p.support.toFinset := by
  rw [ofWalkCycle_def, nodes_mk, PreCycle.ofWalkCycle_verts]
  have hcat : p.support = p.support.dropLast ++ [s] := by
    conv_lhs => rw [← List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil p)]
    simp [SimpleGraph.Walk.getLast_support]
  ext x; rw [List.mem_toFinset, List.mem_toFinset]
  conv_rhs => rw [hcat]
  rw [List.mem_append, List.mem_singleton]
  refine ⟨Or.inl, fun hx ↦ ?_⟩
  rcases hx with hx | rfl
  · exact hx
  · have hlen : 0 < p.support.dropLast.length := by
      rw [List.length_dropLast, SimpleGraph.Walk.length_support]
      have := hp.three_le_length; omega
    have h0 : p.support.dropLast[0]'hlen = x := by
      rw [List.getElem_dropLast, ← List.head_eq_getElem_zero]
      exact SimpleGraph.Walk.head_support p
    have hmem : p.support.dropLast[0]'hlen ∈ p.support.dropLast := List.getElem_mem hlen
    rwa [h0] at hmem

@[grind =] lemma card_nodes_ofWalkCycle [DecidableEq V] {s : V} {p : G.Walk s s}
    (hp : p.IsCycle) : (ofWalkCycle hp).nodes.card = p.length := by
  rw [ofWalkCycle_def, card_nodes_mk, PreCycle.ofWalkCycle_verts, List.length_dropLast,
    SimpleGraph.Walk.length_support]; omega

/-- Every undirected elementary cycle visits at least one vertex. -/
theorem nodes_nonempty [DecidableEq V] (C : ElementaryCycle G) : C.nodes.Nonempty := by
  obtain ⟨c, rfl⟩ := C.exists_rep; rw [nodes_mk, List.toFinset_nonempty_iff]; exact c.verts_ne_nil

/-- Every undirected elementary cycle satisfies `1 ≤ C.nodes.card`. -/
theorem one_le_card_nodes [DecidableEq V] (C : ElementaryCycle G) : 1 ≤ C.nodes.card :=
  Finset.card_pos.mpr C.nodes_nonempty

/-- Every elementary cycle with `3 ≤ C.nodes.card` arises from `SimpleGraph.Walk.IsCycle`. -/
theorem exists_walk_isCycle_of_three_le_card [DecidableEq V] (C : ElementaryCycle G)
    (h3 : 3 ≤ C.nodes.card) :
    ∃ (s : V) (p : G.Walk s s) (hp : p.IsCycle), ofWalkCycle hp = C := by
  obtain ⟨c, rfl⟩ := C.exists_rep; rw [card_nodes_mk] at h3
  obtain ⟨s, p, hp, hc⟩ := c.exists_walk_isCycle h3
  exact ⟨s, p, hp, by rw [ofWalkCycle_def, hc]⟩

/-- Finite set of undirected edges traversed by an elementary cycle `C`. -/
def edgeSet [DecidableEq V] (C : ElementaryCycle G) : Finset (Sym2 V) :=
  Quotient.liftOn C PreCycle.edgeFinset fun _ _ h ↦ PreCycle.edgeFinset_eq_of_equiv h

lemma edgeSet_def [DecidableEq V] (C : ElementaryCycle G) :
    C.edgeSet = Quotient.liftOn C PreCycle.edgeFinset
      (fun _ _ h ↦ PreCycle.edgeFinset_eq_of_equiv h) := by rfl

@[simp, grind =] lemma edgeSet_mk [DecidableEq V] (c : PreCycle G) :
    (mk c).edgeSet = c.edgeFinset := by rw [edgeSet_def, mk_def]; rfl

@[simp, grind =] lemma edgeSet_singleton [DecidableEq V] (G : SimpleGraph V) (s : V) :
    (singleton G s).edgeSet = ∅ := by
  rw [singleton_def, edgeSet_mk]; simp [PreCycle.edgeFinset, PreCycle.singleton]

@[simp, grind =] lemma edgeSet_twoCycle [DecidableEq V] {u v : V} (hadj : G.Adj u v) :
    (twoCycle hadj).edgeSet = {s(u, v)} := by
  rw [twoCycle_def, edgeSet_mk]
  ext e; simp [PreCycle.edgeFinset, PreCycle.twoCycle, List.ofFn_succ, Sym2.eq_swap]

/-- Every edge in `C.edgeSet` is an edge of `G`. -/
theorem edgeSet_subset_graph_edgeSet [DecidableEq V] (C : ElementaryCycle G)
    {e : Sym2 V} (he : e ∈ C.edgeSet) : e ∈ G.edgeSet := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  rw [edgeSet_mk, PreCycle.edgeFinset_def] at he
  split_ifs at he with hl
  · simp at he
  · rw [List.mem_toFinset, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he; rw [SimpleGraph.mem_edgeSet]; exact c.adj_cyclic (by omega) k

/-- Both endpoints of any edge `s(u, v) ∈ C.edgeSet` belong to `C.nodes`. -/
theorem mem_nodes_of_mem_edgeSet [DecidableEq V] {C : ElementaryCycle G} {u v : V}
    (he : s(u, v) ∈ C.edgeSet) : u ∈ C.nodes ∧ v ∈ C.nodes := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  rw [edgeSet_mk, PreCycle.edgeFinset_def] at he
  split_ifs at he with hl
  · simp at he
  · rw [List.mem_toFinset, List.mem_ofFn] at he
    obtain ⟨k, hk⟩ := he
    have hk_eq := Sym2.eq_iff.mp hk.symm
    have hmem1 : c.verts[k.1] ∈ (mk c).nodes := mem_nodes_mk.mpr (List.getElem_mem k.2)
    have hmem2 : c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos) ∈ (mk c).nodes :=
      mem_nodes_mk.mpr (List.getElem_mem _)
    rcases hk_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hmem1, hmem2⟩
    · exact ⟨hmem2, hmem1⟩

/-- Total travel time $t(C)$ around an undirected elementary cycle `C`. -/
noncomputable def travelTime (t : V → V → ℝ) (C : ElementaryCycle G) : ℝ :=
  Quotient.liftOn C (PreCycle.symmTravelTime t)
    fun _ _ h ↦ PreCycle.symmTravelTime_eq_of_equiv t h

lemma travelTime_def (t : V → V → ℝ) (C : ElementaryCycle G) :
    C.travelTime t = Quotient.liftOn C (PreCycle.symmTravelTime t)
      (fun _ _ h ↦ PreCycle.symmTravelTime_eq_of_equiv t h) := by rfl

@[simp, grind =] lemma travelTime_mk (t : V → V → ℝ) (c : PreCycle G) :
    (mk c).travelTime t = c.symmTravelTime t := by rw [travelTime_def, mk_def]; rfl

@[simp, grind =] lemma travelTime_singleton (t : V → V → ℝ) (G : SimpleGraph V) (s : V) :
    (singleton G s).travelTime t = 0 := by
  rw [singleton_def, travelTime_mk, PreCycle.symmTravelTime_singleton]

@[simp, grind =] lemma travelTime_twoCycle (t : V → V → ℝ) {u v : V} (hadj : G.Adj u v) :
    (twoCycle hadj).travelTime t = t u v + t v u := by
  rw [twoCycle_def, travelTime_mk, PreCycle.symmTravelTime_twoCycle]

/-- Under symmetric travel times, a 2-node cycle `(u, v, u)` has travel time `2 * t u v`. -/
theorem travelTime_twoCycle_of_symm {t : V → V → ℝ} (ht : ∀ x y, t x y = t y x)
    {u v : V} (hadj : G.Adj u v) : (twoCycle hadj).travelTime t = 2 * t u v := by
  rw [travelTime_twoCycle, ht v u]; ring

/-- Under symmetric travel times, `(mk c).travelTime t` equals `0` on singletons and the cyclic
edge sum `∑ k, t (c.verts[k]) (c.verts[(k + 1) % L])` when `2 ≤ c.verts.length`. -/
theorem travelTime_mk_of_symm {t : V → V → ℝ} (ht : ∀ u v, t u v = t v u) (c : PreCycle G) :
    (mk c).travelTime t = if c.verts.length ≤ 1 then 0 else ∑ k : Fin c.verts.length,
      t (c.verts[k.1]) (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
  rw [travelTime_mk, PreCycle.symmTravelTime_def]; split_ifs with hl
  · rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : (k.1 + 1) % c.verts.length < c.verts.length := Nat.mod_lt _ c.length_pos
    rw [ht (c.verts[(k.1 + 1) % c.verts.length]'hidx) (c.verts[k.1])]; ring

/-- Cycle travel time is nonnegative whenever edge travel times are nonnegative on `G.Adj`. -/
theorem travelTime_nonneg {t : V → V → ℝ} (ht : ∀ u v, G.Adj u v → 0 ≤ t u v)
    (C : ElementaryCycle G) : 0 ≤ C.travelTime t := by
  obtain ⟨c, rfl⟩ := C.exists_rep; rw [travelTime_mk, PreCycle.symmTravelTime_def]
  split_ifs with hl
  · exact le_rfl
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    have hadj := c.adj_cyclic (by omega) k; linarith [ht _ _ hadj, ht _ _ hadj.symm]

/-- Under unit travel times `t = 1`, every cycle with `2 ≤ C.nodes.card` has travel time
`(C.nodes.card : ℝ)`. -/
theorem travelTime_const_one_eq_card_of_two_le [DecidableEq V] (C : ElementaryCycle G)
    (h2 : 2 ≤ C.nodes.card) : C.travelTime (fun _ _ ↦ 1) = (C.nodes.card : ℝ) := by
  obtain ⟨c, rfl⟩ := C.exists_rep; rw [card_nodes_mk] at h2 ⊢
  rw [travelTime_mk_of_symm (fun _ _ ↦ rfl)]; split_ifs <;> [omega; simp]

/-- Under unit travel times `t = 1`, every elementary cycle satisfies `travelTime ≤ card`. -/
theorem travelTime_const_one_le_card [DecidableEq V] (C : ElementaryCycle G) :
    C.travelTime (fun _ _ ↦ 1) ≤ (C.nodes.card : ℝ) := by
  by_cases h2 : 2 ≤ C.nodes.card
  · exact (travelTime_const_one_eq_card_of_two_le C h2).le
  · obtain ⟨c, rfl⟩ := C.exists_rep; rw [card_nodes_mk] at h2 ⊢
    rw [travelTime_mk, PreCycle.symmTravelTime_def]
    split_ifs <;> [exact Nat.cast_nonneg _; omega]

/-- Critical time $q(C) = \min_{i \in V(C)} q_i$ of an undirected elementary cycle `C`. -/
def critTime [DecidableEq V] (q : V → ℝ) (C : ElementaryCycle G) : ℝ :=
  C.nodes.inf' C.nodes_nonempty q

lemma critTime_def [DecidableEq V] (q : V → ℝ) (C : ElementaryCycle G) :
    C.critTime q = C.nodes.inf' C.nodes_nonempty q := by rfl

/-- `C.critTime q` is bounded above by `q i` for every `i ∈ C.nodes`. -/
theorem critTime_le_of_mem [DecidableEq V] (q : V → ℝ) {C : ElementaryCycle G} {i : V}
    (hi : i ∈ C.nodes) : C.critTime q ≤ q i := by rw [critTime_def]; exact Finset.inf'_le q hi

@[simp, grind =] theorem le_critTime_iff [DecidableEq V] {q : V → ℝ} {C : ElementaryCycle G}
    {b : ℝ} : b ≤ C.critTime q ↔ ∀ i ∈ C.nodes, b ≤ q i := by
  rw [critTime_def, Finset.le_inf'_iff]

theorem critTime_le_iff [DecidableEq V] {q : V → ℝ} {C : ElementaryCycle G} {b : ℝ} :
    C.critTime q ≤ b ↔ ∃ i ∈ C.nodes, q i ≤ b := by rw [critTime_def, Finset.inf'_le_iff]

/-- Every cycle attains its critical time at some vertex `i ∈ C.nodes`. -/
theorem exists_mem_nodes_critTime_eq [DecidableEq V] (q : V → ℝ) (C : ElementaryCycle G) :
    ∃ i ∈ C.nodes, q i = C.critTime q := by
  rw [critTime_def]
  obtain ⟨i, hi, hle⟩ := Finset.exists_mem_eq_inf' C.nodes_nonempty q
  exact ⟨i, hi, hle.symm⟩

/-- Strictly positive node critical times imply `0 < C.critTime q`. -/
theorem critTime_pos [DecidableEq V] {q : V → ℝ} (hq : ∀ i, 0 < q i) (C : ElementaryCycle G) :
    0 < C.critTime q := by
  obtain ⟨i, _, hi_eq⟩ := C.exists_mem_nodes_critTime_eq q; exact hi_eq ▸ hq i

@[simp, grind =] lemma critTime_singleton [DecidableEq V] (q : V → ℝ) (G : SimpleGraph V)
    (s : V) : (singleton G s).critTime q = q s := by
  apply le_antisymm (critTime_le_of_mem q (by simp)); rw [le_critTime_iff]; simp

@[simp, grind =] lemma critTime_twoCycle [DecidableEq V] (q : V → ℝ) {u v : V}
    (hadj : G.Adj u v) : (twoCycle hadj).critTime q = min (q u) (q v) := by
  apply le_antisymm (le_min (critTime_le_of_mem q (by simp)) (critTime_le_of_mem q (by simp)))
  rw [le_critTime_iff]; intro i hi
  rw [nodes_twoCycle, Finset.mem_insert, Finset.mem_singleton] at hi
  exact hi.elim (fun h ↦ h ▸ min_le_left _ _) fun h ↦ h ▸ min_le_right _ _

/-- Length feasibility $t(C) \le q(C)$ of an undirected elementary cycle `C`. -/
def IsLengthFeasible [DecidableEq V] (t : V → V → ℝ) (q : V → ℝ) (C : ElementaryCycle G) : Prop :=
  C.travelTime t ≤ C.critTime q

lemma isLengthFeasible_def [DecidableEq V] (t : V → V → ℝ) (q : V → ℝ) (C : ElementaryCycle G) :
    C.IsLengthFeasible t q = (C.travelTime t ≤ C.critTime q) := by rfl

@[simp, grind =] lemma isLengthFeasible_iff [DecidableEq V] {t : V → V → ℝ} {q : V → ℝ}
    {C : ElementaryCycle G} : C.IsLengthFeasible t q ↔ C.travelTime t ≤ C.critTime q := by rfl

theorem isLengthFeasible_iff_forall_mem [DecidableEq V] {t : V → V → ℝ} {q : V → ℝ}
    {C : ElementaryCycle G} : C.IsLengthFeasible t q ↔ ∀ i ∈ C.nodes, C.travelTime t ≤ q i := by
  rw [isLengthFeasible_iff, le_critTime_iff]

/-- Singleton loop `(s)` is length-feasible whenever `0 ≤ q s`. -/
theorem isLengthFeasible_singleton [DecidableEq V] (t : V → V → ℝ) {q : V → ℝ}
    (G : SimpleGraph V) {s : V} (hq : 0 ≤ q s) : (singleton G s).IsLengthFeasible t q := by
  rw [isLengthFeasible_iff, travelTime_singleton, critTime_singleton]; exact hq

end ElementaryCycle

/-! ### 2. Feasible Cycles ($\Omega$), Incidence, Pricing, and Cycle Partitions -/

/-- Type $\Omega$ of length-feasible undirected elementary cycles in `G`. -/
abbrev FeasibleCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ)
    (q : V → ℝ) : Type _ := {C : ElementaryCycle G // C.IsLengthFeasible t q}

namespace FeasibleCycle
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}

/-- `DecidableEq` instance on `FeasibleCycle G t q`. -/
instance instDecidableEq : DecidableEq (FeasibleCycle G t q) := Subtype.instDecidableEq

/-- Finite enumeration of $\Omega = \mathrm{FeasibleCycle}\, G\, t\, q$ on a finite vertex set. -/
noncomputable instance instFintype [Fintype V] : Fintype (FeasibleCycle G t q) := by
  classical exact Subtype.fintype (fun C : ElementaryCycle G ↦ C.IsLengthFeasible t q)

/-- Singleton feasible cycle `(s)` in $\Omega$ when `0 ≤ q s`. -/
def singleton (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ) (s : V) (hq : 0 ≤ q s) :
    FeasibleCycle G t q :=
  ⟨ElementaryCycle.singleton G s, ElementaryCycle.isLengthFeasible_singleton t G hq⟩

lemma singleton_def (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ) (s : V) (hq : 0 ≤ q s) :
    singleton G t q s hq =
      ⟨ElementaryCycle.singleton G s, ElementaryCycle.isLengthFeasible_singleton t G hq⟩ := by rfl

@[simp, grind =] lemma singleton_val (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ) (s : V)
    (hq : 0 ≤ q s) : (singleton G t q s hq).1 = ElementaryCycle.singleton G s := by rfl

theorem singleton_injective {hq : ∀ i : V, 0 ≤ q i} :
    Function.Injective (fun i : V ↦ singleton G t q i (hq i)) := fun i j hij ↦ by
  simpa using congrArg (fun C : FeasibleCycle G t q ↦ C.1.nodes) hij

end FeasibleCycle

section IncidenceAndPartitions
variable {V : Type*} [DecidableEq V]

/-- Node-cycle binary incidence coefficient $a_i^C \in \{0, 1\}$. -/
def cycleIncidence {G : SimpleGraph V} (i : V) (C : ElementaryCycle G) : ℝ :=
  if i ∈ C.nodes then 1 else 0

lemma cycleIncidence_def {G : SimpleGraph V} (i : V) (C : ElementaryCycle G) :
    cycleIncidence i C = if i ∈ C.nodes then 1 else 0 := by rfl

@[simp, grind =] lemma cycleIncidence_apply {G : SimpleGraph V} (i : V) (C : ElementaryCycle G) :
    cycleIncidence i C = if i ∈ C.nodes then 1 else 0 := by rfl

lemma cycleIncidence_of_mem {G : SimpleGraph V} {i : V} {C : ElementaryCycle G}
    (hi : i ∈ C.nodes) : cycleIncidence i C = 1 := by
  rw [cycleIncidence_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

lemma cycleIncidence_of_notMem {G : SimpleGraph V} {i : V} {C : ElementaryCycle G}
    (hi : i ∉ C.nodes) : cycleIncidence i C = 0 := by
  rw [cycleIncidence_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

theorem cycleIncidence_nonneg {G : SimpleGraph V} (i : V) (C : ElementaryCycle G) :
    0 ≤ cycleIncidence i C := by rw [cycleIncidence_apply]; split_ifs <;> norm_num

theorem cycleIncidence_le_one {G : SimpleGraph V} (i : V) (C : ElementaryCycle G) :
    cycleIncidence i C ≤ 1 := by rw [cycleIncidence_apply]; split_ifs <;> norm_num

/-- Sum of node weights $\sum_{i \in V(C)} \pi_i$ collected along an elementary cycle `C`. -/
def cycleWeight {G : SimpleGraph V} (π : V → ℝ) (C : ElementaryCycle G) : ℝ :=
  ∑ i ∈ C.nodes, π i

lemma cycleWeight_def {G : SimpleGraph V} (π : V → ℝ) (C : ElementaryCycle G) :
    cycleWeight π C = ∑ i ∈ C.nodes, π i := by rfl

@[simp, grind =] lemma cycleWeight_apply {G : SimpleGraph V} (π : V → ℝ) (C : ElementaryCycle G) :
    cycleWeight π C = ∑ i ∈ C.nodes, π i := by rfl

/-- Pricing reduced cost $\overline{c}(C) = 1 - \sum_{i \in V(C)} \pi_i$ of cycle `C`. -/
def reducedCost {G : SimpleGraph V} (π : V → ℝ) (C : ElementaryCycle G) : ℝ :=
  1 - ∑ i ∈ C.nodes, π i

lemma reducedCost_def {G : SimpleGraph V} (π : V → ℝ) (C : ElementaryCycle G) :
    reducedCost π C = 1 - ∑ i ∈ C.nodes, π i := by rfl

@[simp, grind =] lemma reducedCost_apply {G : SimpleGraph V} (π : V → ℝ) (C : ElementaryCycle G) :
    reducedCost π C = 1 - ∑ i ∈ C.nodes, π i := by rfl

theorem reducedCost_eq_one_sub_cycleWeight {G : SimpleGraph V} (π : V → ℝ)
    (C : ElementaryCycle G) : reducedCost π C = 1 - cycleWeight π C := by
  rw [reducedCost_apply, cycleWeight_apply]

@[grind =] lemma reducedCost_singleton (π : V → ℝ) (G : SimpleGraph V) (s : V) :
    reducedCost π (ElementaryCycle.singleton G s) = 1 - π s := by simp [reducedCost_apply]

/-- Equality $\sum_{i \in V} a_i^C \pi_i = \sum_{i \in V(C)} \pi_i$ on a finite vertex set `V`. -/
theorem sum_cycleIncidence_mul [Fintype V] {G : SimpleGraph V} (π : V → ℝ)
    (C : ElementaryCycle G) : (∑ i : V, cycleIncidence i C * π i) = ∑ i ∈ C.nodes, π i := by
  simp [cycleIncidence_apply]

/-- Equality $\overline{c}(C) = 1 - \sum_{i \in V} a_i^C \pi_i = 1 - \sum_{i \in V(C)} \pi_i$. -/
theorem reducedCost_eq_one_sub_sum_incidence [Fintype V] {G : SimpleGraph V} (π : V → ℝ)
    (C : ElementaryCycle G) : reducedCost π C = 1 - ∑ i : V, cycleIncidence i C * π i := by
  rw [reducedCost_apply, sum_cycleIncidence_mul]

/-- Pricing optimality predicate for LCPCCP: `C ∈ Ω` minimizes `reducedCost π` over `Ω`. -/
def IsPricingOptimal (G : SimpleGraph V) (t : V → V → ℝ) (q π : V → ℝ)
    (C : FeasibleCycle G t q) : Prop :=
  ∀ C' : FeasibleCycle G t q, reducedCost π C.1 ≤ reducedCost π C'.1

lemma isPricingOptimal_def (G : SimpleGraph V) (t : V → V → ℝ) (q π : V → ℝ)
    (C : FeasibleCycle G t q) : IsPricingOptimal G t q π C =
      (∀ C' : FeasibleCycle G t q, reducedCost π C.1 ≤ reducedCost π C'.1) := by rfl

@[simp, grind =] lemma isPricingOptimal_iff {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ}
    {C : FeasibleCycle G t q} : IsPricingOptimal G t q π C ↔
      ∀ C' : FeasibleCycle G t q, reducedCost π C.1 ≤ reducedCost π C'.1 := by rfl

/-- Minimizing `reducedCost π` over `Ω` is equivalent to maximizing `cycleWeight π` over `Ω`. -/
theorem isPricingOptimal_iff_cycleWeight_ge {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ}
    {C : FeasibleCycle G t q} : IsPricingOptimal G t q π C ↔
      ∀ C' : FeasibleCycle G t q, cycleWeight π C'.1 ≤ cycleWeight π C.1 := by
  rw [isPricingOptimal_iff]; refine forall_congr' fun C' ↦ ?_
  rw [reducedCost_eq_one_sub_cycleWeight, reducedCost_eq_one_sub_cycleWeight]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Combinatorial cycle partition of `G` into pairwise vertex-disjoint feasible cycles covering
`Finset.univ`. -/
def IsCyclePartition [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (P : Finset (FeasibleCycle G t q)) : Prop :=
  (P : Set (FeasibleCycle G t q)).PairwiseDisjoint (fun C ↦ C.1.nodes) ∧
    P.biUnion (fun C ↦ C.1.nodes) = Finset.univ

lemma isCyclePartition_def [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (P : Finset (FeasibleCycle G t q)) : IsCyclePartition P =
      ((P : Set (FeasibleCycle G t q)).PairwiseDisjoint (fun C ↦ C.1.nodes) ∧
        P.biUnion (fun C ↦ C.1.nodes) = Finset.univ) := by rfl

@[simp, grind =] lemma isCyclePartition_iff [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {P : Finset (FeasibleCycle G t q)} : IsCyclePartition P ↔
      (P : Set (FeasibleCycle G t q)).PairwiseDisjoint (fun C ↦ C.1.nodes) ∧
        P.biUnion (fun C ↦ C.1.nodes) = Finset.univ := by rfl

/-- Pointwise unique-covering characterization of a combinatorial cycle partition. -/
theorem isCyclePartition_iff_existsUnique [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {P : Finset (FeasibleCycle G t q)} :
    IsCyclePartition P ↔ ∀ i : V, ∃! C : FeasibleCycle G t q, C ∈ P ∧ i ∈ C.1.nodes := by
  rw [isCyclePartition_iff]; constructor
  · rintro ⟨hdisj, hcov⟩ i
    obtain ⟨C, hCP, hiC⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ Finset.mem_univ i)
    refine ⟨C, ⟨hCP, hiC⟩, fun C' ⟨hC'P, hiC'⟩ ↦ ?_⟩
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hC'P hCP hne) hiC' hiC
  · intro hex
    refine ⟨fun C₁ hC₁ C₂ hC₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_, ?_⟩
    · obtain ⟨_, _, huniq⟩ := hex i
      exact hne ((huniq C₁ ⟨hC₁, hi₁⟩).trans (huniq C₂ ⟨hC₂, hi₂⟩).symm)
    · ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨C, ⟨hCP, hiC⟩, _⟩ := hex i; exact ⟨C, hCP, hiC⟩

/-- Singleton cycle partition `{singleton i | i : V}` when `∀ i, 0 ≤ q i`. -/
def singletonCyclePartition [Fintype V] (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ)
    (hq : ∀ i : V, 0 ≤ q i) : Finset (FeasibleCycle G t q) :=
  Finset.univ.image fun i : V ↦ FeasibleCycle.singleton G t q i (hq i)

/-- The singleton cycle family forms a valid `IsCyclePartition` of cardinality `Fintype.card V`. -/
theorem isCyclePartition_singletonCyclePartition [Fintype V] (G : SimpleGraph V)
    (t : V → V → ℝ) (q : V → ℝ) (hq : ∀ i : V, 0 ≤ q i) :
    IsCyclePartition (singletonCyclePartition G t q hq) ∧
      (singletonCyclePartition G t q hq).card = Fintype.card V := by
  refine ⟨isCyclePartition_iff_existsUnique.mpr fun i ↦ ?_, ?_⟩
  · refine ⟨FeasibleCycle.singleton G t q i (hq i), by simp [singletonCyclePartition],
      fun C ⟨hCP, hiC⟩ ↦ ?_⟩
    simp only [singletonCyclePartition, Finset.mem_image, Finset.mem_univ, true_and] at hCP
    obtain ⟨j, rfl⟩ := hCP
    simp only [FeasibleCycle.singleton_val, ElementaryCycle.nodes_singleton,
      Finset.mem_singleton] at hiC
    subst hiC; rfl
  · rw [singletonCyclePartition, Finset.card_image_of_injective _ FeasibleCycle.singleton_injective,
      Finset.card_univ]

/-- Whenever `∀ i, 0 < q i`, a feasible combinatorial cycle partition exists. -/
theorem exists_isCyclePartition [Fintype V] (G : SimpleGraph V) (t : V → V → ℝ)
    {q : V → ℝ} (hq : ∀ i : V, 0 < q i) :
    ∃ P : Finset (FeasibleCycle G t q), IsCyclePartition P :=
  ⟨singletonCyclePartition G t q (fun i ↦ (hq i).le),
    (isCyclePartition_singletonCyclePartition G t q (fun i ↦ (hq i).le)).1⟩

end IncidenceAndPartitions

end Papers.arxiv_2607_15837

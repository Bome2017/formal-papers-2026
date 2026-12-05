module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Guo, Mark Jerrum, "Approximate
   counting of vertices of 0/1 polytopes: a stronger hardness result", arXiv:2608.22290,
   https://arxiv.org/abs/2608.22290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
public import Mathlib.Combinatorics.SimpleGraph.Clique

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Bounded-Degree Conflict Graph for Positive 1-in-3-SAT-3

Constructs the `3 * m`-vertex conflict graph $G_0(\psi)$ for any formula $\psi$ satisfying
`PositiveOneInExactThreeSATThree.syntaxCheck ψ = true` (every clause has three distinct positive
variables and every variable occurs at most three times):

* Vertices are pairs `(j, a)` (`u = 3 * j + a` with `j < ψ.length` and `a < 3`), representing the
  local choice that the `a`-th variable of clause `j` is `true` and the other two are `false`.
* Two distinct vertices conflict iff they belong to the same clause or assign opposite Boolean
  values to a shared variable.
* Every vertex has degree at most `20` (`conflictDeg_le_twenty`), every independent set has size
  at most `ψ.length` (`card_le_of_isIndepSet_conflictGraph`), and the independent sets of size
  `ψ.length` are in exact bijection with exact-one satisfying assignments of $\psi$
  (`card_indepSet_eq_oneModelCount`).
* Both the unordered conflict edge list (`conflictEdges`) and the degree-equalizing dummy multiset
  (`conflictDummyList`, bringing every vertex to total degree `20`) are computable in deterministic
  polynomial time.
-/

public section

namespace Papers.arxiv_2608_22290

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped BigOperators

/-- Universal constant degree cap on the positive 1-in-3-SAT-3 conflict graph. -/
@[expose] def conflictMaxDeg : ℕ := 20

theorem conflictMaxDeg_eq : conflictMaxDeg = 20 := rfl

/-- The `a`-th variable occurring in clause `j` of a CNF formula `ψ`. -/
@[expose] def clauseVar (ψ : CNF ℕ) (j a : ℕ) : ℕ :=
  ((ψ.getD j []).getD a (0, true)).1

/-- Executable conflict relation between choice `(j₁, a₁)` and choice `(j₂, a₂)` in `ψ`:
true iff either `j₁ = j₂` with `a₁ ≠ a₂` (same clause) or some shared variable receives opposite
truth assignments under the local exact-one selections `a₁` and `a₂`. -/
@[expose] def conflictPairBool (ψ : CNF ℕ) (j₁ a₁ j₂ a₂ : ℕ) : Bool :=
  (decide (j₁ = j₂) && decide (a₁ ≠ a₂)) ||
    (List.range 3).any fun b₁ =>
      (List.range 3).any fun b₂ =>
        decide (clauseVar ψ j₁ b₁ = clauseVar ψ j₂ b₂) &&
          (decide (b₁ = a₁) != decide (b₂ = a₂))

/-- Canonical list of unordered edges `(u, v)` (`u < v < 3 * ψ.length`) of the conflict graph. -/
@[expose] def conflictEdges (ψ : CNF ℕ) : List (ℕ × ℕ) :=
  (List.range ψ.length).flatMap fun j₁ =>
    (List.range 3).flatMap fun a₁ =>
      (List.range ψ.length).flatMap fun j₂ =>
        (List.range 3).flatMap fun a₂ =>
          if decide (3 * j₁ + a₁ < 3 * j₂ + a₂) && conflictPairBool ψ j₁ a₁ j₂ a₂ then
            [(3 * j₁ + a₁, 3 * j₂ + a₂)]
          else []

/-- Degree of vertex `(j₁, a₁)` in the conflict graph of `ψ`. -/
@[expose] def conflictDeg (ψ : CNF ℕ) (j₁ a₁ : ℕ) : ℕ :=
  ((List.range ψ.length).flatMap fun j₂ =>
    (List.range 3).map fun a₂ => (j₂, a₂)).countP fun p =>
      conflictPairBool ψ j₁ a₁ p.1 p.2

/-- Degree-equalizing dummy incidence list: repeats each vertex `u = 3 * j + a` exactly
`conflictMaxDeg - conflictDeg ψ j a` times. -/
@[expose] def conflictDummyList (ψ : CNF ℕ) : List ℕ :=
  (List.range ψ.length).flatMap fun j =>
    (List.range 3).flatMap fun a =>
      (List.range (conflictMaxDeg - conflictDeg ψ j a)).map fun _ => 3 * j + a

/-! ### 1. Basic Structural Lemmas Under `PositiveOneInExactThreeSATThree.syntaxCheck` -/

private lemma clause_len_three {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {j : ℕ} (hj : j < ψ.length) :
    ψ[j].length = 3 :=
  ((PositiveOneInExactThreeSATThree.syntaxCheck_iff ψ).1 hSyn).1 ψ[j] (List.getElem_mem hj) |>.1

private lemma clause_nodup_vars {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {j : ℕ} (hj : j < ψ.length) :
    (ψ[j].map Prod.fst).Nodup :=
  ((PositiveOneInExactThreeSATThree.syntaxCheck_iff ψ).1 hSyn).1 ψ[j] (List.getElem_mem hj) |>.2

private lemma clause_pos_lit {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {j a : ℕ} (hj : j < ψ.length) (ha : a < 3) :
    (ψ[j][a]'(by rw [clause_len_three hSyn hj]; exact ha)).2 = true := by
  have hpos := ((PositiveOneInExactThreeSATThree.syntaxCheck_iff ψ).1 hSyn).2.1
  rw [OneSAT.positiveCheck_iff] at hpos
  exact hpos ψ[j] (List.getElem_mem hj) _ (List.getElem_mem _)

private lemma clauseVar_eq_getElem {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {j a : ℕ} (hj : j < ψ.length) (ha : a < 3) :
    clauseVar ψ j a = (ψ[j][a]'(by rw [clause_len_three hSyn hj]; exact ha)).1 := by
  unfold clauseVar
  have ha' : a < ψ[j].length := by rw [clause_len_three hSyn hj]; exact ha
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem ha']

private lemma clauseVar_inj {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {j b₁ b₂ : ℕ} (hj : j < ψ.length) (hb₁ : b₁ < 3) (hb₂ : b₂ < 3)
    (heq : clauseVar ψ j b₁ = clauseVar ψ j b₂) : b₁ = b₂ := by
  have hnd := clause_nodup_vars hSyn hj
  have hlen : (ψ[j].map Prod.fst).length = 3 := by simp [clause_len_three hSyn hj]
  rw [clauseVar_eq_getElem hSyn hj hb₁, clauseVar_eq_getElem hSyn hj hb₂] at heq
  have h1 : (ψ[j].map Prod.fst)[b₁]'(by omega) = (ψ[j].map Prod.fst)[b₂]'(by omega) := by
    simpa using heq
  exact (List.Nodup.getElem_inj_iff hnd).1 h1

theorem conflictPairBool_irrefl {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {j a : ℕ} (hj : j < ψ.length) :
    conflictPairBool ψ j a j a = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [conflictPairBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, ne_eq, not_true_eq_false, and_false, false_or] at h
  rcases h with ⟨b₁, hb₁, b₂, hb₂, hvar, hne⟩
  have hbeq : b₁ = b₂ := clauseVar_inj hSyn hj hb₁ hb₂ hvar
  subst hbeq
  simp at hne

theorem conflictPairBool_symm (ψ : CNF ℕ) (j₁ a₁ j₂ a₂ : ℕ) :
    conflictPairBool ψ j₁ a₁ j₂ a₂ = conflictPairBool ψ j₂ a₂ j₁ a₁ := by
  rw [Bool.eq_iff_iff]
  simp only [conflictPairBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range]
  constructor
  · rintro (⟨rfl, hne⟩ | ⟨b₁, hb₁, b₂, hb₂, hvar, hne⟩)
    · exact Or.inl ⟨rfl, hne.symm⟩
    · refine Or.inr ⟨b₂, hb₂, b₁, hb₁, hvar.symm, ?_⟩
      revert hne; cases decide (b₁ = a₁) <;> cases decide (b₂ = a₂) <;> decide
  · rintro (⟨rfl, hne⟩ | ⟨b₂, hb₂, b₁, hb₁, hvar, hne⟩)
    · exact Or.inl ⟨rfl, hne.symm⟩
    · refine Or.inr ⟨b₁, hb₁, b₂, hb₂, hvar.symm, ?_⟩
      revert hne; cases decide (b₁ = a₁) <;> cases decide (b₂ = a₂) <;> decide

/-- The `3 * ψ.length`-vertex conflict simple graph on `Fin (3 * ψ.length)`. -/
def conflictGraph (ψ : CNF ℕ)
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true) :
    SimpleGraph (Fin (3 * ψ.length)) where
  Adj u v := conflictPairBool ψ (u.1 / 3) (u.1 % 3) (v.1 / 3) (v.1 % 3) = true
  symm := ⟨fun u v h => by rwa [conflictPairBool_symm] at h⟩
  loopless := ⟨fun u h => by
    have hirr := conflictPairBool_irrefl hSyn (j := u.1 / 3) (a := u.1 % 3) (by omega)
    exact Bool.false_ne_true (hirr.symm.trans h)⟩

theorem conflictGraph_adj_iff {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    (u v : Fin (3 * ψ.length)) :
    (conflictGraph ψ hSyn).Adj u v ↔
      conflictPairBool ψ (u.1 / 3) (u.1 % 3) (v.1 / 3) (v.1 % 3) = true :=
  Iff.rfl

instance instDecidableRelConflictGraphAdj (ψ : CNF ℕ)
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true) :
    DecidableRel (conflictGraph ψ hSyn).Adj :=
  fun u v => inferInstanceAs (Decidable (conflictPairBool ψ (u.1 / 3) (u.1 % 3)
    (v.1 / 3) (v.1 % 3) = true))

/-! ### 2. Edge List, Degree Bound (`≤ 20`), and Handshaking Identity -/

theorem mem_conflictEdges_iff (ψ : CNF ℕ) (e : ℕ × ℕ) :
    e ∈ conflictEdges ψ ↔
      e.1 < e.2 ∧ e.2 < 3 * ψ.length ∧
        conflictPairBool ψ (e.1 / 3) (e.1 % 3) (e.2 / 3) (e.2 % 3) = true := by
  rcases e with ⟨u, v⟩
  unfold conflictEdges
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j₁, hj₁, a₁, ha₁, j₂, hj₂, a₂, ha₂, hmem⟩
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hd1 : (3 * j₁ + a₁) / 3 = j₁ := by omega
      have hm1 : (3 * j₁ + a₁) % 3 = a₁ := by omega
      have hd2 : (3 * j₂ + a₂) / 3 = j₂ := by omega
      have hm2 : (3 * j₂ + a₂) % 3 = a₂ := by omega
      exact ⟨hcond.1, by omega, by simpa [hd1, hm1, hd2, hm2] using hcond.2⟩
    · simp at hmem
  · rintro ⟨huv, hv, hconf⟩
    refine ⟨u / 3, by omega, u % 3, Nat.mod_lt _ (by omega),
      v / 3, by omega, v % 3, Nat.mod_lt _ (by omega), ?_⟩
    have hu_eq : 3 * (u / 3) + u % 3 = u := by omega
    have hv_eq : 3 * (v / 3) + v % 3 = v := by omega
    simp only [hu_eq, hv_eq, huv, hconf, decide_true, Bool.and_self, ↓reduceIte,
      List.mem_singleton]

private lemma nodup_flatMap_singleton_of_inj {α β : Type*} {l : List α} (hl : l.Nodup)
    (P : α → Bool) (f : α → β) (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.flatMap fun a => if P a then [f a] else []).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    have iht := ih hl.2 (fun x hx y hy hxy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
    split_ifs with hP
    · rw [List.singleton_append, List.nodup_cons]
      refine ⟨?_, iht⟩
      intro hmem
      simp only [List.mem_flatMap] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      split_ifs at hfb
      · simp only [List.mem_singleton] at hfb
        have hab := hf a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hfb
        exact hl.1 (hab ▸ hb)
      · simp at hfb
    · simpa using iht

theorem nodup_conflictEdges (ψ : CNF ℕ) : (conflictEdges ψ).Nodup := by
  let quads : List (((ℕ × ℕ) × ℕ) × ℕ) :=
    (List.range ψ.length).flatMap fun j₁ =>
      (List.range 3).flatMap fun a₁ =>
        (List.range ψ.length).flatMap fun j₂ =>
          (List.range 3).map fun a₂ => (((j₁, a₁), j₂), a₂)
  have hrewrite :
      conflictEdges ψ = quads.flatMap fun q =>
        if decide (3 * q.1.1.1 + q.1.1.2 < 3 * q.1.2 + q.2) &&
            conflictPairBool ψ q.1.1.1 q.1.1.2 q.1.2 q.2 then
          [(3 * q.1.1.1 + q.1.1.2, 3 * q.1.2 + q.2)]
        else [] := by
    simp only [conflictEdges, quads, List.flatMap_assoc, List.flatMap_map]
  rw [hrewrite]
  have hnd_quads : quads.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun j₁ _ => ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun a₁ _ => ?_, ?_⟩
      · refine List.nodup_flatMap.2 ⟨fun j₂ _ => ?_, ?_⟩
        · exact (List.nodup_range (n := 3)).map fun _ _ h => by simpa using h
        · refine (List.nodup_range (n := ψ.length)).imp fun {j₂ j₂'} hne => ?_
          intro x hx₁ hx₂
          simp only [List.mem_map] at hx₁ hx₂
          rcases hx₁ with ⟨_, _, rfl⟩
          rcases hx₂ with ⟨_, _, h⟩
          simp only [Prod.mk.injEq] at h
          exact hne h.1.2.symm
      · refine (List.nodup_range (n := 3)).imp fun {a₁ a₁'} hne => ?_
        intro x hx₁ hx₂
        simp only [List.mem_flatMap, List.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨_, _, _, _, rfl⟩
        rcases hx₂ with ⟨_, _, _, _, h⟩
        simp only [Prod.mk.injEq] at h
        exact hne h.1.1.2.symm
    · refine (List.nodup_range (n := ψ.length)).imp fun {j₁ j₁'} hne => ?_
      intro x hx₁ hx₂
      simp only [List.mem_flatMap, List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, _, _, _, _, rfl⟩
      rcases hx₂ with ⟨_, _, _, _, _, _, h⟩
      simp only [Prod.mk.injEq] at h
      exact hne h.1.1.1.symm
  refine nodup_flatMap_singleton_of_inj hnd_quads _ _ ?_
  intro p hp q hq heq
  simp only [quads, List.mem_flatMap, List.mem_map, List.mem_range] at hp hq
  rcases hp with ⟨j₁, _, a₁, ha₁, j₂, _, a₂, ha₂, rfl⟩
  rcases hq with ⟨j₁', _, a₁', ha₁', j₂', _, a₂', ha₂', rfl⟩
  simp only [Prod.mk.injEq] at heq ⊢
  omega

theorem conflictDeg_eq_card_filter (ψ : CNF ℕ) {j a : ℕ} :
    conflictDeg ψ j a =
      (Finset.univ.filter fun v : Fin (3 * ψ.length) =>
        conflictPairBool ψ j a (v.1 / 3) (v.1 % 3) = true).card := by
  unfold conflictDeg
  let pairs : List (ℕ × ℕ) :=
    (List.range ψ.length).flatMap fun j₂ => (List.range 3).map fun a₂ => (j₂, a₂)
  have hpairs_eq :
      pairs = List.ofFn fun v : Fin (3 * ψ.length) => (v.1 / 3, v.1 % 3) := by
    apply List.ext_getElem
    · simp [pairs, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
    · intro i hi1 hi2
      have hi_lt : i < 3 * ψ.length := by simpa using hi2
      simp only [List.getElem_ofFn]
      -- Compute `pairs[i]` via explicit block indexing:
      have hblk : ∀ (m : ℕ) (k : ℕ) (hk : k < 3 * m),
          ((List.range m).flatMap fun j₂ => (List.range 3).map fun a₂ => (j₂, a₂))[k]'(by
            simp [List.length_flatMap, List.map_const', List.sum_replicate]; omega) =
          (k / 3, k % 3) := by
        intro m
        induction m with
        | zero => intro k hk; omega
        | succ m ih =>
          intro k hk
          have hlen_l : ((List.range m).flatMap fun j₂ =>
              (List.range 3).map fun a₂ => (j₂, a₂)).length = 3 * m := by
            simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
          have hstep :
              ((List.range (m + 1)).flatMap fun j₂ => (List.range 3).map fun a₂ => (j₂, a₂)) =
                ((List.range m).flatMap fun j₂ => (List.range 3).map fun a₂ => (j₂, a₂)) ++
                  (List.range 3).map fun a₂ => (m, a₂) := by
            rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton]
          simp_rw [hstep]
          by_cases hkm : k < 3 * m
          · rw [List.getElem_append_left (by omega)]
            exact ih k hkm
          · rw [List.getElem_append_right (by omega)]
            simp only [hlen_l, List.getElem_map, List.getElem_range]
            ext <;> dsimp <;> omega
      exact hblk ψ.length i hi_lt
  change pairs.countP (fun p => conflictPairBool ψ j a p.1 p.2) = _
  rw [hpairs_eq, List.countP_ofFn]

private lemma sum_count_clause_vars_eq_vars_count (ψ : CNF ℕ) (x : ℕ) :
    (∑ j : Fin ψ.length, (ψ[j.1].map Prod.fst).count x) = ψ.vars.count x := by
  have hvars : ψ.vars = ψ.flatMap (List.map Prod.fst) := by
    rw [CNF.vars, List.flatMap_def, List.map_flatten]
  rw [hvars]
  clear hvars
  induction ψ with
  | nil => simp
  | cons c tl ih =>
    rw [List.flatMap_cons, List.count_append]
    change (∑ j : Fin (tl.length + 1), ((c :: tl)[j.1].map Prod.fst).count x) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

/-- **Constant degree bound**: every vertex `(j, a)` of the positive 1-in-3-SAT-3 conflict graph
has degree at most `conflictMaxDeg = 20`. -/
theorem conflictDeg_le_twenty {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {j a : ℕ} (hj : j < ψ.length) (ha : a < 3) :
    conflictDeg ψ j a ≤ conflictMaxDeg := by
  rw [conflictDeg_eq_card_filter]
  have hocc := ((PositiveOneInExactThreeSATThree.syntaxCheck_iff ψ).1 hSyn).2.2
  -- Partition neighbors into same-clause (`v / 3 = j`, at most 3) and other-clause (`v / 3 ≠ j`).
  set Nbrs := Finset.univ.filter fun v : Fin (3 * ψ.length) =>
    conflictPairBool ψ j a (v.1 / 3) (v.1 % 3) = true
  let Same : Finset (Fin (3 * ψ.length)) :=
    Finset.univ.filter fun v => v.1 / 3 = j
  let OtherClauses (b₁ : Fin 3) : Finset (Fin ψ.length) :=
    Finset.univ.filter fun j₂ : Fin ψ.length =>
      j₂.1 ≠ j ∧ ∃ b₂ : Fin 3, clauseVar ψ j b₁.1 = clauseVar ψ j₂.1 b₂.1
  let OtherVerts (b₁ : Fin 3) : Finset (Fin (3 * ψ.length)) :=
    (OtherClauses b₁).biUnion fun j₂ =>
      Finset.univ.image fun a₂ : Fin 3 => ⟨3 * j₂.1 + a₂.1, by omega⟩
  have hsub : Nbrs ⊆ Same ∪ Finset.univ.biUnion OtherVerts := by
    intro v hv
    simp only [Nbrs, Finset.mem_filter, Finset.mem_univ, true_and, conflictPairBool,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range] at hv
    by_cases hsame : v.1 / 3 = j
    · exact Finset.mem_union_left _ (by simp [Same, hsame])
    · refine Finset.mem_union_right _ ?_
      rcases hv with ⟨heq, _⟩ | ⟨b₁, hb₁, b₂, hb₂, hvar, _⟩
      · exact False.elim (hsame heq.symm)
      · rw [Finset.mem_biUnion]
        refine ⟨⟨b₁, hb₁⟩, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨⟨v.1 / 3, by omega⟩, ?_, ?_⟩
        · simp only [OtherClauses, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hsame, ⟨b₂, hb₂⟩, hvar⟩
        · rw [Finset.mem_image]
          refine ⟨⟨v.1 % 3, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp; omega
  have hSame_card : Same.card ≤ 3 := by
    have hinj : Set.InjOn (fun v : Fin (3 * ψ.length) => (⟨v.1 % 3, Nat.mod_lt _ (by omega)⟩ :
        Fin 3)) (Same : Set (Fin (3 * ψ.length))) := by
      intro u hu v hv heq
      simp only [Finset.mem_coe, Same, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have hm := congrArg Fin.val heq
      dsimp at hm
      ext; omega
    calc Same.card = (Same.image fun v => (⟨v.1 % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 := by simp
  have hOther_card : ∀ b₁ : Fin 3, (OtherClauses b₁).card ≤ 2 := by
    intro b₁
    set x := clauseVar ψ j b₁.1
    have hcnt_self : 1 ≤ (ψ[j].map Prod.fst).count x := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, List.count_eq_zero]
      intro hnot
      apply hnot
      rw [List.mem_map]
      have ha' : b₁.1 < ψ[j].length := by rw [clause_len_three hSyn hj]; exact b₁.2
      refine ⟨ψ[j][b₁.1]'ha', List.getElem_mem ha', ?_⟩
      exact (clauseVar_eq_getElem hSyn hj b₁.2).symm
    have hcnt_other : ∀ j₂ ∈ OtherClauses b₁, 1 ≤ (ψ[j₂.1].map Prod.fst).count x := by
      intro j₂ hj₂
      simp only [OtherClauses, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂
      obtain ⟨_, b₂, hvar⟩ := hj₂
      rw [Nat.one_le_iff_ne_zero, ne_eq, List.count_eq_zero]
      intro hnot
      apply hnot
      rw [List.mem_map]
      have hb2' : b₂.1 < ψ[j₂.1].length := by rw [clause_len_three hSyn j₂.2]; exact b₂.2
      refine ⟨ψ[j₂.1][b₂.1]'hb2', List.getElem_mem hb2', ?_⟩
      exact (clauseVar_eq_getElem hSyn j₂.2 b₂.2).symm.trans hvar.symm
    have hnotmem : (⟨j, hj⟩ : Fin ψ.length) ∉ OtherClauses b₁ := by
      simp [OtherClauses]
    have hsum_sub :
        (ψ[j].map Prod.fst).count x +
          ∑ j₂ ∈ OtherClauses b₁, (ψ[j₂.1].map Prod.fst).count x ≤
        ∑ j₂ : Fin ψ.length, (ψ[j₂.1].map Prod.fst).count x := by
      have hins := Finset.sum_insert (f := fun j₂ : Fin ψ.length => (ψ[j₂.1].map Prod.fst).count x)
        hnotmem
      dsimp only at hins
      rw [← hins]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hsum_ge : (OtherClauses b₁).card ≤
        ∑ j₂ ∈ OtherClauses b₁, (ψ[j₂.1].map Prod.fst).count x := by
      calc (OtherClauses b₁).card = ∑ _j₂ ∈ OtherClauses b₁, 1 := by simp
        _ ≤ ∑ j₂ ∈ OtherClauses b₁, (ψ[j₂.1].map Prod.fst).count x :=
          Finset.sum_le_sum fun j₂ hj₂ => hcnt_other j₂ hj₂
    have htot := sum_count_clause_vars_eq_vars_count ψ x
    have hle3 := hocc x
    omega
  have hOtherVerts_card : ∀ b₁ : Fin 3, (OtherVerts b₁).card ≤ 6 := by
    intro b₁
    calc (OtherVerts b₁).card
        ≤ ∑ j₂ ∈ OtherClauses b₁,
            (Finset.univ.image fun a₂ : Fin 3 =>
              (⟨3 * j₂.1 + a₂.1, by omega⟩ : Fin (3 * ψ.length))).card := Finset.card_biUnion_le
      _ ≤ ∑ _j₂ ∈ OtherClauses b₁, 3 := Finset.sum_le_sum fun _ _ =>
          Finset.card_image_le.trans (by simp)
      _ = (OtherClauses b₁).card * 3 := by simp
      _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (hOther_card b₁)
      _ = 6 := rfl
  -- Note: `Same` includes `(j, a)` itself which is not in `Nbrs`, so `Nbrs ∩ Same` has size ≤ 2!
  have hnot_self : (⟨3 * j + a, by omega⟩ : Fin (3 * ψ.length)) ∉ Nbrs := by
    simp only [Nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hd : (3 * j + a) / 3 = j := by omega
    have hm : (3 * j + a) % 3 = a := by omega
    rw [hd, hm, conflictPairBool_irrefl hSyn hj]
    decide
  have hself_same : (⟨3 * j + a, by omega⟩ : Fin (3 * ψ.length)) ∈ Same := by
    simp only [Same, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hsub' : Nbrs ⊆ (Same.erase ⟨3 * j + a, by omega⟩) ∪ Finset.univ.biUnion OtherVerts := by
    intro v hv
    rcases Finset.mem_union.1 (hsub hv) with hS | hO
    · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun h => hnot_self (h ▸ hv), hS⟩)
    · exact Finset.mem_union_right _ hO
  have hSame_erase : (Same.erase ⟨3 * j + a, by omega⟩).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hself_same]
    omega
  calc Nbrs.card
      ≤ (Same.erase ⟨3 * j + a, by omega⟩).card + (Finset.univ.biUnion OtherVerts).card :=
        (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    _ ≤ 2 + ∑ b₁ : Fin 3, (OtherVerts b₁).card :=
        Nat.add_le_add hSame_erase Finset.card_biUnion_le
    _ ≤ 2 + ∑ _b₁ : Fin 3, 6 := Nat.add_le_add_left (Finset.sum_le_sum fun b₁ _ =>
        hOtherVerts_card b₁) _
    _ = conflictMaxDeg := by simp [conflictMaxDeg]

private lemma count_flatMap_nat (l : List ℕ) (f : ℕ → List ℕ) (x : ℕ) :
    (l.flatMap f).count x = (l.map fun a => (f a).count x).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.count_append, ih]

theorem count_conflictDummyList (ψ : CNF ℕ) {u : ℕ} (hu : u < 3 * ψ.length) :
    (conflictDummyList ψ).count u = conflictMaxDeg - conflictDeg ψ (u / 3) (u % 3) := by
  unfold conflictDummyList
  rw [count_flatMap_nat]
  have hinner : ∀ j ∈ List.range ψ.length,
      ((List.range 3).flatMap fun a =>
        (List.range (conflictMaxDeg - conflictDeg ψ j a)).map fun _ => 3 * j + a).count u =
      if j = u / 3 then conflictMaxDeg - conflictDeg ψ (u / 3) (u % 3) else 0 := by
    intro j _
    rw [count_flatMap_nat]
    have hmap : ∀ a ∈ List.range 3,
        ((List.range (conflictMaxDeg - conflictDeg ψ j a)).map fun _ => 3 * j + a).count u =
          if 3 * j + a = u then conflictMaxDeg - conflictDeg ψ j a else 0 := by
      intro a _
      rw [List.map_const', List.length_range, List.count_replicate]
      by_cases h : 3 * j + a = u <;> simp [h]
    rw [List.map_congr_left hmap]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    by_cases hj : j = u / 3
    · subst hj
      rcases (show u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 by omega) with hm | hm | hm <;>
        simp [hm] <;>
        split_ifs <;> omega
    · simp only [hj, ↓reduceIte]
      split_ifs <;> omega
  rw [List.map_congr_left hinner]
  have hmem : u / 3 ∈ List.range ψ.length := List.mem_range.2 (by omega)
  have hsum_ite : ∀ (l : List ℕ) (x val : ℕ), l.Nodup → x ∈ l →
      (l.map fun j => if j = x then val else 0).sum = val := by
    intro l x val hnd hx
    induction l with
    | nil => simp at hx
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hax : a = x
      · subst hax
        have hzero : (t.map fun j => if j = a then val else 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro y hy
          simp only [List.mem_map] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          have hne : j ≠ a := fun h => hnd.1 (h ▸ hj)
          simp [hne]
        simp [hzero]
      · simp only [hax, ↓reduceIte, zero_add]
        exact ih hnd.2 (List.mem_cons.1 hx |>.resolve_left (Ne.symm hax))
  exact hsum_ite (List.range ψ.length) (u / 3) _ List.nodup_range hmem

theorem mem_conflictDummyList_lt (ψ : CNF ℕ) {u : ℕ} (hu : u ∈ conflictDummyList ψ) :
    u < 3 * ψ.length := by
  simp only [conflictDummyList, List.mem_flatMap, List.mem_map, List.mem_range] at hu
  rcases hu with ⟨j, hj, a, ha, _, _, rfl⟩
  omega

theorem length_conflictDummyList_eq_sum (ψ : CNF ℕ) :
    (conflictDummyList ψ).length =
      ∑ u : Fin (3 * ψ.length), (conflictMaxDeg - conflictDeg ψ (u.1 / 3) (u.1 % 3)) := by
  have hsum_count :
      (conflictDummyList ψ).length =
        ∑ u : Fin (3 * ψ.length), (conflictDummyList ψ).count u.1 := by
    have hperm : ∀ l : List ℕ, (∀ x ∈ l, x < 3 * ψ.length) →
        l.length = ∑ u : Fin (3 * ψ.length), l.count u.1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a < 3 * ψ.length := hl a List.mem_cons_self
        have ht := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        simp only [List.length_cons, List.count_cons, Finset.sum_add_distrib, ← ht]
        have hbeq : (∑ u : Fin (3 * ψ.length), if a == u.1 then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin (3 * ψ.length))]
          · simp
          · intro b _ hb
            have hne : (a == b.1) = false := beq_eq_false_iff_ne.2 fun h =>
              hb (Fin.ext h.symm)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        linarith
    exact hperm (conflictDummyList ψ) (fun _ hx => mem_conflictDummyList_lt ψ hx)
  rw [hsum_count]
  exact Finset.sum_congr rfl fun u _ => count_conflictDummyList ψ u.2

theorem sum_conflictDeg_eq_two_mul_length_conflictEdges {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true) :
    (∑ u : Fin (3 * ψ.length), conflictDeg ψ (u.1 / 3) (u.1 % 3)) =
      2 * (conflictEdges ψ).length := by
  -- Express both sides as cardinalities of ordered vs unordered adjacent pairs in `Fin (3 * m)`.
  let OrdPairs : Finset (Fin (3 * ψ.length) × Fin (3 * ψ.length)) :=
    Finset.univ.filter fun p => (conflictGraph ψ hSyn).Adj p.1 p.2
  let LtPairs : Finset (Fin (3 * ψ.length) × Fin (3 * ψ.length)) :=
    OrdPairs.filter fun p => p.1.1 < p.2.1
  let GtPairs : Finset (Fin (3 * ψ.length) × Fin (3 * ψ.length)) :=
    OrdPairs.filter fun p => p.2.1 < p.1.1
  have hsum_eq : (∑ u : Fin (3 * ψ.length), conflictDeg ψ (u.1 / 3) (u.1 % 3)) = OrdPairs.card := by
    simp_rw [conflictDeg_eq_card_filter]
    have hcard_eq :
        OrdPairs = Finset.univ.biUnion fun u : Fin (3 * ψ.length) =>
          (Finset.univ.filter fun v : Fin (3 * ψ.length) =>
            conflictPairBool ψ (u.1 / 3) (u.1 % 3) (v.1 / 3) (v.1 % 3) = true).image
              (fun v : Fin (3 * ψ.length) => (u, v)) := by
      ext ⟨u, v⟩
      simp [OrdPairs, conflictGraph_adj_iff]
    rw [hcard_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hpart : OrdPairs = LtPairs ∪ GtPairs := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, LtPairs, GtPairs, Finset.mem_filter]
    constructor
    · intro h
      have hne : u ≠ v := (conflictGraph ψ hSyn).ne_of_adj (Finset.mem_filter.1 h).2
      have hne' : u.1 ≠ v.1 := fun heq => hne (Fin.ext heq)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint LtPairs GtPairs := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [LtPairs, GtPairs, Finset.mem_filter] at h1 h2
    omega
  have hsym_card : LtPairs.card = GtPairs.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [LtPairs, GtPairs, OrdPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [LtPairs, GtPairs, OrdPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
  have hlt_eq : LtPairs.card = (conflictEdges ψ).length := by
    rw [← List.toFinset_card_of_nodup (nodup_conflictEdges ψ)]
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [LtPairs, OrdPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        conflictGraph_adj_iff] at hp
      rw [List.mem_toFinset, mem_conflictEdges_iff]
      exact ⟨hp.2, p.2.2, hp.1⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
    · intro e he
      rw [List.mem_toFinset, mem_conflictEdges_iff] at he
      refine ⟨(⟨e.1, by omega⟩, ⟨e.2, he.2.1⟩), ?_, rfl⟩
      simp only [LtPairs, OrdPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        conflictGraph_adj_iff]
      exact ⟨he.2.2, he.1⟩
  rw [hsum_eq, hpart, Finset.card_union_of_disjoint hdisj, ← hsym_card, hlt_eq]
  ring

theorem two_mul_length_conflictEdges_add_length_conflictDummyList {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true) :
    2 * (conflictEdges ψ).length + (conflictDummyList ψ).length =
      conflictMaxDeg * (3 * ψ.length) := by
  rw [← sum_conflictDeg_eq_two_mul_length_conflictEdges hSyn, length_conflictDummyList_eq_sum,
    ← Finset.sum_add_distrib]
  have hpt : ∀ u : Fin (3 * ψ.length),
      conflictDeg ψ (u.1 / 3) (u.1 % 3) +
        (conflictMaxDeg - conflictDeg ψ (u.1 / 3) (u.1 % 3)) = conflictMaxDeg := fun u =>
    Nat.add_sub_of_le (conflictDeg_le_twenty hSyn (by omega) (Nat.mod_lt _ (by omega)))
  simp_rw [hpt]
  simp [Nat.mul_comm]

theorem conflictMaxDeg_mul_le_edges_add_dummy {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true) :
    conflictMaxDeg * ψ.length ≤ (conflictEdges ψ).length + (conflictDummyList ψ).length := by
  have h := two_mul_length_conflictEdges_add_length_conflictDummyList hSyn
  dsimp only [conflictMaxDeg] at h ⊢
  omega

/-! ### 3. Independent Set Size Bound and Exact Bijection with `oneModelCount` -/

/-- Every independent set of `conflictGraph ψ hSyn` contains at most `ψ.length` vertices
(at most one vertex per clause triangle). -/
theorem card_le_of_isIndepSet_conflictGraph {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true)
    {I : Finset (Fin (3 * ψ.length))}
    (hI : (conflictGraph ψ hSyn).IsIndepSet (I : Set (Fin (3 * ψ.length)))) :
    I.card ≤ ψ.length := by
  have hinj : Set.InjOn (fun u : Fin (3 * ψ.length) => (⟨u.1 / 3, by omega⟩ : Fin ψ.length))
      (I : Set (Fin (3 * ψ.length))) := by
    intro u hu v hv hdiv
    by_contra hne
    have hdiv' : u.1 / 3 = v.1 / 3 := congrArg Fin.val hdiv
    have hmod : u.1 % 3 ≠ v.1 % 3 := fun hm => hne (Fin.ext (by omega))
    have hadj : (conflictGraph ψ hSyn).Adj u v := by
      rw [conflictGraph_adj_iff]
      simp [conflictPairBool, hdiv', hmod]
    exact hI hu hv hne hadj
  calc I.card = (I.image fun u => (⟨u.1 / 3, by omega⟩ : Fin ψ.length)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin ψ.length)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = ψ.length := by simp

/-- Exact bijection between size-`ψ.length` independent sets of `conflictGraph ψ hSyn` and
exact-one satisfying assignments of `ψ` (`ψ.oneModelCount`). -/
theorem card_indepSet_eq_oneModelCount {ψ : CNF ℕ}
    (hSyn : PositiveOneInExactThreeSATThree.syntaxCheck ψ = true) :
    (Finset.univ.filter fun I : Finset (Fin (3 * ψ.length)) =>
      I.card = ψ.length ∧ (conflictGraph ψ hSyn).IsIndepSet (I : Set (Fin (3 * ψ.length)))).card =
      ψ.oneModelCount := by
  let ValidChoice (a : Fin ψ.length → Fin 3) : Prop :=
    ∀ j₁ j₂ : Fin ψ.length, conflictPairBool ψ j₁.1 (a j₁).1 j₂.1 (a j₂).1 = false
  let pickTrue (σ : ℕ → Bool) (j : Fin ψ.length) : Fin 3 :=
    if σ (clauseVar ψ j.1 0) then 0
    else if σ (clauseVar ψ j.1 1) then 1
    else 2
  have heval_clause : ∀ (σ : ℕ → Bool) (j : Fin ψ.length),
      ψ[j.1].evalOne σ = true ↔
        ∃! a : Fin 3, σ (clauseVar ψ j.1 a.1) = true := by
    intro σ j
    have hlen := clause_len_three hSyn j.2
    have h0 := clause_pos_lit hSyn j.2 (a := 0) (by decide)
    have h1 := clause_pos_lit hSyn j.2 (a := 1) (by decide)
    have h2 := clause_pos_lit hSyn j.2 (a := 2) (by decide)
    have hv0 := clauseVar_eq_getElem hSyn j.2 (a := 0) (by decide)
    have hv1 := clauseVar_eq_getElem hSyn j.2 (a := 1) (by decide)
    have hv2 := clauseVar_eq_getElem hSyn j.2 (a := 2) (by decide)
    rcases hlist : ψ[j.1] with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _ | ⟨_, _⟩⟩⟩⟩
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp only [hlist, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 hv0 hv1 hv2
      rw [Clause.evalOne_eq_true_iff]
      simp only [List.countP_cons, List.countP_nil, Literal.eval, h0, h1, h2, beq_true,
        ← hv0, ← hv1, ← hv2]
      cases hσ0 : σ (clauseVar ψ j.1 0) <;>
      cases hσ1 : σ (clauseVar ψ j.1 1) <;>
      cases hσ2 : σ (clauseVar ψ j.1 2)
      · constructor
        · intro h; simp at h
        · rintro ⟨a, ha, _⟩; fin_cases a <;> simp_all
      · constructor
        · intro _; exact ⟨2, hσ2, fun b hb => by fin_cases b <;> simp_all⟩
        · intro _; simp
      · constructor
        · intro _; exact ⟨1, hσ1, fun b hb => by fin_cases b <;> simp_all⟩
        · intro _; simp
      · constructor
        · intro h; simp at h
        · rintro ⟨a, _, huniq⟩
          have h12 := (huniq 1 hσ1).trans (huniq 2 hσ2).symm
          exact absurd h12 (by decide)
      · constructor
        · intro _; exact ⟨0, hσ0, fun b hb => by fin_cases b <;> simp_all⟩
        · intro _; simp
      · constructor
        · intro h; simp at h
        · rintro ⟨a, _, huniq⟩
          have h02 := (huniq 0 hσ0).trans (huniq 2 hσ2).symm
          exact absurd h02 (by decide)
      · constructor
        · intro h; simp at h
        · rintro ⟨a, _, huniq⟩
          have h01 := (huniq 0 hσ0).trans (huniq 1 hσ1).symm
          exact absurd h01 (by decide)
      · constructor
        · intro h; simp at h
        · rintro ⟨a, _, huniq⟩
          have h01 := (huniq 0 hσ0).trans (huniq 1 hσ1).symm
          exact absurd h01 (by decide)
    · simp [hlist] at hlen
  have hpick_spec : ∀ {σ : ℕ → Bool}, ψ.evalOne σ = true →
      ∀ (j : Fin ψ.length) (b : Fin 3),
        σ (clauseVar ψ j.1 b.1) = true ↔ b = pickTrue σ j := by
    intro σ hσ j b
    have hj := (CNF.evalOne_eq_true_iff σ ψ).1 hσ ψ[j.1] (List.getElem_mem j.2)
    obtain ⟨a, ha, huniq⟩ := (heval_clause σ j).1 hj
    have hp : pickTrue σ j = a := by
      dsimp only [pickTrue]
      fin_cases a
      · simp [ha]
      · have h0f : σ (clauseVar ψ j.1 0) = false :=
          Bool.eq_false_iff.2 fun ht => absurd (huniq 0 ht) (by decide)
        simp [h0f, ha]
      · have h0f : σ (clauseVar ψ j.1 0) = false :=
          Bool.eq_false_iff.2 fun ht => absurd (huniq 0 ht) (by decide)
        have h1f : σ (clauseVar ψ j.1 1) = false :=
          Bool.eq_false_iff.2 fun ht => absurd (huniq 1 ht) (by decide)
        simp [h0f, h1f]
    rw [hp]
    exact ⟨fun hb => huniq b hb, fun h => h ▸ ha⟩
  -- Step 1: `ψ.oneModelCount = (Finset.univ.filter ValidChoice).card`.
  have hone_eq : ψ.oneModelCount = (Finset.univ.filter ValidChoice).card := by
    refine CNF.oneModelCount_eq_card_filter pickTrue ValidChoice ?_ ?_
    · intro σ τ hσ hτ
      constructor
      · intro heq v hv
        rw [CNF.mem_vars] at hv
        obtain ⟨c, hc, pol, hl⟩ := hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨b, hb, hlb⟩ := List.getElem_of_mem hl
        have hb3 : b < 3 := by rw [← clause_len_three hSyn hj]; exact hb
        have hvar : clauseVar ψ j b = v := by
          rw [clauseVar_eq_getElem hSyn hj hb3, hlb]
        rw [← hvar, Bool.eq_iff_iff, hpick_spec hσ ⟨j, hj⟩ ⟨b, hb3⟩,
          hpick_spec hτ ⟨j, hj⟩ ⟨b, hb3⟩, heq]
      · intro hagree
        funext j
        have h0 : σ (clauseVar ψ j.1 0) = τ (clauseVar ψ j.1 0) := by
          refine hagree _ (CNF.mem_vars.2 ⟨ψ[j.1], List.getElem_mem j.2, true, ?_⟩)
          have hpos := clause_pos_lit hSyn j.2 (a := 0) (by decide)
          have hvar := clauseVar_eq_getElem hSyn j.2 (a := 0) (by decide)
          have hlt : 0 < ψ[j.1].length := by rw [clause_len_three hSyn j.2]; decide
          have hpair : (clauseVar ψ j.1 0, true) = ψ[j.1][0]'hlt := Prod.ext hvar hpos.symm
          rw [hpair]; exact List.getElem_mem hlt
        have h1 : σ (clauseVar ψ j.1 1) = τ (clauseVar ψ j.1 1) := by
          refine hagree _ (CNF.mem_vars.2 ⟨ψ[j.1], List.getElem_mem j.2, true, ?_⟩)
          have hpos := clause_pos_lit hSyn j.2 (a := 1) (by decide)
          have hvar := clauseVar_eq_getElem hSyn j.2 (a := 1) (by decide)
          have hlt : 1 < ψ[j.1].length := by rw [clause_len_three hSyn j.2]; decide
          have hpair : (clauseVar ψ j.1 1, true) = ψ[j.1][1]'hlt := Prod.ext hvar hpos.symm
          rw [hpair]; exact List.getElem_mem hlt
        simp [pickTrue, h0, h1]
    · intro a
      constructor
      · intro ha
        let σ : ℕ → Bool := fun v => decide (∃ j : Fin ψ.length, clauseVar ψ j.1 (a j).1 = v)
        have hσ_eval : ∀ (j : Fin ψ.length) (b : Fin 3),
            σ (clauseVar ψ j.1 b.1) = true ↔ b = a j := by
          intro j b
          simp only [σ, decide_eq_true_eq]
          constructor
          · rintro ⟨j', hj'⟩
            by_contra hne
            have hconf : conflictPairBool ψ j'.1 (a j').1 j.1 (a j).1 = true := by
              simp only [conflictPairBool, Bool.or_eq_true, List.any_eq_true, List.mem_range,
                Bool.and_eq_true, decide_eq_true_eq]
              refine Or.inr ⟨(a j').1, (a j').2, b.1, b.2, hj', ?_⟩
              have hne_val : b.1 ≠ (a j).1 := fun h => hne (Fin.ext h)
              simp [hne_val]
            exact Bool.false_ne_true ((ha j' j).symm.trans hconf)
          · rintro rfl; exact ⟨j, rfl⟩
        have hσ_sat : ψ.evalOne σ = true := by
          rw [CNF.evalOne_eq_true_iff]
          intro c hc
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          exact (heval_clause σ ⟨j, hj⟩).2 ⟨a ⟨j, hj⟩, (hσ_eval ⟨j, hj⟩ (a ⟨j, hj⟩)).2 rfl,
            fun b hb => (hσ_eval ⟨j, hj⟩ b).1 hb⟩
        refine ⟨σ, hσ_sat, funext fun j => ?_⟩
        exact ((hpick_spec hσ_sat j (a j)).1 ((hσ_eval j (a j)).2 rfl)).symm
      · rintro ⟨σ, hσ, rfl⟩ j₁ j₂
        rw [Bool.eq_false_iff]
        intro hconf
        simp only [conflictPairBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.any_eq_true, List.mem_range] at hconf
        rcases hconf with ⟨hj, hne⟩ | ⟨b₁, hb₁, b₂, hb₂, hvar, hne⟩
        · have hj' : j₁ = j₂ := Fin.ext hj
          subst hj'
          exact hne rfl
        · have h1 : σ (clauseVar ψ j₁.1 b₁) = true ↔ b₁ = (pickTrue σ j₁).1 := by
            simpa [Fin.ext_iff] using hpick_spec hσ j₁ ⟨b₁, hb₁⟩
          have h2 : σ (clauseVar ψ j₂.1 b₂) = true ↔ b₂ = (pickTrue σ j₂).1 := by
            simpa [Fin.ext_iff] using hpick_spec hσ j₂ ⟨b₂, hb₂⟩
          rw [hvar] at h1
          have hiff : (b₁ = (pickTrue σ j₁).1) ↔ (b₂ = (pickTrue σ j₂).1) := h1.symm.trans h2
          by_cases hb1 : b₁ = (pickTrue σ j₁).1
          · simp [hb1, hiff.1 hb1] at hne
          · have hb2 : b₂ ≠ (pickTrue σ j₂).1 := mt hiff.2 hb1
            simp [hb1, hb2] at hne
  -- Step 2: Biject `{a | ValidChoice a}` with size-`ψ.length` independent sets of `conflictGraph`.
  rw [hone_eq]
  refine (Finset.card_bij
    (fun (a : Fin ψ.length → Fin 3) _ =>
      Finset.univ.image fun j : Fin ψ.length => (⟨3 * j.1 + (a j).1, by omega⟩ :
        Fin (3 * ψ.length))) ?_ ?_ ?_).symm
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by
        have hv := congrArg Fin.val h; dsimp at hv; omega))]
      simp
    · intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      rcases hu with ⟨j₁, rfl⟩
      rcases hv with ⟨j₂, rfl⟩
      rw [conflictGraph_adj_iff] at hadj
      have hd1 : (3 * j₁.1 + (a j₁).1) / 3 = j₁.1 := by omega
      have hm1 : (3 * j₁.1 + (a j₁).1) % 3 = (a j₁).1 := by omega
      have hd2 : (3 * j₂.1 + (a j₂).1) / 3 = j₂.1 := by omega
      have hm2 : (3 * j₂.1 + (a j₂).1) % 3 = (a j₂).1 := by omega
      rw [hd1, hm1, hd2, hm2] at hadj
      exact Bool.false_ne_true ((ha j₁ j₂).symm.trans hadj)
  · intro a₁ _ a₂ _ heq
    funext j
    have hmem : (⟨3 * j.1 + (a₁ j).1, by omega⟩ : Fin (3 * ψ.length)) ∈
        Finset.univ.image fun k : Fin ψ.length =>
          (⟨3 * k.1 + (a₂ k).1, by omega⟩ : Fin (3 * ψ.length)) := by
      rw [← heq]
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨k, hk⟩
    have hv := congrArg Fin.val hk
    dsimp at hv
    have hkj : k = j := Fin.ext (by omega)
    subst hkj
    exact Fin.ext (by omega)
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
    obtain ⟨hcard, hindep⟩ := hI
    have hproj_inj : Set.InjOn (fun u : Fin (3 * ψ.length) => (⟨u.1 / 3, by omega⟩ :
        Fin ψ.length)) (I : Set (Fin (3 * ψ.length))) := by
      intro u hu v hv hdiv
      by_contra hne
      have hdiv' : u.1 / 3 = v.1 / 3 := congrArg Fin.val hdiv
      have hmod : u.1 % 3 ≠ v.1 % 3 := fun hm => hne (Fin.ext (by omega))
      exact hindep hu hv hne (by rw [conflictGraph_adj_iff]; simp [conflictPairBool, hdiv', hmod])
    have hproj_surj :
        (I.image fun u => (⟨u.1 / 3, by omega⟩ : Fin ψ.length)) = Finset.univ :=
      Finset.eq_univ_of_card _
        (by rw [Finset.card_image_of_injOn hproj_inj, hcard, Fintype.card_fin])
    have hex : ∀ j : Fin ψ.length, ∃ u ∈ I, u.1 / 3 = j.1 := by
      intro j
      have hmem : j ∈ I.image fun u => (⟨u.1 / 3, by omega⟩ : Fin ψ.length) :=
        hproj_surj ▸ Finset.mem_univ j
      obtain ⟨u, hu, huj⟩ := Finset.mem_image.1 hmem
      exact ⟨u, hu, congrArg Fin.val huj⟩
    choose uOf huOf_mem huOf_div using hex
    let a : Fin ψ.length → Fin 3 := fun j => ⟨(uOf j).1 % 3, Nat.mod_lt _ (by omega)⟩
    have huOf_eq : ∀ j : Fin ψ.length, uOf j = ⟨3 * j.1 + (a j).1, by omega⟩ := fun j =>
      Fin.ext (by dsimp [a]; have := huOf_div j; omega)
    refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j₁ j₂
      rw [Bool.eq_false_iff]
      intro hconf
      have hne : uOf j₁ ≠ uOf j₂ := by
        intro heq
        have hj : j₁ = j₂ := Fin.ext ((huOf_div j₁).symm.trans (congrArg (fun x => x.1 / 3) heq
          |>.trans (huOf_div j₂)))
        subst hj
        exact Bool.false_ne_true ((conflictPairBool_irrefl hSyn j₁.2).symm.trans hconf)
      have hadj : (conflictGraph ψ hSyn).Adj (uOf j₁) (uOf j₂) := by
        rw [conflictGraph_adj_iff, huOf_div j₁, huOf_div j₂]
        exact hconf
      exact hindep (huOf_mem j₁) (huOf_mem j₂) hne hadj
    · ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        rw [← huOf_eq j]
        exact huOf_mem j
      · intro hu
        let j : Fin ψ.length := ⟨u.1 / 3, by omega⟩
        refine ⟨j, ?_⟩
        rw [← huOf_eq j]
        exact hproj_inj (huOf_mem j) hu (Fin.ext (huOf_div j))

/-! ### 4. Polynomial-Time Computability of `conflictEdges` and `conflictDummyList` -/

private lemma computableInPolyTime_clauseVar :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => clauseVar p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encUnary) encUnary) encNat := by
  unfold clauseVar
  have hcl : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.getD p.1.2 [])
      (encPair (encPair encCNF encUnary) encUnary) (encClause encNat) :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.fst encCNF encUnary).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd encCNF encUnary).comp (ComputableInPolyTime.fst _ _))
      []
  have hlit : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => (p.1.1.getD p.1.2 []).getD p.2 (0, true))
      (encPair (encPair encCNF encUnary) encUnary) (encPair encNat encBool) :=
    ComputableInPolyTime.listGetDWithInput hcl (ComputableInPolyTime.snd _ _) (0, true)
  exact (ComputableInPolyTime.fst encNat encBool).comp hlit

private lemma computableInPolyTime_conflictPairBool :
    ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        conflictPairBool p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
      encBool := by
  unfold conflictPairBool
  let E := encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary
  have hψ : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) E encCNF := by
    fun_prop
  have hj1 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
      E encUnary := by fun_prop
  have ha1 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
      E encUnary := by fun_prop
  have hj2 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
      E encUnary := by fun_prop
  have ha2 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2)
      E encUnary := by fun_prop
  have hsame : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        decide (p.1.1.1.2 = p.1.2) && decide (p.1.1.2 ≠ p.2)) E encBool := by
    have h1 := ComputableInPolyTime.decide_eq' hj1 hj2
    have h2 : ComputableInPolyTime
        (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ => !decide (p.1.1.2 = p.2)) E encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' ha1 ha2)
    have hfn : (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        decide (p.1.1.1.2 = p.1.2) && decide (p.1.1.2 ≠ p.2)) =
        fun p => decide (p.1.1.1.2 = p.1.2) && !decide (p.1.1.2 = p.2) := by
      funext p; simp
    rw [hfn]
    exact ComputableInPolyTime.bool_and' h1 h2
  have hany : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range 3).any fun b₁ =>
          (List.range 3).any fun b₂ =>
            decide (clauseVar p.1.1.1.1 p.1.1.1.2 b₁ = clauseVar p.1.1.1.1 p.1.2 b₂) &&
              (decide (b₁ = p.1.1.2) != decide (b₂ = p.2))) E encBool := by
    refine ComputableInPolyTime.anyWithInput (encA := encUnary)
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
    refine ComputableInPolyTime.anyWithInput (encA := encUnary)
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
    let E2 := encPair (encPair E encUnary) encUnary
    have hp : ComputableInPolyTime (fun q : (((((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1)
        E2 E := (ComputableInPolyTime.fst E encUnary).comp (ComputableInPolyTime.fst _ _)
    have hb1 : ComputableInPolyTime (fun q : (((((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
        E2 encUnary := (ComputableInPolyTime.snd E encUnary).comp (ComputableInPolyTime.fst _ _)
    have hb2 : ComputableInPolyTime (fun q : (((((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.2)
        E2 encUnary := ComputableInPolyTime.snd _ _
    have hv1 := computableInPolyTime_clauseVar.comp
      (((hψ.comp hp).prod (hj1.comp hp)).prod hb1)
    have hv2 := computableInPolyTime_clauseVar.comp
      (((hψ.comp hp).prod (hj2.comp hp)).prod hb2)
    have hveq := ComputableInPolyTime.decide_eq' hv1 hv2
    have hba1 := ComputableInPolyTime.decide_eq' hb1 (ha1.comp hp)
    have hba2 := ComputableInPolyTime.decide_eq' hb2 (ha2.comp hp)
    have hneq : ComputableInPolyTime
        (fun q : (((((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          decide (q.1.2 = q.1.1.1.1.2) != decide (q.2 = q.1.1.2)) E2 encBool :=
      (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
        (encOut := encBool) fun p : Bool × Bool => p.1 != p.2).comp (hba1.prod hba2)
    exact ComputableInPolyTime.bool_and' hveq hneq
  exact ComputableInPolyTime.bool_or' hsame hany

/-- `conflictEdges` is computable in polynomial time (with unary vertex indices). -/
@[fun_prop]
theorem computableInPolyTime_conflictEdges :
    ComputableInPolyTime conflictEdges encCNF (encList (encPair encUnary encUnary)) := by
  unfold conflictEdges
  have hlen : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.length) encCNF encUnary :=
    ComputableInPolyTime.length_list (encClause encNat)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
  have hlen2 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.length)
      (encPair (encPair encCNF encUnary) encUnary) encUnary :=
    hlen.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen2) ?_
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
  let E := encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary
  have hu : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      3 * p.1.1.1.2 + p.1.1.2) E encUnary := by fun_prop
  have hv : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      3 * p.1.2 + p.2) E encUnary := by fun_prop
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_lt' hu hv)
    computableInPolyTime_conflictPairBool
  exact ComputableInPolyTime.ite' hcond
    (ComputableInPolyTime.cons' (hu.prod hv) (ComputableInPolyTime.const []))
    (ComputableInPolyTime.const [])

/-- `conflictDeg` is computable in polynomial time (returning degree in unary). -/
theorem computableInPolyTime_conflictDeg :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => conflictDeg p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary := by
  unfold conflictDeg
  let E := encPair (encPair encCNF encUnary) encUnary
  have hlen : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.length) E encUnary :=
    (ComputableInPolyTime.length_list (encClause encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hpairs : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ =>
        (List.range p.1.1.length).flatMap fun j₂ => (List.range 3).map fun a₂ => (j₂, a₂))
      E (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen) ?_
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
    exact ((ComputableInPolyTime.snd E encUnary).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.countPWithInput hpairs ?_
  let E3 := encPair E (encPair encUnary encUnary)
  have h1 : ComputableInPolyTime (fun q : ((CNF ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1) E3 E :=
    ComputableInPolyTime.fst _ _
  have h2 : ComputableInPolyTime (fun q : ((CNF ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2)
      E3 (encPair encUnary encUnary) := ComputableInPolyTime.snd _ _
  have harg : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × ℕ) × (ℕ × ℕ) => ((q.1, q.2.1), q.2.2))
      E3 (encPair (encPair E encUnary) encUnary) :=
    (h1.prod ((ComputableInPolyTime.fst encUnary encUnary).comp h2)).prod
      ((ComputableInPolyTime.snd encUnary encUnary).comp h2)
  have hcomp := computableInPolyTime_conflictPairBool.comp harg
  have hfn :
      ((fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
          conflictPairBool p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) ∘
        fun q : ((CNF ℕ × ℕ) × ℕ) × (ℕ × ℕ) => ((q.1, q.2.1), q.2.2)) =
      fun q : ((CNF ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        conflictPairBool q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 := by
    funext ⟨⟨⟨ψ, j₁⟩, a₁⟩, ⟨j₂, a₂⟩⟩
    rfl
  rw [← hfn]
  exact hcomp

/-- `conflictDummyList` is computable in polynomial time (with unary vertex indices). -/
@[fun_prop]
theorem computableInPolyTime_conflictDummyList :
    ComputableInPolyTime conflictDummyList encCNF (encList encUnary) := by
  unfold conflictDummyList
  have hlen : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.length) encCNF encUnary :=
    ComputableInPolyTime.length_list (encClause encNat)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
  let E := encPair (encPair encCNF encUnary) encUnary
  have hrem : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => conflictMaxDeg - conflictDeg p.1.1 p.1.2 p.2) E encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const conflictMaxDeg)
      computableInPolyTime_conflictDeg
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hrem) ?_
  have hu : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => 3 * p.1.2 + p.2) E encUnary := by
    fun_prop
  exact hu.comp (ComputableInPolyTime.fst E encUnary)

end Papers.arxiv_2608_22290

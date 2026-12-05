module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Diego Delle Donne, Mariana
   Escalante, "Capacitated power dominating set problem: a solution approach based on forbidden
   propagation sets", arXiv:2605.18533, https://arxiv.org/abs/2605.18533v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.Basic
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Capacitated Power Dominating Sets, Calculations, and Precedence Digraphs

Foundational graph- and digraph-theoretic definitions, structural equivalences, and running-example
evaluations under standard Lean axioms for CPDS, rule calculations, and precedence digraphs:
1. **Simple directed cycles and chords**: `cycleArcList`, `cycleArcSet`, `cycles`, `cycleVerts`,
   `IsChord`, `IsChordlessCycle`, `cycleArcSet_eq_iff_isRotated`, `cycles_eq_empty_iff_isAcyclic`,
   `exists_shorter_cycle_of_isChord`.
2. **Capacitated functions, monitored sets, and CPDS**: `DomAssignment`, `DomAssignment.equivSigma`,
   `DomAssignment.IsKCapacitated`, `IsMonitoredClosed`, `DomAssignment.monitoredSet`,
   `DomAssignment.monitoredSet_eq_leakyForcingClosure`, `DomAssignment.IsKCapPowerDom`,
   `cpdsNumber`, `IsPowerDomSet`, `pdsNumber`, `cpdsNumber_eq_pdsNumber`, `cpdsNumber_univ_zero`,
   `cpdsNumber_sum`.
3. **Calculations, propagations, and precedence digraphs**: `RuleStep`, `evalSteps`,
   `IsValidStepSeq`, `IsCalculation`, `IsProperCalculation`, `exists_domFirst_isProperCalculation`,
   `appliedPropagations`, `potProp`, `psiSingle`, `psi`, `precDigraph`, `fullPrecDigraph`, `phi`,
   `NoRedundantIncoming`, `exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle`, `phiUnique`.
4. **Seven-vertex running example**: `exampleGraph`, `exampleVP`, `exampleRho`, `exampleSteps`,
   `exampleGraph_connected`, `isProperCalculation_exampleSteps`, `isKCapPowerDom_exampleRho`,
   `cpdsNumber_exampleGraph`.

## Source correspondence
- `main.tex` (`\label{sec.cpds}`, lines 148–488):
  - Lines 150–156: `cycleArcList`, `cycleArcSet`, `cycles`, `cycleVerts`, `IsChord`,
    `IsChordlessCycle`, `exists_shorter_cycle_of_isChord`.
  - Lines 157–313: `DomAssignment`, `DomAssignment.IsKCapacitated`, `IsMonitoredClosed`,
    `DomAssignment.monitoredSet`, `DomAssignment.IsKCapPowerDom`, `cpdsNumber`, `IsPowerDomSet`,
    `pdsNumber`, `cpdsNumber_eq_pdsNumber`, `isKCapPowerDom_zero_iff`, `cpdsNumber_univ_zero`,
    `cpdsNumber_sum`.
  - Lines 314–487: `RuleStep`, `evalSteps`, `IsValidStepSeq`, `IsCalculation`,
    `IsProperCalculation`, `exists_domFirst_isProperCalculation`, `appliedPropagations`, `potProp`,
    `psiSingle`, `psi`, `precDigraph`, `fullPrecDigraph`, `phi`, `NoRedundantIncoming`, `phiUnique`,
    `exampleGraph`, `exampleVP`, `exampleRho`, `exampleSteps`, `cpdsNumber_exampleGraph`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2605_18533

/-! ### 1. Simple Directed Cycles, Chords, and Chord-Shortcut Surgery -/

section DirectedCycles
variable {V : Type*}

/-- The list of consecutive directed arcs `((v₁, v₂), ..., (vₙ, v₁))` of a vertex list. -/
def cycleArcList : List V → List (V × V)
  | [] => []
  | v :: vs => (v :: vs).zip (vs ++ [v])
@[simp, grind =] theorem cycleArcList_nil : cycleArcList ([] : List V) = [] := rfl
@[simp, grind =] theorem cycleArcList_cons (v : V) (vs : List V) :
    cycleArcList (v :: vs) = (v :: vs).zip (vs ++ [v]) := rfl
@[simp] theorem cycleArcList_singleton (v : V) : cycleArcList [v] = [(v, v)] := rfl
@[simp] theorem cycleArcList_pair (u v : V) : cycleArcList [u, v] = [(u, v), (v, u)] := rfl

private lemma cycleArcList_eq_zip_rotate (L : List V) : cycleArcList L = L.zip (L.rotate 1) := by
  cases L <;> simp [List.rotate_cons_succ]

/-- The arc list of `L` has the same length as `L`. -/
@[simp] theorem length_cycleArcList (L : List V) : (cycleArcList L).length = L.length := by
  rw [cycleArcList_eq_zip_rotate, List.length_zip, List.length_rotate, min_self]
@[simp] theorem map_fst_cycleArcList (L : List V) : (cycleArcList L).map Prod.fst = L := by
  rw [cycleArcList_eq_zip_rotate, List.map_fst_zip]; exact (List.length_rotate L 1).symm.le
@[simp] theorem map_snd_cycleArcList (L : List V) :
    (cycleArcList L).map Prod.snd = L.rotate 1 := by
  rw [cycleArcList_eq_zip_rotate, List.map_snd_zip]; exact (List.length_rotate L 1).le
theorem nodup_cycleArcList_of_nodup {L : List V} (hnd : L.Nodup) : (cycleArcList L).Nodup :=
  ((map_fst_cycleArcList L).symm ▸ hnd : ((cycleArcList L).map Prod.fst).Nodup).of_map Prod.fst

theorem cycleArcList_rotate (L : List V) (k : ℕ) :
    cycleArcList (L.rotate k) = (cycleArcList L).rotate k := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  have hrot1 : (L.rotate k).rotate 1 = (L.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [List.getElem_rotate]
  simp only [cycleArcList_eq_zip_rotate, hrot1, List.getElem_rotate, List.length_zip,
    List.length_rotate, min_self, List.getElem_zip]

/-- The set of directed arcs appearing in `cycleArcList L`. -/
def cycleArcSet (L : List V) : Set (V × V) := {e | e ∈ cycleArcList L}
theorem cycleArcSet_def (L : List V) : cycleArcSet L = {e | e ∈ cycleArcList L} := rfl
@[simp, grind =] theorem mem_cycleArcSet {L : List V} {e : V × V} :
    e ∈ cycleArcSet L ↔ e ∈ cycleArcList L := .rfl
@[simp] theorem cycleArcSet_nil : cycleArcSet ([] : List V) = ∅ := by ext; simp
@[simp] theorem cycleArcSet_rotate (L : List V) (k : ℕ) :
    cycleArcSet (L.rotate k) = cycleArcSet L := by
  ext e; simp [cycleArcList_rotate, List.mem_rotate]

private lemma getElem_rotate_one_mem_cycleArcSet {L : List V} {i : ℕ} (hi : i < L.length) :
    (L[i]'hi, (L.rotate 1)[i]'(by simpa using hi)) ∈ cycleArcSet L := by
  rw [mem_cycleArcSet, cycleArcList_eq_zip_rotate]
  simpa using List.getElem_mem (show i < (L.zip (L.rotate 1)).length by simp [hi])

private lemma getElem_succ_mem_cycleArcSet {L : List V} {i : ℕ} (hi : i + 1 < L.length) :
    (L[i]'(Nat.lt_of_succ_lt hi), L[i + 1]'hi) ∈ cycleArcSet L := by
  have hi0 : i < L.length := Nat.lt_of_succ_lt hi
  have hrot : (L.rotate 1)[i]'(by simpa using hi0) = L[i + 1]'hi := by
    rw [List.getElem_rotate]; congr 1; exact Nat.mod_eq_of_lt hi
  exact hrot ▸ getElem_rotate_one_mem_cycleArcSet hi0

private lemma getElem_last_mem_cycleArcSet {L : List V} (hpos : 0 < L.length) :
    (L[L.length - 1]'(by omega), L[0]'hpos) ∈ cycleArcSet L := by
  have hr : L.length - 1 < L.length := by omega
  have hrot : (L.rotate 1)[L.length - 1]'(by simpa using hr) = L[0]'hpos := by
    rw [List.getElem_rotate]; congr 1
    rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
  exact hrot ▸ getElem_rotate_one_mem_cycleArcSet hr

/-- Characterization of `Digraph.IsDirectedCycle` in terms of `cycleArcList`. -/
theorem isDirectedCycle_iff_cycleArcList {D : Digraph V} {L : List V} :
    D.IsDirectedCycle L ↔ L ≠ [] ∧ L.Nodup ∧ ∀ e ∈ cycleArcList L, D.Adj e.1 e.2 := by
  cases L with
  | nil => simp [Digraph.isDirectedCycle_iff]
  | cons v vs =>
    rw [Digraph.isDirectedCycle_iff, cycleArcList_cons, List.forall_mem_iff_getElem,
      List.isChain_iff_getElem]
    simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil,
      Nat.zero_add, min_self, List.getElem_zip]
    refine ⟨fun ⟨hne, hnd, hch, hlast⟩ ↦ ⟨hne, hnd, fun i hi ↦ ?_⟩,
      fun ⟨hne, hnd, hall⟩ ↦ ⟨hne, hnd, fun i hi ↦ ?_, ?_⟩⟩
    · by_cases hlt : i < vs.length
      · rw [List.getElem_append_left hlt]; exact hch i (Nat.succ_lt_succ hlt)
      · have heq : i = vs.length := by omega
        subst heq
        rw [show (v :: vs)[vs.length] = (v :: vs).getLast hne by rw [List.getLast_eq_getElem]; rfl,
          show (vs ++ [v])[vs.length] = v by simp]
        exact hlast
    · have hi' : i < vs.length := by omega
      rw [show (v :: vs)[i + 1] = (vs ++ [v])[i]'(by simp; omega) from
        (List.getElem_append_left hi').symm]
      exact hall i (by omega)
    · rw [show (v :: vs).getLast hne = (v :: vs)[vs.length] by rw [List.getLast_eq_getElem]; rfl,
        show (v :: vs).head hne = (vs ++ [v])[vs.length] by simp]
      exact hall vs.length (Nat.lt_succ_self _)

theorem ncard_cycleArcSet_of_nodup {L : List V} (hnd : L.Nodup) :
    (cycleArcSet L).ncard = L.length := by
  classical
  have hcoe : cycleArcSet L = ((cycleArcList L).toFinset : Set (V × V)) := by ext; simp
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_cycleArcList_of_nodup hnd),
    length_cycleArcList]

private lemma eq_of_nodup_map {α β : Type*} {l : List α} {f : α → β} (h : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hf : f x = f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hij := (List.nodup_iff_injective_getElem.mp h)
    (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨j, by simp [hj]⟩) (by simpa using hf)
  simp [Fin.mk.inj hij]

private lemma eq_of_mem_cycleArcSet_fst_eq {L : List V} (hnd : L.Nodup) {u v₁ v₂ : V}
    (h₁ : (u, v₁) ∈ cycleArcSet L) (h₂ : (u, v₂) ∈ cycleArcSet L) : v₁ = v₂ :=
  (Prod.mk.inj (eq_of_nodup_map (f := Prod.fst) (by simpa using hnd) h₁ h₂ rfl)).2

private lemma eq_of_mem_cycleArcSet_snd_eq {L : List V} (hnd : L.Nodup) {u₁ u₂ v : V}
    (h₁ : (u₁, v) ∈ cycleArcSet L) (h₂ : (u₂, v) ∈ cycleArcSet L) : u₁ = u₂ :=
  (Prod.mk.inj (eq_of_nodup_map (f := Prod.snd)
    (by simpa using (List.nodup_rotate (n := 1)).mpr hnd) h₁ h₂ rfl)).1

/-- Two directed cycles have equal arc sets iff their vertex lists are cyclic rotations. -/
theorem cycleArcSet_eq_iff_isRotated {D₁ D₂ : Digraph V} {L₁ L₂ : List V}
    (h₁ : D₁.IsDirectedCycle L₁) (h₂ : D₂.IsDirectedCycle L₂) :
    cycleArcSet L₁ = cycleArcSet L₂ ↔ L₁ ~r L₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (cycleArcSet_rotate L₁ k).symm⟩
  have hlen : L₁.length = L₂.length := by
    rw [← ncard_cycleArcSet_of_nodup h₁.nodup, heq, ncard_cycleArcSet_of_nodup h₂.nodup]
  have hpos₂ : 0 < L₂.length := h₂.isDirectedPath.length_pos
  have hv₀ : L₂[0]'hpos₂ ∈ L₁ := by
    rw [← map_fst_cycleArcList L₁]
    exact List.mem_map.mpr ⟨_, heq ▸ getElem_rotate_one_mem_cycleArcSet hpos₂, rfl⟩
  obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hv₀
  let M := L₁.rotate k
  have hMnd : M.Nodup := List.nodup_rotate.mpr h₁.nodup
  have hMarc : cycleArcSet M = cycleArcSet L₂ := by rw [cycleArcSet_rotate, heq]
  refine ⟨k, List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
  induction i with
  | zero => rw [List.getElem_rotate]; simpa [Nat.mod_eq_of_lt hk] using hgetk
  | succ i ih =>
    have hm₂ : (M[i]'(Nat.lt_of_succ_lt hi₁), L₂[i + 1]'hi₂) ∈ cycleArcSet M := by
      rw [ih (Nat.lt_of_succ_lt hi₁) (Nat.lt_of_succ_lt hi₂), hMarc]
      exact getElem_succ_mem_cycleArcSet hi₂
    exact eq_of_mem_cycleArcSet_fst_eq hMnd (getElem_succ_mem_cycleArcSet hi₁) hm₂

/-- The family $\mathscr{C}(D)$ of simple directed cycles of `D` as arc sets modulo rotation. -/
def cycles (D : Digraph V) : Set (Set (V × V)) :=
  {C | ∃ L : List V, D.IsDirectedCycle L ∧ cycleArcSet L = C}
theorem cycles_def (D : Digraph V) :
    cycles D = {C | ∃ L : List V, D.IsDirectedCycle L ∧ cycleArcSet L = C} := rfl
@[simp, grind =] theorem mem_cycles_iff {D : Digraph V} {C : Set (V × V)} :
    C ∈ cycles D ↔ ∃ L : List V, D.IsDirectedCycle L ∧ cycleArcSet L = C := .rfl
theorem finite_of_mem_cycles {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D) : C.Finite := by
  classical
  obtain ⟨L, _, rfl⟩ := hC
  exact (show cycleArcSet L = ((cycleArcList L).toFinset : Set (V × V)) by ext; simp) ▸
    Finset.finite_toSet _
theorem pos_ncard_of_mem_cycles {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D) :
    0 < C.ncard := by
  obtain ⟨L, hL, rfl⟩ := hC
  exact (ncard_cycleArcSet_of_nodup hL.nodup).symm ▸ hL.isDirectedPath.length_pos
theorem two_le_ncard_of_mem_cycles_of_isLoopless {D : Digraph V} (hloop : D.IsLoopless)
    {C : Set (V × V)} (hC : C ∈ cycles D) : 2 ≤ C.ncard := by
  obtain ⟨L, hL, rfl⟩ := hC
  exact (ncard_cycleArcSet_of_nodup hL.nodup).symm ▸ hL.two_le_length_of_isLoopless hloop
theorem adj_of_mem_cycles {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D) {e : V × V}
    (he : e ∈ C) : D.Adj e.1 e.2 := by
  obtain ⟨L, hL, rfl⟩ := hC; exact (isDirectedCycle_iff_cycleArcList.mp hL).2.2 e he
theorem mem_cycles_of_forall_adj {D₁ D₂ : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D₁)
    (hadj : ∀ e ∈ C, D₂.Adj e.1 e.2) : C ∈ cycles D₂ := by
  obtain ⟨L, hL, rfl⟩ := hC; obtain ⟨hne, hnd, _⟩ := isDirectedCycle_iff_cycleArcList.mp hL
  exact ⟨L, isDirectedCycle_iff_cycleArcList.mpr ⟨hne, hnd, hadj⟩, rfl⟩
theorem cycles_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) : cycles D₁ ⊆ cycles D₂ :=
  fun _ hC ↦ mem_cycles_of_forall_adj hC fun _ he ↦ hle (adj_of_mem_cycles hC he)

private lemma reflTransGen_head_getLast_of_isChain {D : Digraph V} {L : List V} (h : L ≠ [])
    (hch : L.IsChain D.Adj) : Relation.ReflTransGen D.Adj (L.head h) (L.getLast h) := by
  induction L with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => exact .refl
    | cons b t' =>
      exact .head (List.isChain_cons_cons.mp hch).1
        (ih (List.cons_ne_nil b t') (List.isChain_cons_cons.mp hch).2)

private lemma exists_closed_chain_of_transGen {D : Digraph V} {u v : V}
    (ht : Relation.TransGen D.Adj u v) :
    ∃ W : List V, ∃ h : W ≠ [], W.head h = u ∧ D.Adj (W.getLast h) v ∧ W.IsChain D.Adj := by
  induction ht with
  | single huv => exact ⟨[u], List.cons_ne_nil _ _, rfl, huv, List.isChain_singleton u⟩
  | @tail x y _ hxy ih =>
    obtain ⟨W, hW, hhead, hlast, hch⟩ := ih
    refine ⟨W ++ [x], by simp, by simp [List.head_append_of_ne_nil hW, hhead], by simpa using hxy,
      List.isChain_append.mpr ⟨hch, List.isChain_singleton x, fun a ha b hb ↦ ?_⟩⟩
    rwa [← (by simpa [List.getLast?_eq_some_getLast hW] using ha : W.getLast hW = a),
      ← (by simpa using hb : x = b)]

/-- A digraph contains at least one simple directed cycle iff it is not acyclic. -/
theorem cycles_nonempty_iff_not_isAcyclic {D : Digraph V} :
    (cycles D).Nonempty ↔ ¬ D.IsAcyclic := by
  refine ⟨fun ⟨_, L, hL, _⟩ hacyc ↦ hacyc (L.head hL.ne_nil)
    (Relation.TransGen.tail' (reflTransGen_head_getLast_of_isChain hL.ne_nil hL.isChain)
      hL.adj_getLast_head), fun hnot ↦ ?_⟩
  classical
  rw [Digraph.isAcyclic_iff] at hnot; push Not at hnot; obtain ⟨v₀, hv₀⟩ := hnot
  obtain ⟨W₀, hW₀, hhead₀, hlast₀, hch₀⟩ := exists_closed_chain_of_transGen hv₀
  let P : ℕ → Prop := fun n ↦
    ∃ W : List V, ∃ h : W ≠ [], W.length = n ∧ W.IsChain D.Adj ∧ D.Adj (W.getLast h) (W.head h)
  have hex : ∃ n, P n := ⟨W₀.length, W₀, hW₀, rfl, hch₀, hhead₀.symm ▸ hlast₀⟩
  obtain ⟨W, hW, hlen, hch, hclose⟩ := Nat.find_spec hex
  refine ⟨cycleArcSet W, W, ⟨hW, ?_, hch, hclose⟩, rfl⟩; by_contra hnotnd
  rw [List.nodup_iff_injective_getElem, Function.not_injective_iff] at hnotnd
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnotnd
  have hsub : ∀ {a b : ℕ} (hab : a < b) (hb : b < W.length),
      W[a]'(lt_trans hab hb) = W[b]'hb → P (b - a) := fun {a b} hab hb hab_eq ↦ by
    let U := (W.drop a).take (b - a)
    have hUlen : U.length = b - a := by simp only [U, List.length_take, List.length_drop]; omega
    have hUne : U ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hUhead : U.head hUne = W[a]'(lt_trans hab hb) := by
      rw [List.head_eq_getElem_zero]; simp [U]
    have hUlast : U.getLast hUne = W[b - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]; simp only [U, hUlen, List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hadj : D.Adj (W[b - 1]'(by omega)) (W[b]'hb) := by
      simpa [show b - 1 + 1 = b by omega] using List.isChain_iff_getElem.mp hch (b - 1) (by omega)
    exact ⟨U, hUne, hUlen, (hch.drop a).take (b - a), by rwa [hUlast, hUhead, hab_eq]⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact Nat.find_min hex (by omega) (hsub hlt hj heq)
  · exact Nat.find_min hex (by omega) (hsub hgt hi heq.symm)

/-- A digraph has empty cycle family $\mathscr{C}(D) = \emptyset$ iff it is acyclic. -/
theorem cycles_eq_empty_iff_isAcyclic {D : Digraph V} : cycles D = ∅ ↔ D.IsAcyclic := by
  rw [← Set.not_nonempty_iff_eq_empty, cycles_nonempty_iff_not_isAcyclic, not_not]

/-- The set of vertices visited by an arc set `C`, defined as the set of arc tails. -/
def cycleVerts (C : Set (V × V)) : Set V := Prod.fst '' C
theorem cycleVerts_def (C : Set (V × V)) : cycleVerts C = Prod.fst '' C := rfl
@[simp, grind =] theorem mem_cycleVerts_iff {C : Set (V × V)} {u : V} :
    u ∈ cycleVerts C ↔ ∃ v : V, (u, v) ∈ C :=
  ⟨fun ⟨⟨_, y⟩, hxy, rfl⟩ ↦ ⟨y, hxy⟩, fun ⟨v, huv⟩ ↦ ⟨(u, v), huv, rfl⟩⟩
theorem mem_cycleVerts_iff_exists_out {C : Set (V × V)} {u : V} :
    u ∈ cycleVerts C ↔ ∃ v : V, (u, v) ∈ C := mem_cycleVerts_iff
theorem finite_cycleVerts_of_mem_cycles {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D) :
    (cycleVerts C).Finite := (finite_of_mem_cycles hC).image Prod.fst
private lemma cycleVerts_cycleArcSet (L : List V) : cycleVerts (cycleArcSet L) = {v | v ∈ L} := by
  ext u; rw [cycleVerts_def, Set.mem_image]; refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · rcases h with ⟨⟨a, b⟩, he, rfl⟩
    rw [← map_fst_cycleArcList L]; exact List.mem_map.mpr ⟨(a, b), he, rfl⟩
  · rw [← map_fst_cycleArcList L] at hu
    obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp hu; exact ⟨(a, b), he, rfl⟩
theorem image_snd_eq_cycleVerts_of_mem_cycles {D : Digraph V} {C : Set (V × V)}
    (hC : C ∈ cycles D) : Prod.snd '' C = cycleVerts C := by
  obtain ⟨L, _, rfl⟩ := hC; rw [cycleVerts_cycleArcSet]; ext v
  simp only [Set.mem_image, mem_cycleArcSet, Set.mem_ofPred_eq]
  rw [← List.mem_rotate (n := 1), ← map_snd_cycleArcList L, List.mem_map]
theorem mem_cycleVerts_iff_exists_in {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D)
    {v : V} : v ∈ cycleVerts C ↔ ∃ u : V, (u, v) ∈ C := by
  rw [← image_snd_eq_cycleVerts_of_mem_cycles hC]
  exact ⟨fun ⟨⟨x, _⟩, hxy, rfl⟩ ↦ ⟨x, hxy⟩, fun ⟨u, huv⟩ ↦ ⟨(u, v), huv, rfl⟩⟩
theorem ncard_cycleVerts_eq_ncard_of_mem_cycles {D : Digraph V} {C : Set (V × V)}
    (hC : C ∈ cycles D) : (cycleVerts C).ncard = C.ncard := by
  classical
  obtain ⟨L, hL, rfl⟩ := hC
  have hcoe : ({v : V | v ∈ L} : Set V) = (L.toFinset : Set V) := by ext; simp
  rw [cycleVerts_cycleArcSet, ncard_cycleArcSet_of_nodup hL.nodup, hcoe, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hL.nodup]
theorem eq_of_mem_cycles_fst_eq {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D)
    {u v₁ v₂ : V} (h₁ : (u, v₁) ∈ C) (h₂ : (u, v₂) ∈ C) : v₁ = v₂ := by
  obtain ⟨L, hL, rfl⟩ := hC; exact eq_of_mem_cycleArcSet_fst_eq hL.nodup h₁ h₂
theorem eq_of_mem_cycles_snd_eq {D : Digraph V} {C : Set (V × V)} (hC : C ∈ cycles D)
    {u₁ u₂ v : V} (h₁ : (u₁, v) ∈ C) (h₂ : (u₂, v) ∈ C) : u₁ = u₂ := by
  obtain ⟨L, hL, rfl⟩ := hC; exact eq_of_mem_cycleArcSet_snd_eq hL.nodup h₁ h₂

/-- No simple directed cycle is a proper subset of another simple directed cycle. -/
theorem eq_of_mem_cycles_subset {D₁ D₂ : Digraph V} {C₁ C₂ : Set (V × V)}
    (hC₁ : C₁ ∈ cycles D₁) (hC₂ : C₂ ∈ cycles D₂) (hsub : C₁ ⊆ C₂) : C₁ = C₂ := by
  obtain ⟨L₁, hL₁, rfl⟩ := hC₁; obtain ⟨L₂, hL₂, rfl⟩ := hC₂
  have hlen_le : L₁.length ≤ L₂.length := by
    rw [← ncard_cycleArcSet_of_nodup hL₁.nodup, ← ncard_cycleArcSet_of_nodup hL₂.nodup]
    exact Set.ncard_le_ncard hsub (finite_of_mem_cycles ⟨L₂, hL₂, rfl⟩)
  have hpos₁ : 0 < L₁.length := hL₁.isDirectedPath.length_pos
  have hv₀ : L₁[0]'hpos₁ ∈ L₂ := by
    rw [← map_fst_cycleArcList L₂]
    exact List.mem_map.mpr ⟨_, hsub (getElem_rotate_one_mem_cycleArcSet hpos₁), rfl⟩
  obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hv₀
  let M := L₂.rotate k
  have hMnd : M.Nodup := List.nodup_rotate.mpr hL₂.nodup
  have hMarc : cycleArcSet M = cycleArcSet L₂ := cycleArcSet_rotate L₂ k
  have hMlen : M.length = L₂.length := List.length_rotate L₂ k
  have hagree : ∀ i (hi : i < L₁.length), L₁[i]'hi = M[i]'(by omega) := fun i hi ↦ by
    induction i with
    | zero => rw [List.getElem_rotate]; simpa [Nat.mod_eq_of_lt hk] using hgetk.symm
    | succ i ih =>
      have hm₁ : (M[i]'(by omega), L₁[i + 1]'hi) ∈ cycleArcSet M := by
        rw [← ih (Nat.lt_of_succ_lt hi), hMarc]; exact hsub (getElem_succ_mem_cycleArcSet hi)
      exact eq_of_mem_cycleArcSet_fst_eq hMnd hm₁ (getElem_succ_mem_cycleArcSet (by omega))
  have hnot_lt : ¬ L₁.length < M.length := fun hlt ↦ by
    have hm₁ : (M[L₁.length - 1]'(by omega), L₁[0]'hpos₁) ∈ cycleArcSet M := by
      rw [← hagree (L₁.length - 1) (by omega), hMarc]
      exact hsub (getElem_last_mem_cycleArcSet hpos₁)
    have heq0 : M[0]'(by omega) = M[L₁.length - 1 + 1]'(by omega) :=
      (hagree 0 hpos₁).symm.trans
        (eq_of_mem_cycleArcSet_fst_eq hMnd hm₁ (getElem_succ_mem_cycleArcSet (by omega)))
    have h0eq : 0 = L₁.length - 1 + 1 := Fin.mk.inj <|
      (List.nodup_iff_injective_getElem.mp hMnd) (a₁ := ⟨0, by omega⟩)
        (a₂ := ⟨L₁.length - 1 + 1, by omega⟩) heq0
    omega
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (finite_of_mem_cycles ⟨L₂, hL₂, rfl⟩)
  rw [ncard_cycleArcSet_of_nodup hL₁.nodup, ncard_cycleArcSet_of_nodup hL₂.nodup]; omega

theorem mem_cycles_pair_iff {D : Digraph V} {u v : V} (hne : u ≠ v) :
    ({(u, v), (v, u)} : Set (V × V)) ∈ cycles D ↔ D.Adj u v ∧ D.Adj v u := by
  have hset : cycleArcSet [u, v] = ({(u, v), (v, u)} : Set (V × V)) := by
    ext e; simp [cycleArcSet, or_comm]
  refine ⟨fun hC ↦ ⟨adj_of_mem_cycles hC (e := (u, v)) (by simp),
    adj_of_mem_cycles hC (e := (v, u)) (by simp)⟩,
    fun ⟨huv, hvu⟩ ↦ ⟨[u, v], isDirectedCycle_iff_cycleArcList.mpr ⟨by simp, by simp [hne], ?_⟩,
      hset⟩⟩
  rintro e he; rcases (by simpa using he : e = (u, v) ∨ e = (v, u)) with rfl | rfl <;> assumption

/-- Characterization of `2`-cycles in `cycles D`. -/
theorem mem_cycles_and_ncard_eq_two_iff {D : Digraph V} {C : Set (V × V)} :
    C ∈ cycles D ∧ C.ncard = 2 ↔
      ∃ u v : V, u ≠ v ∧ D.Adj u v ∧ D.Adj v u ∧ C = {(u, v), (v, u)} := by
  have hpair (u v : V) : cycleArcSet [u, v] = ({(u, v), (v, u)} : Set (V × V)) := by
    ext e; simp [cycleArcSet, or_comm]
  refine ⟨fun ⟨hC, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨L, hL, rfl⟩ := hC; rw [ncard_cycleArcSet_of_nodup hL.nodup] at hcard
    obtain ⟨u, v, rfl⟩ : ∃ u v : V, L = [u, v] := by
      rcases L with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hcard; exact ⟨u, v, rfl⟩
    have hne : u ≠ v := by simpa using hL.nodup
    have hmem : ({(u, v), (v, u)} : Set (V × V)) ∈ cycles D := hpair u v ▸ ⟨[u, v], hL, rfl⟩
    exact ⟨u, v, hne, ((mem_cycles_pair_iff hne).mp hmem).1,
      ((mem_cycles_pair_iff hne).mp hmem).2, hpair u v⟩
  · rcases h with ⟨u, v, hne, huv, hvu, rfl⟩
    exact ⟨(mem_cycles_pair_iff hne).mpr ⟨huv, hvu⟩,
      by rw [← hpair u v, ncard_cycleArcSet_of_nodup (by simp [hne])]; rfl⟩

/-- An arc `e` is a chord of `C` in `D` if `e` is an arc of `D` outside `C` between `cycleVerts C`.
-/
def IsChord (D : Digraph V) (C : Set (V × V)) (e : V × V) : Prop :=
  D.Adj e.1 e.2 ∧ e ∉ C ∧ e.1 ∈ cycleVerts C ∧ e.2 ∈ cycleVerts C
theorem isChord_def (D : Digraph V) (C : Set (V × V)) (e : V × V) :
    IsChord D C e = (D.Adj e.1 e.2 ∧ e ∉ C ∧ e.1 ∈ cycleVerts C ∧ e.2 ∈ cycleVerts C) := rfl
@[simp, grind =] theorem isChord_iff {D : Digraph V} {C : Set (V × V)} {e : V × V} :
    IsChord D C e ↔ D.Adj e.1 e.2 ∧ e ∉ C ∧ e.1 ∈ cycleVerts C ∧ e.2 ∈ cycleVerts C := .rfl
/-- A cycle `C` of `D` is chordless if it belongs to `cycles D` and admits no chord in `D`. -/
def IsChordlessCycle (D : Digraph V) (C : Set (V × V)) : Prop :=
  C ∈ cycles D ∧ ∀ e : V × V, ¬ IsChord D C e
theorem isChordlessCycle_def (D : Digraph V) (C : Set (V × V)) :
    IsChordlessCycle D C = (C ∈ cycles D ∧ ∀ e : V × V, ¬ IsChord D C e) := rfl
@[simp, grind =] theorem isChordlessCycle_iff {D : Digraph V} {C : Set (V × V)} :
    IsChordlessCycle D C ↔ C ∈ cycles D ∧ ∀ e : V × V, ¬ IsChord D C e := .rfl

/-- Chord-shortcut surgery: any chord `e` of a cycle `C` in a loopless digraph `D` shortcuts `C`
into a strictly shorter cycle `C' ∈ cycles D` containing `e`, using only arcs of `C ∪ {e}`, and
visiting a subset of `cycleVerts C`. -/
theorem exists_shorter_cycle_of_isChord {D : Digraph V} (hloop : D.IsLoopless)
    {C : Set (V × V)} (hC : C ∈ cycles D) {e : V × V} (hchord : IsChord D C e) :
    ∃ C' ∈ cycles D, e ∈ C' ∧ C' \ {e} ⊆ C ∧ cycleVerts C' ⊆ cycleVerts C ∧
      C'.ncard < C.ncard := by
  obtain ⟨L, hL, rfl⟩ := hC; rcases e with ⟨u, v⟩; obtain ⟨huv, henot, huV, hvV⟩ := hchord
  rw [cycleVerts_cycleArcSet] at huV hvV; obtain ⟨k, hk, hv_eq⟩ := List.getElem_of_mem hvV
  let M := L.rotate k
  have hM : D.IsDirectedCycle M := hL.rotate k
  have hMarc : cycleArcSet M = cycleArcSet L := cycleArcSet_rotate L k
  have hMlen : M.length = L.length := List.length_rotate L k
  have hMpos : 0 < M.length := hM.isDirectedPath.length_pos
  have hM0 : M[0]'hMpos = v := by rw [List.getElem_rotate]; simpa [Nat.mod_eq_of_lt hk] using hv_eq
  have huM : u ∈ M := (List.mem_rotate (n := k)).mpr huV
  obtain ⟨m, hm, hu_eq⟩ := List.getElem_of_mem huM
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    subst hm0; exact hloop.ne_of_adj huv (hu_eq.symm.trans hM0)
  have hm_lt : m + 1 < M.length := by
    by_contra hge; have hmeq : m = M.length - 1 := by omega
    exact henot (hMarc ▸ by simpa [← hmeq, hu_eq, hM0] using getElem_last_mem_cycleArcSet hMpos)
  let L' := M.take (m + 1)
  have hL'len : L'.length = m + 1 := List.length_take_of_le hm_lt.le
  have hL'ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL'nd : L'.Nodup := hM.nodup.sublist (List.take_sublist _ _)
  have hL'head : L'.head hL'ne = v := by
    rw [List.head_eq_getElem_zero, List.getElem_take]; exact hM0
  have hL'last : L'.getLast hL'ne = u := by
    rw [List.getLast_eq_getElem]; simp [hL'len, L', hu_eq]
  have hL' : D.IsDirectedCycle L' :=
    ⟨hL'ne, hL'nd, hM.isChain.take (m + 1), by rwa [hL'last, hL'head]⟩
  refine ⟨cycleArcSet L', ⟨L', hL', rfl⟩,
    by simpa [hL'len, L', hu_eq, hM0] using getElem_last_mem_cycleArcSet (L := L') (by omega),
    ?_, ?_, ?_⟩
  · intro x ⟨hx, hxne⟩; rw [← hMarc]; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < m + 1 := by simpa [hL'len] using hi
    by_cases him : i < m
    · rw [show (cycleArcList L')[i] = (M[i]'(by omega), M[i + 1]'(by omega)) by
        simp only [cycleArcList_eq_zip_rotate, List.getElem_zip, List.getElem_rotate, hL'len,
          Nat.mod_eq_of_lt (by omega : i + 1 < m + 1), L', List.getElem_take]]
      exact getElem_succ_mem_cycleArcSet (by omega)
    · have hieq : i = m := by omega
      subst hieq
      exact (hxne (by simp only [cycleArcList_eq_zip_rotate, List.getElem_zip, List.getElem_rotate,
        hL'len, Nat.mod_self, L', List.getElem_take, hu_eq, hM0, Set.mem_singleton_iff])).elim
  · rw [cycleVerts_cycleArcSet, cycleVerts_cycleArcSet]
    exact fun _ hw ↦ (List.mem_rotate (n := k)).mp (List.mem_of_mem_take hw)
  · rw [ncard_cycleArcSet_of_nodup hL'nd, ncard_cycleArcSet_of_nodup hL.nodup, hL'len, ← hMlen]
    exact hm_lt

/-- Every `2`-cycle in a loopless digraph is chordless. -/
theorem isChordlessCycle_of_mem_cycles_ncard_eq_two {D : Digraph V} (hloop : D.IsLoopless)
    {C : Set (V × V)} (hC : C ∈ cycles D) (hcard : C.ncard = 2) : IsChordlessCycle D C := by
  refine ⟨hC, fun e hch ↦ ?_⟩
  obtain ⟨C', hC', -, -, -, hlt⟩ := exists_shorter_cycle_of_isChord hloop hC hch
  have := two_le_ncard_of_mem_cycles_of_isLoopless hloop hC'; omega

end DirectedCycles

/-! ### 2. Capacitated Functions, Monitored Set $M(\rho)$, and CPDS -/

section CapacitatedPowerDomination
variable {V W : Type*}

/-- A PMU channel assignment $\rho$ on `G`, consisting of PMU locations `dom` ($S_\rho$) and
assigned neighbor subsets `neighbors u` ($\rho(u) \subseteq N(u)$ on `dom`, $\emptyset$ outside).
-/
@[ext]
structure DomAssignment (G : SimpleGraph V) where
  /-- The set $S_\rho = \mathrm{Dom}(\rho)$ of PMU locations. -/
  dom : Set V
  /-- The assigned monitored neighbor subset $\rho(u)$ for $u \in S_\rho$ ($\emptyset$ outside). -/
  neighbors : V → Set V
  /-- Every vertex in `dom` only monitors vertices in its open neighborhood. -/
  neighbors_subset_of_mem : ∀ ⦃u : V⦄, u ∈ dom → neighbors u ⊆ G.neighborSet u
  /-- Every vertex outside `dom` is assigned the empty set. -/
  neighbors_eq_empty_of_notMem : ∀ ⦃u : V⦄, u ∉ dom → neighbors u = ∅

/-- Coercion evaluating a dominating channel assignment on a vertex. -/
instance {G : SimpleGraph V} : CoeFun (DomAssignment G) (fun _ ↦ V → Set V) where
  coe := DomAssignment.neighbors
@[simp] theorem DomAssignment.mk_apply {G : SimpleGraph V} (dom : Set V) (nb : V → Set V)
    (hsub : ∀ ⦃u : V⦄, u ∈ dom → nb u ⊆ G.neighborSet u)
    (hemp : ∀ ⦃u : V⦄, u ∉ dom → nb u = ∅) (u : V) :
    (DomAssignment.mk dom nb hsub hemp : DomAssignment G) u = nb u := rfl

theorem DomAssignment.ext_dom_apply {G : SimpleGraph V} {ρ₁ ρ₂ : DomAssignment G} :
    ρ₁ = ρ₂ ↔ ρ₁.dom = ρ₂.dom ∧ ∀ u ∈ ρ₁.dom, ρ₁ u = ρ₂ u := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hdom, hnb⟩ ↦ DomAssignment.ext hdom ?_⟩
  ext u v; by_cases hu : u ∈ ρ₁.dom; · rw [hnb u hu]
  rw [ρ₁.neighbors_eq_empty_of_notMem hu, ρ₂.neighbors_eq_empty_of_notMem (hdom ▸ hu)]

theorem DomAssignment.apply_subset_neighborSet {G : SimpleGraph V} (ρ : DomAssignment G)
    (u : V) : ρ u ⊆ G.neighborSet u := by
  by_cases hu : u ∈ ρ.dom; · exact ρ.neighbors_subset_of_mem hu
  simp [ρ.neighbors_eq_empty_of_notMem hu]

theorem DomAssignment.apply_eq_empty_of_notMem {G : SimpleGraph V} {ρ : DomAssignment G} {u : V}
    (hu : u ∉ ρ.dom) : ρ u = ∅ := ρ.neighbors_eq_empty_of_notMem hu

theorem DomAssignment.mem_dom_and_adj_of_mem_apply {G : SimpleGraph V} {ρ : DomAssignment G}
    {u v : V} (hv : v ∈ ρ u) : u ∈ ρ.dom ∧ G.Adj u v :=
  ⟨by_contra fun hu ↦ by simp [ρ.apply_eq_empty_of_notMem hu] at hv,
    ρ.apply_subset_neighborSet u hv⟩

/-- Canonical equivalence between `DomAssignment G` and dependent pairs `⟨S, f⟩` with
`f u ⊆ G.neighborSet u.1` for all `u : S`. -/
noncomputable def DomAssignment.equivSigma {G : SimpleGraph V} :
    DomAssignment G ≃ (S : Set V) × {f : S → Set V // ∀ u : S, f u ⊆ G.neighborSet u.1} where
  toFun ρ := ⟨ρ.dom, ⟨fun u ↦ ρ u.1, fun u ↦ ρ.neighbors_subset_of_mem u.2⟩⟩
  invFun p :=
    { dom := p.1
      neighbors := fun u ↦
        @dite _ (u ∈ p.1) (Classical.propDecidable _) (fun hu ↦ p.2.1 ⟨u, hu⟩) (fun _ ↦ ∅)
      neighbors_subset_of_mem := by intro u hu; split_ifs; exact p.2.2 ⟨u, hu⟩
      neighbors_eq_empty_of_notMem := by intro u hu; split_ifs; rfl }
  left_inv ρ := by
    rw [DomAssignment.ext_dom_apply]; refine ⟨rfl, fun u hu ↦ ?_⟩
    change @dite _ (u ∈ ρ.dom) (Classical.propDecidable _) (fun _ ↦ ρ u) (fun _ ↦ ∅) = ρ u
    split_ifs with h; exacts [rfl, (h hu).elim]
  right_inv := by
    rintro ⟨S, f, hf⟩; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ⟨u, hu⟩ ↦ ?_)))
    change @dite _ (u ∈ S) (Classical.propDecidable _) (fun hu' ↦ f ⟨u, hu'⟩) (fun _ ↦ ∅) =
      f ⟨u, hu⟩
    split_ifs with h; exacts [rfl, (h hu).elim]

@[simp] theorem DomAssignment.equivSigma_apply_fst {G : SimpleGraph V} (ρ : DomAssignment G) :
    ρ.equivSigma.1 = ρ.dom := rfl
@[simp] theorem DomAssignment.equivSigma_apply_snd {G : SimpleGraph V} (ρ : DomAssignment G)
    (u : ρ.dom) : ρ.equivSigma.2.1 u = ρ u.1 := rfl
@[simp] theorem DomAssignment.equivSigma_symm_dom {G : SimpleGraph V}
    (p : (S : Set V) × {f : S → Set V // ∀ u : S, f u ⊆ G.neighborSet u.1}) :
    (DomAssignment.equivSigma.symm p).dom = p.1 := rfl
@[simp] theorem DomAssignment.equivSigma_symm_apply_of_mem {G : SimpleGraph V}
    (p : (S : Set V) × {f : S → Set V // ∀ u : S, f u ⊆ G.neighborSet u.1}) {u : V}
    (hu : u ∈ p.1) : DomAssignment.equivSigma.symm p u = p.2.1 ⟨u, hu⟩ := by
  change @dite _ (u ∈ p.1) (Classical.propDecidable _) (fun hu' ↦ p.2.1 ⟨u, hu'⟩) (fun _ ↦ ∅) = _
  split_ifs; rfl
@[simp] theorem DomAssignment.equivSigma_symm_apply_of_notMem {G : SimpleGraph V}
    (p : (S : Set V) × {f : S → Set V // ∀ u : S, f u ⊆ G.neighborSet u.1}) {u : V}
    (hu : u ∉ p.1) : DomAssignment.equivSigma.symm p u = ∅ := by
  change @dite _ (u ∈ p.1) (Classical.propDecidable _) (fun hu' ↦ p.2.1 ⟨u, hu'⟩) (fun _ ↦ ∅) = ∅
  split_ifs; rfl

/-- Trivial `0`-channel assignment placing a PMU at every vertex with empty neighbor sets. -/
def DomAssignment.univEmpty (G : SimpleGraph V) : DomAssignment G :=
  ⟨Set.univ, fun _ ↦ ∅, fun _ _ ↦ Set.empty_subset _, fun _ _ ↦ rfl⟩
@[simp] theorem DomAssignment.univEmpty_dom (G : SimpleGraph V) :
    (DomAssignment.univEmpty G).dom = Set.univ := rfl
@[simp] theorem DomAssignment.univEmpty_apply (G : SimpleGraph V) (u : V) :
    DomAssignment.univEmpty G u = ∅ := rfl

/-- Uncapacitated PMU assignment on `S`, assigning `G.neighborSet u` to every `u ∈ S`. -/
noncomputable def DomAssignment.fullOfSet (G : SimpleGraph V) (S : Set V) : DomAssignment G where
  dom := S
  neighbors u := @ite _ (u ∈ S) (Classical.propDecidable _) (G.neighborSet u) ∅
  neighbors_subset_of_mem _ hu := by split_ifs; exact Set.Subset.rfl
  neighbors_eq_empty_of_notMem _ hu := by split_ifs; rfl
@[simp] theorem DomAssignment.fullOfSet_dom (G : SimpleGraph V) (S : Set V) :
    (DomAssignment.fullOfSet G S).dom = S := rfl
@[simp] theorem DomAssignment.fullOfSet_apply_of_mem (G : SimpleGraph V) {S : Set V} {u : V}
    (hu : u ∈ S) : DomAssignment.fullOfSet G S u = G.neighborSet u := by
  change @ite _ (u ∈ S) (Classical.propDecidable _) (G.neighborSet u) ∅ = _; split_ifs; rfl
@[simp] theorem DomAssignment.fullOfSet_apply_of_notMem (G : SimpleGraph V) {S : Set V} {u : V}
    (hu : u ∉ S) : DomAssignment.fullOfSet G S u = ∅ := by
  change @ite _ (u ∈ S) (Classical.propDecidable _) (G.neighborSet u) ∅ = ∅; split_ifs; rfl
/-- Zero-channel PMU assignment on `S`, assigning `∅` to every vertex. -/
def DomAssignment.emptyOfSet (G : SimpleGraph V) (S : Set V) : DomAssignment G :=
  ⟨S, fun _ ↦ ∅, fun _ _ ↦ Set.empty_subset _, fun _ _ ↦ rfl⟩
@[simp] theorem DomAssignment.emptyOfSet_dom (G : SimpleGraph V) (S : Set V) :
    (DomAssignment.emptyOfSet G S).dom = S := rfl
@[simp] theorem DomAssignment.emptyOfSet_apply (G : SimpleGraph V) (S : Set V) (u : V) :
    DomAssignment.emptyOfSet G S u = ∅ := rfl
/-- Upgrades low-degree PMU locations `u ∈ ρ.dom` (`|N(u)| ≤ k`) to monitor `G.neighborSet u`. -/
noncomputable def DomAssignment.upgradeLowDegree {G : SimpleGraph V} (k : ℕ)
    (ρ : DomAssignment G) : DomAssignment G where
  dom := ρ.dom
  neighbors u := @ite _ (u ∈ ρ.dom ∧ (G.neighborSet u).Finite ∧ (G.neighborSet u).ncard ≤ k)
    (Classical.propDecidable _) (G.neighborSet u) (ρ u)
  neighbors_subset_of_mem u _ := by
    split_ifs; · exact Set.Subset.rfl
    exact ρ.apply_subset_neighborSet u
  neighbors_eq_empty_of_notMem u hu := by
    split_ifs with h; · exact (hu h.1).elim
    exact ρ.apply_eq_empty_of_notMem hu
@[simp] theorem DomAssignment.upgradeLowDegree_dom {G : SimpleGraph V} (k : ℕ)
    (ρ : DomAssignment G) : (ρ.upgradeLowDegree k).dom = ρ.dom := rfl
theorem DomAssignment.subset_upgradeLowDegree {G : SimpleGraph V} (k : ℕ) (ρ : DomAssignment G)
    (u : V) : ρ u ⊆ ρ.upgradeLowDegree k u := by
  change ρ u ⊆ @ite _ (u ∈ ρ.dom ∧ (G.neighborSet u).Finite ∧ (G.neighborSet u).ncard ≤ k)
    (Classical.propDecidable _) (G.neighborSet u) (ρ u)
  split_ifs; · exact ρ.apply_subset_neighborSet u
  exact Set.Subset.rfl
/-- An assignment `ρ` is `$k$-capacitated` if every `u ∈ ρ.dom` monitors at most `k` neighbors. -/
def DomAssignment.IsKCapacitated {G : SimpleGraph V} (k : ℕ) (ρ : DomAssignment G) : Prop :=
  ∀ u ∈ ρ.dom, (ρ u).Finite ∧ (ρ u).ncard ≤ k
theorem DomAssignment.isKCapacitated_def {G : SimpleGraph V} (k : ℕ) (ρ : DomAssignment G) :
    ρ.IsKCapacitated k = ∀ u ∈ ρ.dom, (ρ u).Finite ∧ (ρ u).ncard ≤ k := rfl
@[grind =] theorem DomAssignment.isKCapacitated_iff {G : SimpleGraph V} {k : ℕ}
    {ρ : DomAssignment G} :
    ρ.IsKCapacitated k ↔ ∀ u ∈ ρ.dom, (ρ u).Finite ∧ (ρ u).ncard ≤ k := .rfl
@[simp] theorem DomAssignment.isKCapacitated_iff_ncard [Finite V] {G : SimpleGraph V} {k : ℕ}
    {ρ : DomAssignment G} : ρ.IsKCapacitated k ↔ ∀ u ∈ ρ.dom, (ρ u).ncard ≤ k :=
  ⟨fun h u hu ↦ (h u hu).2, fun h u hu ↦ ⟨Set.toFinite _, h u hu⟩⟩
theorem DomAssignment.IsKCapacitated.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} {ρ : DomAssignment G}
    (hk : k₁ ≤ k₂) (hρ : ρ.IsKCapacitated k₁) : ρ.IsKCapacitated k₂ :=
  fun u hu ↦ ⟨(hρ u hu).1, (hρ u hu).2.trans hk⟩
theorem DomAssignment.IsKCapacitated.upgradeLowDegree {G : SimpleGraph V} {k : ℕ}
    {ρ : DomAssignment G} (hρ : ρ.IsKCapacitated k) : (ρ.upgradeLowDegree k).IsKCapacitated k := by
  intro u hu; let c := u ∈ ρ.dom ∧ (G.neighborSet u).Finite ∧ (G.neighborSet u).ncard ≤ k
  change (@ite _ c (Classical.propDecidable _) (G.neighborSet u) (ρ u)).Finite ∧
    (@ite _ c (Classical.propDecidable _) (G.neighborSet u) (ρ u)).ncard ≤ k
  split_ifs with h; · exact ⟨h.2.1, h.2.2⟩
  exact hρ u hu

/-- Closure predicate for `M` under the domination rule (DR) and propagation rule (PR). -/
def IsMonitoredClosed (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G) (M : Set V) : Prop :=
  (∀ u ∈ ρ.dom, ∀ v ∈ ρ u ∪ {u}, v ∈ M) ∧
    (∀ u ∈ V_P ∩ M, ∀ v ∈ G.neighborSet u, G.neighborSet u \ {v} ⊆ M → v ∈ M)
theorem isMonitoredClosed_def (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G)
    (M : Set V) :
    IsMonitoredClosed G V_P ρ M =
      ((∀ u ∈ ρ.dom, ∀ v ∈ ρ u ∪ {u}, v ∈ M) ∧
        (∀ u ∈ V_P ∩ M, ∀ v ∈ G.neighborSet u, G.neighborSet u \ {v} ⊆ M → v ∈ M)) := rfl
@[simp, grind =] theorem isMonitoredClosed_iff {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {M : Set V} :
    IsMonitoredClosed G V_P ρ M ↔
      (∀ u ∈ ρ.dom, ∀ v ∈ ρ u ∪ {u}, v ∈ M) ∧
        (∀ u ∈ V_P ∩ M, ∀ v ∈ G.neighborSet u, G.neighborSet u \ {v} ⊆ M → v ∈ M) := .rfl
theorem isMonitoredClosed_univ (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G) :
    IsMonitoredClosed G V_P ρ Set.univ := ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- The monitored set $M(\rho)$ of `ρ` with respect to zero-injection set `V_P`. -/
def DomAssignment.monitoredSet {G : SimpleGraph V} (V_P : Set V) (ρ : DomAssignment G) : Set V :=
  sInf {M : Set V | IsMonitoredClosed G V_P ρ M}
theorem DomAssignment.monitoredSet_def {G : SimpleGraph V} (V_P : Set V) (ρ : DomAssignment G) :
    ρ.monitoredSet V_P = sInf {M : Set V | IsMonitoredClosed G V_P ρ M} := rfl
theorem DomAssignment.isMonitoredClosed_monitoredSet {G : SimpleGraph V} (V_P : Set V)
    (ρ : DomAssignment G) : IsMonitoredClosed G V_P ρ (ρ.monitoredSet V_P) := by
  rw [monitoredSet_def, Set.sInf_eq_sInter]
  exact ⟨fun u hu v hv ↦ Set.mem_sInter.mpr fun M hM ↦ hM.1 u hu v hv,
    fun u ⟨huP, huM⟩ v hv hrem ↦ Set.mem_sInter.mpr fun M hM ↦
      hM.2 u ⟨huP, Set.mem_sInter.mp huM M hM⟩ v hv
        (hrem.trans fun w hw ↦ Set.mem_sInter.mp hw M hM)⟩
theorem DomAssignment.mem_monitoredSet_self {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {u : V} (hu : u ∈ ρ.dom) : u ∈ ρ.monitoredSet V_P :=
  (ρ.isMonitoredClosed_monitoredSet V_P).1 u hu u (Or.inr rfl)
theorem DomAssignment.mem_monitoredSet_of_mem_apply {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {u v : V} (hv : v ∈ ρ u) : v ∈ ρ.monitoredSet V_P :=
  (ρ.isMonitoredClosed_monitoredSet V_P).1 u (ρ.mem_dom_and_adj_of_mem_apply hv).1 v (Or.inl hv)
theorem DomAssignment.mem_monitoredSet_of_prop {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {u v : V} (huP : u ∈ V_P) (huM : u ∈ ρ.monitoredSet V_P)
    (huv : v ∈ G.neighborSet u) (hrem : G.neighborSet u \ {v} ⊆ ρ.monitoredSet V_P) :
    v ∈ ρ.monitoredSet V_P :=
  (ρ.isMonitoredClosed_monitoredSet V_P).2 u ⟨huP, huM⟩ v huv hrem
theorem DomAssignment.monitoredSet_le {G : SimpleGraph V} {V_P : Set V} {ρ : DomAssignment G}
    {M : Set V} (hM : IsMonitoredClosed G V_P ρ M) : ρ.monitoredSet V_P ⊆ M := sInf_le hM
theorem DomAssignment.monitoredSet_mono_neighbors {G : SimpleGraph V} {V_P : Set V}
    {ρ₁ ρ₂ : DomAssignment G} (hdom : ρ₁.dom ⊆ ρ₂.dom) (hnb : ∀ u ∈ ρ₁.dom, ρ₁ u ⊆ ρ₂ u) :
    ρ₁.monitoredSet V_P ⊆ ρ₂.monitoredSet V_P :=
  ρ₁.monitoredSet_le ⟨fun u hu v hv ↦ (ρ₂.isMonitoredClosed_monitoredSet V_P).1 u (hdom hu) v
    (hv.elim (fun h ↦ Or.inl (hnb u hu h)) Or.inr), (ρ₂.isMonitoredClosed_monitoredSet V_P).2⟩
theorem DomAssignment.monitoredSet_upgradeLowDegree {G : SimpleGraph V} (V_P : Set V) (k : ℕ)
    (ρ : DomAssignment G) : ρ.monitoredSet V_P ⊆ (ρ.upgradeLowDegree k).monitoredSet V_P :=
  ρ.monitoredSet_mono_neighbors Set.Subset.rfl fun u _ ↦ ρ.subset_upgradeLowDegree k u
@[simp] theorem DomAssignment.monitoredSet_empty_iff {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} : ρ.monitoredSet V_P = ∅ ↔ ρ.dom = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
    Set.notMem_empty u (h ▸ ρ.mem_monitoredSet_self hu), fun h ↦ ?_⟩
  refine Set.Subset.antisymm (ρ.monitoredSet_le ⟨by simp [h], ?_⟩) (Set.empty_subset _)
  rintro u ⟨_, hu⟩; exact False.elim hu

/-- Exact bridge on finite graphs: `ρ.monitoredSet V_P` equals the leak-restricted zero forcing
closure `G.leakyForcingClosure V_Pᶜ (ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u)`. -/
theorem DomAssignment.monitoredSet_eq_leakyForcingClosure [Finite V] {G : SimpleGraph V}
    (V_P : Set V) (ρ : DomAssignment G) :
    ρ.monitoredSet V_P =
      PaperLib.SimpleGraph.leakyForcingClosure G V_Pᶜ (ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u) := by
  let B : Set V := ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u
  refine Set.Subset.antisymm ?_ ?_
  · set C := PaperLib.SimpleGraph.leakyForcingClosure G V_Pᶜ B
    refine ρ.monitoredSet_le ⟨fun u hu v hv ↦
      PaperLib.SimpleGraph.subset_leakyForcingClosure G V_Pᶜ B
        (hv.elim (fun h ↦ Or.inr (Set.mem_biUnion hu h)) fun h ↦ Or.inl (h ▸ hu)),
      fun u ⟨huP, huC⟩ v huv hrem ↦ ?_⟩
    by_cases hvC : v ∈ C
    · exact hvC
    · have hstep : v ∈ PaperLib.SimpleGraph.leakyForcingStep G V_Pᶜ C :=
        (PaperLib.SimpleGraph.mem_leakyForcingStep G V_Pᶜ C v).mpr <|
          Or.inr ⟨u, fun hnot ↦ hnot huP,
            ⟨huC, hvC, huv, fun w haw hwC ↦ by_contra fun hwv ↦ hwC (hrem ⟨haw, hwv⟩)⟩⟩
      rwa [PaperLib.SimpleGraph.leakyForcingStep_leakyForcingClosure G V_Pᶜ B] at hstep
  · refine PaperLib.SimpleGraph.leakyForcingClosure_le_of_leakyForcingStep_eq ?_ ?_
    · rintro v (hv | hv)
      · exact ρ.mem_monitoredSet_self hv
      · obtain ⟨u, _, hvu⟩ := Set.mem_iUnion₂.mp hv; exact ρ.mem_monitoredSet_of_mem_apply hvu
    · refine Set.Subset.antisymm (fun v hv ↦ ?_)
        (PaperLib.SimpleGraph.subset_leakyForcingStep G V_Pᶜ _)
      rcases (PaperLib.SimpleGraph.mem_leakyForcingStep G V_Pᶜ _ v).mp hv with
        hvM | ⟨u, huL, huM, _, huv, huniq⟩
      · exact hvM
      · exact ρ.mem_monitoredSet_of_prop (not_not.mp huL) huM huv fun w ⟨haw, hwv⟩ ↦
          by_contra fun hwM ↦ hwv (huniq w haw hwM)

/-- An assignment `ρ` is a `$k$-capacitated power dominating function` of `(G, V_P)` if it is
`k`-capacitated and monitors every vertex of `G`. -/
def DomAssignment.IsKCapPowerDom {G : SimpleGraph V} (V_P : Set V) (k : ℕ)
    (ρ : DomAssignment G) : Prop :=
  ρ.IsKCapacitated k ∧ ρ.monitoredSet V_P = Set.univ
theorem DomAssignment.isKCapPowerDom_def {G : SimpleGraph V} (V_P : Set V) (k : ℕ)
    (ρ : DomAssignment G) :
    ρ.IsKCapPowerDom V_P k = (ρ.IsKCapacitated k ∧ ρ.monitoredSet V_P = Set.univ) := rfl
@[simp, grind =] theorem DomAssignment.isKCapPowerDom_iff {G : SimpleGraph V} {V_P : Set V}
    {k : ℕ} {ρ : DomAssignment G} :
    ρ.IsKCapPowerDom V_P k ↔ ρ.IsKCapacitated k ∧ ρ.monitoredSet V_P = Set.univ := .rfl
theorem isKCapPowerDom_univEmpty (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    (DomAssignment.univEmpty G).IsKCapPowerDom V_P k :=
  ⟨fun _ _ ↦ ⟨Set.finite_empty, by simp⟩,
    Set.eq_univ_iff_forall.mpr fun v ↦ DomAssignment.mem_monitoredSet_self (Set.mem_univ v)⟩

/-- Optimal value of the capacitated power dominating set problem (CPDS) on `G`. -/
noncomputable def cpdsNumber (G : SimpleGraph V) (V_P : Set V) (k : ℕ) : ℕ :=
  sInf ((fun ρ : DomAssignment G ↦ ρ.dom.ncard) '' {ρ | ρ.dom.Finite ∧ ρ.IsKCapPowerDom V_P k})
theorem cpdsNumber_def (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    cpdsNumber G V_P k = sInf ((fun ρ : DomAssignment G ↦ ρ.dom.ncard) ''
      {ρ | ρ.dom.Finite ∧ ρ.IsKCapPowerDom V_P k}) := rfl
theorem exists_isKCapPowerDom_ncard_eq_cpdsNumber [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (k : ℕ) : ∃ ρ : DomAssignment G, ρ.IsKCapPowerDom V_P k ∧ ρ.dom.ncard = cpdsNumber G V_P k := by
  obtain ⟨ρ, ⟨_, hρ⟩, hcard⟩ := Nat.sInf_mem
    (s := (fun ρ : DomAssignment G ↦ ρ.dom.ncard) '' {ρ | ρ.dom.Finite ∧ ρ.IsKCapPowerDom V_P k})
    ⟨_, DomAssignment.univEmpty G, ⟨Set.toFinite _, isKCapPowerDom_univEmpty G V_P k⟩, rfl⟩
  exact ⟨ρ, hρ, hcard⟩
theorem cpdsNumber_le_of_isKCapPowerDom [Finite V] {G : SimpleGraph V} {V_P : Set V} {k : ℕ}
    {ρ : DomAssignment G} (hρ : ρ.IsKCapPowerDom V_P k) : cpdsNumber G V_P k ≤ ρ.dom.ncard :=
  Nat.sInf_le ⟨ρ, ⟨Set.toFinite _, hρ⟩, rfl⟩
theorem le_cpdsNumber_iff [Finite V] {G : SimpleGraph V} {V_P : Set V} {k m : ℕ} :
    m ≤ cpdsNumber G V_P k ↔ ∀ ρ : DomAssignment G, ρ.IsKCapPowerDom V_P k → m ≤ ρ.dom.ncard :=
  ⟨fun hm _ hρ ↦ hm.trans (cpdsNumber_le_of_isKCapPowerDom hρ), fun h ↦ by
    obtain ⟨ρ, hρ, hcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    exact hcard ▸ h ρ hρ⟩
theorem cpdsNumber_le_natCard [Finite V] (G : SimpleGraph V) (V_P : Set V) (k : ℕ) :
    cpdsNumber G V_P k ≤ Nat.card V :=
  (cpdsNumber_le_of_isKCapPowerDom (isKCapPowerDom_univEmpty G V_P k)).trans_eq (Set.ncard_univ V)
theorem cpdsNumber_anti_k [Finite V] {G : SimpleGraph V} {V_P : Set V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : cpdsNumber G V_P k₂ ≤ cpdsNumber G V_P k₁ :=
  le_cpdsNumber_iff.mpr fun _ hρ ↦ cpdsNumber_le_of_isKCapPowerDom ⟨hρ.1.mono hk, hρ.2⟩

/-- Classical uncapacitated power dominating set predicate for `(G, V_P)`. -/
def IsPowerDomSet (G : SimpleGraph V) (V_P S : Set V) : Prop :=
  (DomAssignment.fullOfSet G S).monitoredSet V_P = Set.univ
theorem isPowerDomSet_def (G : SimpleGraph V) (V_P S : Set V) :
    IsPowerDomSet G V_P S = ((DomAssignment.fullOfSet G S).monitoredSet V_P = Set.univ) := rfl
@[grind =] theorem isPowerDomSet_iff {G : SimpleGraph V} {V_P S : Set V} :
    IsPowerDomSet G V_P S ↔ (DomAssignment.fullOfSet G S).monitoredSet V_P = Set.univ := .rfl

theorem isPowerDomSet_of_isDominatingSet {G : SimpleGraph V} (V_P : Set V) {S : Set V}
    (hdom : G.IsDominatingSet S) : IsPowerDomSet G V_P S := by
  refine Set.eq_univ_iff_forall.mpr fun u ↦ ?_
  by_cases hu : u ∈ S
  · exact DomAssignment.mem_monitoredSet_self (hu : u ∈ (DomAssignment.fullOfSet G S).dom)
  · obtain ⟨v, hv, hadj⟩ := hdom u hu
    apply DomAssignment.mem_monitoredSet_of_mem_apply (u := v)
    rw [DomAssignment.fullOfSet_apply_of_mem G hv]; exact hadj.symm

@[simp] theorem isPowerDomSet_empty_iff {G : SimpleGraph V} {S : Set V} :
    IsPowerDomSet G ∅ S ↔ G.IsDominatingSet S := by
  refine ⟨fun h ↦ (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ S).mpr ?_,
    isPowerDomSet_of_isDominatingSet ∅⟩
  refine Set.eq_univ_of_univ_subset (h ▸ DomAssignment.monitoredSet_le ⟨fun u hu v hv ↦ ?_, ?_⟩)
  · rw [DomAssignment.fullOfSet_dom] at hu; rw [G.mem_setClosedNeighborSet]
    rcases hv with hvρ | rfl
    · rw [DomAssignment.fullOfSet_apply_of_mem G hu] at hvρ; exact Or.inr ⟨u, hu, hvρ⟩
    · exact Or.inl hu
  · rintro u ⟨hu, _⟩; exact False.elim hu

/-- Uncapacitated power domination number of `(G, V_P)`. -/
noncomputable def pdsNumber (G : SimpleGraph V) (V_P : Set V) : ℕ :=
  sInf (Set.ncard '' {S : Set V | S.Finite ∧ IsPowerDomSet G V_P S})
theorem pdsNumber_def (G : SimpleGraph V) (V_P : Set V) :
    pdsNumber G V_P = sInf (Set.ncard '' {S : Set V | S.Finite ∧ IsPowerDomSet G V_P S}) := rfl

/-- When `k` is at least the maximum vertex degree of `G`, CPDS reduces to classical PDS. -/
theorem cpdsNumber_eq_pdsNumber [Finite V] (G : SimpleGraph V) (V_P : Set V) {k : ℕ}
    (hk : ∀ u : V, (G.neighborSet u).ncard ≤ k) : cpdsNumber G V_P k = pdsNumber G V_P := by
  obtain ⟨S, ⟨_, hS⟩, hScard⟩ := Nat.sInf_mem
    (s := Set.ncard '' {S : Set V | S.Finite ∧ IsPowerDomSet G V_P S})
    ⟨_, Set.univ, ⟨Set.toFinite _,
      isPowerDomSet_of_isDominatingSet V_P G.isDominatingSet_univ⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (cpdsNumber_le_of_isKCapPowerDom ⟨DomAssignment.isKCapacitated_iff_ncard.mpr
      fun u hu ↦ ?_, hS⟩).trans_eq hScard
    rw [DomAssignment.fullOfSet_dom] at hu
    rw [DomAssignment.fullOfSet_apply_of_mem G hu]; exact hk u
  · obtain ⟨ρ, hρ, hρcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G V_P k
    have hpds : IsPowerDomSet G V_P ρ.dom := by
      refine Set.eq_univ_of_univ_subset (hρ.2 ▸ ρ.monitoredSet_mono_neighbors Set.Subset.rfl ?_)
      intro u hu; rw [DomAssignment.fullOfSet_apply_of_mem G hu]; exact ρ.apply_subset_neighborSet u
    exact (Nat.sInf_le (s := Set.ncard '' {S : Set V | S.Finite ∧ IsPowerDomSet G V_P S})
      ⟨ρ.dom, ⟨Set.toFinite _, hpds⟩, rfl⟩).trans_eq hρcard

/-- At `k = 0` and `V_P = Set.univ`, `0`-capacitated power dominating functions are zero-channel
assignments whose domain is a zero forcing set of `G`. -/
theorem isKCapPowerDom_zero_iff [Finite V] {G : SimpleGraph V} {ρ : DomAssignment G} :
    ρ.IsKCapPowerDom Set.univ 0 ↔ (∀ u : V, ρ u = ∅) ∧ G.IsZeroForcingSet ρ.dom := by
  classical
  rw [DomAssignment.isKCapPowerDom_iff, DomAssignment.isKCapacitated_iff_ncard,
    DomAssignment.monitoredSet_eq_leakyForcingClosure]
  have hemp_iff : (∀ u ∈ ρ.dom, (ρ u).ncard ≤ 0) ↔ ∀ u : V, ρ u = ∅ :=
    ⟨fun h u ↦ if hu : u ∈ ρ.dom then (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp
      (h u hu)) else ρ.apply_eq_empty_of_notMem hu, fun h u _ ↦ by simp [h u]⟩
  rw [hemp_iff]; refine and_congr_right fun hemp ↦ ?_
  have hunion : (⋃ u ∈ ρ.dom, ρ u) = ∅ := by simp [hemp]
  simp [hunion, SimpleGraph.isZeroForcingSet_iff]

/-- At `k = 0` and `V_P = Set.univ`, `cpdsNumber` equals the zero forcing number of `G`. -/
theorem cpdsNumber_univ_zero [Finite V] (G : SimpleGraph V) :
    cpdsNumber G Set.univ 0 = G.zeroForcingNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
    have hfeas : (DomAssignment.emptyOfSet G B).IsKCapPowerDom Set.univ 0 :=
      isKCapPowerDom_zero_iff.mpr ⟨fun _ ↦ rfl, hB⟩
    exact (cpdsNumber_le_of_isKCapPowerDom hfeas).trans_eq hBcard
  · obtain ⟨ρ, hρ, hρcard⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G Set.univ 0
    exact (PaperLib.SimpleGraph.leakyForcingNumber_zero G ▸
      PaperLib.SimpleGraph.leakyForcingNumber_le_of_isLeakyForcingSet
        (PaperLib.SimpleGraph.isLeakyForcingSet_zero_iff.mpr
          (isKCapPowerDom_zero_iff.mp hρ).2)).trans_eq hρcard

private def domAssignmentPull {U : Type*} {K : SimpleGraph U} {G : SimpleGraph V} (f : V → U)
    (hadj : ∀ u v, K.Adj (f u) (f v) → G.Adj u v) (ρ : DomAssignment K) : DomAssignment G where
  dom := f ⁻¹' ρ.dom
  neighbors u := f ⁻¹' ρ (f u)
  neighbors_subset_of_mem _ hu _ hv := hadj _ _ (ρ.neighbors_subset_of_mem hu hv)
  neighbors_eq_empty_of_notMem _ hu := by simp [ρ.apply_eq_empty_of_notMem hu]

private lemma preimage_monitoredSet_pull {U : Type*} {K : SimpleGraph U} {G : SimpleGraph V}
    {f : V → U} (hf : Function.Injective f) (hiff : ∀ u v, K.Adj (f u) (f v) ↔ G.Adj u v)
    (hclosed : ∀ u y, K.Adj (f u) y → ∃ v, f v = y) (V_P : Set U) (ρ : DomAssignment K) :
    f ⁻¹' ρ.monitoredSet V_P =
      (domAssignmentPull f (fun u v h ↦ (hiff u v).mp h) ρ).monitoredSet (f ⁻¹' V_P) := by
  let ρ' := domAssignmentPull f (fun u v h ↦ (hiff u v).mp h) ρ
  let M₀ := ρ'.monitoredSet (f ⁻¹' V_P)
  refine Set.Subset.antisymm ?_ (ρ'.monitoredSet_le ⟨?_, ?_⟩)
  · let N : Set U := {y | ∀ v, f v = y → v ∈ M₀}
    have hsub : ρ.monitoredSet V_P ⊆ N := ρ.monitoredSet_le ⟨fun x hx y hy v hv ↦ ?_,
        fun x ⟨hxP, hxN⟩ y hxy hrem v hv ↦ ?_⟩
    · exact fun u hu ↦ hsub hu u rfl
    · subst hv; rcases hy with hyρ | hyx
      · obtain ⟨u, rfl⟩ := hclosed v x (ρ.apply_subset_neighborSet x hyρ).symm
        exact ρ'.mem_monitoredSet_of_mem_apply (u := u) hyρ
      · have hxv : f v ∈ ρ.dom := (Set.mem_singleton_iff.mp hyx) ▸ hx
        exact ρ'.mem_monitoredSet_self hxv
    · subst hv; obtain ⟨u, rfl⟩ := hclosed v x hxy.symm
      refine ρ'.mem_monitoredSet_of_prop hxP (hxN u rfl) ((hiff u v).mp hxy) fun w ⟨huw, hwv⟩ ↦ ?_
      exact hrem ⟨(hiff u w).mpr huw, fun hfw ↦ hwv (hf hfw)⟩ w rfl
  · intro u hu v hv
    rcases hv with hvρ | hvu
    · exact ρ.mem_monitoredSet_of_mem_apply hvρ
    · exact (Set.mem_singleton_iff.mp hvu) ▸ ρ.mem_monitoredSet_self hu
  · intro u ⟨huP, huM⟩ v huv hrem
    refine ρ.mem_monitoredSet_of_prop huP huM ((hiff u v).mpr huv) fun z ⟨huz, hzv⟩ ↦ ?_
    obtain ⟨w, rfl⟩ := hclosed u z huz
    exact hrem ⟨(hiff u w).mp huz, fun h ↦ hzv (congrArg f h)⟩

private def domAssignmentSum {G : SimpleGraph V} {H : SimpleGraph W}
    (ρ₁ : DomAssignment G) (ρ₂ : DomAssignment H) : DomAssignment (G ⊕g H) where
  dom := Sum.inl '' ρ₁.dom ∪ Sum.inr '' ρ₂.dom
  neighbors := Sum.elim (fun u ↦ Sum.inl '' ρ₁ u) (fun w ↦ Sum.inr '' ρ₂ w)
  neighbors_subset_of_mem x _ y hy := by
    rcases x with u | w <;> rcases hy with ⟨v, hv, rfl⟩
    · exact (SimpleGraph.sum_adj_inl (G := G) (H := H)).mpr (ρ₁.apply_subset_neighborSet u hv)
    · exact (SimpleGraph.sum_adj_inr (G := G) (H := H)).mpr (ρ₂.apply_subset_neighborSet w hv)
  neighbors_eq_empty_of_notMem x hx := by
    rcases x with u | w
    · exact Set.image_eq_empty.mpr (ρ₁.apply_eq_empty_of_notMem fun h ↦ hx (Or.inl ⟨u, h, rfl⟩))
    · exact Set.image_eq_empty.mpr (ρ₂.apply_eq_empty_of_notMem fun h ↦ hx (Or.inr ⟨w, h, rfl⟩))

/-- Additivity of `cpdsNumber` across disjoint graph sums `G ⊕g H`. -/
theorem cpdsNumber_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (V_P : Set (V ⊕ W)) (k : ℕ) :
    cpdsNumber (G ⊕g H) V_P k =
      cpdsNumber G (Sum.inl ⁻¹' V_P) k + cpdsNumber H (Sum.inr ⁻¹' V_P) k := by
  have hclL : ∀ (u : V) (y : V ⊕ W), (G ⊕g H).Adj (.inl u) y → ∃ v, Sum.inl v = y := by
    rintro u (v | w) h; · exact ⟨v, rfl⟩
    simp at h
  have hclR : ∀ (w : W) (y : V ⊕ W), (G ⊕g H).Adj (.inr w) y → ∃ v, Sum.inr v = y := by
    rintro w (u | v) h; · simp at h
    exact ⟨v, rfl⟩
  have hdisj : ∀ (A : Set V) (B : Set W), Disjoint (Sum.inl '' A : Set (V ⊕ W)) (Sum.inr '' B) :=
    fun _ _ ↦ Set.disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ nomatch h₁.trans h₂.symm
  refine le_antisymm ?_ ?_
  · obtain ⟨ρ₁, hρ₁, hc₁⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber G (Sum.inl ⁻¹' V_P) k
    obtain ⟨ρ₂, hρ₂, hc₂⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber H (Sum.inr ⁻¹' V_P) k
    let ρ := domAssignmentSum ρ₁ ρ₂
    have hpL : domAssignmentPull Sum.inl (fun _ _ ↦ SimpleGraph.sum_adj_inl.mp) ρ = ρ₁ := by
      ext u v <;> simp [ρ, domAssignmentPull, domAssignmentSum]
    have hpR : domAssignmentPull Sum.inr (fun _ _ ↦ SimpleGraph.sum_adj_inr.mp) ρ = ρ₂ := by
      ext w v <;> simp [ρ, domAssignmentPull, domAssignmentSum]
    have hcap : ρ.IsKCapPowerDom V_P k := by
      refine ⟨DomAssignment.isKCapacitated_iff_ncard.mpr ?_, Set.eq_univ_iff_forall.mpr ?_⟩
      · rintro (u | w) hdom
        · change (Sum.inl '' ρ₁ u).ncard ≤ k; rw [Set.ncard_image_of_injective _ Sum.inl_injective]
          exact (hρ₁.1 u (by simpa [ρ, domAssignmentSum] using hdom)).2
        · change (Sum.inr '' ρ₂ w).ncard ≤ k; rw [Set.ncard_image_of_injective _ Sum.inr_injective]
          exact (hρ₂.1 w (by simpa [ρ, domAssignmentSum] using hdom)).2
      · rintro (u | w)
        · change u ∈ Sum.inl ⁻¹' ρ.monitoredSet V_P
          rw [preimage_monitoredSet_pull Sum.inl_injective (fun _ _ ↦ SimpleGraph.sum_adj_inl)
            hclL, hpL, hρ₁.2]; trivial
        · change w ∈ Sum.inr ⁻¹' ρ.monitoredSet V_P
          rw [preimage_monitoredSet_pull Sum.inr_injective (fun _ _ ↦ SimpleGraph.sum_adj_inr)
            hclR, hpR, hρ₂.2]; trivial
    have hcard : ρ.dom.ncard = ρ₁.dom.ncard + ρ₂.dom.ncard := by
      change (Sum.inl '' ρ₁.dom ∪ Sum.inr '' ρ₂.dom).ncard = _
      rw [Set.ncard_union_eq (hdisj _ _) (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
    exact (cpdsNumber_le_of_isKCapPowerDom hcap).trans_eq (hcard.trans (congrArg₂ (· + ·) hc₁ hc₂))
  · obtain ⟨ρ, hρ, hc⟩ := exists_isKCapPowerDom_ncard_eq_cpdsNumber (G ⊕g H) V_P k
    let ρ₁ := domAssignmentPull Sum.inl (fun _ _ ↦ SimpleGraph.sum_adj_inl.mp) ρ
    let ρ₂ := domAssignmentPull Sum.inr (fun _ _ ↦ SimpleGraph.sum_adj_inr.mp) ρ
    have hρ₁ : ρ₁.IsKCapPowerDom (Sum.inl ⁻¹' V_P) k :=
      ⟨DomAssignment.isKCapacitated_iff_ncard.mpr fun u hu ↦
        ((Set.ncard_image_of_injective _ Sum.inl_injective).symm.trans_le
          (Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hv) (Set.toFinite _))).trans
          (hρ.1 (.inl u) hu).2,
        by rw [← preimage_monitoredSet_pull Sum.inl_injective (fun _ _ ↦ SimpleGraph.sum_adj_inl)
            hclL, hρ.2]; rfl⟩
    have hρ₂ : ρ₂.IsKCapPowerDom (Sum.inr ⁻¹' V_P) k :=
      ⟨DomAssignment.isKCapacitated_iff_ncard.mpr fun w hw ↦
        ((Set.ncard_image_of_injective _ Sum.inr_injective).symm.trans_le
          (Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hv) (Set.toFinite _))).trans
          (hρ.1 (.inr w) hw).2,
        by rw [← preimage_monitoredSet_pull Sum.inr_injective (fun _ _ ↦ SimpleGraph.sum_adj_inr)
            hclR, hρ.2]; rfl⟩
    have hdom : ρ.dom = Sum.inl '' ρ₁.dom ∪ Sum.inr '' ρ₂.dom := by
      ext (u | w) <;> simp [ρ₁, ρ₂, domAssignmentPull]
    rw [← hc, hdom, Set.ncard_union_eq (hdisj _ _) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    exact Nat.add_le_add (cpdsNumber_le_of_isKCapPowerDom hρ₁)
      (cpdsNumber_le_of_isKCapPowerDom hρ₂)

end CapacitatedPowerDomination

/-! ### 3. Calculations, Proper Calculations, Propagations $A_P$, and Precedence Digraph $D_R$ -/

section CalculationsAndPrecedence
variable {V : Type*}

/-- A single rule application step: `(DR)` or `(PR)` at `u` monitoring `v`. -/
inductive RuleStep (V : Type*) where
  /-- Domination rule `(DR)` at `u` monitoring `v`. -/
  | dom (u v : V)
  /-- Propagation rule `(PR)` from `u` monitoring `v`. -/
  | prop (u v : V)

/-- The vertex monitored by a `RuleStep`. -/
def RuleStep.target : RuleStep V → V
  | .dom _ v => v
  | .prop _ v => v
@[simp, grind =] theorem RuleStep.target_dom (u v : V) : (RuleStep.dom u v).target = v := rfl
@[simp, grind =] theorem RuleStep.target_prop (u v : V) : (RuleStep.prop u v).target = v := rfl

/-- Preconditions for applying a `RuleStep` when the currently monitored vertex set is `M`. -/
def RuleStep.ValidAt (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G) (M : Set V) :
    RuleStep V → Prop
  | .dom u v => u ∈ ρ.dom ∧ v ∈ ρ u ∪ {u}
  | .prop u v => u ∈ V_P ∩ M ∧ v ∈ G.neighborSet u ∧ G.neighborSet u \ {v} ⊆ M
@[simp, grind =] theorem RuleStep.validAt_dom {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {M : Set V} {u v : V} :
    (RuleStep.dom u v).ValidAt G V_P ρ M ↔ u ∈ ρ.dom ∧ v ∈ ρ u ∪ {u} := .rfl
@[simp, grind =] theorem RuleStep.validAt_prop {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {M : Set V} {u v : V} :
    (RuleStep.prop u v).ValidAt G V_P ρ M ↔
      u ∈ V_P ∩ M ∧ v ∈ G.neighborSet u ∧ G.neighborSet u \ {v} ⊆ M := .rfl
theorem RuleStep.ValidAt.mono {G : SimpleGraph V} {V_P : Set V} {ρ : DomAssignment G}
    {M₁ M₂ : Set V} (hsub : M₁ ⊆ M₂) {s : RuleStep V} (hs : s.ValidAt G V_P ρ M₁) :
    s.ValidAt G V_P ρ M₂ := by
  cases s <;> [exact hs; exact ⟨⟨hs.1.1, hsub hs.1.2⟩, hs.2.1, hs.2.2.trans hsub⟩]

/-- The set of vertices monitored by a sequence of `RuleStep`s. -/
def evalSteps (steps : List (RuleStep V)) : Set V := {v | v ∈ steps.map RuleStep.target}
theorem evalSteps_def (steps : List (RuleStep V)) :
    evalSteps steps = {v | v ∈ steps.map RuleStep.target} := rfl
@[simp, grind =] theorem mem_evalSteps {steps : List (RuleStep V)} {v : V} :
    v ∈ evalSteps steps ↔ v ∈ steps.map RuleStep.target := .rfl
@[simp] theorem evalSteps_nil : evalSteps ([] : List (RuleStep V)) = ∅ := by ext; simp
@[simp] theorem evalSteps_cons (s : RuleStep V) (steps : List (RuleStep V)) :
    evalSteps (s :: steps) = insert s.target (evalSteps steps) := by ext; simp
theorem evalSteps_singleton (s : RuleStep V) : evalSteps [s] = {s.target} := by ext; simp
@[simp] theorem evalSteps_append (xs ys : List (RuleStep V)) :
    evalSteps (xs ++ ys) = evalSteps xs ∪ evalSteps ys := by ext; simp
theorem evalSteps_take_zero (steps : List (RuleStep V)) :
    evalSteps (steps.take 0) = ∅ := by simp
theorem evalSteps_take_succ (steps : List (RuleStep V)) {i : ℕ} (hi : i < steps.length) :
    evalSteps (steps.take (i + 1)) = insert steps[i].target (evalSteps (steps.take i)) := by
  rw [List.take_succ_eq_append_getElem hi, evalSteps_append, evalSteps_singleton]; ext v
  simp [or_comm]
theorem finite_evalSteps (steps : List (RuleStep V)) : (evalSteps steps).Finite := by
  classical
  exact (show evalSteps steps = ((steps.map RuleStep.target).toFinset : Set V) by ext; simp) ▸
    Finset.finite_toSet _

/-- A sequence `steps` is valid if each step satisfies its preconditions on the prefix set. -/
def IsValidStepSeq (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G)
    (steps : List (RuleStep V)) : Prop :=
  ∀ i : Fin steps.length, steps[i].ValidAt G V_P ρ (evalSteps (steps.take i.1))
theorem isValidStepSeq_def (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G)
    (steps : List (RuleStep V)) :
    IsValidStepSeq G V_P ρ steps =
      ∀ i : Fin steps.length, steps[i].ValidAt G V_P ρ (evalSteps (steps.take i.1)) := rfl
@[simp, grind =] theorem isValidStepSeq_iff {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} :
    IsValidStepSeq G V_P ρ steps ↔
      ∀ i : Fin steps.length, steps[i].ValidAt G V_P ρ (evalSteps (steps.take i.1)) := .rfl
theorem evalSteps_subset_monitoredSet {G : SimpleGraph V} {V_P : Set V} {ρ : DomAssignment G}
    {steps : List (RuleStep V)} (hval : IsValidStepSeq G V_P ρ steps) :
    evalSteps steps ⊆ ρ.monitoredSet V_P := by
  have hpref : ∀ k ≤ steps.length, evalSteps (steps.take k) ⊆ ρ.monitoredSet V_P := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < steps.length := hk
      rw [evalSteps_take_succ steps hklt]; refine Set.insert_subset ?_ (ih hklt.le)
      have hs : steps[k].ValidAt G V_P ρ (ρ.monitoredSet V_P) := by
        simpa only [Fin.getElem_fin] using (hval ⟨k, hklt⟩).mono (ih hklt.le)
      rcases hsk : steps[k] with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [hsk] at hs
      · exact (ρ.isMonitoredClosed_monitoredSet V_P).1 u hs.1 v hs.2
      · exact (ρ.isMonitoredClosed_monitoredSet V_P).2 u hs.1 v hs.2.1 hs.2.2
  simpa using hpref steps.length le_rfl

/-- A calculation of `M(ρ)` is a valid rule sequence after which no further step can add a new
monitored vertex. -/
def IsCalculation (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G)
    (steps : List (RuleStep V)) : Prop :=
  IsValidStepSeq G V_P ρ steps ∧
    ∀ s : RuleStep V, s.ValidAt G V_P ρ (evalSteps steps) → s.target ∈ evalSteps steps
theorem isCalculation_def (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G)
    (steps : List (RuleStep V)) :
    IsCalculation G V_P ρ steps =
      (IsValidStepSeq G V_P ρ steps ∧
        ∀ s : RuleStep V, s.ValidAt G V_P ρ (evalSteps steps) → s.target ∈ evalSteps steps) := rfl
@[simp, grind =] theorem isCalculation_iff {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} :
    IsCalculation G V_P ρ steps ↔
      IsValidStepSeq G V_P ρ steps ∧
        ∀ s : RuleStep V, s.ValidAt G V_P ρ (evalSteps steps) → s.target ∈ evalSteps steps := .rfl
theorem isMonitoredClosed_evalSteps_of_isCalculation {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} (hcalc : IsCalculation G V_P ρ steps) :
    IsMonitoredClosed G V_P ρ (evalSteps steps) :=
  ⟨fun u hu v hv ↦ hcalc.2 (.dom u v) ⟨hu, hv⟩,
    fun u hu v hv hrem ↦ hcalc.2 (.prop u v) ⟨hu, hv, hrem⟩⟩

/-- A valid step sequence is a calculation iff its monitored set equals `ρ.monitoredSet V_P`. -/
theorem isCalculation_iff_evalSteps_eq_monitoredSet {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} :
    IsCalculation G V_P ρ steps ↔
      IsValidStepSeq G V_P ρ steps ∧ evalSteps steps = ρ.monitoredSet V_P := by
  refine ⟨fun hcalc ↦ ⟨hcalc.1, Set.Subset.antisymm (evalSteps_subset_monitoredSet hcalc.1)
    (ρ.monitoredSet_le (isMonitoredClosed_evalSteps_of_isCalculation hcalc))⟩,
    fun ⟨hval, heq⟩ ↦ ⟨hval, fun s hs ↦ ?_⟩⟩
  rw [heq] at hs ⊢
  cases s with
  | dom u v => exact (ρ.isMonitoredClosed_monitoredSet V_P).1 u hs.1 v hs.2
  | prop u v => exact (ρ.isMonitoredClosed_monitoredSet V_P).2 u hs.1 v hs.2.1 hs.2.2

/-- A calculation is proper when each step increases the monitored set cardinality by `1`. -/
def IsProperCalculation (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G)
    (steps : List (RuleStep V)) : Prop :=
  IsCalculation G V_P ρ steps ∧
    ∀ i : Fin steps.length,
      (evalSteps (steps.take (i.1 + 1))).ncard = (evalSteps (steps.take i.1)).ncard + 1
theorem isProperCalculation_def (G : SimpleGraph V) (V_P : Set V) (ρ : DomAssignment G)
    (steps : List (RuleStep V)) :
    IsProperCalculation G V_P ρ steps =
      (IsCalculation G V_P ρ steps ∧
        ∀ i : Fin steps.length,
          (evalSteps (steps.take (i.1 + 1))).ncard = (evalSteps (steps.take i.1)).ncard + 1) := rfl
@[simp, grind =] theorem isProperCalculation_iff {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} :
    IsProperCalculation G V_P ρ steps ↔
      IsCalculation G V_P ρ steps ∧
        ∀ i : Fin steps.length,
          (evalSteps (steps.take (i.1 + 1))).ncard = (evalSteps (steps.take i.1)).ncard + 1 := .rfl

/-- A calculation is proper iff its sequence of target vertices has no duplicates. -/
theorem isProperCalculation_iff_nodup_targets {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} :
    IsProperCalculation G V_P ρ steps ↔
      IsCalculation G V_P ρ steps ∧ (steps.map RuleStep.target).Nodup := by
  refine and_congr_right fun _ ↦ ?_
  have hstep : ∀ i : Fin steps.length,
      ((evalSteps (steps.take (i.1 + 1))).ncard = (evalSteps (steps.take i.1)).ncard + 1) ↔
        steps[i].target ∉ evalSteps (steps.take i.1) := fun i ↦ by
    rw [evalSteps_take_succ steps i.2]; simp only [Fin.getElem_fin]
    refine ⟨fun hEq hmem ↦ ?_, fun hnot ↦ Set.ncard_insert_of_notMem hnot (finite_evalSteps _)⟩
    rw [Set.insert_eq_of_mem hmem] at hEq; omega
  have htake_mem : ∀ {x y : ℕ} (hxy : x < y) (hy : y < steps.length),
      (steps[x]'(lt_trans hxy hy)).target ∈ evalSteps (steps.take y) := fun hxy hy ↦
    List.mem_map.mpr ⟨_, List.mem_take_iff_getElem.mpr ⟨_, lt_min hxy (lt_trans hxy hy), rfl⟩, rfl⟩
  simp_rw [hstep]; rw [List.nodup_iff_injective_getElem]
  refine ⟨fun h a b hab ↦ ?_, fun hinj i hmem ↦ ?_⟩
  · have ha : a.1 < steps.length := by simpa using a.2
    have hb : b.1 < steps.length := by simpa using b.2
    simp only [List.getElem_map] at hab; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact h ⟨b.1, hb⟩ (by simpa [Fin.getElem_fin, ← hab] using htake_mem hlt hb)
    · exact h ⟨a.1, ha⟩ (by simpa [Fin.getElem_fin, hab] using htake_mem hgt ha)
  · obtain ⟨s, hs, hst⟩ := List.mem_map.mp hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hs
    have hj_lt : j < i.1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have heq := hinj (a₁ := ⟨j, by simp; omega⟩) (a₂ := ⟨i.1, by simp [i.2]⟩)
      (by simpa [List.getElem_map, Fin.getElem_fin] using hst)
    exact hj_lt.ne (Fin.mk.inj heq)

theorem IsProperCalculation.target_notMem_evalSteps_take {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} (hprop : IsProperCalculation G V_P ρ steps)
    (i : Fin steps.length) : steps[i].target ∉ evalSteps (steps.take i.1) := by
  intro hmem; have hEq := hprop.2 i; rw [evalSteps_take_succ steps i.2] at hEq
  simp only [Fin.getElem_fin] at hmem; rw [Set.insert_eq_of_mem hmem] at hEq; omega

theorem IsProperCalculation.eq_of_target_eq {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} (hprop : IsProperCalculation G V_P ρ steps)
    {i j : Fin steps.length} (h : steps[i].target = steps[j].target) : i = j := by
  have hinj :=
    List.nodup_iff_injective_getElem.mp (isProperCalculation_iff_nodup_targets.mp hprop).2
  have hij := hinj (a₁ := ⟨i.1, by simp [i.2]⟩) (a₂ := ⟨j.1, by simp [j.2]⟩)
    (by simpa [List.getElem_map, Fin.getElem_fin] using h)
  exact Fin.ext (Fin.mk.inj hij)

/-- On any finite graph, every `DomAssignment` admits a domination-first proper calculation
`domSteps ++ propSteps` of `ρ.monitoredSet V_P`, where `domSteps` consists solely of `(DR)` steps
monitoring `ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u` and `propSteps` consists solely of `(PR)` steps. -/
theorem exists_domFirst_isProperCalculation [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (ρ : DomAssignment G) :
    ∃ domSteps propSteps : List (RuleStep V),
      IsProperCalculation G V_P ρ (domSteps ++ propSteps) ∧
      (∀ s ∈ domSteps, ∃ u v : V, s = .dom u v) ∧
      evalSteps domSteps = (ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u) ∧
      (∀ s ∈ propSteps, ∃ u v : V, s = .prop u v) := by
  classical
  let B : Set V := ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u
  let bList : List V := (Set.toFinite B).toFinset.toList
  have hb_mem : ∀ v : V, v ∈ bList ↔ v ∈ B := fun v ↦ by simp [bList]
  have hsrc : ∀ v ∈ B, ∃ u ∈ ρ.dom, v ∈ ρ u ∪ {u} := by
    rintro v (hv | hv)
    · exact ⟨v, hv, Or.inr rfl⟩
    · obtain ⟨u, hu, hvu⟩ := Set.mem_iUnion₂.mp hv; exact ⟨u, hu, Or.inl hvu⟩
  let src : V → V := fun v ↦ if hv : v ∈ B then Classical.choose (hsrc v hv) else v
  let domSteps : List (RuleStep V) := bList.map fun v ↦ RuleStep.dom (src v) v
  have hdom_targets : domSteps.map RuleStep.target = bList := by simp [domSteps, Function.comp_def]
  have hdom_eval : evalSteps domSteps = B := by ext v; simp [evalSteps, hdom_targets, hb_mem]
  obtain ⟨M, hM, hLM, heq⟩ :=
    PaperLib.SimpleGraph.exists_isForcingSeq_leakyForcingClosure G V_Pᶜ B
  let propSteps : List (RuleStep V) := M.map fun p ↦ RuleStep.prop p.1 p.2
  have hprop_targets : propSteps.map RuleStep.target = M.map Prod.snd := by
    simp [propSteps, Function.comp_def]
  have hnd_all : ((domSteps ++ propSteps).map RuleStep.target).Nodup := by
    rw [List.map_append, hdom_targets, hprop_targets]
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _, hM.nodup_map_snd, fun x hx₁ y hy₂ hxy ↦ ?_⟩
    subst hxy; exact Set.disjoint_left.mp hM.disjoint_targets ((hb_mem x).mp hx₁) hy₂
  have hval : IsValidStepSeq G V_P ρ (domSteps ++ propSteps) := by
    intro i; simp only [Fin.getElem_fin]
    by_cases hi : i.1 < domSteps.length
    · have hib : i.1 < bList.length := by simpa [domSteps] using hi
      have hvB : bList[i.1] ∈ B := (hb_mem _).mp (List.getElem_mem hib)
      rw [List.getElem_append_left hi]
      simp only [domSteps, List.getElem_map, RuleStep.validAt_dom, src, hvB, ↓reduceDIte]
      exact Classical.choose_spec (hsrc bList[i.1] hvB)
    · have hge : domSteps.length ≤ i.1 := Nat.le_of_not_lt hi
      let j : ℕ := i.1 - domSteps.length
      have hj : j < M.length := by
        have hlen : i.1 < domSteps.length + propSteps.length := by simpa using i.2
        simp only [propSteps, List.length_map] at hlen; omega
      have hpref : evalSteps ((domSteps ++ propSteps).take i.1) =
          SimpleGraph.forcingPrefix B M j := by
        ext v
        simp only [mem_evalSteps, List.take_append, List.take_of_length_le hge, List.map_append,
          List.mem_append, hdom_targets, hb_mem, SimpleGraph.mem_forcingPrefix, propSteps,
          ← List.map_take, List.map_map, Function.comp_def, RuleStep.target_prop, j]
      rw [hpref, List.getElem_append_right hge]
      have hzf := hM ⟨j, hj⟩
      have huP : M[j].1 ∈ V_P := not_not.mp (hLM M[j] (List.getElem_mem hj))
      simpa [propSteps, j] using
        (⟨⟨huP, hzf.1⟩, hzf.2.2.1, fun w ⟨haw, hwv⟩ ↦
          by_contra fun hwP ↦ hwv (hzf.2.2.2 w haw hwP)⟩ :
          (RuleStep.prop M[j].1 M[j].2).ValidAt G V_P ρ (SimpleGraph.forcingPrefix B M j))
  have heval_all : evalSteps (domSteps ++ propSteps) = ρ.monitoredSet V_P := by
    rw [evalSteps_append, hdom_eval, DomAssignment.monitoredSet_eq_leakyForcingClosure, ← heq]
    ext v; simp [evalSteps, hprop_targets]
  refine ⟨domSteps, propSteps, isProperCalculation_iff_nodup_targets.mpr
    ⟨isCalculation_iff_evalSteps_eq_monitoredSet.mpr ⟨hval, heval_all⟩, hnd_all⟩,
    fun s hs ↦ by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs; exact ⟨src v, v, rfl⟩, hdom_eval,
    fun s hs ↦ by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs; exact ⟨p.1, p.2, rfl⟩⟩

theorem exists_isProperCalculation [Finite V] (G : SimpleGraph V) (V_P : Set V)
    (ρ : DomAssignment G) : ∃ steps : List (RuleStep V), IsProperCalculation G V_P ρ steps := by
  obtain ⟨d, p, h, -⟩ := exists_domFirst_isProperCalculation G V_P ρ; exact ⟨d ++ p, h⟩

/-- The set of propagations `(u, v)` applied via `(PR)` in a rule sequence `steps`. -/
def appliedPropagations (steps : List (RuleStep V)) : Set (V × V) :=
  {p | RuleStep.prop p.1 p.2 ∈ steps}
theorem appliedPropagations_def (steps : List (RuleStep V)) :
    appliedPropagations steps = {p | RuleStep.prop p.1 p.2 ∈ steps} := rfl
@[simp, grind =] theorem mem_appliedPropagations {steps : List (RuleStep V)} {p : V × V} :
    p ∈ appliedPropagations steps ↔ RuleStep.prop p.1 p.2 ∈ steps := .rfl

theorem image_snd_appliedPropagations_domFirst {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {domSteps propSteps : List (RuleStep V)}
    (hprop : IsProperCalculation G V_P ρ (domSteps ++ propSteps))
    (hdom_only : ∀ s ∈ domSteps, ∃ u v : V, s = .dom u v)
    (hdom_eval : evalSteps domSteps = (ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u))
    (hprop_only : ∀ s ∈ propSteps, ∃ u v : V, s = .prop u v) :
    Prod.snd '' appliedPropagations (domSteps ++ propSteps) =
      ρ.monitoredSet V_P \ (ρ.dom ∪ ⋃ u ∈ ρ.dom, ρ u) := by
  have heval := (isCalculation_iff_evalSteps_eq_monitoredSet.mp hprop.1).2
  have hnd := (isProperCalculation_iff_nodup_targets.mp hprop).2
  rw [List.map_append] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  ext v; simp only [Set.mem_image, mem_appliedPropagations, List.mem_append, Set.mem_sdiff,
    ← hdom_eval, ← heval, evalSteps_append, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, w⟩, hd | hp, rfl⟩
    · obtain ⟨a, b, hab⟩ := hdom_only _ hd; cases hab
    · exact ⟨Or.inr (List.mem_map.mpr ⟨.prop u w, hp, rfl⟩),
        fun hB ↦ hdisj w hB w (List.mem_map.mpr ⟨.prop u w, hp, rfl⟩) rfl⟩
  · rintro ⟨hB | hP, hnotB⟩
    · exact (hnotB hB).elim
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hP
      obtain ⟨u, w, rfl⟩ := hprop_only s hs; exact ⟨(u, w), Or.inr hs, rfl⟩

/-- The set $A_P = \{(u, v) : u \in V_P,\ v \in N(u)\}$ of all potential propagations. -/
def potProp (G : SimpleGraph V) (V_P : Set V) : Set (V × V) :=
  {p | p.1 ∈ V_P ∧ p.2 ∈ G.neighborSet p.1}
theorem potProp_def (G : SimpleGraph V) (V_P : Set V) :
    potProp G V_P = {p | p.1 ∈ V_P ∧ p.2 ∈ G.neighborSet p.1} := rfl
@[simp, grind =] theorem mem_potProp {G : SimpleGraph V} {V_P : Set V} {p : V × V} :
    p ∈ potProp G V_P ↔ p.1 ∈ V_P ∧ G.Adj p.1 p.2 := .rfl
theorem ne_of_mem_potProp {G : SimpleGraph V} {V_P : Set V} {p : V × V}
    (hp : p ∈ potProp G V_P) : p.1 ≠ p.2 := hp.2.ne
theorem appliedPropagations_subset_potProp {G : SimpleGraph V} {V_P : Set V} {ρ : DomAssignment G}
    {steps : List (RuleStep V)} (hval : IsValidStepSeq G V_P ρ steps) :
    appliedPropagations steps ⊆ potProp G V_P := by
  intro p hp; obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
  have hv : steps[i].ValidAt G V_P ρ (evalSteps (steps.take i)) := by
    simpa only [Fin.getElem_fin] using hval ⟨i, hi⟩
  rw [hget] at hv; exact ⟨hv.1.1, hv.2.1⟩

/-- The set $\psi(u, v) = \{(w, v) : w \in N[u] \setminus \{v\}\}$ of precedences imposed by `p`. -/
def psiSingle (G : SimpleGraph V) (p : V × V) : Set (V × V) :=
  {e | e.2 = p.2 ∧ e.1 ∈ G.closedNeighborSet p.1 \ {p.2}}
theorem psiSingle_def (G : SimpleGraph V) (p : V × V) :
    psiSingle G p = {e | e.2 = p.2 ∧ e.1 ∈ G.closedNeighborSet p.1 \ {p.2}} := rfl
@[simp, grind =] theorem mem_psiSingle {G : SimpleGraph V} {p e : V × V} :
    e ∈ psiSingle G p ↔ e.2 = p.2 ∧ (e.1 = p.1 ∨ G.Adj p.1 e.1) ∧ e.1 ≠ p.2 := .rfl
theorem self_mem_psiSingle_of_ne (G : SimpleGraph V) {p : V × V} (hne : p.1 ≠ p.2) :
    p ∈ psiSingle G p := ⟨rfl, Or.inl rfl, hne⟩

/-- The set $\psi(R) = \bigcup_{p \in R} \psi(p)$ of precedences imposed by `R`. -/
def psi (G : SimpleGraph V) (R : Set (V × V)) : Set (V × V) := ⋃ p ∈ R, psiSingle G p
theorem psi_def (G : SimpleGraph V) (R : Set (V × V)) : psi G R = ⋃ p ∈ R, psiSingle G p := rfl
@[simp, grind =] theorem mem_psi {G : SimpleGraph V} {R : Set (V × V)} {e : V × V} :
    e ∈ psi G R ↔ ∃ p ∈ R, e ∈ psiSingle G p := by simp only [psi, Set.mem_iUnion, exists_prop]

/-- The precedence digraph $D_R = (V, \psi(R))$ imposed by a propagation set `R`. -/
def precDigraph (G : SimpleGraph V) (R : Set (V × V)) : Digraph V where Adj w v := (w, v) ∈ psi G R
theorem precDigraph_def (G : SimpleGraph V) (R : Set (V × V)) :
    precDigraph G R = ⟨fun w v ↦ (w, v) ∈ psi G R⟩ := rfl
@[simp, grind =] theorem precDigraph_adj (G : SimpleGraph V) (R : Set (V × V)) (w v : V) :
    (precDigraph G R).Adj w v ↔ (w, v) ∈ psi G R := .rfl

/-- The full precedence digraph $D = D_{A_P}$ associated with all potential propagations. -/
def fullPrecDigraph (G : SimpleGraph V) (V_P : Set V) : Digraph V := precDigraph G (potProp G V_P)
theorem fullPrecDigraph_def (G : SimpleGraph V) (V_P : Set V) :
    fullPrecDigraph G V_P = precDigraph G (potProp G V_P) := rfl
@[simp, grind =] theorem fullPrecDigraph_adj (G : SimpleGraph V) (V_P : Set V) (w v : V) :
    (fullPrecDigraph G V_P).Adj w v ↔ (w, v) ∈ psi G (potProp G V_P) := .rfl
theorem isLoopless_precDigraph (G : SimpleGraph V) (R : Set (V × V)) :
    (precDigraph G R).IsLoopless := by
  intro v hv; obtain ⟨_, _, rfl, _, hne⟩ := mem_psi.mp hv; exact hne rfl
theorem isLoopless_fullPrecDigraph (G : SimpleGraph V) (V_P : Set V) :
    (fullPrecDigraph G V_P).IsLoopless := isLoopless_precDigraph G _
theorem precDigraph_mono {G : SimpleGraph V} {R₁ R₂ : Set (V × V)} (h : R₁ ⊆ R₂) :
    precDigraph G R₁ ≤ precDigraph G R₂ :=
  fun _ _ hadj ↦ Set.biUnion_mono h (fun _ _ ↦ Set.Subset.rfl) hadj

/-- The inverse mapping $\varphi(w, v) = \{(u, v) \in A_P : w \in N[u] \setminus \{v\}\}$. -/
def phi (G : SimpleGraph V) (V_P : Set V) (e : V × V) : Set (V × V) :=
  {p ∈ potProp G V_P | e.2 = p.2 ∧ e.1 ∈ G.closedNeighborSet p.1 \ {p.2}}
theorem phi_def (G : SimpleGraph V) (V_P : Set V) (e : V × V) :
    phi G V_P e = {p ∈ potProp G V_P | e.2 = p.2 ∧ e.1 ∈ G.closedNeighborSet p.1 \ {p.2}} := rfl
@[simp, grind =] theorem mem_phi {G : SimpleGraph V} {V_P : Set V} {e p : V × V} :
    p ∈ phi G V_P e ↔
      (p.1 ∈ V_P ∧ G.Adj p.1 p.2) ∧ e.2 = p.2 ∧ (e.1 = p.1 ∨ G.Adj p.1 e.1) ∧ e.1 ≠ p.2 := .rfl
theorem mem_psiSingle_iff_mem_phi {G : SimpleGraph V} {V_P : Set V} {p e : V × V}
    (hp : p ∈ potProp G V_P) : e ∈ psiSingle G p ↔ p ∈ phi G V_P e :=
  ⟨fun he ↦ ⟨hp, he⟩, fun hφ ↦ hφ.2⟩
theorem snd_eq_of_mem_phi {G : SimpleGraph V} {V_P : Set V} {e p : V × V}
    (hp : p ∈ phi G V_P e) : p.2 = e.2 := hp.2.1.symm

/-- A propagation set `R` has no redundant incoming propagations if at most one propagation in `R`
enters any vertex of `V`. -/
def NoRedundantIncoming (R : Set (V × V)) : Prop :=
  ∀ ⦃p p' : V × V⦄, p ∈ R → p' ∈ R → p.2 = p'.2 → p = p'
theorem noRedundantIncoming_def (R : Set (V × V)) :
    NoRedundantIncoming R = ∀ ⦃p p' : V × V⦄, p ∈ R → p' ∈ R → p.2 = p'.2 → p = p' := rfl
@[simp, grind =] theorem noRedundantIncoming_iff {R : Set (V × V)} :
    NoRedundantIncoming R ↔ ∀ ⦃p p' : V × V⦄, p ∈ R → p' ∈ R → p.2 = p'.2 → p = p' := .rfl
theorem noRedundantIncoming_appliedPropagations {G : SimpleGraph V} {V_P : Set V}
    {ρ : DomAssignment G} {steps : List (RuleStep V)} (hprop : IsProperCalculation G V_P ρ steps) :
    NoRedundantIncoming (appliedPropagations steps) := by
  intro p p' hp hp' hsnd
  obtain ⟨i, hi, heᵢ⟩ := List.getElem_of_mem hp; obtain ⟨j, hj, heⱼ⟩ := List.getElem_of_mem hp'
  let fi : Fin steps.length := ⟨i, hi⟩; let fj : Fin steps.length := ⟨j, hj⟩
  have htarget : steps[fi].target = steps[fj].target := by
    simp [fi, fj, Fin.getElem_fin, heᵢ, heⱼ, hsnd]
  have hij_val : i = j := Fin.mk.inj (hprop.eq_of_target_eq htarget)
  subst hij_val; exact Prod.ext (RuleStep.prop.inj (heᵢ.symm.trans heⱼ)).1 hsnd

/-- Temporal precedence along an applied propagation in a proper calculation. -/
theorem exists_step_lt_of_mem_appliedPropagations_of_mem_psiSingle {G : SimpleGraph V}
    {V_P : Set V} {ρ : DomAssignment G} {steps : List (RuleStep V)}
    (hprop : IsProperCalculation G V_P ρ steps) {p e : V × V}
    (hp : p ∈ appliedPropagations steps) (he : e ∈ psiSingle G p) :
    ∃ i j : Fin steps.length, i < j ∧ steps[i].target = e.1 ∧ steps[j].target = e.2 := by
  obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem hp
  have hv_j : steps[j].ValidAt G V_P ρ (evalSteps (steps.take j)) := by
    simpa only [Fin.getElem_fin] using hprop.1.1 ⟨j, hj⟩
  rw [hget_j] at hv_j; obtain ⟨he_snd, he_nb, he_ne⟩ := mem_psiSingle.mp he
  have he1_mem : e.1 ∈ evalSteps (steps.take j) :=
    he_nb.elim (fun he1 ↦ he1 ▸ hv_j.1.2) (fun hadj ↦ hv_j.2.2 ⟨hadj, he_ne⟩)
  obtain ⟨s, hs, hst⟩ := List.mem_map.mp he1_mem
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hs
  have hij : i < j := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  exact ⟨⟨i, lt_trans hij hj⟩, ⟨j, hj⟩, hij, by simpa [Fin.getElem_fin] using hst,
    by simp [Fin.getElem_fin, hget_j, he_snd]⟩

/-- Any arc `e` of `precDigraph G R` (`R ⊆ potProp G V_P`) has a witness in `phi G V_P e ∩ R`. -/
theorem nonempty_phi_inter_of_adj_precDigraph {G : SimpleGraph V} {V_P : Set V}
    {R : Set (V × V)} (hR : R ⊆ potProp G V_P) {e : V × V}
    (hadj : (precDigraph G R).Adj e.1 e.2) : (phi G V_P e ∩ R).Nonempty :=
  let ⟨p, hpR, he⟩ := mem_psi.mp hadj; ⟨p, (mem_psiSingle_iff_mem_phi (hR hpR)).mp he, hpR⟩
/-- Arcs with distinct target vertices have disjoint inverse propagation sets `phi G V_P`. -/
theorem disjoint_phi_of_snd_ne {G : SimpleGraph V} (V_P : Set V) {e e' : V × V}
    (hne : e.2 ≠ e'.2) : Disjoint (phi G V_P e) (phi G V_P e') :=
  Set.disjoint_left.mpr fun _ hp hp' ↦ hne (hp.2.1.trans hp'.2.1.symm)
/-- Under `NoRedundantIncoming R`, every arc of `precDigraph G R` has a unique witness in `R`. -/
theorem existsUnique_mem_phi_inter {G : SimpleGraph V} {V_P : Set V} {R : Set (V × V)}
    (hR : R ⊆ potProp G V_P) (hnr : NoRedundantIncoming R) {e : V × V}
    (hadj : (precDigraph G R).Adj e.1 e.2) : ∃! p : V × V, p ∈ phi G V_P e ∩ R := by
  obtain ⟨p, hp⟩ := nonempty_phi_inter_of_adj_precDigraph hR hadj
  exact ⟨p, hp, fun p' hp' ↦ hnr hp'.2 hp.2 (hp'.1.2.1.symm.trans hp.1.2.1)⟩
/-- Under `NoRedundantIncoming R`, `phi G V_P e ∩ R` has cardinality `1` on arcs of $D_R$. -/
theorem ncard_phi_inter_eq_one {G : SimpleGraph V} {V_P : Set V} {R : Set (V × V)}
    (hR : R ⊆ potProp G V_P) (hnr : NoRedundantIncoming R) {e : V × V}
    (hadj : (precDigraph G R).Adj e.1 e.2) : (phi G V_P e ∩ R).ncard = 1 := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_mem_phi_inter hR hnr hadj
  rw [show phi G V_P e ∩ R = {p} from Set.ext fun q ↦ ⟨fun hq ↦ huniq q hq, fun hq ↦ hq ▸ hp⟩,
    Set.ncard_singleton]

/-- The unique propagation $\varphi_R(e) \in \varphi(e) \cap R$ imposing an arc `e` of $D_R$. -/
noncomputable def phiUnique (G : SimpleGraph V) (V_P : Set V) (R : Set (V × V)) (e : V × V) :
    V × V :=
  @dite _ (phi G V_P e ∩ R).Nonempty (Classical.propDecidable _) Set.Nonempty.some (fun _ ↦ e)
/-- `phiUnique G V_P R e` belongs to `phi G V_P e ∩ R` whenever `e` is an arc of $D_R$. -/
theorem phiUnique_mem {G : SimpleGraph V} {V_P : Set V} {R : Set (V × V)}
    (hR : R ⊆ potProp G V_P) {e : V × V} (hadj : (precDigraph G R).Adj e.1 e.2) :
    phiUnique G V_P R e ∈ phi G V_P e ∩ R := by
  have hne := nonempty_phi_inter_of_adj_precDigraph hR hadj
  change (@dite _ (phi G V_P e ∩ R).Nonempty (Classical.propDecidable _) Set.Nonempty.some
    (fun _ ↦ e)) ∈ _
  split_ifs; exact hne.some_mem
/-- Under `NoRedundantIncoming R`, `phi G V_P e ∩ R` equals `{phiUnique G V_P R e}` on $D_R$. -/
theorem phi_inter_eq_singleton_phiUnique {G : SimpleGraph V} {V_P : Set V} {R : Set (V × V)}
    (hR : R ⊆ potProp G V_P) (hnr : NoRedundantIncoming R) {e : V × V}
    (hadj : (precDigraph G R).Adj e.1 e.2) :
    phi G V_P e ∩ R = {phiUnique G V_P R e} := by
  have hmem := phiUnique_mem hR hadj
  exact Set.ext fun q ↦ ⟨fun hq ↦ hnr hq.2 hmem.2 (hq.1.2.1.symm.trans hmem.1.2.1),
    fun hq ↦ hq ▸ hmem⟩
@[simp] theorem phiUnique_snd (G : SimpleGraph V) (V_P : Set V) (R : Set (V × V)) (e : V × V) :
    (phiUnique G V_P R e).2 = e.2 := by
  change (@dite _ (phi G V_P e ∩ R).Nonempty (Classical.propDecidable _) Set.Nonempty.some
    (fun _ ↦ e)).2 = e.2
  split_ifs with h; exacts [h.some_mem.1.2.1.symm, rfl]

end CalculationsAndPrecedence

/-! ### 4. Seven-Vertex Running Example -/

section RunningExample

/-- Boolean adjacency predicate for the 7-vertex running example graph ($a=0, \dots, g=6$). -/
def exampleGraphAdj (u v : Fin 7) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) || (u == 3 && v == 0) || (u == 0 && v == 3) ||
  (u == 0 && v == 4) || (u == 4 && v == 0) || (u == 1 && v == 5) || (u == 5 && v == 1) ||
  (u == 2 && v == 6) || (u == 6 && v == 2)

/-- The 7-vertex running example graph ($a=0, b=1, c=2, d=3, e=4, f=5, g=6$). -/
def exampleGraph : SimpleGraph (Fin 7) where
  Adj u v := exampleGraphAdj u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Boolean decidability of adjacency in `exampleGraph`. -/
instance : DecidableRel exampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (exampleGraphAdj u v = true))
/-- The zero-injection vertex set $\{a, b, c, d\} = \{0, 1, 2, 3\}$ of `exampleGraph`. -/
def exampleVP : Set (Fin 7) := {0, 1, 2, 3}
/-- The 2-capacitated PMU assignment on `exampleGraph` ($S_\rho = \{0\}$, $\rho(0) = \{1, 3\}$). -/
def exampleRho : DomAssignment exampleGraph where
  dom := {0}
  neighbors u := if u = 0 then {1, 3} else ∅
  neighbors_subset_of_mem u hu v hv := by
    rcases Set.mem_singleton_iff.mp hu with rfl
    rcases (by simpa using hv : v = 1 ∨ v = 3) with rfl | rfl <;> decide
  neighbors_eq_empty_of_notMem u hu :=
    ite_eq_right_iff.mpr fun h ↦ (hu (Set.mem_singleton_iff.mpr h)).elim
/-- The 7-step rule calculation monitoring all vertices of `exampleGraph` from `exampleRho`. -/
def exampleSteps : List (RuleStep (Fin 7)) :=
  [.dom 0 0, .dom 0 1, .dom 0 3, .prop 0 4, .prop 3 2, .prop 1 5, .prop 2 6]

/-- The 7-vertex running example graph is connected. -/
theorem exampleGraph_connected : exampleGraph.Connected := by
  have hr {u v : Fin 7} (h : exampleGraph.Adj u v) : exampleGraph.Reachable u v := h.reachable
  have h01 : exampleGraph.Reachable 0 1 := hr (by decide)
  have h02 : exampleGraph.Reachable 0 2 := h01.trans (hr (by decide))
  have h0 : ∀ v : Fin 7, exampleGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    exacts [.refl 0, h01, h02, hr (by decide), hr (by decide), h01.trans (hr (by decide)),
      h02.trans (hr (by decide))]
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
private lemma evalSteps_exampleSteps_eq_univ : evalSteps exampleSteps = Set.univ := by
  ext v; fin_cases v <;> simp [exampleSteps, evalSteps]

/-- `exampleSteps` is a proper calculation of `exampleRho.monitoredSet exampleVP`. -/
theorem isProperCalculation_exampleSteps :
    IsProperCalculation exampleGraph exampleVP exampleRho exampleSteps := by
  rw [isProperCalculation_iff_nodup_targets]
  refine ⟨⟨fun i ↦ ?_, fun _ _ ↦ evalSteps_exampleSteps_eq_univ ▸ Set.mem_univ _⟩, by decide⟩
  fin_cases i
  · simp [exampleSteps, exampleRho]
  · simp [exampleSteps, exampleRho]
  · simp [exampleSteps, exampleRho]
  all_goals
    refine ⟨⟨by simp [exampleVP], by simp [exampleSteps]⟩, by decide, fun w ⟨hadj, _⟩ ↦ ?_⟩
    fin_cases w <;> first | exact absurd hadj (by decide) | simp_all [exampleSteps]

/-- `exampleRho` is a 2-capacitated power dominating function of `(exampleGraph, exampleVP)`. -/
theorem isKCapPowerDom_exampleRho : exampleRho.IsKCapPowerDom exampleVP 2 := by
  refine ⟨DomAssignment.isKCapacitated_iff_ncard.mpr fun u hu ↦ ?_,
    (isCalculation_iff_evalSteps_eq_monitoredSet.mp isProperCalculation_exampleSteps.1).2 ▸
      evalSteps_exampleSteps_eq_univ⟩
  rcases Set.mem_singleton_iff.mp hu with rfl
  rw [show exampleRho 0 = (({1, 3} : Finset (Fin 7)) : Set (Fin 7)) by ext v; simp [exampleRho],
    Set.ncard_coe_finset]; decide

/-- Exact optimal CPDS value on the running example: `cpdsNumber exampleGraph exampleVP 2 = 1`. -/
theorem cpdsNumber_exampleGraph : cpdsNumber exampleGraph exampleVP 2 = 1 := by
  refine le_antisymm (by simpa [exampleRho] using
    cpdsNumber_le_of_isKCapPowerDom isKCapPowerDom_exampleRho)
    (le_cpdsNumber_iff.mpr fun ρ hρ ↦ Nat.pos_of_ne_zero fun h0 ↦ ?_)
  have hmon : ρ.monitoredSet exampleVP = ∅ :=
    DomAssignment.monitoredSet_empty_iff.mpr ((Set.ncard_eq_zero (Set.toFinite _)).mp h0)
  exact (show (0 : Fin 7) ∈ (∅ : Set (Fin 7)) by rw [← hmon, hρ.2]; trivial)

end RunningExample

end Papers.arxiv_2605_18533

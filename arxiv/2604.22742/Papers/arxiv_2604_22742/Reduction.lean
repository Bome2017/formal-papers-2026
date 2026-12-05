module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import Papers.arxiv_2604_22742.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives

/-!
# Connected-Component Contraction and Algebraic PCSP Reductions (Theorem 2.1)

This module provides a polynomial-time connected-component contraction routine (`contractTable`)
for variable identification in finite relational structures and proves **Theorem 2.1**
(`pcsp_polyTimeReducible_of_pol_subset`) of Demian Banakh and Katzper Michno,
*Boolean PCSPs through the lens of Fourier Analysis* (`arXiv:2604.22742`): minion inclusion
`Pol(𝒜, ℬ) ⊆ Pol(𝒜', ℬ')` implies a polynomial-time reduction `PCSP(𝒜', ℬ') ≤_p PCSP(𝒜, ℬ)`.
-/

public section

open scoped BigOperators
open Finset Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2604_22742

/-! ### List indexing helpers -/

private theorem list_getD_of_lt {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem list_getD_of_le {α : Type*} (l : List α) {i : ℕ} (hi : l.length ≤ i) (d : α) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem list_getD_congr_default {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d₁ d₂ : α) : l.getD i d₁ = l.getD i d₂ := by
  rw [list_getD_of_lt l hi d₁, list_getD_of_lt l hi d₂]

private theorem list_not_nodup_split {α : Type*} :
    ∀ {l : List α}, ¬ l.Nodup →
      ∃ (a : α) (l₁ l₂ l₃ : List α), l = l₁ ++ a :: l₂ ++ a :: l₃
  | [], h => False.elim (h List.nodup_nil)
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    push Not at h
    by_cases hx : x ∈ xs
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
      exact ⟨x, [], l₂, l₃, by simp⟩
    · obtain ⟨a, l₁, l₂, l₃, rfl⟩ := list_not_nodup_split (h hx)
      exact ⟨a, x :: l₁, l₂, l₃, by simp [List.cons_append]⟩

/-! ### Polynomial-time connected-component contraction -/

/-- Undirected reachability on `{0, ..., n - 1}` along a list of equality edges. -/
inductive UndirReach (n : ℕ) (edges : List (ℕ × ℕ)) : ℕ → ℕ → Prop
  | refl {v : ℕ} (hv : v < n) : UndirReach n edges v v
  | step_fwd {u v w : ℕ} (hu : u < n) (hv : v < n)
      (he : (u, v) ∈ edges) (h : UndirReach n edges v w) : UndirReach n edges u w
  | step_bwd {u v w : ℕ} (hu : u < n) (hv : v < n)
      (he : (v, u) ∈ edges) (h : UndirReach n edges v w) : UndirReach n edges u w

theorem UndirReach.trans {n : ℕ} {edges : List (ℕ × ℕ)} {u v w : ℕ}
    (h1 : UndirReach n edges u v) (h2 : UndirReach n edges v w) :
    UndirReach n edges u w := by
  induction h1 with
  | refl _ => exact h2
  | step_fwd hu hv he _ ih => exact .step_fwd hu hv he (ih h2)
  | step_bwd hu hv he _ ih => exact .step_bwd hu hv he (ih h2)

theorem UndirReach.eq_of_edge_eq {A : Type*} {n : ℕ} {edges : List (ℕ × ℕ)}
    {h : ℕ → A} (hedge : ∀ e ∈ edges, e.1 < n → e.2 < n → h e.1 = h e.2)
    {u v : ℕ} (hr : UndirReach n edges u v) : h u = h v := by
  induction hr with
  | refl _ => rfl
  | step_fwd hu hv he _ ih => exact (hedge _ he hu hv).trans ih
  | step_bwd hu hv he _ ih => exact (hedge _ he hv hu).symm.trans ih

/-- Bounded-length undirected reachability (at most `k` edges) on `{0, ..., n - 1}`. -/
private inductive UndirReachLe (n : ℕ) (edges : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop
  | refl {k v : ℕ} (hv : v < n) : UndirReachLe n edges k v v
  | step_fwd {k u v w : ℕ} (hu : u < n) (hv : v < n)
      (he : (u, v) ∈ edges) (h : UndirReachLe n edges k v w) :
      UndirReachLe n edges (k + 1) u w
  | step_bwd {k u v w : ℕ} (hu : u < n) (hv : v < n)
      (he : (v, u) ∈ edges) (h : UndirReachLe n edges k v w) :
      UndirReachLe n edges (k + 1) u w

private theorem UndirReachLe.mono {n : ℕ} {edges : List (ℕ × ℕ)} {k₁ k₂ u v : ℕ}
    (hk : k₁ ≤ k₂) (h : UndirReachLe n edges k₁ u v) :
    UndirReachLe n edges k₂ u v := by
  induction h generalizing k₂ with
  | refl hv => exact .refl hv
  | @step_fwd k u v w hu hv he _ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂' => exact .step_fwd hu hv he (ih (by omega))
  | @step_bwd k u v w hu hv he _ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂' => exact .step_bwd hu hv he (ih (by omega))

/-- A vertex list encoding an undirected walk in `{0, ..., n - 1}`. -/
private def IsWalk (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ → Prop
  | [] => False
  | [v] => v < n
  | u :: v :: rest =>
      u < n ∧ v < n ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) ∧ IsWalk n edges (v :: rest)

private theorem isWalk_to_reachLe {n : ℕ} {edges : List (ℕ × ℕ)} :
    ∀ {l : List ℕ} {u v : ℕ},
      IsWalk n edges l → l.head? = some u → l.getLast? = some v →
      UndirReachLe n edges (l.length - 1) u v
  | [], _, _, h, _, _ => False.elim h
  | [a], u, v, h, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu; subst hv
    exact .refl h
  | a :: b :: rest, u, v, ⟨ha, hb, he, hrest⟩, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have hv' : (b :: rest).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hv
    have ih := isWalk_to_reachLe hrest rfl hv'
    have hlen : (a :: b :: rest).length - 1 = (b :: rest).length - 1 + 1 := by simp
    rw [hlen]
    rcases he with he | he
    · exact .step_fwd ha hb he ih
    · exact .step_bwd ha hb he ih

private theorem reach_to_walk {n : ℕ} {edges : List (ℕ × ℕ)} {u v : ℕ}
    (h : UndirReach n edges u v) :
    ∃ l : List ℕ, IsWalk n edges l ∧ l.head? = some u ∧ l.getLast? = some v := by
  induction h with
  | @refl v₀ hv => exact ⟨[v₀], hv, rfl, rfl⟩
  | @step_fwd u₀ v₀ w₀ hu hv he _ ih =>
    obtain ⟨l, hl, hhead, hlast⟩ := ih
    cases l with
    | nil => simp at hhead
    | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨u₀ :: b :: rest, ⟨hu, hv, Or.inl he, hl⟩, rfl, by
        simpa [List.getLast?_cons_cons] using hlast⟩
  | @step_bwd u₀ v₀ w₀ hu hv he _ ih =>
    obtain ⟨l, hl, hhead, hlast⟩ := ih
    cases l with
    | nil => simp at hhead
    | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨u₀ :: b :: rest, ⟨hu, hv, Or.inr he, hl⟩, rfl, by
        simpa [List.getLast?_cons_cons] using hlast⟩

private theorem isWalk_mem_lt {n : ℕ} {edges : List (ℕ × ℕ)} :
    ∀ {l : List ℕ}, IsWalk n edges l → ∀ x ∈ l, x < n
  | [], h => False.elim h
  | [a], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ h
  | a :: _ :: _, ⟨ha, _, _, hrest⟩ => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ha
    · exact isWalk_mem_lt hrest x hx'

private theorem isWalk_append_drop {n : ℕ} {edges : List (ℕ × ℕ)} :
    ∀ {l₁ l₂ : List ℕ} {a : ℕ},
      IsWalk n edges (l₁ ++ a :: l₂) → IsWalk n edges (a :: l₂)
  | [], _, _, h => h
  | [_], _, _, ⟨_, _, _, hrest⟩ => hrest
  | _ :: y :: rest, _, _, ⟨_, _, _, hrest⟩ => isWalk_append_drop (l₁ := y :: rest) hrest

private theorem isWalk_shortcut {n : ℕ} {edges : List (ℕ × ℕ)} :
    ∀ {l₁ l₂ l₃ : List ℕ} {a : ℕ},
      IsWalk n edges (l₁ ++ a :: l₂ ++ a :: l₃) →
      IsWalk n edges (l₁ ++ a :: l₃)
  | [], l₂, l₃, a, h => by
    have h' : IsWalk n edges ((a :: l₂) ++ a :: l₃) := by simpa using h
    exact isWalk_append_drop h'
  | [x], l₂, l₃, a, h => by
    have ⟨hx, ha, he, hrest⟩ := h
    have hdrop := isWalk_append_drop (l₁ := a :: l₂) (l₂ := l₃) (a := a)
      (by simpa [List.cons_append] using hrest)
    exact ⟨hx, ha, he, hdrop⟩
  | _ :: y :: rest, l₂, l₃, a, h => by
    have ⟨hx, hy, he, hrest⟩ := h
    exact ⟨hx, hy, he, isWalk_shortcut (l₁ := y :: rest) hrest⟩

private theorem exists_short_walk {n : ℕ} {edges : List (ℕ × ℕ)} {u v : ℕ}
    (h : ∃ l : List ℕ, IsWalk n edges l ∧ l.head? = some u ∧ l.getLast? = some v) :
    ∃ l : List ℕ, IsWalk n edges l ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.length ≤ n := by
  classical
  have hne : ∃ k, ∃ l : List ℕ, l.length = k ∧ IsWalk n edges l ∧
      l.head? = some u ∧ l.getLast? = some v := by
    obtain ⟨l, hl, hh, hg⟩ := h
    exact ⟨l.length, l, rfl, hl, hh, hg⟩
  let k := Nat.find hne
  obtain ⟨l, hlen, hl, hhead, hlast⟩ := Nat.find_spec hne
  refine ⟨l, hl, hhead, hlast, ?_⟩
  by_contra hgt
  push Not at hgt
  have hdup : ¬ l.Nodup := by
    intro hnd
    let f : Fin l.length → Fin n := fun i => ⟨l[i], isWalk_mem_lt hl _ (List.getElem_mem i.2)⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hval : l[i.1] = l[j.1] := congrArg Fin.val hij
      exact (List.nodup_iff_injective_getElem.1 hnd) hval
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨a, l₁, l₂, l₃, rfl⟩ := list_not_nodup_split hdup
  let l' := l₁ ++ a :: l₃
  have hl' : IsWalk n edges l' := isWalk_shortcut (by simpa [List.append_assoc] using hl)
  have hhead' : l'.head? = some u := by
    cases l₁ with
    | nil => simpa [l'] using hhead
    | cons _ _ => simpa [l'] using hhead
  have hlast' : l'.getLast? = some v := by
    have hne3 : (a :: l₃) ≠ [] := List.cons_ne_nil _ _
    have h1 : (l₁ ++ a :: (l₂ ++ a :: l₃)).getLast? = (a :: l₃).getLast? := by
      rw [show l₁ ++ a :: (l₂ ++ a :: l₃) = (l₁ ++ a :: l₂) ++ a :: l₃ by
        simp [List.append_assoc]]
      exact List.getLast?_append_of_ne_nil _ hne3
    have h2 : l'.getLast? = (a :: l₃).getLast? := List.getLast?_append_of_ne_nil _ hne3
    rw [h2, ← h1]
    simpa [List.append_assoc] using hlast
  have hlt : l'.length < Nat.find hne := by
    rw [← hlen]
    simp only [l', List.length_append, List.length_cons]
    omega
  exact Nat.find_min hne hlt ⟨l', rfl, hl', hhead', hlast'⟩

private theorem reach_to_reachLe_n {n : ℕ} {edges : List (ℕ × ℕ)} {u v : ℕ}
    (h : UndirReach n edges u v) : UndirReachLe n edges n u v := by
  obtain ⟨l, hl, hh, hg, hlen⟩ := exists_short_walk (reach_to_walk h)
  exact (isWalk_to_reachLe hl hh hg).mono (by omega)

/-- One Bellman–Ford relaxation pass propagating the minimum vertex ID across `edges`. -/
private def relaxStep (edges : List (ℕ × ℕ)) (comp : List ℕ) : List ℕ :=
  (List.range comp.length).map fun v =>
    edges.foldl (fun acc e =>
      if e.1 == v then min acc (comp.getD e.2 acc)
      else if e.2 == v then min acc (comp.getD e.1 acc)
      else acc) (comp.getD v v)

/-- Bellman–Ford connected-component table on `{0, ..., n - 1}`. -/
def contractTable (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  (relaxStep edges)^[n] (List.range n)

private theorem length_relaxStep (edges : List (ℕ × ℕ)) (comp : List ℕ) :
    (relaxStep edges comp).length = comp.length := by
  simp [relaxStep]

private theorem foldl_relax_le_init (edges : List (ℕ × ℕ)) (comp : List ℕ) (v init : ℕ) :
    edges.foldl (fun acc e =>
      if e.1 == v then min acc (comp.getD e.2 acc)
      else if e.2 == v then min acc (comp.getD e.1 acc)
      else acc) init ≤ init := by
  induction edges generalizing init with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    split_ifs
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_left _ _
    · exact le_rfl

private theorem foldl_relax_le_fwd (edges : List (ℕ × ℕ)) (comp : List ℕ) (v init : ℕ)
    {w : ℕ} (he : (v, w) ∈ edges) :
    edges.foldl (fun acc e =>
      if e.1 == v then min acc (comp.getD e.2 acc)
      else if e.2 == v then min acc (comp.getD e.1 acc)
      else acc) init ≤ comp.getD w init := by
  induction edges generalizing init with
  | nil => simp at he
  | cons e es ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | hes
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact (foldl_relax_le_init es comp v _).trans (Nat.min_le_right _ _)
    · by_cases hlt : w < comp.length
      · rw [← list_getD_congr_default comp hlt _ init]
        exact ih _ hes
      · conv_rhs => rw [list_getD_of_le comp (by omega)]
        exact (foldl_relax_le_init es comp v _).trans (by
          split_ifs
          · exact Nat.min_le_left _ _
          · exact Nat.min_le_left _ _
          · exact le_rfl)

private theorem foldl_relax_le_bwd (edges : List (ℕ × ℕ)) (comp : List ℕ) (v init : ℕ)
    {w : ℕ} (he : (w, v) ∈ edges) :
    edges.foldl (fun acc e =>
      if e.1 == v then min acc (comp.getD e.2 acc)
      else if e.2 == v then min acc (comp.getD e.1 acc)
      else acc) init ≤ comp.getD w init := by
  induction edges generalizing init with
  | nil => simp at he
  | cons e es ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | hes
    · by_cases hvw : w = v
      · subst hvw
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (foldl_relax_le_init es comp w _).trans (Nat.min_le_right _ _)
      · have hne : (w == v) = false := beq_false_of_ne hvw
        simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        exact (foldl_relax_le_init es comp v _).trans (Nat.min_le_right _ _)
    · by_cases hlt : w < comp.length
      · rw [← list_getD_congr_default comp hlt _ init]
        exact ih _ hes
      · conv_rhs => rw [list_getD_of_le comp (by omega)]
        exact (foldl_relax_le_init es comp v _).trans (by
          split_ifs
          · exact Nat.min_le_left _ _
          · exact Nat.min_le_left _ _
          · exact le_rfl)

private theorem foldl_relax_reach {n : ℕ} (edges : List (ℕ × ℕ)) (comp : List ℕ)
    (hlen : comp.length = n)
    (hreach : ∀ u < n, UndirReach n edges u (comp.getD u u))
    (sub : List (ℕ × ℕ)) (hsub : ∀ e ∈ sub, e ∈ edges)
    {v init : ℕ} (hv : v < n) (hinit : UndirReach n edges v init) :
    UndirReach n edges v
      (sub.foldl (fun acc e =>
        if e.1 == v then min acc (comp.getD e.2 acc)
        else if e.2 == v then min acc (comp.getD e.1 acc)
        else acc) init) := by
  induction sub generalizing init with
  | nil => exact hinit
  | cons e es ih =>
    simp only [List.foldl_cons]
    refine ih (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) ?_
    have heMem : e ∈ edges := hsub e (List.mem_cons_self ..)
    split_ifs with h1 h2
    · have h1' : e.1 = v := beq_iff_eq.1 h1
      rcases min_choice init (comp.getD e.2 init) with hmin | hmin <;> rw [hmin]
      · exact hinit
      · by_cases h2lt : e.2 < n
        · rw [list_getD_congr_default comp (by omega) init e.2]
          have hstep : UndirReach n edges v e.2 :=
            .step_fwd hv h2lt (h1' ▸ heMem) (.refl h2lt)
          exact hstep.trans (hreach e.2 h2lt)
        · rw [list_getD_of_le comp (by omega)]
          exact hinit
    · have h2' : e.2 = v := beq_iff_eq.1 h2
      rcases min_choice init (comp.getD e.1 init) with hmin | hmin <;> rw [hmin]
      · exact hinit
      · by_cases h1lt : e.1 < n
        · rw [list_getD_congr_default comp (by omega) init e.1]
          have hstep : UndirReach n edges v e.1 :=
            .step_bwd hv h1lt (h2' ▸ heMem) (.refl h1lt)
          exact hstep.trans (hreach e.1 h1lt)
        · rw [list_getD_of_le comp (by omega)]
          exact hinit
    · exact hinit

private theorem getD_relaxStep_le_getD (edges : List (ℕ × ℕ)) (comp : List ℕ)
    {v : ℕ} (hv : v < comp.length) :
    (relaxStep edges comp).getD v v ≤ comp.getD v v := by
  have hv' : v < (relaxStep edges comp).length := by rw [length_relaxStep]; exact hv
  rw [list_getD_of_lt _ hv']
  simp only [relaxStep, List.getElem_map, List.getElem_range]
  exact foldl_relax_le_init edges comp v (comp.getD v v)

private theorem iterate_relaxStep_invariant (n : ℕ) (edges : List (ℕ × ℕ)) (k : ℕ) :
    ((relaxStep edges)^[k] (List.range n)).length = n ∧
    (∀ v < n, ((relaxStep edges)^[k] (List.range n)).getD v v ≤ v) ∧
    (∀ v < n, UndirReach n edges v (((relaxStep edges)^[k] (List.range n)).getD v v)) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun v hv => ?_, fun v hv => ?_⟩
    · rw [Function.iterate_zero_apply, list_getD_of_lt _ (by simp [hv]), List.getElem_range]
    · rw [Function.iterate_zero_apply, list_getD_of_lt _ (by simp [hv]), List.getElem_range]
      exact .refl hv
  | succ k ih =>
    obtain ⟨hlen, hle, hreach⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [length_relaxStep, hlen], fun v hv => ?_, fun v hv => ?_⟩
    · exact (getD_relaxStep_le_getD edges _ (by omega)).trans (hle v hv)
    · have hv' : v < (relaxStep edges ((relaxStep edges)^[k] (List.range n))).length := by
        rw [length_relaxStep, hlen]; exact hv
      rw [list_getD_of_lt _ hv']
      simp only [relaxStep, List.getElem_map, List.getElem_range]
      exact foldl_relax_reach edges _ hlen hreach edges (fun _ h => h) hv (hreach v hv)

private theorem getD_iterate_relaxStep_le_of_reachLe {n : ℕ} {edges : List (ℕ × ℕ)}
    {k u v : ℕ} (h : UndirReachLe n edges k v u) :
    ((relaxStep edges)^[k] (List.range n)).getD v v ≤ u := by
  induction h with
  | @refl k v hv => exact (iterate_relaxStep_invariant n edges k).2.1 v hv
  | @step_fwd k v w u hv hw he _ ih =>
    have hlen : ((relaxStep edges)^[k] (List.range n)).length = n :=
      (iterate_relaxStep_invariant n edges k).1
    rw [Function.iterate_succ_apply']
    have hv' : v < (relaxStep edges ((relaxStep edges)^[k] (List.range n))).length := by
      rw [length_relaxStep, hlen]; exact hv
    rw [list_getD_of_lt _ hv']
    simp only [relaxStep, List.getElem_map, List.getElem_range]
    have h1 := foldl_relax_le_fwd edges ((relaxStep edges)^[k] (List.range n)) v
      (((relaxStep edges)^[k] (List.range n)).getD v v) he
    have h2 := list_getD_congr_default ((relaxStep edges)^[k] (List.range n))
      (by omega : w < ((relaxStep edges)^[k] (List.range n)).length)
      (((relaxStep edges)^[k] (List.range n)).getD v v) w
    rw [h2] at h1
    exact h1.trans ih
  | @step_bwd k v w u hv hw he _ ih =>
    have hlen : ((relaxStep edges)^[k] (List.range n)).length = n :=
      (iterate_relaxStep_invariant n edges k).1
    rw [Function.iterate_succ_apply']
    have hv' : v < (relaxStep edges ((relaxStep edges)^[k] (List.range n))).length := by
      rw [length_relaxStep, hlen]; exact hv
    rw [list_getD_of_lt _ hv']
    simp only [relaxStep, List.getElem_map, List.getElem_range]
    have h1 := foldl_relax_le_bwd edges ((relaxStep edges)^[k] (List.range n)) v
      (((relaxStep edges)^[k] (List.range n)).getD v v) he
    have h2 := list_getD_congr_default ((relaxStep edges)^[k] (List.range n))
      (by omega : w < ((relaxStep edges)^[k] (List.range n)).length)
      (((relaxStep edges)^[k] (List.range n)).getD v v) w
    rw [h2] at h1
    exact h1.trans ih

theorem contractTable_length (n : ℕ) (edges : List (ℕ × ℕ)) :
    (contractTable n edges).length = n :=
  (iterate_relaxStep_invariant n edges n).1

theorem contractTable_getD_lt (n : ℕ) (edges : List (ℕ × ℕ)) {v : ℕ} (hv : v < n) :
    (contractTable n edges).getD v 0 < n := by
  rw [list_getD_congr_default _ (by rw [contractTable_length]; exact hv) 0 v]
  exact lt_of_le_of_lt ((iterate_relaxStep_invariant n edges n).2.1 v hv) hv

theorem contractTable_reach (n : ℕ) (edges : List (ℕ × ℕ)) {v : ℕ} (hv : v < n) :
    UndirReach n edges v ((contractTable n edges).getD v 0) := by
  rw [list_getD_congr_default _ (by rw [contractTable_length]; exact hv) 0 v]
  exact (iterate_relaxStep_invariant n edges n).2.2 v hv

theorem contractTable_eq_of_edge (n : ℕ) (edges : List (ℕ × ℕ))
    {e : ℕ × ℕ} (he : e ∈ edges) (h1 : e.1 < n) (h2 : e.2 < n) :
    (contractTable n edges).getD e.1 0 = (contractTable n edges).getD e.2 0 := by
  have hr1 : UndirReach n edges e.1 ((contractTable n edges).getD e.2 e.2) :=
    .step_fwd h1 h2 he ((iterate_relaxStep_invariant n edges n).2.2 e.2 h2)
  have hr2 : UndirReach n edges e.2 ((contractTable n edges).getD e.1 e.1) :=
    .step_bwd h2 h1 he ((iterate_relaxStep_invariant n edges n).2.2 e.1 h1)
  have heq : (contractTable n edges).getD e.1 e.1 = (contractTable n edges).getD e.2 e.2 :=
    le_antisymm
      (getD_iterate_relaxStep_le_of_reachLe (reach_to_reachLe_n hr1))
      (getD_iterate_relaxStep_le_of_reachLe (reach_to_reachLe_n hr2))
  rw [list_getD_congr_default _ (by rw [contractTable_length]; exact h1) 0 e.1,
    list_getD_congr_default _ (by rw [contractTable_length]; exact h2) 0 e.2, heq]

private theorem isPolyTime_relaxStep :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ => relaxStep p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) (encList encUnary))
      (encList encUnary) := by
  let encE := encList (encPair encUnary encUnary)
  let encC := encList encUnary
  let encIn := encPair (encPair encE encC) encUnary
  have hinner : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ =>
        q.1.1.foldl (fun acc e =>
          if e.1 == q.2 then min acc (q.1.2.getD e.2 acc)
          else if e.2 == q.2 then min acc (q.1.2.getD e.1 acc)
          else acc) (q.1.2.getD q.2 q.2))
      encIn encUnary := by
    have hstep : ComputableInPolyTime
        (fun r : (((List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
          if r.2.1 == r.1.1.2 then min r.1.2 (r.1.1.1.2.getD r.2.2 r.1.2)
          else if r.2.2 == r.1.1.2 then min r.1.2 (r.1.1.1.2.getD r.2.1 r.1.2)
          else r.1.2)
        (encPair (encPair encIn encUnary) (encPair encUnary encUnary)) encUnary := by
      have hrew : (fun r : (((List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
            if r.2.1 == r.1.1.2 then min r.1.2 (r.1.1.1.2.getD r.2.2 r.1.2)
            else if r.2.2 == r.1.1.2 then min r.1.2 (r.1.1.1.2.getD r.2.1 r.1.2)
            else r.1.2) =
          (fun r =>
            if r.2.1 == r.1.1.2 then
              min r.1.2 (if r.2.2 < r.1.1.1.2.length then r.1.1.1.2.getD r.2.2 0 else r.1.2)
            else if r.2.2 == r.1.1.2 then
              min r.1.2 (if r.2.1 < r.1.1.1.2.length then r.1.1.1.2.getD r.2.1 0 else r.1.2)
            else r.1.2) := by
        funext r
        have heq1 : r.1.1.1.2.getD r.2.2 r.1.2 =
            if r.2.2 < r.1.1.1.2.length then r.1.1.1.2.getD r.2.2 0 else r.1.2 := by
          split_ifs with hlt
          · exact list_getD_congr_default _ hlt _ 0
          · exact list_getD_of_le _ (by omega) _
        have heq2 : r.1.1.1.2.getD r.2.1 r.1.2 =
            if r.2.1 < r.1.1.1.2.length then r.1.1.1.2.getD r.2.1 0 else r.1.2 := by
          split_ifs with hlt
          · exact list_getD_congr_default _ hlt _ 0
          · exact list_getD_of_le _ (by omega) _
        rw [heq1, heq2]
      rw [hrew]
      fun_prop
    have hinit : ComputableInPolyTime
        (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ => q.1.2.getD q.2 q.2) encIn encUnary := by
      have hrew : (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ => q.1.2.getD q.2 q.2) =
          (fun q => if q.2 < q.1.2.length then q.1.2.getD q.2 0 else q.2) := by
        funext q
        split_ifs with hlt
        · exact list_getD_congr_default _ hlt _ 0
        · exact list_getD_of_le _ (by omega) _
      rw [hrew]
      fun_prop
    exact ComputableInPolyTime.foldlWith (encIn := encIn) (encP := encIn)
      (encA := encPair encUnary encUnary) (encB := encUnary) (encL := encE)
      (par := id) (list := fun q => q.1.1) (init := fun q => q.1.2.getD q.2 q.2)
      (step := fun q acc e =>
        if e.1 == q.2 then min acc (q.1.2.getD e.2 acc)
        else if e.2 == q.2 then min acc (q.1.2.getD e.1 acc)
        else acc)
      ComputableInPolyTime.id' (by fun_prop) hinit hstep
      (B := fun q => (encUnary (q.1.2.getD q.2 q.2)).length)
      hinit.polyBounded_length
      (fun q i _ => by
        simp only [encUnary_apply, List.length_replicate, id_eq]
        exact foldl_relax_le_init (q.1.1.take i) q.1.2 q.2 (q.1.2.getD q.2 q.2))
  simpa only [relaxStep] using
    ComputableInPolyTime.mapWithInput
      (list := fun p : List (ℕ × ℕ) × List ℕ => List.range p.2.length)
      (f := fun p v =>
        p.1.foldl (fun acc e =>
          if e.1 == v then min acc (p.2.getD e.2 acc)
          else if e.2 == v then min acc (p.2.getD e.1 acc)
          else acc) (p.2.getD v v))
      (by fun_prop) hinner

theorem isPolyTime_contractTable :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => contractTable p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary)))
      (encList encUnary) := by
  let encE := encList (encPair encUnary encUnary)
  let encIn := encPair encUnary encE
  have hB : PolyBounded (fun x : ℕ × List (ℕ × ℕ) => (encIn x).length)
      (fun x => x.1 * (2 * x.1 + 1)) := by
    have h1 : PolyBounded (fun x : ℕ × List (ℕ × ℕ) => (encIn x).length) (fun x => x.1) :=
      (ComputableInPolyTime.fst encUnary encE).polyBounded
    exact h1.mul ((PolyBounded.const 2 |>.mul h1).add (.const 1))
  exact ComputableInPolyTime.iterateWith (encIn := encIn)
    (encPar := encE) (encState := encList encUnary)
    (par := Prod.snd) (count := Prod.fst) (init := fun p => List.range p.1)
    (step := relaxStep)
    (by fun_prop) (by fun_prop) (by fun_prop) isPolyTime_relaxStep hB
    (fun x i _ => by
      obtain ⟨hlen, hle, _⟩ := iterate_relaxStep_invariant x.1 x.2 i
      have hbound : ∀ a ∈ (relaxStep x.2)^[i] (List.range x.1), (encUnary a).length ≤ x.1 := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
        simp only [encUnary_apply, List.length_replicate]
        have hj' : j < x.1 := by omega
        rw [← list_getD_of_lt _ hj j]
        exact (hle j hj').trans hj'.le
      exact (length_encList_le encUnary _ hbound).trans (by rw [hlen]))

/-! ### Polynomial-time helpers for `FinRelInstance` -/

theorem isPolyTime_finRelInstance_vertices (sig : List ℕ) :
    ComputableInPolyTime (fun I : FinRelInstance sig => I.vertices)
      (FinRelInstance.encoding sig) encUnary := by
  let encPairSig := encPair encUnary (encPi (Index := Fin sig.length) (encList (encList encUnary)))
  have hfst := ComputableInPolyTime.fst encUnary
    (encPi (Index := Fin sig.length) (encList (encList encUnary)))
  have hexpose : ComputableInPolyTime
      (fun I : FinRelInstance sig =>
        (I.vertices, fun i : Fin sig.length => (I.tuples i).map fun t => List.ofFn t))
      (FinRelInstance.encoding sig) encPairSig :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun I =>
      (FinRelInstance.encoding_apply sig I).symm
  exact hfst.comp hexpose

theorem isPolyTime_finRelInstance_tuples (sig : List ℕ) (i : Fin sig.length) :
    ComputableInPolyTime
      (fun I : FinRelInstance sig => (I.tuples i).map fun t => List.ofFn t)
      (FinRelInstance.encoding sig) (encList (encList encUnary)) := by
  let encPiSig := encPi (Index := Fin sig.length) (encList (encList encUnary))
  let encPairSig := encPair encUnary encPiSig
  have hexpose : ComputableInPolyTime
      (fun I : FinRelInstance sig =>
        (I.vertices, fun j : Fin sig.length => (I.tuples j).map fun t => List.ofFn t))
      (FinRelInstance.encoding sig) encPairSig :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun I =>
      (FinRelInstance.encoding_apply sig I).symm
  have hsnd := ComputableInPolyTime.snd encUnary encPiSig
  have hpi := ComputableInPolyTime.pi_apply (Index := Fin sig.length)
    (encList (encList encUnary)) i
  exact hpi.comp (hsnd.comp hexpose)

theorem isPolyTime_finRelInstance_mk {α : Type} {encIn : α ↪ List Bool}
    {sig : List ℕ} (f : α → FinRelInstance sig)
    (hverts : ComputableInPolyTime (fun x => (f x).vertices) encIn encUnary)
    (htuples : ∀ i : Fin sig.length,
      ComputableInPolyTime (fun x => ((f x).tuples i).map fun t => List.ofFn t)
        encIn (encList (encList encUnary))) :
    ComputableInPolyTime f encIn (FinRelInstance.encoding sig) := by
  have hpi : ComputableInPolyTime
      (fun x => fun i : Fin sig.length => ((f x).tuples i).map fun t => List.ofFn t)
      encIn (encPi (Index := Fin sig.length) (encList (encList encUnary))) :=
    ComputableInPolyTime.pi htuples
  exact (hverts.prod hpi).of_enc_eq fun x => FinRelInstance.encoding_apply sig (f x)

/-! ### Theorem 2.1: Polymorphism minion inclusion implies poly-time PCSP reduction -/

private noncomputable def relFinset {A : Type} [Fintype A] {sig : List ℕ}
    (𝒜 : RelStruct A sig) (i : Fin sig.length) : Finset (Fin (sig.get i) → A) := by
  classical exact Finset.univ.filter fun t => t ∈ 𝒜.rels i

private theorem mem_relFinset_iff {A : Type} [Fintype A] {sig : List ℕ}
    (𝒜 : RelStruct A sig) (i : Fin sig.length) (t : Fin (sig.get i) → A) :
    t ∈ relFinset 𝒜 i ↔ t ∈ 𝒜.rels i := by
  classical simp [relFinset]

private noncomputable def gadgetRowEquiv {A : Type} [Fintype A] {sig' : List ℕ}
    (𝒜' : RelStruct A sig') (i : Fin sig'.length) :
    Fin (relFinset 𝒜' i).card ≃ {t // t ∈ relFinset 𝒜' i} :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def gadgetPowEquiv {A : Type} [Fintype A] {sig' : List ℕ}
    (𝒜' : RelStruct A sig') (i : Fin sig'.length) :
    Fin (Fintype.card (Fin (relFinset 𝒜' i).card → A)) ≃ (Fin (relFinset 𝒜' i).card → A) :=
  (Fintype.equivFin (Fin (relFinset 𝒜' i).card → A)).symm

private noncomputable def gadgetDist {A : Type} [Fintype A] {sig' : List ℕ}
    (𝒜' : RelStruct A sig') (i : Fin sig'.length) (r : Fin (sig'.get i)) :
    Fin (Fintype.card (Fin (relFinset 𝒜' i).card → A)) :=
  (gadgetPowEquiv 𝒜' i).symm fun s => (gadgetRowEquiv 𝒜' i s).1 r

private noncomputable def gadgetTuples {A : Type} [Fintype A] {sig sig' : List ℕ}
    (𝒜 : RelStruct A sig) (𝒜' : RelStruct A sig')
    (i : Fin sig'.length) (j : Fin sig.length) :
    List (Fin (sig.get j) → Fin (Fintype.card (Fin (relFinset 𝒜' i).card → A))) := by
  classical
  exact (Finset.univ.filter fun t : Fin (sig.get j) →
      Fin (Fintype.card (Fin (relFinset 𝒜' i).card → A)) =>
    (fun r => gadgetPowEquiv 𝒜' i (t r)) ∈ (𝒜.pow (relFinset 𝒜' i).card).rels j).toList

private theorem mem_gadgetTuples_iff {A : Type} [Fintype A] {sig sig' : List ℕ}
    (𝒜 : RelStruct A sig) (𝒜' : RelStruct A sig')
    (i : Fin sig'.length) (j : Fin sig.length)
    (t : Fin (sig.get j) → Fin (Fintype.card (Fin (relFinset 𝒜' i).card → A))) :
    t ∈ gadgetTuples 𝒜 𝒜' i j ↔
      (fun r => gadgetPowEquiv 𝒜' i (t r)) ∈ (𝒜.pow (relFinset 𝒜' i).card).rels j := by
  classical simp [gadgetTuples]

/-- **Theorem 2.1** (Barto–Bulín–Krokhin–Opršal; Section 2.1): if `Pol(𝒜, ℬ) ⊆ Pol(𝒜', ℬ')`
for finite templates on `(A, B)` (with nonempty relations in `𝒜'`), then `PCSP(𝒜', ℬ')` reduces
to `PCSP(𝒜, ℬ)` in polynomial time. -/
theorem pcsp_polyTimeReducible_of_pol_subset
    {A B : Type} [Finite A] [Finite B] [Nonempty A]
    {sig sig' : List ℕ}
    (𝒜 : RelStruct A sig) (ℬ : RelStruct B sig) (hAB : HasHom 𝒜 ℬ)
    (𝒜' : RelStruct A sig') (ℬ' : RelStruct B sig') (hAB' : HasHom 𝒜' ℬ')
    (hR' : ∀ i : Fin sig'.length, (𝒜'.rels i).Nonempty)
    (hsub : (Pol 𝒜 ℬ).Sub (Pol 𝒜' ℬ')) :
    PromiseProblem.PolyTimeReducible
      (FinRelInstance.encoding sig') (FinRelInstance.encoding sig)
      (PCSP 𝒜' ℬ' hAB') (PCSP 𝒜 ℬ hAB) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let kOf : Fin sig'.length → ℕ := fun i => (relFinset 𝒜' i).card
  let blockOf : Fin sig'.length → ℕ := fun i => Fintype.card (Fin (kOf i) → A)
  let Bsize : ℕ := (Finset.univ.sup blockOf) + 1
  have hblock_lt (i : Fin sig'.length) : blockOf i < Bsize :=
    Nat.lt_succ_of_le (Finset.le_sup (f := blockOf) (Finset.mem_univ i))
  let flatConstraints (I' : FinRelInstance sig') : List (Fin sig'.length × List ℕ) :=
    (List.finRange sig'.length).flatMap fun i =>
      ((I'.tuples i).map fun t => List.ofFn t).map fun l => (i, l)
  let totalN (I' : FinRelInstance sig') : ℕ :=
    I'.vertices + (flatConstraints I').length * Bsize
  let eqEdges (I' : FinRelInstance sig') : List (ℕ × ℕ) :=
    ((flatConstraints I').zipIdx).flatMap fun p =>
      (List.finRange (sig'.get p.1.1)).map fun r =>
        (p.1.2.getD r.1 0, I'.vertices + p.2 * Bsize + (gadgetDist 𝒜' p.1.1 r).1)
  let comp (I' : FinRelInstance sig') : List ℕ :=
    contractTable (totalN I') (eqEdges I')
  let redTuples (I' : FinRelInstance sig') (j : Fin sig.length) : List (Fin (sig.get j) → ℕ) :=
    ((flatConstraints I').zipIdx).flatMap fun p =>
      (gadgetTuples 𝒜 𝒜' p.1.1 j).map fun t => fun r =>
        (comp I').getD (I'.vertices + p.2 * Bsize + (t r).1) 0
  let red (I' : FinRelInstance sig') : FinRelInstance sig :=
    ⟨totalN I', redTuples I'⟩
  -- 1. Polynomial-time computability of `red`.
  have hflat : ComputableInPolyTime flatConstraints
      (FinRelInstance.encoding sig')
      (encList (encPair (encFinEnum (Fin sig'.length)) (encList encUnary))) := by
    refine ComputableInPolyTime.flatMapConst (List.finRange sig'.length) fun i _ => ?_
    have ht := isPolyTime_finRelInstance_tuples sig' i
    have hpair : ComputableInPolyTime
        (fun p : FinRelInstance sig' × List ℕ => (i, p.2))
        (encPair (FinRelInstance.encoding sig') (encList encUnary))
        (encPair (encFinEnum (Fin sig'.length)) (encList encUnary)) :=
      (ComputableInPolyTime.const i).prod (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.mapWithInput ht hpair
  have hverts_in := isPolyTime_finRelInstance_vertices sig'
  have htotalN : ComputableInPolyTime totalN (FinRelInstance.encoding sig') encUnary := by
    dsimp only [totalN]
    fun_prop
  have heqEdges : ComputableInPolyTime eqEdges
      (FinRelInstance.encoding sig') (encList (encPair encUnary encUnary)) := by
    let encElem := encPair (encPair (encFinEnum (Fin sig'.length)) (encList encUnary)) encUnary
    have hzip : ComputableInPolyTime (fun I' => (flatConstraints I').zipIdx)
        (FinRelInstance.encoding sig') (encList encElem) :=
      (ComputableInPolyTime.zipIdx _).comp hflat
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    have hidx : ComputableInPolyTime
        (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) => q.2.1.1)
        (encPair (FinRelInstance.encoding sig') encElem) (encFinEnum (Fin sig'.length)) := by
      fun_prop
    refine hidx.finite_cases
      (branch := fun i q => (List.finRange (sig'.get i)).map fun r =>
        (q.2.1.2.getD r.1 0, q.1.vertices + q.2.2 * Bsize + (gadgetDist 𝒜' i r).1))
      fun i => ?_
    refine ComputableInPolyTime.mapConst (List.finRange (sig'.get i)) fun r _ => ?_
    have hq1 : ComputableInPolyTime
        (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) =>
          q.2.1.2.getD r.1 0)
        (encPair (FinRelInstance.encoding sig') encElem) encUnary := by
      have hl : ComputableInPolyTime
          (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) => q.2.1.2)
          (encPair (FinRelInstance.encoding sig') encElem) (encList encUnary) := by fun_prop
      exact ComputableInPolyTime.listGetDWithInput hl (ComputableInPolyTime.const r.1) 0
    have hq2 : ComputableInPolyTime
        (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) =>
          q.1.vertices + q.2.2 * Bsize + (gadgetDist 𝒜' i r).1)
        (encPair (FinRelInstance.encoding sig') encElem) encUnary := by
      have hv : ComputableInPolyTime
          (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) => q.1.vertices)
          (encPair (FinRelInstance.encoding sig') encElem) encUnary :=
        hverts_in.comp (ComputableInPolyTime.fst _ _)
      have hc : ComputableInPolyTime
          (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) => q.2.2)
          (encPair (FinRelInstance.encoding sig') encElem) encUnary := by fun_prop
      fun_prop
    exact hq1.prod hq2
  have hcomp : ComputableInPolyTime comp (FinRelInstance.encoding sig') (encList encUnary) :=
    isPolyTime_contractTable.comp (htotalN.prod heqEdges)
  have hred_poly : ComputableInPolyTime red
      (FinRelInstance.encoding sig') (FinRelInstance.encoding sig) := by
    refine isPolyTime_finRelInstance_mk red htotalN fun j => ?_
    let encElem := encPair (encPair (encFinEnum (Fin sig'.length)) (encList encUnary)) encUnary
    have hzip : ComputableInPolyTime (fun I' => (flatConstraints I').zipIdx)
        (FinRelInstance.encoding sig') (encList encElem) :=
      (ComputableInPolyTime.zipIdx _).comp hflat
    let br : Fin sig'.length →
        FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) → List (List ℕ) :=
      fun i q => (gadgetTuples 𝒜 𝒜' i j).map fun t =>
        List.ofFn fun r => (comp q.1).getD (q.1.vertices + q.2.2 * Bsize + (t r).1) 0
    have hrew : (fun I' => (redTuples I' j).map fun t => List.ofFn t) =
        (fun I' => ((flatConstraints I').zipIdx).flatMap fun p => br p.1.1 (I', p)) := by
      funext I'
      simp only [redTuples, br, List.map_flatMap, List.map_map]
      rfl
    rw [hrew]
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    have hidx : ComputableInPolyTime
        (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) => q.2.1.1)
        (encPair (FinRelInstance.encoding sig') encElem) (encFinEnum (Fin sig'.length)) := by
      fun_prop
    have hbr : ∀ i : Fin sig'.length, ComputableInPolyTime (br i)
        (encPair (FinRelInstance.encoding sig') encElem) (encList (encList encUnary)) := by
      intro i
      dsimp only [br]
      refine ComputableInPolyTime.mapConst (gadgetTuples 𝒜 𝒜' i j) fun t _ => ?_
      refine ComputableInPolyTime.ofFn fun r => ?_
      have hcomp_q : ComputableInPolyTime
          (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) => comp q.1)
          (encPair (FinRelInstance.encoding sig') encElem) (encList encUnary) :=
        hcomp.comp (ComputableInPolyTime.fst _ _)
      have hpos_q : ComputableInPolyTime
          (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) =>
            q.1.vertices + q.2.2 * Bsize + (t r).1)
          (encPair (FinRelInstance.encoding sig') encElem) encUnary := by
        have hv : ComputableInPolyTime
            (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) => q.1.vertices)
            (encPair (FinRelInstance.encoding sig') encElem) encUnary :=
          hverts_in.comp (ComputableInPolyTime.fst _ _)
        have hc : ComputableInPolyTime
            (fun q : FinRelInstance sig' × ((Fin sig'.length × List ℕ) × ℕ) => q.2.2)
            (encPair (FinRelInstance.encoding sig') encElem) encUnary := by fun_prop
        fun_prop
      exact ComputableInPolyTime.listGetDWithInput hcomp_q hpos_q 0
    exact ComputableInPolyTime.finite_cases hidx hbr
  -- Helper: `red I'` is always well-formed.
  have hwf_red (I' : FinRelInstance sig') : (red I').WellFormed := by
    intro j t ht r
    simp only [red, redTuples, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨p, hp, t₀, _, rfl⟩ := ht
    have hc : p.2 < (flatConstraints I').length := by
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.1 hp
      simp only [List.length_zipIdx] at hidx
      simp only [List.getElem_zipIdx, Nat.zero_add] at heq
      have : p.2 = idx := congrArg Prod.snd heq.symm
      omega
    have hpos_lt : I'.vertices + p.2 * Bsize + (t₀ r).1 < totalN I' := by
      have h1 : (t₀ r).1 < Bsize := lt_trans (t₀ r).2 (hblock_lt p.1.1)
      have h2 : p.2 * Bsize + Bsize ≤ (flatConstraints I').length * Bsize := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right Bsize hc
      dsimp only [totalN]
      omega
    exact contractTable_getD_lt _ _ hpos_lt
  -- 2. Completeness & Soundness.
  refine ⟨red, hred_poly, ?_, ?_⟩
  · -- Completeness: `I' ∈ yes → red I' ∈ yes`.
    rintro I' ⟨hwf', g, hg⟩
    refine ⟨hwf_red I', ?_⟩
    have hex_proj : ∀ p ∈ (flatConstraints I').zipIdx,
        ∃ s : Fin (kOf p.1.1),
          ∀ r : Fin (sig'.get p.1.1),
            gadgetPowEquiv 𝒜' p.1.1 (gadgetDist 𝒜' p.1.1 r) s = g (p.1.2.getD r.1 0) := by
      intro p hp
      have hp1 : p.1 ∈ flatConstraints I' := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.1 hp
        simp only [List.length_zipIdx] at hidx
        simp only [List.getElem_zipIdx] at heq
        have : p.1 = (flatConstraints I')[idx] := congrArg Prod.fst heq.symm
        rw [this]
        exact List.getElem_mem hidx
      simp only [flatConstraints, List.mem_flatMap, List.mem_map] at hp1
      obtain ⟨i₀, _, l, ⟨t, ht, rfl⟩, heq⟩ := hp1
      have hi : i₀ = p.1.1 := congrArg Prod.fst heq
      have hl : List.ofFn t = p.1.2 := congrArg Prod.snd heq
      subst hi
      have hgt : g ∘ t ∈ relFinset 𝒜' p.1.1 := (mem_relFinset_iff 𝒜' p.1.1 _).2 (hg p.1.1 t ht)
      refine ⟨(gadgetRowEquiv 𝒜' p.1.1).symm ⟨g ∘ t, hgt⟩, fun r => ?_⟩
      simp only [gadgetDist, Equiv.apply_symm_apply]
      rw [← hl, list_getD_of_lt _ (by simp), List.getElem_ofFn]
      rfl
    inhabit A
    let G : ℕ → A := fun v =>
      if v < I'.vertices then g v
      else
        let c := (v - I'.vertices) / Bsize
        let off := (v - I'.vertices) % Bsize
        if hc : c < (flatConstraints I').length then
          let p := ((flatConstraints I').zipIdx)[c]'(by simp [hc])
          if hoff : off < blockOf p.1.1 then
            let s := Classical.choose (hex_proj p (List.getElem_mem _))
            gadgetPowEquiv 𝒜' p.1.1 ⟨off, hoff⟩ s
          else default
        else default
    have hG_gadget (c : ℕ) (hc : c < (flatConstraints I').length)
        (off : ℕ) (hoff : off < blockOf (((flatConstraints I').zipIdx)[c]'(by simp [hc])).1.1) :
        let p := ((flatConstraints I').zipIdx)[c]'(by simp [hc])
        G (I'.vertices + c * Bsize + off) =
          gadgetPowEquiv 𝒜' p.1.1 ⟨off, hoff⟩
            (Classical.choose (hex_proj p (List.getElem_mem _))) := by
      have hoff_lt : off < Bsize := lt_trans hoff (hblock_lt _)
      have hnotlt : ¬ (I'.vertices + c * Bsize + off < I'.vertices) := by omega
      have hsub_eq : I'.vertices + c * Bsize + off - I'.vertices = c * Bsize + off := by omega
      have hdiv : (c * Bsize + off) / Bsize = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hoff_lt,
          Nat.zero_add]
      have hmod : (c * Bsize + off) % Bsize = off := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
      dsimp only [G]
      simp only [hnotlt, ↓reduceIte]
      have hq : (I'.vertices + c * Bsize + off - I'.vertices) / Bsize = c := by
        rw [hsub_eq, hdiv]
      have hr : (I'.vertices + c * Bsize + off - I'.vertices) % Bsize = off := by
        rw [hsub_eq, hmod]
      generalize hq' : (I'.vertices + c * Bsize + off - I'.vertices) / Bsize = c'
      generalize hr' : (I'.vertices + c * Bsize + off - I'.vertices) % Bsize = off'
      rw [hq] at hq'; rw [hr] at hr'; subst hq'; subst hr'
      simp only [hc, hoff, ↓reduceDIte]
    have hG_edge : ∀ e ∈ eqEdges I', e.1 < totalN I' → e.2 < totalN I' → G e.1 = G e.2 := by
      intro e he _ _
      simp only [eqEdges, List.mem_flatMap, List.mem_map] at he
      obtain ⟨p, hp, r, _, rfl⟩ := he
      obtain ⟨c, hc_zip, hpc⟩ := List.mem_iff_getElem.1 hp
      have hc : c < (flatConstraints I').length := by simpa using hc_zip
      have hpc2 : p.2 = c := by
        have := congrArg Prod.snd hpc; simpa [List.getElem_zipIdx] using this.symm
      have hpc1 : p.1 = (flatConstraints I')[c] := by
        have := congrArg Prod.fst hpc; simpa [List.getElem_zipIdx] using this.symm
      have hp1_mem : p.1 ∈ flatConstraints I' := hpc1 ▸ List.getElem_mem hc
      have hlt_v : p.1.2.getD r.1 0 < I'.vertices := by
        simp only [flatConstraints, List.mem_flatMap, List.mem_map] at hp1_mem
        obtain ⟨i₀, _, _, ⟨t, ht, rfl⟩, heq⟩ := hp1_mem
        have hi : i₀ = p.1.1 := congrArg Prod.fst heq
        have hl : List.ofFn t = p.1.2 := congrArg Prod.snd heq
        subst hi
        rw [← hl, list_getD_of_lt _ (by simp), List.getElem_ofFn]
        exact hwf' p.1.1 t ht r
      have hG1 : G (p.1.2.getD r.1 0) = g (p.1.2.getD r.1 0) := by
        simp only [G, hlt_v, ↓reduceIte]
      rw [hG1, hpc2]
      subst hpc
      have hoff : (gadgetDist 𝒜' ((flatConstraints I').zipIdx[c]).1.1 r).1 <
          blockOf ((flatConstraints I').zipIdx[c]).1.1 := (gadgetDist _ _ r).2
      rw [hG_gadget c hc (gadgetDist 𝒜' ((flatConstraints I').zipIdx[c]).1.1 r).1 hoff]
      exact (Classical.choose_spec (hex_proj _ (List.getElem_mem _)) r).symm
    refine ⟨G, fun j t ht => ?_⟩
    simp only [FinRelInstance.toRelStructNat_rels, Set.mem_ofPred_eq, red, redTuples,
      List.mem_flatMap, List.mem_map] at ht
    obtain ⟨p, hp, t₀, ht₀, rfl⟩ := ht
    obtain ⟨c, hc_zip, hpc⟩ := List.mem_iff_getElem.1 hp
    have hc : c < (flatConstraints I').length := by simpa using hc_zip
    have hpc2 : p.2 = c := by
      have := congrArg Prod.snd hpc; simpa [List.getElem_zipIdx] using this.symm
    have hcomp_eq (r : Fin (sig.get j)) :
        G ((comp I').getD (I'.vertices + p.2 * Bsize + (t₀ r).1) 0) =
          gadgetPowEquiv 𝒜' p.1.1 (t₀ r) (Classical.choose (hex_proj p hp)) := by
      have hpos_lt : I'.vertices + p.2 * Bsize + (t₀ r).1 < totalN I' := by
        have h1 : (t₀ r).1 < Bsize := lt_trans (t₀ r).2 (hblock_lt p.1.1)
        have h2 : p.2 * Bsize + Bsize ≤ (flatConstraints I').length * Bsize := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right Bsize (by omega)
        dsimp only [totalN]; omega
      rw [← (contractTable_reach (totalN I') (eqEdges I') hpos_lt).eq_of_edge_eq hG_edge, hpc2]
      subst hpc
      rw [hG_gadget c hc (t₀ r).1 (t₀ r).2]
    have hfn : G ∘ (fun r => (comp I').getD (I'.vertices + p.2 * Bsize + (t₀ r).1) 0) =
        fun r => gadgetPowEquiv 𝒜' p.1.1 (t₀ r) (Classical.choose (hex_proj p hp)) := by
      funext r; exact hcomp_eq r
    rw [hfn]
    exact (mem_gadgetTuples_iff 𝒜 𝒜' p.1.1 j t₀).1 ht₀ (Classical.choose (hex_proj p hp))
  · -- Soundness: hom `red I' → ℬ` gives hom `I' → ℬ'`.
    rintro I' ⟨hwf', hno'⟩
    refine ⟨hwf_red I', fun ⟨h, hh⟩ => hno' ?_⟩
    refine ⟨fun v => h ((comp I').getD v 0), fun i t ht => ?_⟩
    have hmem : (i, List.ofFn t) ∈ flatConstraints I' := by
      simp only [flatConstraints, List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, List.ofFn t, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨c, hc, hfc⟩ := List.mem_iff_getElem.1 hmem
    let p := ((flatConstraints I').zipIdx)[c]'(by simp [hc])
    have hp_mem : p ∈ (flatConstraints I').zipIdx := List.getElem_mem _
    have hp1 : p.1 = (i, List.ofFn t) := by simpa [p] using hfc
    have hp2 : p.2 = c := by simp [p]
    let f : (Fin (kOf i) → A) → B := fun a =>
      h ((comp I').getD (I'.vertices + c * Bsize + ((gadgetPowEquiv 𝒜' i).symm a).1) 0)
    have hf_pol : IsPolymorphism 𝒜 ℬ f := by
      intro j u hu
      let t₀ : Fin (sig.get j) → Fin (blockOf i) := fun r => (gadgetPowEquiv 𝒜' i).symm (u r)
      have ht₀_mem : t₀ ∈ gadgetTuples 𝒜 𝒜' i j := by
        rw [mem_gadgetTuples_iff]
        convert hu using 1
        funext r
        exact (gadgetPowEquiv 𝒜' i).apply_symm_apply (u r)
      have hred_mem : (fun r => (comp I').getD (I'.vertices + c * Bsize + (t₀ r).1) 0) ∈
          (red I').toRelStructNat.rels j := by
        simp only [FinRelInstance.toRelStructNat_rels, Set.mem_ofPred_eq, red, redTuples,
          List.mem_flatMap, List.mem_map]
        refine ⟨p, hp_mem, ?_⟩
        rw [hp2]
        have hi_eq : p.1.1 = i := congrArg Prod.fst hp1
        refine ⟨cast (by rw [hi_eq]) t₀, ?_, ?_⟩
        · exact hi_eq.symm ▸ ht₀_mem
        · funext r
          cases hi_eq
          rfl
      exact hh j _ hred_mem
    have hk_pos : 0 < kOf i := Finset.card_pos.2 (let ⟨t', ht'⟩ := hR' i
      ⟨t', (mem_relFinset_iff 𝒜' i t').2 ht'⟩)
    have hf_pol' : IsPolymorphism 𝒜' ℬ' f := hsub hk_pos f hf_pol
    have hrows : (fun r s => (gadgetRowEquiv 𝒜' i s).1 r) ∈ (𝒜'.pow (kOf i)).rels i := fun s =>
      (mem_relFinset_iff 𝒜' i _).1 (gadgetRowEquiv 𝒜' i s).2
    have hB' : (f ∘ fun r s => (gadgetRowEquiv 𝒜' i s).1 r) ∈ ℬ'.rels i := hf_pol' i _ hrows
    convert hB' using 1
    funext r
    simp only [Function.comp_apply, f]
    have hedge : (t r, I'.vertices + c * Bsize + (gadgetDist 𝒜' i r).1) ∈ eqEdges I' := by
      simp only [eqEdges, List.mem_flatMap, List.mem_map]
      refine ⟨p, hp_mem, ?_⟩
      have hi_eq : p.1.1 = i := congrArg Prod.fst hp1
      have hl_eq : p.1.2 = List.ofFn t := congrArg Prod.snd hp1
      refine ⟨cast (by rw [hi_eq]) r, List.mem_finRange _, ?_⟩
      rw [hp2]
      cases hi_eq
      rw [cast_eq, hl_eq, list_getD_of_lt _ (by simp), List.getElem_ofFn]
    have htr_lt : t r < totalN I' :=
      lt_of_lt_of_le (hwf' i t ht r) (Nat.le_add_right _ _)
    have hpos_lt : I'.vertices + c * Bsize + (gadgetDist 𝒜' i r).1 < totalN I' := by
      have h1 : (gadgetDist 𝒜' i r).1 < Bsize := lt_trans (gadgetDist 𝒜' i r).2 (hblock_lt i)
      have h2 : c * Bsize + Bsize ≤ (flatConstraints I').length * Bsize := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right Bsize hc
      dsimp only [totalN]; omega
    rw [contractTable_eq_of_edge (totalN I') (eqEdges I') hedge htr_lt hpos_lt]
    rfl

end Papers.arxiv_2604_22742

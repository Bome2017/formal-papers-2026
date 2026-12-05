module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.GeneralReduction
public import Papers.arxiv_2603_24492.ProblemReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Encoded Apex-Graph Reductions and Elimination-Forest Depth Bounds

This module implements polynomial-time encoded universal-apex (`apexUGraph`, `apexElimInput`) and
`s`-`t`-apex (`stApexUGraph`, `stApexElimInput`) reductions on `ElimForestInput`, proves explicit
graph isomorphisms to `apexGraph` and `stApexGraph` (`ProblemReductions.lean`), and verifies that
adding the apex root increases elimination-forest depth by at most `1`.

## Main definitions

* `Papers.arxiv_2603_24492.apexUGraph`, `stApexUGraph`: encoded universal-apex and `s`-`t`-apex
  graphs on `G.n + 1` vertices.
* `Papers.arxiv_2603_24492.apexParentList`, `apexElimInput`, `stApexElimInput`: encoded
  elimination forests placing the apex vertex above all existing roots.

## Main results

* `Papers.arxiv_2603_24492.apexUGraph_iso`, `stApexUGraph_iso`: graph isomorphisms to
  `apexGraph G.graph` and `stApexGraph G.graph s t`.
* `Papers.arxiv_2603_24492.apexElimInput_spec`, `stApexElimInput_spec`,
  `tauEst_apexElimInput_le`, `tauEst_stApexElimInput_le`: validity and `τ' ≤ τ + 1` depth bounds.
* `Papers.arxiv_2603_24492.apexElimInput_polyTime`, `stApexElimInput_polyTime`,
  `pccInput_mk_polyTime`: polynomial-time Turing-machine certificates.
-/

public section

namespace Papers.arxiv_2603_24492

open Cslib Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- File-local decidable adjacency instance for `UGraphInstance.graph`. -/
local instance instDecidableRelUGraphApex (G : UGraphInstance) : DecidableRel G.graph.Adj :=
  ugraphDecidableAdj G

/-! ### Encoded apex graphs and elimination forests -/

/-- Encoded universal-apex graph on `G.n + 1` vertices: vertex `G.n` is adjacent to every
`i < G.n`, while `0..G.n-1` inherit `G.adjN`. -/
@[expose]
def apexUGraph (G : UGraphInstance) : UGraphInstance where
  n := G.n + 1
  adj i j :=
    if i.1 < G.n && j.1 < G.n then G.adjN i.1 j.1
    else if i.1 < G.n && j.1 == G.n then true
    else if j.1 < G.n && i.1 == G.n then true
    else false
  symm i j := by
    by_cases hi : i.1 < G.n <;> by_cases hj : j.1 < G.n
    · simp only [hi, hj, decide_true, Bool.and_self, ↓reduceIte]
      have h1 := adjN_eq_true_iff_adj G hi hj
      have h2 := adjN_eq_true_iff_adj G hj hi
      by_cases hadj : G.graph.Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · rw [h1.mpr hadj, h2.mpr hadj.symm]
      · have h1f : G.adjN i.1 j.1 = false := Bool.eq_false_iff.mpr fun h => hadj (h1.mp h)
        have h2f : G.adjN j.1 i.1 = false :=
          Bool.eq_false_iff.mpr fun h => hadj (h2.mp h).symm
        rw [h1f, h2f]
    · have hj_eq : j.1 = G.n := by have := j.isLt; omega
      simp [hi, hj_eq]
    · have hi_eq : i.1 = G.n := by have := i.isLt; omega
      simp [hj, hi_eq]
    · have hi_eq : i.1 = G.n := by have := i.isLt; omega
      have hj_eq : j.1 = G.n := by have := j.isLt; omega
      simp [hi_eq, hj_eq]
  loopless i := by
    by_cases hi : i.1 < G.n
    · simp only [hi, decide_true, Bool.and_self, ↓reduceIte]
      exact Bool.eq_false_iff.mpr fun h =>
        G.graph.loopless.irrefl ⟨i.1, hi⟩ ((adjN_eq_true_iff_adj G hi hi).mp h)
    · have hi_eq : i.1 = G.n := by have := i.isLt; omega
      simp [hi_eq]

/-- Encoded `s`-`t`-apex graph on `G.n + 1` vertices: vertex `G.n` is adjacent to `i < G.n` iff
`i = s ∨ i = t`, while `0..G.n-1` inherit `G.adjN`. -/
@[expose]
def stApexUGraph (G : UGraphInstance) (s t : ℕ) : UGraphInstance where
  n := G.n + 1
  adj i j :=
    if i.1 < G.n && j.1 < G.n then G.adjN i.1 j.1
    else if i.1 < G.n && j.1 == G.n then (i.1 == s) || (i.1 == t)
    else if j.1 < G.n && i.1 == G.n then (j.1 == s) || (j.1 == t)
    else false
  symm i j := by
    by_cases hi : i.1 < G.n <;> by_cases hj : j.1 < G.n
    · simp only [hi, hj, decide_true, Bool.and_self, ↓reduceIte]
      have h1 := adjN_eq_true_iff_adj G hi hj
      have h2 := adjN_eq_true_iff_adj G hj hi
      by_cases hadj : G.graph.Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · rw [h1.mpr hadj, h2.mpr hadj.symm]
      · have h1f : G.adjN i.1 j.1 = false := Bool.eq_false_iff.mpr fun h => hadj (h1.mp h)
        have h2f : G.adjN j.1 i.1 = false :=
          Bool.eq_false_iff.mpr fun h => hadj (h2.mp h).symm
        rw [h1f, h2f]
    · have hj_eq : j.1 = G.n := by have := j.isLt; omega
      simp [hi, hj_eq]
    · have hi_eq : i.1 = G.n := by have := i.isLt; omega
      simp [hj, hi_eq]
    · have hi_eq : i.1 = G.n := by have := i.isLt; omega
      have hj_eq : j.1 = G.n := by have := j.isLt; omega
      simp [hi_eq, hj_eq]
  loopless i := by
    by_cases hi : i.1 < G.n
    · simp only [hi, decide_true, Bool.and_self, ↓reduceIte]
      exact Bool.eq_false_iff.mpr fun h =>
        G.graph.loopless.irrefl ⟨i.1, hi⟩ ((adjN_eq_true_iff_adj G hi hi).mp h)
    · have hi_eq : i.1 = G.n := by have := i.isLt; omega
      simp [hi_eq]

/-- Shared parent-array transformation placing new root `ef.graph.n` above all roots of `ef`. -/
@[expose]
def apexParentList (ef : ElimForestInput) : List ℕ :=
  let n := ef.graph.n
  (List.range n).map (fun i =>
    let p := ef.parent.getD i i
    if p == i then n else p) ++ [n]

/-- Encoded elimination forest for `apexUGraph ef.graph` (depth `≤ tauEst ef + 1`; maps malformed
inputs to `emptyElimForest`). -/
@[expose]
def apexElimInput (ef : ElimForestInput) : ElimForestInput :=
  if isValidElimForestBool ef then ⟨apexUGraph ef.graph, apexParentList ef⟩
  else emptyElimForest

/-- Encoded elimination forest for `stApexUGraph ef.graph s t` (depth `≤ tauEst ef + 1`; maps
malformed inputs to `emptyElimForest`). -/
@[expose]
def stApexElimInput (ef : ElimForestInput) (s t : ℕ) : ElimForestInput :=
  if isValidElimForestBool ef then ⟨stApexUGraph ef.graph s t, apexParentList ef⟩
  else emptyElimForest

/-! ### Graph isomorphisms and validity / depth specifications -/

private def finSuccEquivOption (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun i := if hi : i.1 < n then some ⟨i.1, hi⟩ else none
  invFun
    | some v => ⟨v.1, Nat.lt_succ_of_lt v.isLt⟩
    | none => ⟨n, Nat.lt_succ_self n⟩
  left_inv i := by
    by_cases hi : i.1 < n
    · simp [hi]
    · have heq : i.1 = n := by have := i.isLt; omega
      simp [Fin.ext_iff, heq]
  right_inv x := by
    cases x with
    | none => simp
    | some v => simp [v.isLt]

/-- Explicit graph isomorphism `(apexUGraph G).graph ≃g apexGraph G.graph`. -/
def apexUGraph_iso (G : UGraphInstance) : (apexUGraph G).graph ≃g apexGraph G.graph where
  toEquiv := finSuccEquivOption G.n
  map_rel_iff' {i j} := by
    change (apexGraph G.graph).Adj (finSuccEquivOption G.n i) (finSuccEquivOption G.n j) ↔
      (apexUGraph G).adj i j = true
    have hi_lt : i.1 < G.n + 1 := i.isLt
    have hj_lt : j.1 < G.n + 1 := j.isLt
    by_cases hi : i.1 < G.n <;> by_cases hj : j.1 < G.n
    · simp only [finSuccEquivOption, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
        apexGraph_adj_some_some, apexUGraph, decide_true, Bool.and_self, ↓reduceIte]
      exact (adjN_eq_true_iff_adj G hi hj).symm
    · have hj_eq : j.1 = G.n := by omega
      simp [finSuccEquivOption, hi, hj_eq, apexGraph_adj_some_none, apexUGraph]
    · have hi_eq : i.1 = G.n := by omega
      simp [finSuccEquivOption, hj, hi_eq, apexGraph_adj_none_some, apexUGraph]
    · have hi_eq : i.1 = G.n := by omega
      have hj_eq : j.1 = G.n := by omega
      simp [finSuccEquivOption, hi_eq, hj_eq, apexUGraph]

/-- Explicit graph isomorphism `(stApexUGraph G s t).graph ≃g stApexGraph G.graph s t`. -/
def stApexUGraph_iso (G : UGraphInstance) {s t : ℕ} (hs : s < G.n) (ht : t < G.n) :
    (stApexUGraph G s t).graph ≃g stApexGraph G.graph ⟨s, hs⟩ ⟨t, ht⟩ where
  toEquiv := finSuccEquivOption G.n
  map_rel_iff' {i j} := by
    change (stApexGraph G.graph ⟨s, hs⟩ ⟨t, ht⟩).Adj
        (finSuccEquivOption G.n i) (finSuccEquivOption G.n j) ↔
      (stApexUGraph G s t).adj i j = true
    have hi_lt : i.1 < G.n + 1 := i.isLt
    have hj_lt : j.1 < G.n + 1 := j.isLt
    by_cases hi : i.1 < G.n <;> by_cases hj : j.1 < G.n
    · simp only [finSuccEquivOption, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
        stApexGraph_adj_some_some, stApexUGraph, decide_true, Bool.and_self, ↓reduceIte]
      exact (adjN_eq_true_iff_adj G hi hj).symm
    · have hj_eq : j.1 = G.n := by omega
      simp [finSuccEquivOption, hi, hj_eq, stApexGraph_adj_some_none, stApexUGraph, Fin.ext_iff]
    · have hi_eq : i.1 = G.n := by omega
      simp [finSuccEquivOption, hj, hi_eq, stApexGraph_adj_none_some, stApexUGraph, Fin.ext_iff]
    · have hi_eq : i.1 = G.n := by omega
      have hj_eq : j.1 = G.n := by omega
      simp [finSuccEquivOption, hi_eq, hj_eq, stApexUGraph]

private theorem apexParentList_valid_and_depth {ef : ElimForestInput} (hef : ef.IsValid)
    {H : UGraphInstance} (hHn : H.n = ef.graph.n + 1)
    (hH_sub : ∀ (i j : Fin H.n) (hi : i.1 < ef.graph.n) (hj : j.1 < ef.graph.n),
      H.graph.Adj i j → ef.graph.graph.Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩) :
    let ef' : ElimForestInput := ⟨H, apexParentList ef⟩
    ef'.IsValid ∧ tauEst ef' ≤ tauEst ef + 1 := by
  intro ef'
  set T := ef.elimForest hef
  have hlen : ef'.parent.length = H.n := by
    simp only [ef', apexParentList, List.length_append, List.length_map, List.length_range,
      List.length_singleton, hHn]
  let rootV : Fin H.n := ⟨ef.graph.n, by omega⟩
  let liftV : Fin ef.graph.n → Fin H.n := fun v => ⟨v.1, by have := v.isLt; omega⟩
  let parFn : Fin H.n → Fin H.n := fun i =>
    if hi : i.1 < ef.graph.n then
      let v : Fin ef.graph.n := ⟨i.1, hi⟩
      if T.parent v = v then rootV else liftV (T.parent v)
    else rootV
  have hparFn_root : parFn rootV = rootV := by
    simp [parFn, rootV]
  have hreach_lt : ∀ (d : ℕ) (v : Fin ef.graph.n), T.distToRoot v = d →
      parFn^[d + 1] (liftV v) = rootV := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hrt : T.parent v = v := T.distToRoot_eq_zero_iff.mp hv
      simp [parFn, liftV, v.isLt, hrt]
    | succ d ih =>
      intro v hv
      have hnotroot : ¬T.IsRoot v := by
        intro hrt
        have h0 := T.distToRoot_eq_zero_iff.mpr hrt
        omega
      have hdist_par : T.distToRoot (T.parent v) = d := by
        have hstep := T.distToRoot_eq_add_one hnotroot
        omega
      rw [Function.iterate_succ_apply]
      have hne : T.parent v ≠ v := hnotroot
      have hstep : parFn (liftV v) = liftV (T.parent v) := by
        simp [parFn, liftV, v.isLt, hne]
      rw [hstep]
      exact ih (T.parent v) hdist_par
  have hanc_root : ∀ i : Fin H.n, ∃ k : ℕ, parFn^[k] i = rootV := by
    intro i
    by_cases hi : i.1 < ef.graph.n
    · refine ⟨T.distToRoot ⟨i.1, hi⟩ + 1, ?_⟩
      exact hreach_lt (T.distToRoot ⟨i.1, hi⟩) ⟨i.1, hi⟩ rfl
    · have hi_eq : i = rootV := Fin.ext (by change i.1 = ef.graph.n; have := i.isLt; omega)
      exact ⟨0, hi_eq⟩
  have hanc_lift : ∀ {u v : Fin ef.graph.n}, T.IsAncestor u v →
      ∃ k : ℕ, parFn^[k] (liftV v) = liftV u := by
    intro u v huv
    have hstep : ∀ (d : ℕ) (x : Fin ef.graph.n), T.distToRoot x - T.distToRoot u = d →
        T.IsAncestor u x → ∃ k : ℕ, parFn^[k] (liftV x) = liftV u := by
      intro d
      induction d with
      | zero =>
        intro x hd hux
        have heq : x = u := by
          have h1 := hux.iterate_dist_sub_eq
          rw [hd] at h1
          exact h1
        exact ⟨0, by subst heq; rfl⟩
      | succ d ih =>
        intro x hd hux
        have hne : u ≠ x := by rintro rfl; omega
        have hlt := hux.distToRoot_lt_of_ne hne
        have hnotroot : ¬T.IsRoot x := by
          intro hrt
          have h0 := T.distToRoot_eq_zero_iff.mpr hrt
          omega
        have hdp : T.distToRoot (T.parent x) = T.distToRoot x - 1 := by
          have := T.distToRoot_eq_add_one hnotroot
          omega
        have hux' : T.IsAncestor u (T.parent x) := by
          have hit := hux.iterate_dist_sub_eq
          have hsub : T.distToRoot x - T.distToRoot u = (T.distToRoot x - T.distToRoot u - 1) + 1 :=
            by omega
          rw [hsub, Function.iterate_succ_apply] at hit
          exact ⟨_, hit⟩
        obtain ⟨k, hk⟩ := ih (T.parent x) (by omega) hux'
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hne_par : T.parent x ≠ x := hnotroot
        have hpar_x : parFn (liftV x) = liftV (T.parent x) := by
          simp [parFn, liftV, x.isLt, hne_par]
        rw [hpar_x, hk]
    exact hstep (T.distToRoot v - T.distToRoot u) v rfl huv
  let T' : EliminationForest H.graph :=
    { parent := parFn
      reachesRoot := fun i => by
        obtain ⟨k, hk⟩ := hanc_root i
        exact ⟨k, by rw [hk, hparFn_root]⟩
      adj_comparable := fun {i j} hij => by
        by_cases hi : i.1 < ef.graph.n <;> by_cases hj : j.1 < ef.graph.n
        · rcases T.adj_comparable (hH_sub i j hi hj hij) with h1 | h2
          · exact Or.inl (hanc_lift h1)
          · exact Or.inr (hanc_lift h2)
        · have hj_eq : j = rootV := Fin.ext (by change j.1 = ef.graph.n; have := j.isLt; omega)
          rw [hj_eq]
          exact Or.inr (hanc_root i)
        · have hi_eq : i = rootV := Fin.ext (by change i.1 = ef.graph.n; have := i.isLt; omega)
          rw [hi_eq]
          exact Or.inl (hanc_root j)
        · exfalso
          have heq : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          exact H.graph.loopless.irrefl i (heq ▸ hij) }
  have hparFn_eq : ∀ i : Fin H.n, (parFn i).1 = ef'.parent.getD i.1 0 := by
    intro i
    by_cases hi : i.1 < ef.graph.n
    · have hi_len : i.1 < ef.parent.length := hef.1.symm ▸ hi
      have hget : ef'.parent.getD i.1 0 =
          let p := ef.parent.getD i.1 i.1
          if p == i.1 then ef.graph.n else p := by
        change (apexParentList ef).getD i.1 0 = _
        unfold apexParentList
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hi]),
          List.getElem?_eq_getElem (by simp [hi]), Option.getD_some]
        simp
      have hp0 : ef.parent.getD i.1 i.1 = ef.parent.getD i.1 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi_len, Option.getD_some, Option.getD_some]
      have hTpar : (T.parent ⟨i.1, hi⟩).1 = ef.parent.getD i.1 0 :=
        ef.elimForest_parent hef ⟨i.1, hi⟩
      rw [hget, hp0, ← hTpar]
      simp only [parFn, hi, ↓reduceDIte, liftV, rootV]
      by_cases hrt : T.parent ⟨i.1, hi⟩ = ⟨i.1, hi⟩
      · simp [hrt]
      · have hval : (T.parent ⟨i.1, hi⟩).1 ≠ i.1 := fun h => hrt (Fin.ext h)
        simp [hrt, hval]
    · have hi_eq : i.1 = ef.graph.n := by have := i.isLt; omega
      have hget : ef'.parent.getD i.1 0 = ef.graph.n := by
        change (apexParentList ef).getD i.1 0 = ef.graph.n
        unfold apexParentList
        rw [hi_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp), List.length_map, List.length_range,
          Nat.sub_self]
        rfl
      rw [hget]
      simp [parFn, hi, rootV]
  have hef' : ef'.IsValid := ⟨hlen, ⟨T', hparFn_eq⟩⟩
  have hdepth' : T'.depth ≤ T.depth + 1 := by
    rw [RootedForest.depth_le_iff]
    intro i
    rw [RootedForest.depthOf_eq]
    by_cases hi : i.1 < ef.graph.n
    · set v : Fin ef.graph.n := ⟨i.1, hi⟩
      have hle : T'.distToRoot i ≤ T.distToRoot v + 1 := by
        refine T'.distToRoot_le_of_iterate_eq ?_
        have hi' : i = liftV v := rfl
        change parFn (parFn^[T.distToRoot v + 1] i) = parFn^[T.distToRoot v + 1] i
        rw [hi', hreach_lt (T.distToRoot v) v rfl, hparFn_root]
      have hd := T.depthOf_le_depth v
      rw [RootedForest.depthOf_eq] at hd
      omega
    · have hi_eq : i = rootV := Fin.ext (by change i.1 = ef.graph.n; have := i.isLt; omega)
      have h0 : T'.distToRoot i = 0 :=
        T'.distToRoot_eq_zero_iff.mpr (by rw [hi_eq]; exact hparFn_root)
      omega
  refine ⟨hef', ?_⟩
  rw [tauEst_eq_depth hef', tauEst_eq_depth hef]
  have huniq : T' = ef'.elimForest hef' := ef'.elimForest_unique hef' T' hparFn_eq
  rw [← huniq]
  exact hdepth'

theorem apexElimInput_spec {ef : ElimForestInput} (hef : ef.IsValid) :
    (apexElimInput ef).IsValid ∧ tauEst (apexElimInput ef) ≤ tauEst ef + 1 ∧
      (apexElimInput ef).graph = apexUGraph ef.graph := by
  have hv : isValidElimForestBool ef = true := (isValidElimForestBool_iff ef).mpr hef
  have heq : apexElimInput ef = ⟨apexUGraph ef.graph, apexParentList ef⟩ := by
    unfold apexElimInput; simp [hv]
  rw [heq]
  have h := apexParentList_valid_and_depth hef (H := apexUGraph ef.graph) rfl
    (fun i j hi hj hadj => by
      change (apexUGraph ef.graph).adj i j = true at hadj
      unfold apexUGraph at hadj
      simp only [hi, hj, decide_true, Bool.and_self, ↓reduceIte] at hadj
      exact (adjN_eq_true_iff_adj ef.graph hi hj).mp hadj)
  exact ⟨h.1, h.2, rfl⟩

theorem tauEst_apexElimInput_le (ef : ElimForestInput) :
    tauEst (apexElimInput ef) ≤ tauEst ef + 1 := by
  by_cases hv : isValidElimForestBool ef = true
  · exact (apexElimInput_spec ((isValidElimForestBool_iff ef).mp hv)).2.1
  · have heq : apexElimInput ef = emptyElimForest := by
      unfold apexElimInput; simp [Bool.eq_false_iff.mpr hv]
    rw [heq, tauEst_emptyElimForest]
    omega

theorem stApexElimInput_spec {ef : ElimForestInput} (hef : ef.IsValid) (s t : ℕ) :
    (stApexElimInput ef s t).IsValid ∧ tauEst (stApexElimInput ef s t) ≤ tauEst ef + 1 ∧
      (stApexElimInput ef s t).graph = stApexUGraph ef.graph s t := by
  have hv : isValidElimForestBool ef = true := (isValidElimForestBool_iff ef).mpr hef
  have heq : stApexElimInput ef s t = ⟨stApexUGraph ef.graph s t, apexParentList ef⟩ := by
    unfold stApexElimInput; simp [hv]
  rw [heq]
  have h := apexParentList_valid_and_depth hef (H := stApexUGraph ef.graph s t) rfl
    (fun i j hi hj hadj => by
      change (stApexUGraph ef.graph s t).adj i j = true at hadj
      unfold stApexUGraph at hadj
      simp only [hi, hj, decide_true, Bool.and_self, ↓reduceIte] at hadj
      exact (adjN_eq_true_iff_adj ef.graph hi hj).mp hadj)
  exact ⟨h.1, h.2, rfl⟩

theorem tauEst_stApexElimInput_le (ef : ElimForestInput) (s t : ℕ) :
    tauEst (stApexElimInput ef s t) ≤ tauEst ef + 1 := by
  by_cases hv : isValidElimForestBool ef = true
  · exact (stApexElimInput_spec ((isValidElimForestBool_iff ef).mp hv) s t).2.1
  · have heq : stApexElimInput ef s t = emptyElimForest := by
      unfold stApexElimInput; simp [Bool.eq_false_iff.mpr hv]
    rw [heq, tauEst_emptyElimForest]
    omega

/-! ### Polynomial-time certificates for apex constructions -/

theorem apexUGraph_polyTime :
    ComputableInPolyTime apexUGraph encUGraph encUGraph := by
  refine ugraphBuild_polyTime (g := fun G i j =>
    if i < G.n && j < G.n then G.adjN i j
    else if i < G.n && j == G.n then true
    else if j < G.n && i == G.n then true
    else false) ?_ ?_ (fun _ _ _ => rfl)
  · exact (unary_add.comp (ugraphN_polyTime.prod (const (encOut := encUnary) 1))).of_enc_eq
      fun _ => by simp only [Function.comp_apply, apexUGraph]
  · let enc := encPair (encPair encUGraph encUnary) encUnary
    have hG : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.1.1) enc encUGraph :=
      (fst _ _).fst'
    have hi : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.1.2) enc encUnary :=
      (fst _ _).snd'
    have hj : ComputableInPolyTime (fun q : (UGraphInstance × ℕ) × ℕ => q.2) enc encUnary :=
      snd _ _
    have hn := ugraphN_polyTime.comp hG
    have hc1 := bool_and' (unary_lt' hi hn) (unary_lt' hj hn)
    have hc2 := bool_and' (unary_lt' hi hn) (unary_beq hj hn)
    have hc3 := bool_and' (unary_lt' hj hn) (unary_beq hi hn)
    have hadj := ugraphAdjN_polyTime.comp (hG.prod (hi.prod hj))
    exact (hc1.ite' hadj (hc2.ite' (const (encOut := encBool) true)
      (hc3.ite' (const (encOut := encBool) true) (const (encOut := encBool) false)))).of_enc_eq
        fun _ => by simp only [Function.comp_apply]

theorem stApexUGraph_polyTime :
    ComputableInPolyTime (fun p : UGraphInstance × (ℕ × ℕ) => stApexUGraph p.1 p.2.1 p.2.2)
      (encPair encUGraph (encPair encNat encNat)) encUGraph := by
  let encP := encPair encUGraph (encPair encNat encNat)
  refine ugraphBuild_polyTime (g := fun p i j =>
    if i < p.1.n && j < p.1.n then p.1.adjN i j
    else if i < p.1.n && j == p.1.n then (i == p.2.1) || (i == p.2.2)
    else if j < p.1.n && i == p.1.n then (j == p.2.1) || (j == p.2.2)
    else false) ?_ ?_ (fun _ _ _ => rfl)
  · exact (unary_add.comp ((ugraphN_polyTime.comp (fst _ _)).prod
      (const (encOut := encUnary) 1))).of_enc_eq fun _ => by
        simp only [Function.comp_apply, stApexUGraph]
  · let enc := encPair (encPair encP encUnary) encUnary
    have hp : ComputableInPolyTime (fun q : ((UGraphInstance × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1)
        enc encP := (fst _ _).fst'
    have hi : ComputableInPolyTime (fun q : ((UGraphInstance × (ℕ × ℕ)) × ℕ) × ℕ => q.1.2)
        enc encUnary := (fst _ _).snd'
    have hj : ComputableInPolyTime (fun q : ((UGraphInstance × (ℕ × ℕ)) × ℕ) × ℕ => q.2)
        enc encUnary := snd _ _
    have hG := hp.fst'
    have hs := hp.snd'.fst'
    have ht := hp.snd'.snd'
    have hn := ugraphN_polyTime.comp hG
    have hc1 := bool_and' (unary_lt' hi hn) (unary_lt' hj hn)
    have hc2 := bool_and' (unary_lt' hi hn) (unary_beq hj hn)
    have hc3 := bool_and' (unary_lt' hj hn) (unary_beq hi hn)
    have hadj := ugraphAdjN_polyTime.comp (hG.prod (hi.prod hj))
    have hi_bin := unary_to_binary.comp hi
    have hj_bin := unary_to_binary.comp hj
    have hb2 := bool_or' (hi_bin.beq hs) (hi_bin.beq ht)
    have hb3 := bool_or' (hj_bin.beq hs) (hj_bin.beq ht)
    exact (hc1.ite' hadj (hc2.ite' hb2 (hc3.ite' hb3 (const (encOut := encBool) false)))).of_enc_eq
      fun _ => by simp only [Function.comp_apply]

theorem apexParentList_polyTime :
    ComputableInPolyTime apexParentList encElimForestInput (encList encNat) := by
  have hG := elimForestInput_graph_polyTime
  have hpar := elimForestInput_parent_polyTime
  have hn := ugraphN_polyTime.comp hG
  have hmap : ComputableInPolyTime
      (fun ef : ElimForestInput =>
        (List.range ef.graph.n).map fun i =>
          let p := ef.parent.getD i i
          if p == i then ef.graph.n else p)
      encElimForestInput (encList encNat) := by
    refine mapWithInput (range.comp hn) ?_
    have hef := fst encElimForestInput encUnary
    have hi := snd encElimForestInput encUnary
    have hi_bin := unary_to_binary.comp hi
    have hp := optionGetDWithInput (getElem? (hpar.comp hef) hi) hi_bin
    have hn_bin := unary_to_binary.comp (hn.comp hef)
    exact ((hp.beq hi_bin).ite' hn_bin hp).of_enc_eq fun q => by
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
  have htail : ComputableInPolyTime (fun ef : ElimForestInput => [ef.graph.n])
      encElimForestInput (encList encNat) :=
    (cons encNat).comp ((unary_to_binary.comp hn).prod (const (encOut := encList encNat) []))
  exact ((listAppend encNat).comp (hmap.prod htail)).of_enc_eq fun _ => by
    simp only [Function.comp_apply, apexParentList]

theorem apexElimInput_polyTime :
    ComputableInPolyTime apexElimInput encElimForestInput encElimForestInput := by
  have hG' := apexUGraph_polyTime.comp elimForestInput_graph_polyTime
  have hyes := elimForestInput_mk_polyTime hG' apexParentList_polyTime
  exact (isValidElimForestBool_polyTime.ite' hyes
    (const (encOut := encElimForestInput) emptyElimForest)).of_enc_eq fun _ => by
      simp only [Function.comp_apply, apexElimInput]

theorem stApexElimInput_polyTime :
    ComputableInPolyTime (fun x : ElimForestInput × (ℕ × ℕ) => stApexElimInput x.1 x.2.1 x.2.2)
      (encPair encElimForestInput (encPair encNat encNat)) encElimForestInput := by
  let enc := encPair encElimForestInput (encPair encNat encNat)
  have hef : ComputableInPolyTime (fun x : ElimForestInput × (ℕ × ℕ) => x.1)
      enc encElimForestInput := fst _ _
  have hst : ComputableInPolyTime (fun x : ElimForestInput × (ℕ × ℕ) => x.2)
      enc (encPair encNat encNat) := snd _ _
  have hG' := stApexUGraph_polyTime.comp ((elimForestInput_graph_polyTime.comp hef).prod hst)
  have hpar' := apexParentList_polyTime.comp hef
  have hyes := elimForestInput_mk_polyTime hG' hpar'
  exact ((isValidElimForestBool_polyTime.comp hef).ite' hyes
    (const (encOut := encElimForestInput) emptyElimForest)).of_enc_eq fun _ => by
      simp only [Function.comp_apply, stApexElimInput]

/-- Polynomial-time constructor for `PartialCycleCoverInput`. -/
theorem pccInput_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {ef : γ → ElimForestInput} {k ℓ : γ → ℕ}
    (hef : ComputableInPolyTime ef encIn encElimForestInput)
    (hk : ComputableInPolyTime k encIn encNat)
    (hl : ComputableInPolyTime ℓ encIn encNat) :
    ComputableInPolyTime (fun a => PartialCycleCoverInput.mk (ef a) (k a) (ℓ a))
      encIn encPartialCycleCoverInput :=
  (hef.prod (hk.prod hl)).of_enc_eq fun _ => encPartialCycleCoverInput_apply _

end Papers.arxiv_2603_24492

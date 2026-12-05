/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang,
   "Degeneracy bounds, stability, and a sharp gap for $B$-colorings", arXiv:2609.02845,
   https://arxiv.org/abs/2609.02845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02845.QuotientDeficit

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Tight Singleton Propagation and the Clean Endpoint Theorem

This module proves the tight singleton edge propagation claim and the clean endpoint theorem
for finite connected nonbipartite $\Delta$-regular simple graphs with $\Delta \ge 3$, following
Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds, stability, and a sharp gap for
$B$-colorings* (`arXiv:2609.02845`).

## Main declarations

- **Tight singleton propagation**: `cl_propagation`.
- **Clean endpoint theorem**: `thm_clean_endpoint`.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`
(within `\label{sec:clean}`):
- `\label{cl:propagation}`: `cl_propagation`.
- `\label{thm:clean-endpoint}`: `thm_clean_endpoint`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_02845

/-! ### 1. Tight Singleton Edge Propagation -/
section Propagation
variable {V : Type*}

private lemma sdiff_eq_singleton_of_quotientEta_eq_one {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {A B : FalseTwinClass G} (hη : quotientEta G A B = 1) :
    ∃ Z, (quotientGraph G).neighborFinset A \ (quotientGraph G).neighborFinset B = {Z} ∧
      classWeight G Z = 1 := by
  let E := (quotientGraph G).neighborFinset A \ (quotientGraph G).neighborFinset B
  have hsum : ∑ Z ∈ E, classWeight G Z = 1 := by simpa [E, quotientEta_def] using hη
  have hne : E.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [hemp, Finset.sum_empty] at hsum; omega
  obtain ⟨Z, hZ⟩ := hne
  have hwZ : classWeight G Z = 1 := Nat.le_antisymm
    (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hZ) (classWeight_pos G Z)
  have huniq : ∀ W ∈ E, W = Z := by
    intro W hW; by_contra hWZ
    have hle : classWeight G Z + classWeight G W ≤ ∑ U ∈ E, classWeight G U := by
      rw [← Finset.sum_pair (Ne.symm hWZ)]
      exact Finset.sum_le_sum_of_subset
        (Finset.insert_subset_iff.mpr ⟨hZ, Finset.singleton_subset_iff.mpr hW⟩)
    have hWpos := classWeight_pos G W
    omega
  refine ⟨Z, ?_, hwZ⟩
  ext W; simp only [Finset.mem_singleton]; exact ⟨huniq W, fun h ↦ h ▸ hZ⟩

/-- Tight singleton edge propagation: if `classWeight G S = 1`, `(quotientGraph G).Adj S Y`, and
`quotientDeficit G Δ S Y = Δ - 1`, then `quotientCommonEdgeCount G S Y = 0`, `quotientEta G P S = 1`
for every `P ∈ (quotientGraph G).neighborFinset Y \ {S}`, and both
`N_Q(P) \ N_Q(S)` and `N_Q(S) \ N_Q(P)` are singletons of weight `1`. -/
theorem cl_propagation (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    {S Y : FalseTwinClass G} (hS : classWeight G S = 1) (hSY : (quotientGraph G).Adj S Y)
    (hD : quotientDeficit G Δ S Y = Δ - 1) :
    quotientCommonEdgeCount G S Y = 0 ∧
      ∀ P ∈ (quotientGraph G).neighborFinset Y \ {S},
        quotientEta G P S = 1 ∧
          (∃ Z, (quotientGraph G).neighborFinset P \ (quotientGraph G).neighborFinset S = {Z} ∧
            classWeight G Z = 1) ∧
          (∃ Z', (quotientGraph G).neighborFinset S \ (quotientGraph G).neighborFinset P = {Z'} ∧
            classWeight G Z' = 1) := by
  have hR := R_formula hreg hSY.symm
  rw [← quotientDeficit_symm G Δ S Y, hD, hS] at hR
  obtain ⟨hce, heta⟩ := (quotientRemainder_eq_zero_iff hreg Y S).mp (by omega)
  refine ⟨quotientCommonEdgeCount_symm G S Y ▸ hce, fun P hP ↦ ?_⟩
  have hPS := heta P hP
  exact ⟨hPS, sdiff_eq_singleton_of_quotientEta_eq_one hPS,
    sdiff_eq_singleton_of_quotientEta_eq_one ((quotientEta_symm hreg P S).symm.trans hPS)⟩

end Propagation

/-! ### 2. Cycle/Walk Helpers and the Clean Endpoint Theorem -/
section CleanEndpoint
variable {V : Type*}

private lemma clean_endpoint_of_quotient (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {Δ : ℕ} {X Y : FalseTwinClass G} (hXY : (quotientGraph G).Adj X Y)
    (hD : Δ ≤ quotientDeficit G Δ X Y)
    (hclean : ∀ Z ∈ (quotientGraph G).neighborFinset X, Δ - 1 ≤ quotientDeficit G Δ X Z) :
    ∃ u v : V, G.Adj u v ∧ Δ ≤ edgeDeficit G Δ u v ∧
      ∀ x ∈ G.neighborFinset u \ {v}, Δ - 1 ≤ edgeDeficit G Δ u x := by
  refine ⟨X.out, Y.out, ?_, ?_, ?_⟩
  · rw [← Quotient.out_eq X, ← Quotient.out_eq Y, quotientGraph_adj_mk] at hXY; exact hXY
  · rw [← Quotient.out_eq X, ← Quotient.out_eq Y, quotientDeficit_mk] at hD; exact hD
  · intro x hx
    have hux : G.Adj X.out x := (mem_neighborFinset G X.out x).mp (Finset.mem_sdiff.mp hx).1
    have hZ : (⟦x⟧ : FalseTwinClass G) ∈ (quotientGraph G).neighborFinset X := by
      rw [mem_neighborFinset, ← Quotient.out_eq X, quotientGraph_adj_mk]; exact hux
    have hxD := hclean ⟦x⟧ hZ
    rw [← Quotient.out_eq X, quotientDeficit_mk] at hxD; exact hxD

private lemma clean_endpoint_case_ge_two (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ)
    (hnb : ¬ G.IsBipartite) {X₀ : FalseTwinClass G}
    (hm : ∀ Z : FalseTwinClass G, classWeight G X₀ ≤ classWeight G Z)
    (h2 : 2 ≤ classWeight G X₀) :
    ∃ u v : V, G.Adj u v ∧ Δ ≤ edgeDeficit G Δ u v ∧
      ∀ x ∈ G.neighborFinset u \ {v}, Δ - 1 ≤ edgeDeficit G Δ u x := by
  let Q := quotientGraph G
  have hex_odd : ∃ (a : FalseTwinClass G) (c : Q.Walk a a), c.IsCycle ∧ Odd c.length := by
    by_contra hno
    exact quotientGraph_not_isBipartite hnb (isBipartite_iff_not_exists_odd_isCycle.mpr hno)
  obtain ⟨a, c, hc, _⟩ := hex_odd
  let m := classWeight G X₀
  have hpair : {c.snd, c.penultimate} ⊆ Q.neighborFinset a := by
    intro Z hZ; rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hZ with rfl | hZ'
    · exact c.adj_snd hc.not_nil
    · rw [Finset.mem_singleton.mp hZ']; exact (c.adj_penultimate hc.not_nil).symm
  have h2m : 2 * m ≤ Δ := by
    have hsum_le := Finset.sum_le_sum_of_subset (f := classWeight G) hpair
    rw [Finset.sum_pair hc.snd_ne_penultimate, sum_neighborFinset_classWeight_eq hreg a] at hsum_le
    have hs := hm c.snd; have hp := hm c.penultimate; omega
  have hm_mul : Δ ≤ m * (Δ - m) :=
    (show Δ ≤ 2 * (Δ - m) by omega).trans (Nat.mul_le_mul_right (Δ - m) h2)
  have hclean : ∀ Y ∈ Q.neighborFinset X₀, Δ ≤ quotientDeficit G Δ X₀ Y := by
    intro Y hY
    have hXY : Q.Adj X₀ Y := (mem_neighborFinset Q X₀ Y).mp hY
    rw [quotientDeficit_symm, lem_quotient_formula hreg hXY.symm]
    have heta_ge : ∀ P ∈ Q.neighborFinset Y \ {X₀}, m ≤ quotientEta G P X₀ := by
      intro P hP
      have h1 := one_le_quotientEta hreg (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hP).2)
      have hne : (Q.neighborFinset P \ Q.neighborFinset X₀).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        rw [quotientEta_def, hemp, Finset.sum_empty] at h1; omega
      obtain ⟨Z, hZ⟩ := hne
      exact (hm Z).trans (by
        rw [quotientEta_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hZ)
    have hsum_ge : ∑ P ∈ Q.neighborFinset Y \ {X₀}, classWeight G P * m ≤
        ∑ P ∈ Q.neighborFinset Y \ {X₀}, classWeight G P * quotientEta G P X₀ :=
      Finset.sum_le_sum fun P hP ↦ Nat.mul_le_mul_left _ (heta_ge P hP)
    rw [← Finset.sum_mul] at hsum_ge
    have hdeg := sum_neighborFinset_sdiff_classWeight_eq hreg hXY.symm
    dsimp only [Q] at hsum_ge
    have hsum_eq : ∑ P ∈ (quotientGraph G).neighborFinset Y \ {X₀}, classWeight G P = Δ - m := by
      omega
    rw [hsum_eq, mul_comm] at hsum_ge; omega
  have hne : (Q.neighborFinset X₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hdeg := sum_neighborFinset_classWeight_eq hreg X₀
    dsimp only [Q] at hemp
    rw [hemp, Finset.sum_empty] at hdeg; omega
  obtain ⟨Y, hY⟩ := hne
  exact clean_endpoint_of_quotient G ((mem_neighborFinset Q X₀ Y).mp hY) (hclean Y hY)
    fun Z hZ ↦ (Nat.sub_le Δ 1).trans (hclean Z hZ)

private lemma isCycle_cons_append_cons_of_notMem {α : Type*} {H : SimpleGraph α}
    {S₀ a w : α} {q : H.Walk a w} (hq : q.IsPath) (hne : w ≠ a) (hS₀ : S₀ ∉ q.support)
    (hSa : H.Adj S₀ a) (hSw : H.Adj S₀ w) :
    (Walk.cons hSa (q.append (Walk.cons hSw.symm Walk.nil))).IsCycle := by
  let q' : H.Walk a S₀ := q.append (Walk.cons hSw.symm Walk.nil)
  rw [Walk.cons_isCycle_iff]
  have hnodup : q'.support.Nodup := by
    rw [show q'.support = q.support ++ [S₀] by simp [q', Walk.support_append]]
    exact List.nodup_append_comm.mp (List.nodup_cons.mpr ⟨hS₀, hq.support_nodup⟩)
  refine ⟨Walk.IsPath.mk' hnodup, fun he ↦ ?_⟩
  rw [show q'.edges = q.edges ++ [s(w, S₀)] by simp [q', Walk.edges_append]] at he
  rcases List.mem_append.mp he with heq | hew
  · exact hS₀ (Walk.fst_mem_support_of_mem_edges q heq)
  · rw [List.mem_singleton, Sym2.eq_iff] at hew
    rcases hew with ⟨h₁, _⟩ | ⟨_, h₂⟩
    · exact hSw.ne h₁
    · exact hne h₂.symm

private lemma exists_odd_arc_of_mem_support {α : Type*} {H : SimpleGraph α} {a w : α}
    {c : H.Walk a a} (hc : c.IsCycle) (hodd : Odd c.length) (hw : w ∈ c.support) (hwne : w ≠ a) :
    ∃ (q : H.Walk a w), q.IsPath ∧ Odd q.length ∧ q.length + 2 ≤ c.length ∧
      q.support ⊆ c.support := by
  classical
  let arc₁ := c.takeUntil w hw
  let arc₂ := c.dropUntil w hw
  have hspec : arc₁.append arc₂ = c := c.take_spec hw
  have hsum : arc₁.length + arc₂.length = c.length := by rw [← Walk.length_append, hspec]
  have hpos₁ : 0 < arc₁.length := by
    rcases harc₁ : arc₁ with _ | ⟨_, _⟩
    · exact absurd rfl hwne
    · simp
  have hpos₂ : 0 < arc₂.length := by
    rcases harc₂ : arc₂ with _ | ⟨_, _⟩
    · exact absurd rfl hwne.symm
    · simp
  have heven_or : Even arc₁.length ∨ Even arc₂.length := by
    by_contra! hno
    exact (Nat.not_even_iff_odd.mpr hodd) (hsum ▸ hno.1.add_odd hno.2)
  rcases heven_or with ⟨k₁, hk₁⟩ | ⟨k₂, hk₂⟩
  · obtain ⟨k, hk⟩ := hodd
    have hq₂ : arc₂.IsPath :=
      (hspec.symm ▸ hc).isPath_of_append_right (Walk.not_nil_of_ne hwne.symm)
    refine ⟨arc₂.reverse, hq₂.reverse, ⟨k - k₁, by rw [Walk.length_reverse]; omega⟩,
      by simp; omega, fun x hx ↦ c.support_dropUntil_subset_support hw ?_⟩
    rwa [Walk.support_reverse, List.mem_reverse] at hx
  · obtain ⟨k, hk⟩ := hodd
    exact ⟨arc₁, hc.isPath_takeUntil hw, ⟨k - k₂, by omega⟩, by omega,
      c.support_takeUntil_subset_support hw⟩

private lemma mem_edges_iff_exists_getVert {α : Type*} {H : SimpleGraph α} {u v : α}
    (w : H.Walk u v) {e : Sym2 α} (he : e ∈ w.edges) :
    ∃ k < w.length, e = s(w.getVert k, w.getVert (k + 1)) := by
  induction w with
  | nil => simp at he
  | @cons a b c h p ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hp
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, heq⟩ := ih hp; exact ⟨k + 1, by simp; omega, heq⟩

private lemma oddGirth_cycle_mem_edges_of_adj {α : Type*} {H : SimpleGraph α} {a : α}
    (c : H.Walk a a) (hlen : c.length = H.oddGirth) (hodd : Odd c.length)
    {u v : α} (hu : u ∈ c.support) (hv : v ∈ c.support) (hadj : H.Adj u v) :
    s(u, v) ∈ c.edges := by
  classical
  let c' := c.rotate u hu
  have hc'len : c'.length = c.length := c.length_rotate u hu
  have hv' : v ∈ c'.support := (c.mem_support_rotate_iff u hu).mpr hv
  let arc₁ := c'.takeUntil v hv'
  let arc₂ := c'.dropUntil v hv'
  have hspec : arc₁.append arc₂ = c' := c'.take_spec hv'
  have hsum : arc₁.length + arc₂.length = c.length := by rw [← Walk.length_append, hspec, hc'len]
  have hne : u ≠ v := hadj.ne
  have hpos₁ : 0 < arc₁.length := by
    rcases harc₁ : arc₁ with _ | ⟨_, _⟩
    · exact absurd rfl hne
    · simp
  have hpos₂ : 0 < arc₂.length := by
    rcases harc₂ : arc₂ with _ | ⟨_, _⟩
    · exact absurd rfl hne.symm
    · simp
  have hed : c'.edges = arc₁.edges ++ arc₂.edges := by
    rw [← hspec, Walk.edges_append]
  have heven_or : Even arc₁.length ∨ Even arc₂.length := by
    by_contra! hno
    exact (Nat.not_even_iff_odd.mpr hodd) (hsum ▸ hno.1.add_odd hno.2)
  have hmem_c' : s(u, v) ∈ c'.edges := by
    rcases heven_or with hev₁ | hev₂
    · have hle : c.length ≤ arc₁.length + 1 := by
        have hw : Odd (Walk.cons hadj.symm arc₁).length := by
          simpa [Walk.length_cons] using hev₁.add_one
        simpa [hlen, Walk.length_cons] using (Walk.cons hadj.symm arc₁).oddGirth_le_length_of_odd hw
      have hlen2 : arc₂.length = 1 := by omega
      rcases harc₂ : arc₂ with _ | ⟨hadj₂, q₂⟩
      · rw [harc₂] at hlen2; simp at hlen2
      · rcases hq₂ : q₂ with _ | ⟨_, _⟩
        · rw [harc₂, hq₂, Walk.edges_cons, Walk.edges_nil] at hed
          rw [hed, Sym2.eq_swap]; exact List.mem_append_right _ (List.mem_singleton_self _)
        · rw [harc₂, hq₂] at hlen2; simp [Walk.length_cons] at hlen2
    · have hle : c.length ≤ arc₂.length + 1 := by
        have hw : Odd (Walk.cons hadj arc₂).length := by
          simpa [Walk.length_cons] using hev₂.add_one
        simpa [hlen, Walk.length_cons] using (Walk.cons hadj arc₂).oddGirth_le_length_of_odd hw
      have hlen1 : arc₁.length = 1 := by omega
      rcases harc₁ : arc₁ with _ | ⟨hadj₁, q₁⟩
      · rw [harc₁] at hlen1; simp at hlen1
      · rcases hq₁ : q₁ with _ | ⟨_, _⟩
        · rw [harc₁, hq₁, Walk.edges_cons, Walk.edges_nil] at hed
          rw [hed]; exact List.mem_cons_self
        · rw [harc₁, hq₁] at hlen1; simp [Walk.length_cons] at hlen1
  exact (c.rotate_edges u hu).perm.mem_iff.mp hmem_c'

private def cycleVert {α : Type*} {H : SimpleGraph α} {a : α} (c : H.Walk a a) (i : ℤ) : α :=
  c.getVert (i % (c.length : ℤ)).toNat

private lemma cycleVert_nat {α : Type*} {H : SimpleGraph α} {a : α} {c : H.Walk a a}
    (hc : c.IsCycle) {k : ℕ} (hk : k < c.length) : cycleVert c (k : ℤ) = c.getVert k := by
  have hlen : (0 : ℤ) < c.length := by have := hc.three_le_length; omega
  simp [cycleVert, Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega : (k : ℤ) < c.length)]

private lemma cycleVert_zero {α : Type*} {H : SimpleGraph α} {a : α} {c : H.Walk a a}
    (hc : c.IsCycle) : cycleVert c 0 = a := by
  have h3 := hc.three_le_length
  exact (cycleVert_nat hc (k := 0) (by omega)).trans (Walk.getVert_zero c)

private lemma cycleVert_add_length {α : Type*} {H : SimpleGraph α} {a : α} (c : H.Walk a a)
    (i : ℤ) : cycleVert c (i + c.length) = cycleVert c i := by
  simp [cycleVert, Int.add_emod_right]

private lemma cycleVert_eq_iff {α : Type*} {H : SimpleGraph α} {a : α} {c : H.Walk a a}
    (hc : c.IsCycle) (i j : ℤ) :
    cycleVert c i = cycleVert c j ↔ i % (c.length : ℤ) = j % (c.length : ℤ) := by
  have h3 := hc.three_le_length
  have hpos : (0 : ℤ) < c.length := by omega
  have hi : (i % (c.length : ℤ)).toNat ≤ c.length - 1 := by
    have h1 := Int.emod_nonneg i hpos.ne'; have h2 := Int.emod_lt_of_pos i hpos; omega
  have hj : (j % (c.length : ℤ)).toNat ≤ c.length - 1 := by
    have h1 := Int.emod_nonneg j hpos.ne'; have h2 := Int.emod_lt_of_pos j hpos; omega
  refine ⟨fun heq ↦ ?_, fun heq ↦ by simp [cycleVert, heq]⟩
  have hnat := hc.getVert_injOn' hi hj heq
  have h1 := Int.emod_nonneg i hpos.ne'; have h2 := Int.emod_nonneg j hpos.ne'; omega

private lemma cycleVert_ne_of_sub {α : Type*} {H : SimpleGraph α} {a : α} {c : H.Walk a a}
    (hc : c.IsCycle) {i j : ℤ} (hpos : 0 < j - i) (hlt : j - i < c.length) :
    cycleVert c i ≠ cycleVert c j := by
  intro heq
  rw [cycleVert_eq_iff hc] at heq
  have hmod : (j - i) % (c.length : ℤ) = 0 := by
    rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
  rw [Int.emod_eq_of_lt hpos.le hlt] at hmod
  omega

private lemma adj_cycleVert_add_one {α : Type*} {H : SimpleGraph α} {a : α} {c : H.Walk a a}
    (hc : c.IsCycle) (i : ℤ) : H.Adj (cycleVert c i) (cycleVert c (i + 1)) := by
  have h3 := hc.three_le_length
  have hpos : (0 : ℤ) < c.length := by omega
  let k := (i % (c.length : ℤ)).toNat
  have hk_lt : k < c.length := by
    have h1 := Int.emod_nonneg i hpos.ne'; have h2 := Int.emod_lt_of_pos i hpos; omega
  have hk_eq : i % (c.length : ℤ) = k := by have h1 := Int.emod_nonneg i hpos.ne'; omega
  have h1mod : (1 : ℤ) % (c.length : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hadj := c.adj_getVert_succ hk_lt
  change H.Adj (c.getVert k) _
  by_cases hlast : k + 1 < c.length
  · have hmod : ((i + 1) % (c.length : ℤ)).toNat = k + 1 := by
      rw [Int.add_emod, hk_eq, h1mod, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    simpa [cycleVert, hmod] using hadj
  · have hmod : ((i + 1) % (c.length : ℤ)).toNat = 0 := by
      rw [Int.add_emod, hk_eq, h1mod, show (k : ℤ) + 1 = c.length by omega, Int.emod_self]; simp
    have h0 : c.getVert (k + 1) = c.getVert 0 := by
      rw [show k + 1 = c.length by omega, Walk.getVert_length, Walk.getVert_zero]
    simpa [cycleVert, hmod, h0] using hadj

private lemma oddGirth_cycle_chord_mod {α : Type*} {H : SimpleGraph α} {a : α} {c : H.Walk a a}
    (hc : c.IsCycle) (hlen : c.length = H.oddGirth) (hodd : Odd c.length) {i j : ℤ}
    (hadj : H.Adj (cycleVert c i) (cycleVert c j)) :
    (j - i) % (c.length : ℤ) = 1 ∨ (j - i) % (c.length : ℤ) = (c.length : ℤ) - 1 := by
  have hed : s(cycleVert c i, cycleVert c j) ∈ c.edges := oddGirth_cycle_mem_edges_of_adj c
    hlen hodd (Walk.getVert_mem_support c _) (Walk.getVert_mem_support c _) hadj
  obtain ⟨k, hk, heq⟩ := mem_edges_iff_exists_getVert c hed
  have hk0 : c.getVert k = cycleVert c k := (cycleVert_nat hc hk).symm
  have hk1 : c.getVert (k + 1) = cycleVert c (k + 1) := by
    by_cases hkl : k + 1 < c.length
    · exact (cycleVert_nat hc hkl).symm
    · have hl : c.getVert (k + 1) = a := by
        rw [show k + 1 = c.length by omega, Walk.getVert_length]
      have hr : cycleVert c (k + 1) = a := by
        rw [show (k : ℤ) + 1 = 0 + c.length by omega, cycleVert_add_length, cycleVert_zero hc]
      exact hl.trans hr.symm
  rw [hk0, hk1, Sym2.eq_iff] at heq
  have h3 := hc.three_le_length
  rcases heq with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · left; rw [cycleVert_eq_iff hc] at hi hj; rw [Int.sub_emod, hi, hj, ← Int.sub_emod]
    simp [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < c.length)]
  · right; rw [cycleVert_eq_iff hc] at hi hj; rw [Int.sub_emod, hi, hj, ← Int.sub_emod]
    have hneg : (k : ℤ) - (k + 1) = -1 := by omega
    have hmod : ((-1 : ℤ) + 1 * c.length) % (c.length : ℤ) = (-1 : ℤ) % (c.length : ℤ) :=
      Int.add_mul_emod_self_right _ _ _
    rw [hneg, ← hmod, Int.emod_eq_of_lt (by omega) (by omega)]; omega

private lemma oddGirth_cycle_no_chord_three {α : Type*} {H : SimpleGraph α} {a : α}
    {c : H.Walk a a} (hc : c.IsCycle) (hlen : c.length = H.oddGirth) (hodd : Odd c.length)
    (h5 : 5 ≤ c.length) (k : ℤ) : ¬ H.Adj (cycleVert c k) (cycleVert c (k + 3)) := by
  intro hadj
  have h3eq : k + 3 - k = 3 := by omega
  have h3mod : (3 : ℤ) % (c.length : ℤ) = 3 := Int.emod_eq_of_lt (by omega) (by omega)
  rcases oddGirth_cycle_chord_mod hc hlen hodd hadj with hmod | hmod <;>
    { rw [h3eq, h3mod] at hmod; omega }

private lemma case_one_min_walk_zero (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (hexS : ∃ S : FalseTwinClass G, classWeight G S = 1)
    (hAll : ∀ S Y : FalseTwinClass G, classWeight G S = 1 → (quotientGraph G).Adj S Y →
      quotientDeficit G Δ S Y = Δ - 1) :
    ∃ (a : FalseTwinClass G) (c : (quotientGraph G).Walk a a),
      c.IsCycle ∧ c.length = (quotientGraph G).oddGirth ∧ Odd c.length ∧ classWeight G a = 1 := by
  let Q := quotientGraph G
  classical
  have hQconn : Q.Connected := quotientGraph_connected hconn
  have hQnb : ¬ Q.IsBipartite := quotientGraph_not_isBipartite hnb
  have hprop : ∀ {S Y}, classWeight G S = 1 → Q.Adj S Y →
      ∀ P ∈ Q.neighborFinset Y \ {S},
        ∃ Z, Q.neighborFinset P \ Q.neighborFinset S = {Z} ∧ classWeight G Z = 1 :=
    fun hS hSY P hP ↦ ((cl_propagation G hreg hS hSY (hAll _ _ hS hSY)).2 P hP).2.1
  let HasWalk (t : ℕ) : Prop :=
    ∃ (a z : FalseTwinClass G) (c : Q.Walk a a) (S : FalseTwinClass G) (p : Q.Walk S z),
      c.IsCycle ∧ c.length = Q.oddGirth ∧ Odd c.length ∧ z ∈ c.support ∧
        classWeight G S = 1 ∧ p.length = t
  have hNonempty : ∃ t, HasWalk t := by
    obtain ⟨a, c, hc, hcodd, hlen⟩ := exists_oddGirth_eq_length hQnb
    obtain ⟨S, hS⟩ := hexS; obtain ⟨p⟩ := hQconn S a
    exact ⟨p.length, a, a, c, S, p, hc, hlen.symm, hcodd, c.start_mem_support, hS, rfl⟩
  let t := Nat.find hNonempty
  obtain ⟨a₀, z₀, c₀, S₀, p, hc₀, hc₀len, hc₀odd, hz₀, hS₀, hplen⟩ := Nat.find_spec hNonempty
  have ht_min : ∀ k < t, ¬ HasWalk k := fun k hk ↦ Nat.find_min hNonempty hk
  let c := c₀.rotate z₀ hz₀
  have hc : c.IsCycle := hc₀.rotate hz₀
  have hclen : c.length = Q.oddGirth := (c₀.length_rotate z₀ hz₀).trans hc₀len
  have hcodd : Odd c.length := (c₀.length_rotate z₀ hz₀).symm ▸ hc₀odd
  by_cases ht0 : t = 0
  · cases p with
    | nil => exact ⟨z₀, c, hc, hclen, hcodd, hS₀⟩
    | cons _ _ => simp only [Walk.length_cons] at hplen; omega
  exfalso
  have hnot_zero : ¬ HasWalk 0 := ht_min 0 (Nat.pos_of_ne_zero ht0)
  have hS₀_not_supp : S₀ ∉ c.support := fun hmem ↦
    hnot_zero ⟨z₀, S₀, c, S₀, Walk.nil, hc, hclen, hcodd, hmem, hS₀, rfl⟩
  by_cases ht3 : 3 ≤ t
  · cases p with
    | nil => simp at hplen; omega
    | @cons _ P₁ _ h₀₁ p₁ =>
      cases p₁ with
      | nil => simp at hplen; omega
      | @cons _ P₂ _ h₁₂ p₂ =>
        cases p₂ with
        | nil => simp at hplen; omega
        | @cons _ P₃ _ h₂₃ q =>
          have hP₂_ne : P₂ ≠ S₀ := fun h ↦
            ht_min (q.length + 1) (by simp only [Walk.length_cons] at hplen; omega)
              ⟨z₀, z₀, c, P₂, Walk.cons (h ▸ h₂₃) q, hc, hclen, hcodd, c.start_mem_support,
                h ▸ hS₀, rfl⟩
          obtain ⟨Z, hdiff, hZ⟩ := hprop hS₀ h₀₁ P₂
            (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr h₁₂,
              Finset.notMem_singleton.mpr hP₂_ne⟩)
          have hP₃_not : ¬ Q.Adj S₀ P₃ := fun h₀₃ ↦
            ht_min (q.length + 1) (by simp only [Walk.length_cons] at hplen; omega)
              ⟨z₀, z₀, c, S₀, Walk.cons h₀₃ q, hc, hclen, hcodd, c.start_mem_support, hS₀, rfl⟩
          have hP₃_mem : P₃ ∈ Q.neighborFinset P₂ \ Q.neighborFinset S₀ :=
            Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr h₂₃,
              fun h ↦ hP₃_not ((mem_neighborFinset _ _ _).mp h)⟩
          rw [hdiff, Finset.mem_singleton] at hP₃_mem
          exact ht_min q.length (by simp only [Walk.length_cons] at hplen; omega)
            ⟨z₀, z₀, c, P₃, q, hc, hclen, hcodd, c.start_mem_support, hP₃_mem ▸ hZ, rfl⟩
  · have ht12 : t = 1 ∨ t = 2 := by omega
    rcases ht12 with ht1 | ht2
    · cases p with
      | nil => simp at hplen; omega
      | @cons _ P₁ _ h₀₁ p₁ =>
        cases p₁ with
        | cons _ _ => simp only [Walk.length_cons] at hplen; omega
        | nil =>
          have hno_nbr : ∀ w ∈ c.support, Q.Adj S₀ w → w = z₀ := by
            intro w hw hSw; by_contra hwne
            obtain ⟨q, hq, hqodd, hqle, hqsub⟩ := exists_odd_arc_of_mem_support hc hcodd hw hwne
            let cnew := Walk.cons h₀₁ (q.append (Walk.cons hSw.symm Walk.nil))
            have hcnew := isCycle_cons_append_cons_of_notMem hq hwne
              (fun hm ↦ hS₀_not_supp (hqsub hm)) h₀₁ hSw
            have hcnew_odd : Odd cnew.length := by
              simpa [cnew, Walk.length_cons, Walk.length_append] using
                hqodd.add_even (by decide : Even 2)
            have hcnew_le : cnew.length ≤ c.length := by
              simp only [cnew, Walk.length_cons, Walk.length_append, Walk.length_nil]; omega
            have hcnew_ge : c.length ≤ cnew.length := hclen ▸ hcnew.oddGirth_le_length hcnew_odd
            exact hnot_zero ⟨S₀, S₀, cnew, S₀, Walk.nil, hcnew,
              hclen ▸ Nat.le_antisymm hcnew_le hcnew_ge, hcnew_odd, cnew.start_mem_support, hS₀,
              rfl⟩
          have h3 := hc.three_le_length
          have hz₀_0 : cycleVert c 0 = z₀ := cycleVert_zero hc
          have hX₁_ne_S₀ : cycleVert c 1 ≠ S₀ :=
            fun h ↦ hS₀_not_supp (h ▸ Walk.getVert_mem_support c _)
          have hX₂_ne_z₀ : cycleVert c 2 ≠ z₀ := fun h ↦
            cycleVert_ne_of_sub hc (i := 0) (j := 2) (by omega) (by omega) (hz₀_0.trans h.symm)
          have h01_adj : Q.Adj z₀ (cycleVert c 1) := by
            simpa [hz₀_0] using adj_cycleVert_add_one hc 0
          obtain ⟨Z, hdiff, hZ⟩ := hprop hS₀ h₀₁ (cycleVert c 1) (Finset.mem_sdiff.mpr
            ⟨(mem_neighborFinset _ _ _).mpr h01_adj,
              Finset.notMem_singleton.mpr hX₁_ne_S₀⟩)
          have hX₂_not : ¬ Q.Adj S₀ (cycleVert c 2) := fun hS₂ ↦
            hX₂_ne_z₀ (hno_nbr _ (Walk.getVert_mem_support c _) hS₂)
          have hX₂_mem : cycleVert c 2 ∈ Q.neighborFinset (cycleVert c 1) \ Q.neighborFinset S₀ :=
            Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr
              (by simpa using adj_cycleVert_add_one hc 1),
              fun h ↦ hX₂_not ((mem_neighborFinset _ _ _).mp h)⟩
          rw [hdiff, Finset.mem_singleton] at hX₂_mem
          exact hnot_zero ⟨z₀, cycleVert c 2, c, cycleVert c 2, Walk.nil, hc, hclen, hcodd,
            Walk.getVert_mem_support c _, hX₂_mem ▸ hZ, rfl⟩
    · cases p with
      | nil => simp at hplen; omega
      | @cons _ P₁ _ h₀₁ p₁ =>
        cases p₁ with
        | nil => simp at hplen; omega
        | @cons _ P₂ _ h₁₂ p₂ =>
          cases p₂ with
          | cons _ _ => simp only [Walk.length_cons] at hplen; omega
          | nil =>
            have hP₂_ne : z₀ ≠ S₀ := fun h ↦ hS₀_not_supp (h ▸ c.start_mem_support)
            obtain ⟨Z, hdiff, _⟩ := hprop hS₀ h₀₁ z₀ (Finset.mem_sdiff.mpr
              ⟨(mem_neighborFinset _ _ _).mpr h₁₂, Finset.notMem_singleton.mpr hP₂_ne⟩)
            have hno1 : ∀ w ∈ c.support, ¬ Q.Adj S₀ w := fun w hw hSw ↦
              ht_min 1 (by omega) ⟨z₀, w, c, S₀, Walk.cons hSw Walk.nil, hc, hclen, hcodd,
                hw, hS₀, rfl⟩
            have hsnd : c.snd ∈ Q.neighborFinset z₀ \ Q.neighborFinset S₀ :=
              Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (c.adj_snd hc.not_nil),
                fun h ↦ hno1 c.snd (Walk.getVert_mem_support c _) ((mem_neighborFinset _ _ _).mp h)⟩
            have hpen : c.penultimate ∈ Q.neighborFinset z₀ \ Q.neighborFinset S₀ :=
              Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr
                (c.adj_penultimate hc.not_nil).symm,
                fun h ↦ hno1 c.penultimate (Walk.getVert_mem_support c _)
                  ((mem_neighborFinset _ _ _).mp h)⟩
            rw [hdiff, Finset.mem_singleton] at hsnd hpen
            exact hc.snd_ne_penultimate (hsnd.trans hpen.symm)

private lemma adj_out_of_quotientGraph {G : SimpleGraph V} {X Y : FalseTwinClass G}
    (h : (quotientGraph G).Adj X Y) : G.Adj X.out Y.out := by
  rw [← Quotient.out_eq X, ← Quotient.out_eq Y, quotientGraph_adj_mk] at h
  exact h

private lemma case_one_length_three_false (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hreg : G.IsRegularOfDegree Δ)
    {a : FalseTwinClass G} {c : (quotientGraph G).Walk a a} (hc : c.IsCycle) (h3 : c.length = 3)
    (hall_w : ∀ i : ℤ, classWeight G (cycleVert c i) = 1)
    (hprop : ∀ {S Y}, classWeight G S = 1 → (quotientGraph G).Adj S Y →
      quotientCommonEdgeCount G S Y = 0 ∧
        ∀ P ∈ (quotientGraph G).neighborFinset Y \ {S},
          (∃ Z, (quotientGraph G).neighborFinset P \ (quotientGraph G).neighborFinset S = {Z}) ∧
          (∃ Z', (quotientGraph G).neighborFinset S \ (quotientGraph G).neighborFinset P = {Z'})) :
    False := by
  let Q := quotientGraph G
  have hce0 := (hprop (hall_w 0) (by simpa using adj_cycleVert_add_one hc 0)).1
  have hdiff_set : ∀ i : ℤ,
      Q.neighborFinset (cycleVert c (i - 1)) \ Q.neighborFinset (cycleVert c (i + 1)) =
        {cycleVert c (i + 1)} ∧
      Q.neighborFinset (cycleVert c (i + 1)) \ Q.neighborFinset (cycleVert c (i - 1)) =
        {cycleVert c (i - 1)} := by
    intro i
    have hi1_adj : Q.Adj (cycleVert c (i + 1)) (cycleVert c i) := by
      simpa using (adj_cycleVert_add_one hc i).symm
    have him1_adj : Q.Adj (cycleVert c i) (cycleVert c (i - 1)) := by
      simpa using (adj_cycleVert_add_one hc (i - 1)).symm
    have him1_ne : cycleVert c (i - 1) ≠ cycleVert c (i + 1) :=
      cycleVert_ne_of_sub hc (by omega) (by omega)
    obtain ⟨⟨Z₁, hd₁⟩, ⟨Z₂, hd₂⟩⟩ := (hprop (hall_w (i + 1)) hi1_adj).2 (cycleVert c (i - 1))
      (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr him1_adj,
        Finset.notMem_singleton.mpr him1_ne⟩)
    have hm1_adj_p1 : Q.Adj (cycleVert c (i - 1)) (cycleVert c (i + 1)) := by
      have heq : cycleVert c (i - 1) = cycleVert c (i + 2) := by
        rw [cycleVert_eq_iff hc, h3]; omega
      rw [heq]
      simpa [show (i + 1 + 1 : ℤ) = i + 2 by omega] using (adj_cycleVert_add_one hc (i + 1)).symm
    have hp1_in : cycleVert c (i + 1) ∈
        Q.neighborFinset (cycleVert c (i - 1)) \ Q.neighborFinset (cycleVert c (i + 1)) :=
      Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hm1_adj_p1,
        fun h ↦ Q.loopless.irrefl _ ((mem_neighborFinset _ _ _).mp h)⟩
    have hm1_in : cycleVert c (i - 1) ∈
        Q.neighborFinset (cycleVert c (i + 1)) \ Q.neighborFinset (cycleVert c (i - 1)) :=
      Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hm1_adj_p1.symm,
        fun h ↦ Q.loopless.irrefl _ ((mem_neighborFinset _ _ _).mp h)⟩
    rw [hd₁, Finset.mem_singleton] at hp1_in
    rw [hd₂, Finset.mem_singleton] at hm1_in
    exact ⟨hp1_in ▸ hd₁, hm1_in ▸ hd₂⟩
  let O := Q.neighborFinset (cycleVert c 0) \ {cycleVert c 1, cycleVert c 2}
  have h12_ne : cycleVert c 1 ≠ cycleVert c 2 := cycleVert_ne_of_sub hc (by omega) (by omega)
  have hO_ne : O.Nonempty := by
    have hm1 : cycleVert c (-1) = cycleVert c 2 := by rw [cycleVert_eq_iff hc, h3]; omega
    have hsub : {cycleVert c 1, cycleVert c 2} ⊆ Q.neighborFinset (cycleVert c 0) := by
      intro Z hZ; rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hZ with rfl | hZ'
      · simpa using adj_cycleVert_add_one hc 0
      · rw [Finset.mem_singleton.mp hZ', ← hm1]; simpa using (adj_cycleVert_add_one hc (-1)).symm
    have hsum := Finset.sum_sdiff hsub (f := classWeight G)
    rw [Finset.sum_pair h12_ne, hall_w 1, hall_w 2,
      sum_neighborFinset_classWeight_eq hreg] at hsum
    by_contra h0
    have hemp : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    dsimp only [O] at hemp
    rw [hemp, Finset.sum_empty] at hsum; omega
  obtain ⟨Z, hZ⟩ := hO_ne
  obtain ⟨hZ0, hZ12⟩ := Finset.mem_sdiff.mp hZ
  have hZ_ne1 : Z ≠ cycleVert c 1 := fun h ↦ hZ12 (Finset.mem_insert.mpr (Or.inl h))
  have hZ_ne2 : Z ≠ cycleVert c 2 :=
    fun h ↦ hZ12 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have hd02 := (hdiff_set 1).1
  rw [show (1 - 1 : ℤ) = 0 by omega, show (1 + 1 : ℤ) = 2 by omega] at hd02
  have hd01 : Q.neighborFinset (cycleVert c 0) \ Q.neighborFinset (cycleVert c 1) =
      {cycleVert c 1} := by
    have h := (hdiff_set 2).2
    have h30 : cycleVert c 3 = cycleVert c 0 := by rw [cycleVert_eq_iff hc, h3]; omega
    rwa [show (2 - 1 : ℤ) = 1 by omega, show (2 + 1 : ℤ) = 3 by omega, h30] at h
  have hZ_adj0 : Q.Adj (cycleVert c 0) Z := (mem_neighborFinset _ _ _).mp hZ0
  have hZ_adj1 : Q.Adj (cycleVert c 1) Z := by
    by_contra hnot
    have hm : Z ∈ Q.neighborFinset (cycleVert c 0) \ Q.neighborFinset (cycleVert c 1) :=
      Finset.mem_sdiff.mpr ⟨hZ0, fun h ↦ hnot ((mem_neighborFinset _ _ _).mp h)⟩
    rw [hd01, Finset.mem_singleton] at hm; exact hZ_ne1 hm
  have hZ_adj2 : Q.Adj (cycleVert c 2) Z := by
    by_contra hnot
    have hm : Z ∈ Q.neighborFinset (cycleVert c 0) \ Q.neighborFinset (cycleVert c 2) :=
      Finset.mem_sdiff.mpr ⟨hZ0, fun h ↦ hnot ((mem_neighborFinset _ _ _).mp h)⟩
    rw [hd02, Finset.mem_singleton] at hm; exact hZ_ne2 hm
  have h02 : Q.Adj (cycleVert c 0) (cycleVert c 2) := by
    have heq : cycleVert c 0 = cycleVert c 3 := by rw [cycleVert_eq_iff hc, h3]; omega
    rw [heq]; simpa using (adj_cycleVert_add_one hc 2).symm
  have hpos : 0 < quotientCommonEdgeCount G (cycleVert c 0) (cycleVert c 1) := by
    rw [← Quotient.out_eq (cycleVert c 0), ← Quotient.out_eq (cycleVert c 1)]
    exact quotientCommonEdgeCount_pos_of_adj
      ⟨adj_out_of_quotientGraph h02,
        adj_out_of_quotientGraph (by simpa using adj_cycleVert_add_one hc 1)⟩
      ⟨adj_out_of_quotientGraph hZ_adj0, adj_out_of_quotientGraph hZ_adj1⟩
      (adj_out_of_quotientGraph hZ_adj2)
  omega

private lemma case_one_length_ge_five_false (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hreg : G.IsRegularOfDegree Δ)
    {a : FalseTwinClass G} {c : (quotientGraph G).Walk a a} (hc : c.IsCycle)
    (hclen : c.length = (quotientGraph G).oddGirth) (hcodd : Odd c.length) (h5 : 5 ≤ c.length)
    (hall_w : ∀ i : ℤ, classWeight G (cycleVert c i) = 1)
    (hprop : ∀ {S Y}, classWeight G S = 1 → (quotientGraph G).Adj S Y →
      quotientCommonEdgeCount G S Y = 0 ∧
        ∀ P ∈ (quotientGraph G).neighborFinset Y \ {S},
          (∃ Z, (quotientGraph G).neighborFinset P \ (quotientGraph G).neighborFinset S = {Z}) ∧
          (∃ Z', (quotientGraph G).neighborFinset S \ (quotientGraph G).neighborFinset P = {Z'})) :
    False := by
  let Q := quotientGraph G
  have hnochord3 : ∀ k : ℤ, ¬ Q.Adj (cycleVert c k) (cycleVert c (k + 3)) :=
    oddGirth_cycle_no_chord_three hc hclen hcodd h5
  have hdiff_eq : ∀ i : ℤ,
      Q.neighborFinset (cycleVert c (i - 1)) \ Q.neighborFinset (cycleVert c (i + 1)) =
        {cycleVert c (i - 2)} ∧
      Q.neighborFinset (cycleVert c (i + 1)) \ Q.neighborFinset (cycleVert c (i - 1)) =
        {cycleVert c (i + 2)} := by
    intro i
    have hi1_adj : Q.Adj (cycleVert c (i + 1)) (cycleVert c i) := by
      simpa using (adj_cycleVert_add_one hc i).symm
    have him1_adj : Q.Adj (cycleVert c i) (cycleVert c (i - 1)) := by
      simpa using (adj_cycleVert_add_one hc (i - 1)).symm
    have him1_ne : cycleVert c (i - 1) ≠ cycleVert c (i + 1) :=
      cycleVert_ne_of_sub hc (by omega) (by omega)
    obtain ⟨⟨Z₁, hd₁⟩, ⟨Z₂, hd₂⟩⟩ := (hprop (hall_w (i + 1)) hi1_adj).2 (cycleVert c (i - 1))
      (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr him1_adj,
        Finset.notMem_singleton.mpr him1_ne⟩)
    have hm2_in : cycleVert c (i - 2) ∈
        Q.neighborFinset (cycleVert c (i - 1)) \ Q.neighborFinset (cycleVert c (i + 1)) :=
      Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr
        (by simpa [show (i - 2 + 1 : ℤ) = i - 1 by omega] using
          (adj_cycleVert_add_one hc (i - 2)).symm),
        fun h ↦ hnochord3 (i - 2) (by
          simpa [show (i - 2 : ℤ) + 3 = i + 1 by omega] using
            ((mem_neighborFinset _ _ _).mp h).symm)⟩
    have hp2_in : cycleVert c (i + 2) ∈
        Q.neighborFinset (cycleVert c (i + 1)) \ Q.neighborFinset (cycleVert c (i - 1)) :=
      Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr
        (by simpa [show (i + 1 + 1 : ℤ) = i + 2 by omega] using adj_cycleVert_add_one hc (i + 1)),
        fun h ↦ hnochord3 (i - 1) (by
          simpa [show (i - 1 : ℤ) + 3 = i + 2 by omega] using (mem_neighborFinset _ _ _).mp h)⟩
    rw [hd₁, Finset.mem_singleton] at hm2_in; rw [hd₂, Finset.mem_singleton] at hp2_in
    exact ⟨hm2_in ▸ hd₁, hp2_in ▸ hd₂⟩
  let O (i : ℤ) := Q.neighborFinset (cycleVert c i) \ {cycleVert c (i - 1), cycleVert c (i + 1)}
  have hO_step : ∀ i : ℤ, O (i - 1) = O (i + 1) := by
    intro i; obtain ⟨hd₁, hd₂⟩ := hdiff_eq i
    ext Z; simp only [O, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [show (i - 1 - 1 : ℤ) = i - 2 by omega, show (i - 1 + 1 : ℤ) = i by omega,
      show (i + 1 - 1 : ℤ) = i by omega, show (i + 1 + 1 : ℤ) = i + 2 by omega]
    constructor
    · rintro ⟨hZm1, hZ_m2, hZ_i⟩
      have hZp1 : Z ∈ Q.neighborFinset (cycleVert c (i + 1)) := by
        by_contra hnot
        have hmem := Finset.mem_sdiff.mpr ⟨hZm1, hnot⟩
        rw [hd₁, Finset.mem_singleton] at hmem; exact hZ_m2 hmem
      refine ⟨hZp1, hZ_i, fun hZ_p2 ↦ hnochord3 (i - 1) (by
        simpa [show (i - 1 : ℤ) + 3 = i + 2 by omega, hZ_p2] using
          (mem_neighborFinset _ _ _).mp hZm1)⟩
    · rintro ⟨hZp1, hZ_i, hZ_p2⟩
      have hZm1 : Z ∈ Q.neighborFinset (cycleVert c (i - 1)) := by
        by_contra hnot
        have hmem := Finset.mem_sdiff.mpr ⟨hZp1, hnot⟩
        rw [hd₂, Finset.mem_singleton] at hmem; exact hZ_p2 hmem
      refine ⟨hZm1, fun hZ_m2 ↦ hnochord3 (i - 2) (by
        simpa [show (i - 2 : ℤ) + 3 = i + 1 by omega, hZ_m2] using
          ((mem_neighborFinset _ _ _).mp hZp1).symm), hZ_i⟩
  have hO_two : ∀ j : ℤ, O (j + 2) = O j := fun j ↦ by
    simpa [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega] using
      (hO_step (j + 1)).symm
  have hO_even : ∀ k : ℕ, O (2 * (k : ℤ)) = O 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, mul_add, mul_one]; exact (hO_two _).trans ih
  have hO_one : O 1 = O 0 := by
    rcases hcodd with ⟨k, hk⟩
    have heq : O 1 = O (2 * ((k + 1 : ℕ) : ℤ)) := by
      have h1 : cycleVert c 1 = cycleVert c (2 * ((k + 1 : ℕ) : ℤ)) := by
        rw [cycleVert_eq_iff hc, Nat.cast_add, Nat.cast_one,
          show (2 * ((k : ℤ) + 1) : ℤ) = 1 + (c.length : ℤ) by omega, Int.add_emod_right]
      have hm1 : cycleVert c (1 - 1) = cycleVert c (2 * ((k + 1 : ℕ) : ℤ) - 1) := by
        rw [cycleVert_eq_iff hc, Nat.cast_add, Nat.cast_one,
          show (2 * ((k : ℤ) + 1) - 1 : ℤ) = (1 - 1) + (c.length : ℤ) by omega, Int.add_emod_right]
      have hp1 : cycleVert c (1 + 1) = cycleVert c (2 * ((k + 1 : ℕ) : ℤ) + 1) := by
        rw [cycleVert_eq_iff hc, Nat.cast_add, Nat.cast_one,
          show (2 * ((k : ℤ) + 1) + 1 : ℤ) = (1 + 1) + (c.length : ℤ) by omega, Int.add_emod_right]
      dsimp only [O]
      rw [h1, hm1, hp1]
    exact heq.trans (hO_even (k + 1))
  have hO0_ne : (O 0).Nonempty := by
    have hm1_ne : cycleVert c (-1) ≠ cycleVert c 1 :=
      cycleVert_ne_of_sub hc (by omega) (by omega)
    have hsub : {cycleVert c (-1), cycleVert c 1} ⊆ Q.neighborFinset (cycleVert c 0) := by
      intro Z hZ; rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp hZ with rfl | hZ'
      · simpa using (adj_cycleVert_add_one hc (-1)).symm
      · rw [Finset.mem_singleton.mp hZ']; simpa using adj_cycleVert_add_one hc 0
    have hsum := Finset.sum_sdiff hsub (f := classWeight G)
    rw [Finset.sum_pair hm1_ne, hall_w (-1), hall_w 1,
      sum_neighborFinset_classWeight_eq hreg] at hsum
    by_contra h0
    have hemp : O 0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    dsimp only [O] at hemp
    rw [show (0 - 1 : ℤ) = -1 by omega, show (0 + 1 : ℤ) = 1 by omega] at hemp
    rw [hemp, Finset.sum_empty] at hsum; omega
  obtain ⟨Z, hZ⟩ := hO0_ne
  have hZ0 : Q.Adj Z (cycleVert c 0) :=
    ((mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hZ).1).symm
  have hZ1 : Q.Adj (cycleVert c 1) Z := by
    rw [← hO_one] at hZ; exact (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hZ).1
  let w₃ := Walk.cons hZ0
    (Walk.cons (by simpa using adj_cycleVert_add_one hc 0) (Walk.cons hZ1 Walk.nil))
  have h3le : c.length ≤ w₃.length := hclen ▸ w₃.oddGirth_le_length_of_odd
    (by simp only [w₃, Walk.length_cons, Walk.length_nil]; decide)
  simp only [w₃, Walk.length_cons, Walk.length_nil] at h3le; omega

private lemma clean_endpoint_case_one_contradiction (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hreg : G.IsRegularOfDegree Δ)
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (hexS : ∃ S : FalseTwinClass G, classWeight G S = 1)
    (hAll : ∀ S Y : FalseTwinClass G, classWeight G S = 1 → (quotientGraph G).Adj S Y →
      quotientDeficit G Δ S Y = Δ - 1) :
    False := by
  let Q := quotientGraph G
  obtain ⟨a, c, hc, hclen, hcodd, ha_w⟩ := case_one_min_walk_zero G hreg hconn hnb hexS hAll
  have hℓ3 : 3 ≤ c.length := hc.three_le_length
  have hw0 : classWeight G (cycleVert c 0) = 1 := (cycleVert_zero hc).symm ▸ ha_w
  have hprop : ∀ {S Y}, classWeight G S = 1 → Q.Adj S Y →
      quotientCommonEdgeCount G S Y = 0 ∧
        ∀ P ∈ Q.neighborFinset Y \ {S},
          (∃ Z, Q.neighborFinset P \ Q.neighborFinset S = {Z}) ∧
          (∃ Z', Q.neighborFinset S \ Q.neighborFinset P = {Z'}) := by
    intro S Y hS hSY
    have hcl := cl_propagation G hreg hS hSY (hAll _ _ hS hSY)
    exact ⟨hcl.1, fun P hP ↦ let ⟨_, ⟨Z, hz, _⟩, ⟨Z', hz', _⟩⟩ := hcl.2 P hP; ⟨⟨Z, hz⟩, ⟨Z', hz'⟩⟩⟩
  have hprop1 : ∀ {S Y}, classWeight G S = 1 → Q.Adj S Y →
      ∀ P ∈ Q.neighborFinset Y \ {S},
        ∃ Z', Q.neighborFinset S \ Q.neighborFinset P = {Z'} ∧ classWeight G Z' = 1 :=
    fun hS hSY P hP ↦ ((cl_propagation G hreg hS hSY (hAll _ _ hS hSY)).2 P hP).2.2
  have hstep_w : ∀ i : ℤ, classWeight G (cycleVert c i) = 1 →
      classWeight G (cycleVert c (i + 1)) = 1 := by
    intro i hi
    have hi_adj : Q.Adj (cycleVert c i) (cycleVert c (i - 1)) := by
      simpa using (adj_cycleVert_add_one hc (i - 1)).symm
    have hm1_m2 : Q.Adj (cycleVert c (i - 1)) (cycleVert c (i - 2)) := by
      simpa [show (i - 2 + 1 : ℤ) = i - 1 by omega] using (adj_cycleVert_add_one hc (i - 2)).symm
    have hm2_ne : cycleVert c (i - 2) ≠ cycleVert c i :=
      cycleVert_ne_of_sub hc (by omega) (by omega)
    obtain ⟨Z', hdiff', hZ'⟩ := hprop1 hi hi_adj (cycleVert c (i - 2))
      (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hm1_m2,
        Finset.notMem_singleton.mpr hm2_ne⟩)
    have hnot_adj : ¬ Q.Adj (cycleVert c (i - 2)) (cycleVert c (i + 1)) := by
      rcases (show c.length = 3 ∨ 5 ≤ c.length by rcases hcodd with ⟨k, hk⟩; omega) with h3 | h5
      · have heq : cycleVert c (i + 1) = cycleVert c (i - 2) := by
          rw [cycleVert_eq_iff hc, h3]; omega
        rw [heq]; exact Q.loopless.irrefl _
      · have h3eq : cycleVert c (i + 1) = cycleVert c ((i - 2) + 3) :=
          congrArg (cycleVert c) (by omega)
        rw [h3eq]
        exact oddGirth_cycle_no_chord_three hc hclen hcodd h5 (i - 2)
    have hp1_mem : cycleVert c (i + 1) ∈
        Q.neighborFinset (cycleVert c i) \ Q.neighborFinset (cycleVert c (i - 2)) :=
      Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (adj_cycleVert_add_one hc i),
        fun h ↦ hnot_adj ((mem_neighborFinset _ _ _).mp h)⟩
    rw [hdiff', Finset.mem_singleton] at hp1_mem
    exact hp1_mem ▸ hZ'
  have hnat_w : ∀ n : ℕ, classWeight G (cycleVert c n) = 1 := by
    intro n; induction n with
    | zero => simpa using hw0
    | succ n ih => exact hstep_w n (by simpa using ih)
  have hall_w : ∀ i : ℤ, classWeight G (cycleVert c i) = 1 := by
    intro i
    have hi : cycleVert c i = cycleVert c ((i % (c.length : ℤ)).toNat : ℤ) := by
      rw [cycleVert_eq_iff hc]
      have hpos : (0 : ℤ) < c.length := by omega
      have h1 := Int.emod_nonneg i hpos.ne'
      rw [Int.ofNat_toNat, max_eq_left h1, Int.emod_emod]
    exact hi ▸ hnat_w _
  rcases (show c.length = 3 ∨ 5 ≤ c.length by rcases hcodd with ⟨k, hk⟩; omega) with h3 | h5
  · exact case_one_length_three_false G hΔ hreg hc h3 hall_w hprop
  · exact case_one_length_ge_five_false G hΔ hreg hc hclen hcodd h5 hall_w hprop

/-- Clean endpoint theorem: in any finite connected nonbipartite $\Delta$-regular simple graph
with $\Delta \ge 3$, there exist adjacent vertices `u` and `v` with `Δ ≤ edgeDeficit G Δ u v`
such that every `x ∈ G.neighborFinset u \ {v}` satisfies `Δ - 1 ≤ edgeDeficit G Δ u x`. -/
theorem thm_clean_endpoint (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (hreg : G.IsRegularOfDegree Δ) :
    ∃ u v : V, G.Adj u v ∧ Δ ≤ edgeDeficit G Δ u v ∧
      ∀ x ∈ G.neighborFinset u \ {v}, Δ - 1 ≤ edgeDeficit G Δ u x := by
  have : Nonempty V := hconn.nonempty
  have hQne : (Finset.univ : Finset (FalseTwinClass G)).Nonempty :=
    ⟨⟦Classical.arbitrary V⟧, Finset.mem_univ _⟩
  obtain ⟨X₀, _, hm_eq⟩ := Finset.exists_mem_eq_inf' hQne (classWeight G)
  have hm_le : ∀ Z : FalseTwinClass G, classWeight G X₀ ≤ classWeight G Z := fun Z ↦ by
    rw [← hm_eq]; exact Finset.inf'_le (classWeight G) (Finset.mem_univ Z)
  have hm_pos : 1 ≤ classWeight G X₀ := classWeight_pos G X₀
  by_cases h2 : 2 ≤ classWeight G X₀
  · exact clean_endpoint_case_ge_two G hreg hnb hm_le h2
  · have hm1 : classWeight G X₀ = 1 := by omega
    by_contra hnone
    have hAll : ∀ S Y : FalseTwinClass G, classWeight G S = 1 → (quotientGraph G).Adj S Y →
        quotientDeficit G Δ S Y = Δ - 1 := by
      intro S Y hS hSY
      have hge := (basic_D_bound hreg hSY).2
      rw [hS] at hge
      have hlt : quotientDeficit G Δ S Y < Δ := by
        by_contra! hD
        exact hnone (clean_endpoint_of_quotient G hSY hD fun Z hZ ↦ by
          have hb := (basic_D_bound hreg ((mem_neighborFinset _ _ _).mp hZ)).2
          rwa [hS] at hb)
      omega
    exact clean_endpoint_case_one_contradiction G hΔ hreg hconn hnb ⟨X₀, hm1⟩ hAll

end CleanEndpoint

end Papers.arxiv_2609_02845

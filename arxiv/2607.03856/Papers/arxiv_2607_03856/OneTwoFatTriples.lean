module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zian Chen, Jinghua Deng, "The exact
   generalized Turán number for \(C_6\) in \(C_8\)-free graphs", arXiv:2607.03856,
   https://arxiv.org/abs/2607.03856. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03856.CodegreeDecomposition
public import PaperLib.Combinatorics.ExtremalGraphTheory.OctagonFourCycle

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Codegree Budget and One- or Two-Fat Triples in `C_8`-Free Graphs

This module formalizes Section 2.2 (One or two fat pairs) of Zian Chen and Jinghua Deng,
"The exact generalized Turán number for $C_6$ in $C_8$-free graphs" (`arXiv:2607.03856`),
establishing the linear codegree budget over fat edges (Lemma 2.5),
the non-fat pair product estimate (Equation (4)), and the $O_K(\rho n^3) +
O_{K,\rho}(n^2)$ bounds on six-cycles charged to 2-fat and 1-fat triples (Lemma 2.6).

## Main declarations

* `Papers.arxiv_2607_03856.sum_fat_edge_codegree_offDiag_eq_two_mul`: exact factor-of-two
  relation between the ordered off-diagonal fat-edge codegree sum and the unordered `Sym2`
  edge sum.
* `Papers.arxiv_2607_03856.exists_sum_fat_edge_codegree_le`,
  `exists_sum_fat_edgeFinset_codegree_le`: Lemma 2.5, bounding $\sum_{e \in E(\tilde{G}_{\rho
  n})} d_G(e) \le
  3n + O_\rho(1)$ (and $6n + O_\rho(1)$ for ordered pairs).
* `exists_sum_two_fat_chargedCount_le`: first part of Lemma 2.6, bounding the total charge on
  2-fat triples by
  $36 \rho n^3 + O_\rho(n^2)$.
* `Papers.arxiv_2607_03856.sum_mul_pairCodegree_lt_le`: Equation (4),
  bounding $\sum_{\omega_0 \notin \{v_1, v_2\},\, p_{\omega_0}, q_{\omega_0} < \rho n}
  p_{\omega_0} q_{\omega_0} \le (K + 1) \rho n^2$ for $K \ge 10$ and $0 < \rho \le 1$.
* `exists_sum_one_fat_chargedCount_le`: second part of Lemma 2.6, bounding the total charge on
  1-fat triples by
  $3(K + 1) \rho n^3 + O_{K,\rho}(n^2)$.

## Source correspondence

Corresponds to Section 2.2 (`\subsection{One or two fat pairs}`, lines 309–428) of
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`):
Lemma 2.5, Equation (4), and Lemma 2.6. Verified under the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset

/-! ### 1. Linear Codegree Budget over Fat Edges (`lem:linear-budget`) -/

section LinearFatBudget

private lemma exists_card_edgeFinset_fatGraph_le.{u} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (cycleGraph 8).Free G →
      #(fatGraph G (ρ * Fintype.card V)).edgeFinset ≤ M := by
  obtain ⟨C₂, hC₂_pos, hsq⟩ := exists_sum_sq_codegree_le_of_free_cycleGraph_eight.{u}
  refine ⟨Nat.ceil (C₂ / (2 * ρ ^ 2)), fun {V} _ _ G _ hfree ↦ ?_⟩
  have hsq' : ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 ≤
      C₂ * (Fintype.card V : ℝ) ^ 2 := by
    simpa only [card_neighborFinset_inter_eq_pairCodegree] using hsq G hfree
  have hedge := card_edgeFinset_fatGraph_le_of_sum_sq_codegree G hρ hC₂_pos.le hsq'
  have hceil : C₂ / (2 * ρ ^ 2) ≤ (Nat.ceil (C₂ / (2 * ρ ^ 2)) : ℝ) := Nat.le_ceil _
  exact_mod_cast hedge.trans hceil

private lemma sum_fat_edge_codegree_eq_two_mul_sum_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) :
    ∑ p ∈ Finset.univ.offDiag.filter (fun p ↦ (fatGraph G L).Adj p.1 p.2),
      pairCodegree G p.1 p.2 =
      ∑ x : V, 2 * #((fatGraph G L).induce (G.neighborFinset x : Set V)).edgeFinset := by
  let F := fatGraph G L
  let Eord := Finset.univ.offDiag.filter (fun p : V × V ↦ F.Adj p.1 p.2)
  have h1 : ∀ p ∈ Eord, pairCodegree G p.1 p.2 =
      ∑ x : V, if x ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
    intro p _
    rw [pairCodegree_def, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc ∑ p ∈ Eord, pairCodegree G p.1 p.2
      = ∑ p ∈ Eord, ∑ x : V, if x ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 :=
        Finset.sum_congr rfl h1
    _ = ∑ x : V, ∑ p ∈ Eord, if x ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ x : V, 2 * #(F.induce (G.neighborFinset x : Set V)).edgeFinset := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        let Fx := F.induce (G.neighborFinset x : Set V)
        rw [← Fx.sum_degrees_eq_twice_card_edges]
        have hdeg : ∀ u' : G.neighborFinset x,
            Fx.degree u' = #(Eord.filter fun p ↦ p.1 = u'.1 ∧ x ∈ G.neighborFinset p.2) := by
          intro u'
          rw [← Fx.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun v' _ ↦ (u'.1, v'.1)) ?_ ?_ ?_
          · intro v' hv'
            have hadj : F.Adj u'.1 v'.1 := by simpa [Fx, mem_neighborFinset] using hv'
            have hmem_eord : (u'.1, v'.1) ∈ Eord :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, F.ne_of_adj hadj⟩,
                  hadj⟩
            have hmem_x : x ∈ G.neighborFinset v'.1 := by
              rw [G.mem_neighborFinset, G.adj_comm, ← G.mem_neighborFinset]
              exact v'.2
            exact Finset.mem_filter.mpr ⟨hmem_eord, rfl, hmem_x⟩
          · intro v₁ _ v₂ _ h
            exact Subtype.ext (Prod.mk.inj h).2
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hp_eord, hp1, hxp2⟩
            have hadj : F.Adj p.1 p.2 := (Finset.mem_filter.mp hp_eord).2
            have hp2x : p.2 ∈ G.neighborFinset x := by
              rw [G.mem_neighborFinset, G.adj_comm, ← G.mem_neighborFinset]
              exact hxp2
            refine ⟨⟨p.2, hp2x⟩, ?_, Prod.ext hp1.symm rfl⟩
            simpa [Fx, mem_neighborFinset, hp1] using hadj
        calc (∑ p ∈ Eord, if x ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0)
            = #(Eord.filter fun p ↦ x ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2) := by
              rw [Finset.card_filter]
          _ = ∑ u' : G.neighborFinset x,
                #(Eord.filter fun p ↦ p.1 = u'.1 ∧ x ∈ G.neighborFinset p.2) := by
              rw [← Finset.card_biUnion]
              · congr 1
                ext p
                simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_biUnion,
                  Finset.mem_univ, true_and, Subtype.exists, G.mem_neighborFinset]
                constructor
                · rintro ⟨hp, hx1, hx2⟩
                  exact ⟨p.1, hx1.symm, hp, rfl, hx2⟩
                · rintro ⟨u, hxu, hp, rfl, hx2⟩
                  exact ⟨hp, hxu.symm, hx2⟩
              · intro u₁ _ u₂ _ hne
                refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
                have h1' := (Finset.mem_filter.mp hp₁).2.1
                have h2' := (Finset.mem_filter.mp hp₂).2.1
                exact hne (Subtype.ext (h1'.symm.trans h2'))
          _ = ∑ u' : G.neighborFinset x, Fx.degree u' := by
              simp_rw [← hdeg]

private lemma card_active_le_two_mul_edges {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] :
    #(Finset.univ.filter fun v : V ↦ 1 ≤ F.degree v) ≤ 2 * #F.edgeFinset := by
  let Vstar := Finset.univ.filter fun v : V ↦ 1 ≤ F.degree v
  calc #Vstar
      = ∑ _ ∈ Vstar, 1 := by simp
    _ ≤ ∑ v ∈ Vstar, F.degree v :=
        Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : V, F.degree v :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ Vstar)
    _ = 2 * #F.edgeFinset := F.sum_degrees_eq_twice_card_edges

private lemma card_induce_neighborFinset_le_edges {V : Type*} [Fintype V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj] (x : V) :
    #(F.induce (G.neighborFinset x : Set V)).edgeFinset ≤ #F.edgeFinset := by
  refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      change s(a.1, b.1) ∈ F.edgeFinset
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
      rw [SimpleGraph.mem_edgeFinset]
      exact he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h

private lemma card_induce_neighborFinset_le_three_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj] (x : V)
    (hcard : #((Finset.univ.filter fun v : V ↦ 1 ≤ F.degree v) ∩ G.neighborFinset x) ≤ 3) :
    #(F.induce (G.neighborFinset x : Set V)).edgeFinset ≤ 3 := by
  set Vstar := Finset.univ.filter fun v : V ↦ 1 ≤ F.degree v
  set Sx := Vstar ∩ G.neighborFinset x
  set Fx := F.induce (G.neighborFinset x : Set V)
  have hdeg_le : ∀ u' : G.neighborFinset x,
      Fx.degree u' ≤ if u'.1 ∈ Sx then #Sx - 1 else 0 := by
    intro u'
    by_cases hu' : u'.1 ∈ Sx
    · simp only [hu', ↓reduceIte]
      rw [← Fx.card_neighborFinset_eq_degree]
      refine (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans_eq
        (Finset.card_erase_of_mem hu')
      intro v' hv'
      have hadj : F.Adj u'.1 v'.1 := by simpa [Fx, mem_neighborFinset] using hv'
      have hv_deg : 1 ≤ F.degree v'.1 := by
        rw [← F.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u'.1, (F.mem_neighborFinset _ _).mpr hadj.symm⟩
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨(F.ne_of_adj hadj).symm, Finset.mem_inter.mpr ⟨?_, v'.2⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_deg⟩
    · simp only [hu', ↓reduceIte]
      have hnot_vstar : u'.1 ∉ Vstar := fun hv ↦ hu' (Finset.mem_inter.mpr ⟨hv, u'.2⟩)
      have hdeg0 : F.degree u'.1 = 0 := by
        simp only [Vstar, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_vstar
        omega
      rw [Nat.le_zero, ← Fx.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro v' hv'
      have hadj : F.Adj u'.1 v'.1 := by simpa [Fx, mem_neighborFinset] using hv'
      have hpos : 0 < F.degree u'.1 := by
        rw [← F.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v'.1, (F.mem_neighborFinset _ _).mpr hadj⟩
      omega
  have h2e : 2 * #Fx.edgeFinset ≤ #Sx * (#Sx - 1) := by
    calc 2 * #Fx.edgeFinset
        = ∑ u' : G.neighborFinset x, Fx.degree u' := Fx.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ u' : G.neighborFinset x, (if u'.1 ∈ Sx then #Sx - 1 else 0) :=
          Finset.sum_le_sum fun u' _ ↦ hdeg_le u'
      _ = ∑ u ∈ G.neighborFinset x, (if u ∈ Sx then #Sx - 1 else 0) :=
          Finset.sum_coe_sort (G.neighborFinset x) (fun u ↦ if u ∈ Sx then #Sx - 1 else 0)
      _ = #(G.neighborFinset x |>.filter fun u ↦ u ∈ Sx) * (#Sx - 1) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      _ ≤ #Sx * (#Sx - 1) := by
          refine Nat.mul_le_mul_right _ (Finset.card_le_card fun u hu ↦ ?_)
          exact (Finset.mem_filter.mp hu).2
  have hprod_le : #Sx * (#Sx - 1) ≤ 6 := by
    have hSx3 : #Sx ≤ 3 := hcard
    rcases Nat.eq_zero_or_pos #Sx with h0 | hpos
    · simp [h0]
    · have : #Sx - 1 ≤ 2 := by omega
      exact Nat.mul_le_mul hSx3 this
  change #Fx.edgeFinset ≤ 3
  omega

private lemma card_high_local_edges_le {V : Type*} [Fintype V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (hfree : (cycleGraph 8).Free G) {M : ℕ} (hM : #F.edgeFinset ≤ M) :
    #(Finset.univ.filter fun x : V ↦
      4 ≤ #(F.induce (G.neighborFinset x : Set V)).edgeFinset) ≤
      3 * (2 * M).choose 4 := by
  classical
  set Vstar := Finset.univ.filter fun v : V ↦ 1 ≤ F.degree v
  set X := Finset.univ.filter fun x : V ↦
    4 ≤ #(F.induce (G.neighborFinset x : Set V)).edgeFinset
  let C : Finset V → Finset V := fun T ↦
    Finset.univ.filter fun x : V ↦ ∀ v ∈ T, x ∈ G.neighborFinset v
  have hcover : X ⊆ (Vstar.powersetCard 4).biUnion C := by
    intro x hx
    have h4 : 4 ≤ #(F.induce (G.neighborFinset x : Set V)).edgeFinset :=
      (Finset.mem_filter.mp hx).2
    have hSx : 4 ≤ #(Vstar ∩ G.neighborFinset x) := by
      by_contra hlt
      have hlt' : #((Finset.univ.filter fun v : V ↦ 1 ≤ F.degree v) ∩ G.neighborFinset x) ≤ 3 := by
        dsimp [Vstar] at hlt
        omega
      exact absurd (card_induce_neighborFinset_le_three_of_card_le F G x hlt') (by omega)
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hSx
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨hT_sub.trans Finset.inter_subset_left, hT_card⟩, ?_⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v hv
    simpa only [G.mem_neighborFinset, G.adj_comm] using (Finset.mem_inter.mp (hT_sub hv)).2
  have hC_le : ∀ T ∈ Vstar.powersetCard 4, #(C T) ≤ 3 := by
    intro T hT
    have hT4 : #T = 4 := (Finset.mem_powersetCard.mp hT).2
    obtain ⟨x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, rfl⟩ := Finset.card_eq_four.mp hT4
    have hsub : C {x₁, x₂, x₃, x₄} ⊆
        G.neighborFinset x₁ ∩ G.neighborFinset x₂ ∩
          G.neighborFinset x₃ ∩ G.neighborFinset x₄ := by
      intro x hx
      have hall := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_inter]
      exact ⟨⟨⟨hall x₁ (by simp), hall x₂ (by simp)⟩, hall x₃ (by simp)⟩, hall x₄ (by simp)⟩
    exact (Finset.card_le_card hsub).trans
      (card_commonNeighbors_four_le_three hfree h12 h13 h14 h23 h24 h34)
  have hVstar_le : #Vstar ≤ 2 * M :=
    (card_active_le_two_mul_edges F).trans (Nat.mul_le_mul_left 2 hM)
  calc #X
      ≤ #((Vstar.powersetCard 4).biUnion C) := Finset.card_le_card hcover
    _ ≤ ∑ T ∈ Vstar.powersetCard 4, #(C T) := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Vstar.powersetCard 4, 3 := Finset.sum_le_sum hC_le
    _ = #(Vstar.powersetCard 4) * 3 := by simp
    _ = (#Vstar).choose 4 * 3 := by rw [Finset.card_powersetCard]
    _ ≤ (2 * M).choose 4 * 3 := Nat.mul_le_mul_right 3 (Nat.choose_le_choose 4 hVstar_le)
    _ = 3 * (2 * M).choose 4 := by ring

/-- Exact factor-of-two relation between the ordered off-diagonal fat-edge codegree sum and the
unordered `Sym2` edge sum over `(fatGraph G L).edgeFinset`. -/
theorem sum_fat_edge_codegree_offDiag_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) :
    ∑ p ∈ Finset.univ.offDiag.filter (fun p ↦ (fatGraph G L).Adj p.1 p.2),
      (pairCodegree G p.1 p.2 : ℝ) =
      2 * ∑ e ∈ (fatGraph G L).edgeFinset,
        ((Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e : ℕ) : ℝ) := by
  let F := fatGraph G L
  let Eord := Finset.univ.offDiag.filter (fun p : V × V ↦ F.Adj p.1 p.2)
  let f : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hmaps : ∀ p ∈ Eord, f p ∈ F.edgeFinset := by
    intro p hp
    exact F.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  have hfib : ∀ e ∈ F.edgeFinset,
      ∑ p ∈ Eord.filter (fun p ↦ f p = e), (pairCodegree G p.1 p.2 : ℝ) =
        2 * ((Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e : ℕ) : ℝ) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : F.Adj u v := F.mem_edgeFinset.mp he
      have huv : u ≠ v := F.ne_of_adj hadj
      have hset : Eord.filter (fun p ↦ f p = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Eord, f, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨huv, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨huv.symm, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      have hne_pair : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.mk.inj h).1
      rw [hset, Finset.sum_pair hne_pair, Sym2.lift_mk, pairCodegree_comm G v u]
      ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  exact Finset.sum_congr rfl hfib

/-- **Lemma 2.5 (`lem:linear-budget`, ordered form)**: for every $\rho > 0$, there exists
$C_\rho > 0$ such that every finite $C_8$-free graph $G$ on $n$ vertices satisfies
$\sum_{(u,v) \in E^{\mathrm{ord}}(\tilde{G}_{\rho n})} d_G(u, v) \le 6n + C_\rho$. -/
theorem exists_sum_fat_edge_codegree_le.{u} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Cρ : ℝ, 0 < Cρ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        ∑ p ∈ Finset.univ.offDiag.filter
            (fun p ↦ (fatGraph G (ρ * Fintype.card V)).Adj p.1 p.2),
          (pairCodegree G p.1 p.2 : ℝ) ≤
          6 * (Fintype.card V : ℝ) + Cρ := by
  obtain ⟨M, hM_all⟩ := exists_card_edgeFinset_fatGraph_le.{u} hρ
  let C_nat : ℕ := 3 * (2 * M).choose 4 * (2 * M)
  refine ⟨max 1 (C_nat : ℝ), by positivity, fun {V} _ _ G _ hfree ↦ ?_⟩
  let F := fatGraph G (ρ * Fintype.card V)
  let X := Finset.univ.filter fun x : V ↦
    4 ≤ #(F.induce (G.neighborFinset x : Set V)).edgeFinset
  have hM : #F.edgeFinset ≤ M := hM_all G hfree
  have hX_le : #X ≤ 3 * (2 * M).choose 4 := card_high_local_edges_le F G hfree hM
  have hnat :
      ∑ p ∈ Finset.univ.offDiag.filter (fun p ↦ F.Adj p.1 p.2), pairCodegree G p.1 p.2 ≤
        6 * Fintype.card V + C_nat := by
    rw [sum_fat_edge_codegree_eq_two_mul_sum_induce,
      ← Finset.sum_sdiff (Finset.subset_univ X)]
    have hlow :
        ∑ x ∈ Finset.univ \ X, 2 * #(F.induce (G.neighborFinset x : Set V)).edgeFinset ≤
          6 * Fintype.card V := by
      calc ∑ x ∈ Finset.univ \ X, 2 * #(F.induce (G.neighborFinset x : Set V)).edgeFinset
          ≤ ∑ _ ∈ Finset.univ \ X, 6 := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hnot : ¬ 4 ≤ #(F.induce (G.neighborFinset x : Set V)).edgeFinset := by
              have hmem := (Finset.mem_sdiff.mp hx).2
              simpa [X] using hmem
            omega
        _ = #(Finset.univ \ X) * 6 := by simp
        _ ≤ Fintype.card V * 6 := Nat.mul_le_mul_right 6 (Finset.card_le_univ _)
        _ = 6 * Fintype.card V := by ring
    have hhigh :
        ∑ x ∈ X, 2 * #(F.induce (G.neighborFinset x : Set V)).edgeFinset ≤ C_nat := by
      calc ∑ x ∈ X, 2 * #(F.induce (G.neighborFinset x : Set V)).edgeFinset
          ≤ ∑ _ ∈ X, 2 * M :=
            Finset.sum_le_sum fun x _ ↦
              Nat.mul_le_mul_left 2 ((card_induce_neighborFinset_le_edges F G x).trans hM)
        _ = #X * (2 * M) := by simp
        _ ≤ 3 * (2 * M).choose 4 * (2 * M) := Nat.mul_le_mul_right _ hX_le
        _ = C_nat := rfl
    exact Nat.add_le_add hlow hhigh
  have hcast :
      (∑ p ∈ Finset.univ.offDiag.filter (fun p ↦ F.Adj p.1 p.2),
        (pairCodegree G p.1 p.2 : ℝ)) ≤
        6 * (Fintype.card V : ℝ) + (C_nat : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa [Nat.cast_sum] using h
  linarith [le_max_right (1 : ℝ) (C_nat : ℝ)]

/-- **Lemma 2.5 (`lem:linear-budget`, unordered `Sym2` edge form)**: for every $\rho > 0$, there
exists $C_\rho > 0$ such that every finite $C_8$-free graph $G$ on $n$ vertices satisfies
$\sum_{e \in E(\tilde{G}_{\rho n})} d_G(e) \le 3n + C_\rho / 2$. -/
theorem exists_sum_fat_edgeFinset_codegree_le.{u} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Cρ : ℝ, 0 < Cρ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        ∑ e ∈ (fatGraph G (ρ * Fintype.card V)).edgeFinset,
          ((Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e : ℕ) : ℝ) ≤
          3 * (Fintype.card V : ℝ) + Cρ / 2 := by
  obtain ⟨Cρ, hCρ, hord⟩ := exists_sum_fat_edge_codegree_le.{u} hρ
  refine ⟨Cρ, hCρ, fun {V} _ _ G _ hfree ↦ ?_⟩
  have h2 := hord G hfree
  rw [sum_fat_edge_codegree_offDiag_eq_two_mul] at h2
  linarith

end LinearFatBudget

/-! ### 2. Total Charge on Two-Fat Triples (`lem:one-two-fat`, part 1) -/

section TwoFatTriples

private lemma two_fat_triple_decomp {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℝ} {T : Finset V}
    (h2fat : IsIFat G L T 2) :
    ∃ p₁ ∈ Finset.univ.offDiag.filter (fun p ↦ (fatGraph G L).Adj p.1 p.2),
      ∃ p₂ ∈ Finset.univ.offDiag.filter (fun p ↦ (fatGraph G L).Adj p.1 p.2),
        T = {p₁.1, p₁.2, p₂.2} ∧
        (chargedCount G T : ℝ) ≤
          L * ((pairCodegree G p₁.1 p₁.2 : ℝ) * (pairCodegree G p₂.1 p₂.2 : ℝ)) := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp h2fat.1
  have hprod : (chargedCount G {u, v, w} : ℝ) ≤
      (pairCodegree G u v : ℝ) * (pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ) := by
    have hnat : (chargedCount G {u, v, w} : ℝ) ≤ (tripleProdCodegree G {u, v, w} : ℝ) := by
      exact_mod_cast chargedCount_le_tripleProdCodegree G {u, v, w}
    rw [tripleProdCodegree_eq_of_triple G huv hvw huw.symm] at hnat
    simpa [Nat.cast_mul] using hnat
  have hcases := (isIFat_two_triple_iff G L huv hvw huw.symm).mp h2fat
  rcases hcases with ⟨huv', hvw', hwu'⟩ | ⟨huv', hvw', hwu'⟩ | ⟨huv', hvw', hwu'⟩
  · refine ⟨(v, u), ?_, (v, w), ?_, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨huv.symm, huv'.symm⟩
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨hvw, hvw'⟩
    · ext x; simp [or_left_comm]
    · have hwu_lt : (pairCodegree G w u : ℝ) ≤ L := by
        by_contra hgt
        push Not at hgt
        exact hwu' (fatGraph_adj_iff_pairCodegree.mpr ⟨huw.symm, hgt.le⟩)
      rw [pairCodegree_comm G v u]
      have hc0 : (0 : ℝ) ≤ (pairCodegree G u v : ℝ) * (pairCodegree G v w : ℝ) := by positivity
      calc (chargedCount G {u, v, w} : ℝ)
          ≤ (pairCodegree G u v : ℝ) * (pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ) := hprod
        _ ≤ (pairCodegree G u v : ℝ) * (pairCodegree G v w : ℝ) * L :=
            mul_le_mul_of_nonneg_left hwu_lt hc0
        _ = L * ((pairCodegree G u v : ℝ) * (pairCodegree G v w : ℝ)) := by ring
  · refine ⟨(u, v), ?_, (u, w), ?_, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨huv, huv'⟩
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨huw, hwu'.symm⟩
    · rfl
    · have hvw_lt : (pairCodegree G v w : ℝ) ≤ L := by
        by_contra hgt
        push Not at hgt
        exact hvw' (fatGraph_adj_iff_pairCodegree.mpr ⟨hvw, hgt.le⟩)
      rw [pairCodegree_comm G u w]
      have hc0 : (0 : ℝ) ≤ (pairCodegree G u v : ℝ) * (pairCodegree G w u : ℝ) := by positivity
      calc (chargedCount G {u, v, w} : ℝ)
          ≤ (pairCodegree G u v : ℝ) * (pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ) := hprod
        _ = ((pairCodegree G u v : ℝ) * (pairCodegree G w u : ℝ)) * (pairCodegree G v w : ℝ) := by
            ring
        _ ≤ ((pairCodegree G u v : ℝ) * (pairCodegree G w u : ℝ)) * L :=
            mul_le_mul_of_nonneg_left hvw_lt hc0
        _ = L * ((pairCodegree G u v : ℝ) * (pairCodegree G w u : ℝ)) := by ring
  · refine ⟨(w, v), ?_, (w, u), ?_, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨hvw.symm, hvw'.symm⟩
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨huw.symm, hwu'⟩
    · ext x; simp [or_left_comm, or_comm]
    · have huv_lt : (pairCodegree G u v : ℝ) ≤ L := by
        by_contra hgt
        push Not at hgt
        exact huv' (fatGraph_adj_iff_pairCodegree.mpr ⟨huv, hgt.le⟩)
      rw [pairCodegree_comm G w v]
      have hc0 : (0 : ℝ) ≤ (pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ) := by positivity
      calc (chargedCount G {u, v, w} : ℝ)
          ≤ (pairCodegree G u v : ℝ) * (pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ) := hprod
        _ = ((pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ)) * (pairCodegree G u v : ℝ) := by
            ring
        _ ≤ ((pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ)) * L :=
            mul_le_mul_of_nonneg_left huv_lt hc0
        _ = L * ((pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ)) := by ring

/-- **Lemma 2.6 (`lem:one-two-fat`, 2-fat part)**: for every $\rho > 0$, there exists $C_\rho > 0$
such that every finite linearly ordered $C_8$-free graph $G$ on $n$ vertices satisfies
$\sum_{T\text{ 2-fat}} F^\#(T) \le 36 \rho n^3 + C_\rho n^2$. -/
theorem exists_sum_two_fat_chargedCount_le.{u} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Cρ : ℝ, 0 < Cρ ∧
      ∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
        [DecidablePred fun T ↦ IsIFat G (ρ * Fintype.card V) T 2],
        (cycleGraph 8).Free G →
        ∑ T ∈ (Finset.univ.powersetCard 3).filter
            (fun T ↦ IsIFat G (ρ * Fintype.card V) T 2),
          (chargedCount G T : ℝ) ≤
          36 * ρ * (Fintype.card V : ℝ) ^ 3 + Cρ * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_sum_fat_edge_codegree_le.{u} hρ
  refine ⟨12 * ρ * C₁ + ρ * C₁ ^ 2, by positivity, fun {V} _ _ G _ _ hfree ↦ ?_⟩
  let n : ℝ := Fintype.card V
  let L : ℝ := ρ * n
  let 𝒯₂ := (Finset.univ.powersetCard 3).filter (fun T ↦ IsIFat G L T 2)
  let Eord := Finset.univ.offDiag.filter (fun p : V × V ↦ (fatGraph G L).Adj p.1 p.2)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by positivity
  by_cases hn_zero : Fintype.card V = 0
  · have hemp : 𝒯₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      have hcard3 : #T = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      have hle0 : #T ≤ Fintype.card V := T.card_le_univ
      omega
    change ∑ T ∈ 𝒯₂, (chargedCount G T : ℝ) ≤ _
    rw [hemp, Finset.sum_empty]
    positivity
  · have hn_ge1 : (1 : ℝ) ≤ n := by
      change (1 : ℝ) ≤ (Fintype.card V : ℝ)
      exact_mod_cast Nat.pos_of_ne_zero hn_zero
    have hmap : ∀ T ∈ 𝒯₂,
        ∃ q ∈ Eord ×ˢ Eord,
          {q.1.1, q.1.2, q.2.2} = T ∧
          (chargedCount G T : ℝ) ≤
            L * ((pairCodegree G q.1.1 q.1.2 : ℝ) * (pairCodegree G q.2.1 q.2.2 : ℝ)) := by
      intro T hT
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl, hbd⟩ :=
        two_fat_triple_decomp G (Finset.mem_filter.mp hT).2
      exact ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl, hbd⟩
    choose φ hφ_mem hφ_eq hφ_bd using hmap
    let g : (V × V) × (V × V) → Finset V := fun q ↦ {q.1.1, q.1.2, q.2.2}
    let w : (V × V) × (V × V) → ℝ :=
      fun q ↦ L * ((pairCodegree G q.1.1 q.1.2 : ℝ) * (pairCodegree G q.2.1 q.2.2 : ℝ))
    have hw_nonneg : ∀ q, 0 ≤ w q := fun q ↦ by dsimp [w]; positivity
    have hsum_le :
        ∑ T ∈ 𝒯₂, (chargedCount G T : ℝ) ≤ ∑ q ∈ Eord ×ˢ Eord, w q := by
      calc ∑ T ∈ 𝒯₂, (chargedCount G T : ℝ)
          ≤ ∑ T ∈ 𝒯₂, ∑ q ∈ (Eord ×ˢ Eord).filter (fun q ↦ g q = T), w q := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            have hq₀ : φ T hT ∈ (Eord ×ˢ Eord).filter (fun q ↦ g q = T) :=
              Finset.mem_filter.mpr ⟨hφ_mem T hT, hφ_eq T hT⟩
            rw [← Finset.sum_erase_add _ _ hq₀]
            exact (hφ_bd T hT).trans
              (le_add_of_nonneg_left (Finset.sum_nonneg fun q _ ↦ hw_nonneg q))
        _ ≤ ∑ T ∈ 𝒯₂.attach.image (fun T ↦ g (φ T.1 T.2)),
              ∑ q ∈ (Eord ×ˢ Eord).filter (fun q ↦ g q = T), w q := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
              Finset.sum_nonneg fun q _ ↦ hw_nonneg q
            intro T hT
            exact Finset.mem_image.mpr ⟨⟨T, hT⟩, Finset.mem_attach _ _, hφ_eq T hT⟩
        _ ≤ ∑ T ∈ (Eord ×ˢ Eord).image g,
              ∑ q ∈ (Eord ×ˢ Eord).filter (fun q ↦ g q = T), w q := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
              Finset.sum_nonneg fun q _ ↦ hw_nonneg q
            intro T hT
            rcases Finset.mem_image.mp hT with ⟨⟨T₀, hT₀⟩, _, rfl⟩
            exact Finset.mem_image_of_mem g (hφ_mem T₀ hT₀)
        _ = ∑ q ∈ Eord ×ˢ Eord, w q :=
            Finset.sum_fiberwise_of_maps_to (fun _ h ↦ Finset.mem_image_of_mem g h) w
    have hprod_eq :
        (∑ q ∈ Eord ×ˢ Eord, w q) =
          L * (∑ p ∈ Eord, (pairCodegree G p.1 p.2 : ℝ)) ^ 2 := by
      dsimp only [w]
      rw [← Finset.mul_sum, Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hS_le : ∑ p ∈ Eord, (pairCodegree G p.1 p.2 : ℝ) ≤ 6 * n + C₁ := hlin G hfree
    have hS_sq :
        (∑ p ∈ Eord, (pairCodegree G p.1 p.2 : ℝ)) ^ 2 ≤ (6 * n + C₁) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hS_le 2
    have hn_le_n2 : n ≤ n ^ 2 := by nlinarith
    calc ∑ T ∈ 𝒯₂, (chargedCount G T : ℝ)
        ≤ L * (∑ p ∈ Eord, (pairCodegree G p.1 p.2 : ℝ)) ^ 2 := hsum_le.trans_eq hprod_eq
      _ ≤ L * (6 * n + C₁) ^ 2 := mul_le_mul_of_nonneg_left hS_sq hL0
      _ = 36 * ρ * n ^ 3 + 12 * ρ * C₁ * n ^ 2 + (ρ * C₁ ^ 2) * n := by dsimp [L]; ring
      _ ≤ 36 * ρ * n ^ 3 + 12 * ρ * C₁ * n ^ 2 + (ρ * C₁ ^ 2) * n ^ 2 := by
          have : (ρ * C₁ ^ 2) * n ≤ (ρ * C₁ ^ 2) * n ^ 2 :=
            mul_le_mul_of_nonneg_left hn_le_n2 (by positivity)
          linarith
      _ = 36 * ρ * n ^ 3 + (12 * ρ * C₁ + ρ * C₁ ^ 2) * n ^ 2 := by ring

end TwoFatTriples

/-! ### 3. Equation (4) (`eq:pq`) and Total Charge on One-Fat Triples (`lem:one-two-fat`, part 2) -/

section OneFatTriples

private lemma card_common_large_codegree_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {K : ℕ} (hK : 10 ≤ K) {v₁ v₂ : V} (hv : v₁ ≠ v₂) :
    #((Finset.univ \ {v₁, v₂}).filter
        fun ω₀ ↦ K ≤ pairCodegree G v₁ ω₀ ∧ K ≤ pairCodegree G v₂ ω₀) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨ω₁, hω₁, ω₂, hω₂, hne⟩ := Finset.one_lt_card.mp hgt
  rcases Finset.mem_filter.mp hω₁ with ⟨hω₁_not, h1a, h1b⟩
  rcases Finset.mem_filter.mp hω₂ with ⟨hω₂_not, h2a, h2b⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hω₁_not hω₂_not
  have h1v₁ : ω₁ ≠ v₁ := hω₁_not.1
  have h1v₂ : ω₁ ≠ v₂ := hω₁_not.2
  have h2v₁ : ω₂ ≠ v₁ := hω₂_not.1
  have h2v₂ : ω₂ ≠ v₂ := hω₂_not.2
  let x : Fin 4 → V := fun i ↦ match i with
    | 0 => v₁
    | 1 => ω₁
    | 2 => v₂
    | 3 => ω₂
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [x] at hij <;>
      first
      | rfl
      | exact absurd hij hv
      | exact absurd hij hv.symm
      | exact absurd hij hne
      | exact absurd hij hne.symm
      | exact absurd hij h1v₁
      | exact absurd hij h1v₁.symm
      | exact absurd hij h1v₂
      | exact absurd hij h1v₂.symm
      | exact absurd hij h2v₁
      | exact absurd hij h2v₁.symm
      | exact absurd hij h2v₂
      | exact absurd hij h2v₂.symm
  have hadj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j →
      (G.codegreeGraph 10).Adj (x i) (x j) := by
    intro i j hij
    have hstep : ∀ a b : V, a ≠ b → 10 ≤ pairCodegree G a b →
        (G.codegreeGraph 10).Adj a b := by
      intro a b hab h10
      rw [codegreeGraph_adj, ncard_commonNeighbors_eq_card_neighborFinset_inter,
        card_neighborFinset_inter_eq_pairCodegree]
      exact ⟨hab, h10⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;> try contradiction
    · exact hstep v₁ ω₁ h1v₁.symm (by omega)
    · exact hstep v₁ ω₂ h2v₁.symm (by omega)
    · exact hstep ω₁ v₁ h1v₁ (by rw [pairCodegree_comm]; omega)
    · exact hstep ω₁ v₂ h1v₂ (by rw [pairCodegree_comm]; omega)
    · exact hstep v₂ ω₁ h1v₂.symm (by omega)
    · exact hstep v₂ ω₂ h2v₂.symm (by omega)
    · exact hstep ω₂ v₁ h2v₁ (by rw [pairCodegree_comm]; omega)
    · exact hstep ω₂ v₂ h2v₂ (by rw [pairCodegree_comm]; omega)
  exact SimpleGraph.free_cycleGraph_four_codegreeGraph hfree (by omega : 8 ≤ 10)
    ⟨⟨x, hadj⟩, hx_inj⟩

/-- **Equation (4) (`eq:pq`)**: for $K \ge 10$, $0 < \rho \le 1$, and distinct vertices
$v_1 \ne v_2$ in a finite $C_8$-free graph $G$ on $n$ vertices,
$\sum_{\omega_0 \notin \{v_1, v_2\},\, d(v_1, \omega_0), d(v_2, \omega_0) < \rho n}
d(v_1, \omega_0) d(v_2, \omega_0) \le (K + 1) \rho n^2$. -/
theorem sum_mul_pairCodegree_lt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {K : ℕ} (hK : 10 ≤ K) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    {v₁ v₂ : V} (hv : v₁ ≠ v₂) :
    ∑ ω₀ ∈ (Finset.univ \ {v₁, v₂}).filter
        (fun ω₀ ↦ (pairCodegree G v₁ ω₀ : ℝ) < ρ * Fintype.card V ∧
          (pairCodegree G v₂ ω₀ : ℝ) < ρ * Fintype.card V),
      (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ) ≤
      ((K : ℝ) + 1) * ρ * (Fintype.card V : ℝ) ^ 2 := by
  let n : ℝ := Fintype.card V
  let S := (Finset.univ \ {v₁, v₂}).filter
    (fun ω₀ ↦ (pairCodegree G v₁ ω₀ : ℝ) < ρ * n ∧ (pairCodegree G v₂ ω₀ : ℝ) < ρ * n)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  rw [← Finset.sum_filter_add_sum_filter_not S
    (fun ω₀ ↦ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K)]
  have hsmall :
      ∑ ω₀ ∈ S.filter (fun ω₀ ↦ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K),
        (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ) ≤
        (K : ℝ) * ρ * n ^ 2 := by
    have hterm : ∀ ω₀ ∈ S.filter (fun ω₀ ↦ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K),
        (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ) ≤ (K : ℝ) * (ρ * n) := by
      intro ω₀ hω₀
      rcases Finset.mem_filter.mp hω₀ with ⟨hS, hmin⟩
      rcases (Finset.mem_filter.mp hS).2 with ⟨hlt1, hlt2⟩
      rcases min_lt_iff.mp hmin with h1 | h2
      · have h1R : (pairCodegree G v₁ ω₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1.le
        exact mul_le_mul h1R hlt2.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · have h2R : (pairCodegree G v₂ ω₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast h2.le
        calc (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ)
            ≤ (ρ * n) * (K : ℝ) :=
              mul_le_mul hlt1.le h2R (Nat.cast_nonneg _) (by positivity)
          _ = (K : ℝ) * (ρ * n) := by ring
    have hcard_le :
        (#(S.filter fun ω₀ ↦ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K) : ℝ) ≤ n := by
      change (#(S.filter _) : ℝ) ≤ (Fintype.card V : ℝ)
      exact_mod_cast Finset.card_le_univ _
    calc ∑ ω₀ ∈ S.filter (fun ω₀ ↦ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K),
          (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ)
        ≤ ∑ _ ∈ S.filter (fun ω₀ ↦ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K),
            (K : ℝ) * (ρ * n) := Finset.sum_le_sum hterm
      _ = (#(S.filter fun ω₀ ↦ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K) : ℝ) *
            ((K : ℝ) * (ρ * n)) := by simp
      _ ≤ n * ((K : ℝ) * (ρ * n)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (K : ℝ) * ρ * n ^ 2 := by ring
  have hbig :
      ∑ ω₀ ∈ S.filter (fun ω₀ ↦ ¬ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K),
        (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ) ≤
        ρ * n ^ 2 := by
    let Sbig := S.filter (fun ω₀ ↦ ¬ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) < K)
    have hsub : Sbig ⊆ (Finset.univ \ {v₁, v₂}).filter
        (fun ω₀ ↦ K ≤ pairCodegree G v₁ ω₀ ∧ K ≤ pairCodegree G v₂ ω₀) := by
      intro ω₀ hω₀
      rcases Finset.mem_filter.mp hω₀ with ⟨hS, hnot⟩
      have hge : K ≤ min (pairCodegree G v₁ ω₀) (pairCodegree G v₂ ω₀) := not_lt.mp hnot
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hS).1, (le_min_iff.mp hge).1, (le_min_iff.mp hge).2⟩
    have hcard1 : (#Sbig : ℝ) ≤ 1 := by
      have hnat : #Sbig ≤ 1 :=
        (Finset.card_le_card hsub).trans (card_common_large_codegree_le_one G hfree hK hv)
      exact_mod_cast hnat
    have hterm : ∀ ω₀ ∈ Sbig,
        (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ) ≤ ρ * n ^ 2 := by
      intro ω₀ hω₀
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hω₀).1).2 with ⟨hlt1, hlt2⟩
      calc (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ)
          ≤ (ρ * n) * (ρ * n) :=
            mul_le_mul hlt1.le hlt2.le (Nat.cast_nonneg _) (by positivity)
        _ = ρ * (ρ * n ^ 2) := by ring
        _ ≤ 1 * (ρ * n ^ 2) := mul_le_mul_of_nonneg_right hρ_le (by positivity)
        _ = ρ * n ^ 2 := one_mul _
    calc ∑ ω₀ ∈ Sbig, (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ)
        ≤ ∑ _ ∈ Sbig, ρ * n ^ 2 := Finset.sum_le_sum hterm
      _ = (#Sbig : ℝ) * (ρ * n ^ 2) := by simp
      _ ≤ 1 * (ρ * n ^ 2) := mul_le_mul_of_nonneg_right hcard1 (by positivity)
      _ = ρ * n ^ 2 := one_mul _
  linarith [show ((K : ℝ) + 1) * ρ * n ^ 2 = (K : ℝ) * ρ * n ^ 2 + ρ * n ^ 2 by ring]

private def sym2PairFinset {V : Type*} [DecidableEq V] (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun u v ↦ {u, v}, fun u v ↦ Finset.pair_comm u v⟩ e

private lemma sym2PairFinset_mk {V : Type*} [DecidableEq V] (u v : V) :
    sym2PairFinset s(u, v) = {u, v} := rfl

private lemma one_fat_triple_decomp {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) {T : Finset V}
    (h1fat : IsIFat G L T 1) :
    ∃ e ∈ (fatGraph G L).edgeFinset,
      ∃ ω₀ ∈ (Finset.univ \ sym2PairFinset e).filter
          (fun ω₀ ↦ ∀ x ∈ sym2PairFinset e, (pairCodegree G x ω₀ : ℝ) < L),
        insert ω₀ (sym2PairFinset e) = T := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp h1fat.1
  have hcases := (isIFat_one_triple_iff G L huv hvw huw.symm).mp h1fat
  have hlt_of_not_adj : ∀ {a b : V}, a ≠ b → ¬ (fatGraph G L).Adj a b →
      (pairCodegree G a b : ℝ) < L := by
    intro a b hab hnot
    by_contra hge
    push Not at hge
    exact hnot (fatGraph_adj_iff_pairCodegree.mpr ⟨hab, hge⟩)
  rcases hcases with ⟨huv', hvw', hwu'⟩ | ⟨hnuv, hvw', hnwu⟩ | ⟨hnuv, hnvw, hwu'⟩
  · refine ⟨s(u, v), (fatGraph G L).mem_edgeFinset.mpr huv', w, ?_, ?_⟩
    · rw [sym2PairFinset_mk, Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huw.symm, hvw.symm]⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxv
      · rw [hxu]
        exact hlt_of_not_adj huw (fun h ↦ hwu' h.symm)
      · rw [hxv]
        exact hlt_of_not_adj hvw hvw'
    · rw [sym2PairFinset_mk]
      ext x; simp [or_left_comm, or_comm]
  · refine ⟨s(v, w), (fatGraph G L).mem_edgeFinset.mpr hvw', u, ?_, ?_⟩
    · rw [sym2PairFinset_mk, Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huv, huw]⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxv | hxw
      · rw [hxv]
        exact hlt_of_not_adj huv.symm (fun h ↦ hnuv h.symm)
      · rw [hxw]
        exact hlt_of_not_adj huw.symm hnwu
    · rw [sym2PairFinset_mk]
  · refine ⟨s(w, u), (fatGraph G L).mem_edgeFinset.mpr hwu', v, ?_, ?_⟩
    · rw [sym2PairFinset_mk, Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huv.symm, hvw]⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxw | hxu
      · rw [hxw]
        exact hlt_of_not_adj hvw.symm (fun h ↦ hnvw h.symm)
      · rw [hxu]
        exact hlt_of_not_adj huv hnuv
    · rw [sym2PairFinset_mk]
      ext x; simp [or_left_comm, or_comm]

/-- **Lemma 2.6 (`lem:one-two-fat`, 1-fat part)**: for $K \ge 10$ and $0 < \rho \le 1$, there
exists $C_{K,\rho} > 0$ such that every finite linearly ordered $C_8$-free graph $G$ on $n$
vertices satisfies
$\sum_{T\text{ 1-fat}} F^\#(T) \le 3(K + 1)\rho n^3 + C_{K,\rho} n^2$. -/
theorem exists_sum_one_fat_chargedCount_le.{u} {K : ℕ} (hK : 10 ≤ K)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
        [DecidablePred fun T ↦ IsIFat G (ρ * Fintype.card V) T 1],
        (cycleGraph 8).Free G →
        ∑ T ∈ (Finset.univ.powersetCard 3).filter
            (fun T ↦ IsIFat G (ρ * Fintype.card V) T 1),
          (chargedCount G T : ℝ) ≤
          3 * ((K : ℝ) + 1) * ρ * (Fintype.card V : ℝ) ^ 3 +
            C * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_sum_fat_edgeFinset_codegree_le.{u} hρ_pos
  refine ⟨((K : ℝ) + 1) * ρ * (C₁ / 2), by positivity, fun {V} _ _ G _ _ hfree ↦ ?_⟩
  let n : ℝ := Fintype.card V
  let L : ℝ := ρ * n
  let 𝒯₁ := (Finset.univ.powersetCard 3).filter (fun T ↦ IsIFat G L T 1)
  let E := (fatGraph G L).edgeFinset
  let fib : Sym2 V → Finset V := fun e ↦
    (Finset.univ \ sym2PairFinset e).filter
      (fun ω₀ ↦ ∀ x ∈ sym2PairFinset e, (pairCodegree G x ω₀ : ℝ) < L)
  let g : (Σ _ : Sym2 V, V) → Finset V := fun q ↦ insert q.2 (sym2PairFinset q.1)
  have hmap : ∀ T ∈ 𝒯₁, ∃ q ∈ E.sigma fib, g q = T := by
    intro T hT
    obtain ⟨e, he, ω₀, hω₀, hinsert⟩ :=
      one_fat_triple_decomp G L (Finset.mem_filter.mp hT).2
    exact ⟨⟨e, ω₀⟩, Finset.mem_sigma.mpr ⟨he, hω₀⟩, hinsert⟩
  choose φ hφ_mem hφ_eq using hmap
  have hsum_le :
      ∑ T ∈ 𝒯₁, (chargedCount G T : ℝ) ≤
        ∑ q ∈ E.sigma fib, (chargedCount G (g q) : ℝ) := by
    calc ∑ T ∈ 𝒯₁, (chargedCount G T : ℝ)
        ≤ ∑ T ∈ 𝒯₁, ∑ q ∈ (E.sigma fib).filter (fun q ↦ g q = T), (chargedCount G (g q) : ℝ) := by
          refine Finset.sum_le_sum fun T hT ↦ ?_
          have hq₀ : φ T hT ∈ (E.sigma fib).filter (fun q ↦ g q = T) :=
            Finset.mem_filter.mpr ⟨hφ_mem T hT, hφ_eq T hT⟩
          rw [← Finset.sum_erase_add _ _ hq₀, hφ_eq T hT]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      _ ≤ ∑ T ∈ 𝒯₁.attach.image (fun T ↦ g (φ T.1 T.2)),
            ∑ q ∈ (E.sigma fib).filter (fun q ↦ g q = T), (chargedCount G (g q) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          intro T hT
          exact Finset.mem_image.mpr ⟨⟨T, hT⟩, Finset.mem_attach _ _, hφ_eq T hT⟩
      _ ≤ ∑ T ∈ (E.sigma fib).image g,
            ∑ q ∈ (E.sigma fib).filter (fun q ↦ g q = T), (chargedCount G (g q) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          intro T hT
          rcases Finset.mem_image.mp hT with ⟨⟨T₀, hT₀⟩, _, rfl⟩
          exact Finset.mem_image_of_mem g (hφ_mem T₀ hT₀)
      _ = ∑ q ∈ E.sigma fib, (chargedCount G (g q) : ℝ) :=
          Finset.sum_fiberwise_of_maps_to
            (fun _ h ↦ Finset.mem_image_of_mem g h) (fun q ↦ (chargedCount G (g q) : ℝ))
  have hfiber_le : ∀ e ∈ E,
      ∑ ω₀ ∈ fib e, (chargedCount G (g ⟨e, ω₀⟩) : ℝ) ≤
        ((Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e : ℕ) : ℝ) *
          (((K : ℝ) + 1) * ρ * n ^ 2) := by
    intro e he
    induction e using Sym2.ind with
    | _ v₁ v₂ =>
      have hadj : (fatGraph G L).Adj v₁ v₂ := (fatGraph G L).mem_edgeFinset.mp he
      have hv : v₁ ≠ v₂ := (fatGraph G L).ne_of_adj hadj
      have hfib_eq : fib s(v₁, v₂) =
          (Finset.univ \ {v₁, v₂}).filter
            (fun ω₀ ↦ (pairCodegree G v₁ ω₀ : ℝ) < L ∧ (pairCodegree G v₂ ω₀ : ℝ) < L) := by
        ext ω₀
        simp only [fib, sym2PairFinset_mk, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hnot, hall⟩
          exact ⟨hnot, hall v₁ (Or.inl rfl), hall v₂ (Or.inr rfl)⟩
        · rintro ⟨hnot, h1, h2⟩
          refine ⟨hnot, fun x hx ↦ ?_⟩
          rcases hx with rfl | rfl
          · exact h1
          · exact h2
      rw [hfib_eq, Sym2.lift_mk]
      have hterm : ∀ ω₀ ∈ (Finset.univ \ {v₁, v₂}).filter
          (fun ω₀ ↦ (pairCodegree G v₁ ω₀ : ℝ) < L ∧ (pairCodegree G v₂ ω₀ : ℝ) < L),
          (chargedCount G (g ⟨s(v₁, v₂), ω₀⟩) : ℝ) ≤
            (pairCodegree G v₁ v₂ : ℝ) *
              ((pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ)) := by
        intro ω₀ hω₀
        have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hω₀).1).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hnat : (chargedCount G {ω₀, v₁, v₂} : ℝ) ≤
            (tripleProdCodegree G {ω₀, v₁, v₂} : ℝ) := by
          exact_mod_cast chargedCount_le_tripleProdCodegree G {ω₀, v₁, v₂}
        rw [tripleProdCodegree_eq_of_triple G hnot.1 hv (Ne.symm hnot.2)] at hnat
        have hg_eq : g ⟨s(v₁, v₂), ω₀⟩ = {ω₀, v₁, v₂} := by
          simp only [g, sym2PairFinset_mk]
        rw [hg_eq]
        push_cast at hnat
        rw [pairCodegree_comm G ω₀ v₁] at hnat
        linarith [show (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₁ v₂ : ℝ) *
            (pairCodegree G v₂ ω₀ : ℝ) =
            (pairCodegree G v₁ v₂ : ℝ) *
              ((pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ)) by ring]
      calc ∑ ω₀ ∈ (Finset.univ \ {v₁, v₂}).filter
            (fun ω₀ ↦ (pairCodegree G v₁ ω₀ : ℝ) < L ∧ (pairCodegree G v₂ ω₀ : ℝ) < L),
            (chargedCount G (g ⟨s(v₁, v₂), ω₀⟩) : ℝ)
          ≤ ∑ ω₀ ∈ (Finset.univ \ {v₁, v₂}).filter
              (fun ω₀ ↦ (pairCodegree G v₁ ω₀ : ℝ) < L ∧ (pairCodegree G v₂ ω₀ : ℝ) < L),
              (pairCodegree G v₁ v₂ : ℝ) *
                ((pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (pairCodegree G v₁ v₂ : ℝ) *
              ∑ ω₀ ∈ (Finset.univ \ {v₁, v₂}).filter
                (fun ω₀ ↦ (pairCodegree G v₁ ω₀ : ℝ) < L ∧ (pairCodegree G v₂ ω₀ : ℝ) < L),
                (pairCodegree G v₁ ω₀ : ℝ) * (pairCodegree G v₂ ω₀ : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (pairCodegree G v₁ v₂ : ℝ) * (((K : ℝ) + 1) * ρ * n ^ 2) :=
            mul_le_mul_of_nonneg_left
              (sum_mul_pairCodegree_lt_le G hfree hK hρ_pos hρ_le hv) (Nat.cast_nonneg _)
  have hE_le :
      ∑ e ∈ E, ((Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e : ℕ) : ℝ) ≤
        3 * n + C₁ / 2 :=
    hlin G hfree
  calc ∑ T ∈ 𝒯₁, (chargedCount G T : ℝ)
      ≤ ∑ q ∈ E.sigma fib, (chargedCount G (g q) : ℝ) := hsum_le
    _ = ∑ e ∈ E, ∑ ω₀ ∈ fib e, (chargedCount G (g ⟨e, ω₀⟩) : ℝ) :=
        Finset.sum_sigma _ _ _
    _ ≤ ∑ e ∈ E,
          ((Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e : ℕ) : ℝ) *
            (((K : ℝ) + 1) * ρ * n ^ 2) := Finset.sum_le_sum hfiber_le
    _ = (((K : ℝ) + 1) * ρ * n ^ 2) *
          ∑ e ∈ E, ((Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e : ℕ) : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (((K : ℝ) + 1) * ρ * n ^ 2) * (3 * n + C₁ / 2) :=
        mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = 3 * ((K : ℝ) + 1) * ρ * n ^ 3 + (((K : ℝ) + 1) * ρ * (C₁ / 2)) * n ^ 2 := by ring

end OneFatTriples

end Papers.arxiv_2607_03856

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Xiangxiang Nie, Simón Piga,
   Bjarne Schülke, "Upper bounds on the running time of bootstrap percolation",
   arXiv:2604.22630v1, https://arxiv.org/abs/2604.22630. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStoneSimonovits
public import PaperLib.Combinatorics.Hypergraph.Supersaturation
public import Papers.arxiv_2604_22630.CopyCounting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Factor-Two Extremal Bound and Direct Turán Density Upper Bound

This module formalizes two results from *Upper bounds on the running time of bootstrap percolation*
(`arXiv:2604.22630v1`):

1. **Fabian–Morris–Szabó bound (Proposition 1.6 of [FMS:2508], cited in Section 1)**: for every
   `k`-uniform hypergraph `F` with at least two edges
   (`maxBootstrapTime_le_two_mul_singleTuranNumber`) and in particular every finite simple graph
   `F` with at least two edges (`maxBootstrapTime_le_two_mul_extremalNumber`),
   `M_F(n) ≤ 2 * ex(n, F)` for every `n : ℕ`.
2. **Theorem 3.1 (`thm:simple`, Section 3)**: for every integer `k ≥ 2` and every finite
   `k`-uniform hypergraph `F`, `M_F(n) ≤ (π(F) + o(1)) * n.choose k`
   (`maxBootstrapTime_le_turanDensity_add_eps`), proved directly by combining hypergraph
   supersaturation with the consecutive-step edge observation and pinned-vertex copy counting.

All declarations in this file rely only on standard Lean axioms.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2604_22630

/-! ### 1. Fabian–Morris–Szabó Bound: `M_F(n) ≤ 2 * ex(n, F)` -/

private lemma paritySubgraph_not_embeds {k : ℕ} {U V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    (hF : 2 ≤ #F.edges) {e : Fin (H.bootstrapTime F) → Finset V}
    (he : ∀ i, e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges)
    (b : ℕ) :
    ¬ F.Embeds
        ⟨((univ : Finset (Fin (H.bootstrapTime F))).filter fun i ↦ i.1 % 2 = b).image e,
          fun d hd ↦ by
            rcases mem_image.mp hd with ⟨i, -, rfl⟩
            exact (H.bootstrapIter F (i.1 + 1)).edge_card (e i) (he i).1⟩ := by
  classical
  set G_b : UniformHypergraph k V :=
    ⟨((univ : Finset (Fin (H.bootstrapTime F))).filter fun i ↦ i.1 % 2 = b).image e,
      fun d hd ↦ by
        rcases mem_image.mp hd with ⟨i, -, rfl⟩
        exact (H.bootstrapIter F (i.1 + 1)).edge_card (e i) (he i).1⟩
  intro hemb
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨φ_fn, hφ⟩
  rcases UniformHypergraph.isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  let φ : U ↪ V := ⟨φ_fn, hφ_inj⟩
  have hhom : ∀ f ∈ F.edges, f.map φ ∈ G_b.edges := fun f hf ↦ by
    rw [map_eq_image]
    exact (UniformHypergraph.isHom_iff.mp hφ_hom) f hf
  let I : Finset (Fin (H.bootstrapTime F)) :=
    (univ.filter fun i ↦ i.1 % 2 = b).filter fun i ↦ ∃ f ∈ F.edges, f.map φ = e i
  have hcardI : #I = #F.edges := by
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_ |>.trans
      (card_image_of_injective _ (Finset.map_injective φ))
    · intro i hi
      rcases (mem_filter.mp hi).2 with ⟨f, hf, hfe⟩
      exact mem_image.mpr ⟨f, hf, hfe⟩
    · intro i₁ _ i₂ _ hEq
      exact stepEdges_injective he hEq
    · intro d hd
      rcases mem_image.mp hd with ⟨f, hf, rfl⟩
      have hmem := hhom f hf
      rcases mem_image.mp hmem with ⟨i, hi, hei⟩
      exact ⟨i, mem_filter.mpr ⟨hi, ⟨f, hf, hei.symm⟩⟩, hei⟩
  have hI_nonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  let m : Fin (H.bootstrapTime F) := I.max' hI_nonempty
  have hmI : m ∈ I := max'_mem I hI_nonempty
  have hm_par : m.1 % 2 = b := (mem_filter.mp (mem_filter.mp hmI).1).2
  rcases (mem_filter.mp hmI).2 with ⟨f_m, hf_m, hfm_eq⟩
  have hm_ge_two : 2 ≤ m.1 := by
    rcases Finset.one_lt_card.mp (by omega : 1 < #I) with ⟨i₁, hi₁, i₂, hi₂, hne⟩
    have h1_le : i₁ ≤ m := le_max' I i₁ hi₁
    have h2_le : i₂ ≤ m := le_max' I i₂ hi₂
    have hlt_ex : ∃ j ∈ I, j < m := by
      by_cases h1 : i₁ = m
      · exact ⟨i₂, hi₂, lt_of_le_of_ne h2_le (h1 ▸ hne.symm)⟩
      · exact ⟨i₁, hi₁, lt_of_le_of_ne h1_le h1⟩
    rcases hlt_ex with ⟨j, hjI, hjm⟩
    have hj_par : j.1 % 2 = b := (mem_filter.mp (mem_filter.mp hjI).1).2
    have hj_lt : j.1 < m.1 := hjm
    omega
  have hother : ∀ f' ∈ F.edges, f' ≠ f_m → f'.map φ ∈ (H.bootstrapIter F (m.1 - 1)).edges := by
    intro f' hf' hne
    rcases mem_image.mp (hhom f' hf') with ⟨j, hj_fil, hje⟩
    have hjI : j ∈ I := mem_filter.mpr ⟨hj_fil, ⟨f', hf', hje.symm⟩⟩
    have hj_le : j ≤ m := le_max' I j hjI
    have hj_ne : j ≠ m := fun hEq ↦
      hne (Finset.map_injective φ (hje.symm.trans (hEq ▸ hfm_eq.symm)))
    have hj_lt_fin : j < m := lt_of_le_of_ne hj_le hj_ne
    have hj_lt : j.1 < m.1 := hj_lt_fin
    have hj_par : j.1 % 2 = b := (mem_filter.mp hj_fil).2
    have hstep_le : j.1 + 1 ≤ m.1 - 1 := by omega
    rw [← hje]
    exact UniformHypergraph.bootstrapIter_mono_nat H F hstep_le (he j).1
  have hadd : e m ∈ ((H.bootstrapIter F (m.1 - 1)).bootstrapStep F).edges :=
    UniformHypergraph.mem_bootstrapStep_edges_iff.mpr (.inr ⟨f_m, hf_m, φ, hfm_eq, hother⟩)
  rw [← UniformHypergraph.bootstrapIter_succ, Nat.sub_add_cancel (by omega : 1 ≤ m.1)] at hadd
  exact (he m).2 hadd

/-- General `k`-uniform version of the Fabian–Morris–Szabó bound: if a finite `k`-uniform
hypergraph `F` has at least two edges, then `F.maxBootstrapTime n ≤ 2 * F.singleTuranNumber n`
for every `n : ℕ`. -/
theorem maxBootstrapTime_le_two_mul_singleTuranNumber {k : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph k U) (hF : 2 ≤ #F.edges) (n : ℕ) :
    F.maxBootstrapTime n ≤ 2 * F.singleTuranNumber n := by
  classical
  obtain ⟨H, hH⟩ := F.exists_bootstrapTime_eq_maxBootstrapTime n
  obtain ⟨e, he⟩ := exists_stepEdges_of_bootstrapTime H F
  let E₀ : Finset (Fin (H.bootstrapTime F)) := univ.filter fun i ↦ i.1 % 2 = 0
  let E₁ : Finset (Fin (H.bootstrapTime F)) := univ.filter fun i ↦ i.1 % 2 = 1
  let G₀ : UniformHypergraph k (Fin n) :=
    ⟨E₀.image e, fun d hd ↦ by
      rcases mem_image.mp hd with ⟨i, -, rfl⟩
      exact (H.bootstrapIter F (i.1 + 1)).edge_card (e i) (he i).1⟩
  let G₁ : UniformHypergraph k (Fin n) :=
    ⟨E₁.image e, fun d hd ↦ by
      rcases mem_image.mp hd with ⟨i, -, rfl⟩
      exact (H.bootstrapIter F (i.1 + 1)).edge_card (e i) (he i).1⟩
  have hfree₀ : ¬ F.Embeds G₀ := paritySubgraph_not_embeds hF he 0
  have hfree₁ : ¬ F.Embeds G₁ := paritySubgraph_not_embeds hF he 1
  have hle₀ : #G₀.edges ≤ F.singleTuranNumber n :=
    UniformHypergraph.card_edges_le_singleTuranNumber hfree₀
  have hle₁ : #G₁.edges ≤ F.singleTuranNumber n :=
    UniformHypergraph.card_edges_le_singleTuranNumber hfree₁
  have hcard₀ : #G₀.edges = #E₀ := card_image_of_injective _ (stepEdges_injective he)
  have hcard₁ : #G₁.edges = #E₁ := card_image_of_injective _ (stepEdges_injective he)
  have hdisj : Disjoint E₀ E₁ := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    have h0 := (mem_filter.mp hi₀).2
    have h1 := (mem_filter.mp hi₁).2
    omega
  have hunion : E₀ ∪ E₁ = univ := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, E₀, E₁]
    omega
  have hsum : #E₀ + #E₁ = H.bootstrapTime F := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  omega

/-- **Fabian–Morris–Szabó bound (Proposition 1.6 of [FMS:2508], cited in Section 1 of
`arXiv:2604.22630v1`)**: if `F` is a finite simple graph with at least two edges, then
`SimpleGraph.maxBootstrapTime F n ≤ 2 * SimpleGraph.extremalNumber n F` for every `n : ℕ`. -/
theorem maxBootstrapTime_le_two_mul_extremalNumber {W : Type*} [Finite W]
    (F : SimpleGraph W) (hF : 2 ≤ F.edgeSet.ncard) (n : ℕ) :
    SimpleGraph.maxBootstrapTime F n ≤ 2 * SimpleGraph.extremalNumber n F := by
  classical
  have := Fintype.ofFinite W
  have := Classical.decRel F.Adj
  have hcard_edges : #F.toUniformHypergraph.edges = F.edgeSet.ncard := by
    have hbij : #F.edgeFinset = #F.toUniformHypergraph.edges := by
      refine Finset.card_bij (fun (s : Sym2 W) _ ↦ s.toFinset) ?_ ?_ ?_
      · intro s hs
        induction s using Sym2.ind with
        | _ u v =>
          have hadj : F.Adj u v := by simpa [SimpleGraph.mem_edgeFinset] using hs
          simpa [Sym2.toFinset_mk_eq] using
            SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj
      · intro s₁ hs₁ s₂ hs₂ hEq
        induction s₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction s₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have hne₁ : u₁ ≠ v₁ :=
              (by simpa [SimpleGraph.mem_edgeFinset] using hs₁ : F.Adj u₁ v₁).ne
            simp only [Sym2.toFinset_mk_eq] at hEq
            have hu₁ : u₁ ∈ ({u₂, v₂} : Finset W) := by rw [← hEq]; simp
            have hv₁ : v₁ ∈ ({u₂, v₂} : Finset W) := by rw [← hEq]; simp
            simp only [mem_insert, mem_singleton] at hu₁ hv₁
            rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
            · exact (hne₁ rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hne₁ rfl).elim
      · intro e he
        rcases Finset.card_eq_two.mp (F.toUniformHypergraph.edge_card e he) with ⟨u, v, -, rfl⟩
        have hadj : F.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he
        exact ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using hadj, Sym2.toFinset_mk_eq⟩
    rw [← hbij, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [SimpleGraph.maxBootstrapTime_toUniformHypergraph F n,
    ← SimpleGraph.singleTuranNumber_toUniformHypergraph F n]
  exact maxBootstrapTime_le_two_mul_singleTuranNumber F.toUniformHypergraph (hcard_edges ▸ hF) n

/-! ### 2. Direct Proof of Theorem 3.1: `M_F(n) ≤ (π(F) + o(1)) * n.choose k` -/

private noncomputable def maxCopyStep {k : ℕ} {U V : Type*} [Fintype V]
    (H : UniformHypergraph k V) (F : UniformHypergraph k U)
    (D : Finset V × Finset (Finset V)) : ℕ :=
  if h : (D.2.image (H.bootstrapAddStep F)).Nonempty then
    (D.2.image (H.bootstrapAddStep F)).max' h
  else 0

private lemma maxCopyStep_props {k : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U} (hF : 2 ≤ #F.edges)
    {e : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e i) = k}
    (he : ∀ i, e i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧ e i ∉ (H.bootstrapIter F i.1).edges)
    {D : Finset V × Finset (Finset V)} (hD : D ∈ F.copiesIn (stepGraph e hcard)) :
    2 ≤ maxCopyStep H F D ∧ maxCopyStep H F D ≤ H.bootstrapTime F ∧
      ∃ hm : maxCopyStep H F D - 1 < H.bootstrapTime F,
        e ⟨maxCopyStep H F D - 1, hm⟩ ∈ D.2 ∧
        e ⟨maxCopyStep H F D - 2, by omega⟩ ∈ D.2 := by
  classical
  obtain ⟨hD_sub, hD_card, -⟩ := mem_copiesIn_props hD
  set S := D.2.image (H.bootstrapAddStep F)
  have hcardS : #S = #F.edges := by
    rw [card_image_of_injOn ((bootstrapAddStep_injOn_stepGraph he).mono hD_sub), hD_card]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmax_eq : maxCopyStep H F D = S.max' hS_ne := by
    dsimp only [maxCopyStep]
    exact dite_eq_left_of_eq_true (eq_true hS_ne)
  set m := maxCopyStep H F D
  have hmS : m ∈ S := hmax_eq ▸ max'_mem S hS_ne
  rcases mem_image.mp hmS with ⟨d_max, hd_max, hadd_max⟩
  rcases (mem_stepGraph_edges_iff hcard).mp (hD_sub hd_max) with ⟨i_max, rfl⟩
  have hm_val : m = i_max.1 + 1 := (hadd_max.symm.trans (bootstrapAddStep_stepEdge he i_max))
  have hm_le : m ≤ H.bootstrapTime F := by omega
  have hm_ge_two : 2 ≤ m := by
    rcases Finset.one_lt_card.mp (by omega : 1 < #S) with ⟨s₁, hs₁, s₂, hs₂, hne⟩
    have h1_le : s₁ ≤ m := hmax_eq ▸ le_max' S s₁ hs₁
    have h2_le : s₂ ≤ m := hmax_eq ▸ le_max' S s₂ hs₂
    have hpos_all : ∀ s ∈ S, 1 ≤ s := by
      intro s hs
      rcases mem_image.mp hs with ⟨d, hd, rfl⟩
      rcases (mem_stepGraph_edges_iff hcard).mp (hD_sub hd) with ⟨j, rfl⟩
      rw [bootstrapAddStep_stepEdge he j]
      omega
    have h1_pos := hpos_all s₁ hs₁
    have h2_pos := hpos_all s₂ hs₂
    omega
  have hi_eq : (⟨m - 1, by omega⟩ : Fin (H.bootstrapTime F)) = i_max := Fin.ext (by dsimp; omega)
  have hmax_mem : e ⟨m - 1, by omega⟩ ∈ D.2 := by rw [hi_eq]; exact hd_max
  refine ⟨hm_ge_two, hm_le, by omega, hmax_mem, ?_⟩
  by_contra hnot_pred
  obtain ⟨φ, -, hD2⟩ := exists_emb_of_mem_copiesIn hD
  have hmax_in_img : e i_max ∈ F.edges.image (fun f ↦ f.map φ) := hD2 ▸ hd_max
  rcases mem_image.mp hmax_in_img with ⟨f_max, hf_max, hfm_eq⟩
  have hother : ∀ f' ∈ F.edges, f' ≠ f_max → f'.map φ ∈ (H.bootstrapIter F (m - 2)).edges := by
    intro f' hf' hne
    have hf'_mem : f'.map φ ∈ D.2 := hD2 ▸ mem_image.mpr ⟨f', hf', rfl⟩
    rcases (mem_stepGraph_edges_iff hcard).mp (hD_sub hf'_mem) with ⟨j, hj_eq⟩
    have hj_add : j.1 + 1 ∈ S := by
      rw [← bootstrapAddStep_stepEdge he j]
      exact mem_image.mpr ⟨e j, hj_eq ▸ hf'_mem, rfl⟩
    have hj_le : j.1 + 1 ≤ m := hmax_eq ▸ le_max' S _ hj_add
    have hj_ne_max : j ≠ i_max := fun hEq ↦
      hne (Finset.map_injective φ (hj_eq.symm.trans (hEq ▸ hfm_eq.symm)))
    have hj_ne_pred : j ≠ ⟨m - 2, by omega⟩ := fun hEq ↦
      hnot_pred (hEq ▸ (hj_eq ▸ hf'_mem))
    have hj_step : j.1 + 1 ≤ m - 2 := by
      have h1 : j.1 ≠ i_max.1 := fun h ↦ hj_ne_max (Fin.ext h)
      have h2 : j.1 ≠ m - 2 := fun h ↦ hj_ne_pred (Fin.ext h)
      omega
    rw [← hj_eq]
    exact UniformHypergraph.bootstrapIter_mono_nat H F hj_step (he j).1
  have hadd : e i_max ∈ ((H.bootstrapIter F (m - 2)).bootstrapStep F).edges :=
    UniformHypergraph.mem_bootstrapStep_edges_iff.mpr (.inr ⟨f_max, hf_max, φ, hfm_eq, hother⟩)
  rw [← UniformHypergraph.bootstrapIter_succ,
    show m - 2 + 1 = i_max.1 by omega] at hadd
  exact (he i_max).2 hadd

/-- **Theorem 3.1 (`arXiv:2604.22630v1`, Section 3)**:
for every integer `k ≥ 2`, every finite `k`-uniform hypergraph `F`, and every `ε > 0`, there
exists `n₀ : ℕ` such that `M_F(n) ≤ (π(F) + ε) * n.choose k` for all `n ≥ n₀`.

Proved directly by supersaturation, the consecutive-step edge observation, and pinned-vertex copy
counting (explicitly tracking the `F`-dependent multiplicity factor
`(Fintype.card U).descFactorial (k + 1)`). -/
theorem maxBootstrapTime_le_turanDensity_add_eps {k : ℕ} (hk : 2 ≤ k)
    {U : Type*} [Fintype U] (F : UniformHypergraph k U) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (F.maxBootstrapTime n : ℝ) ≤ (F.singleTuranDensity + ε) * (n.choose k : ℝ) := by
  classical
  by_cases hsmall : #F.edges ≤ 1
  · refine ⟨max (k + 1) (Nat.ceil (1 / ε) + 1), fun n hn ↦ ?_⟩
    have hkn : k + 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_eps : (1 / ε) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (1 / ε) ≤ n := by
        have := le_trans (le_max_right _ _) hn
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h1_le : (1 : ℝ) ≤ ε * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_eps (le_of_lt hε)
      rwa [mul_one_div_cancel (ne_of_gt hε)] at this
    have hch : (n : ℝ) ≤ (n.choose k : ℝ) := by
      exact_mod_cast choose_ge_self (by omega : 1 ≤ k) hkn
    have hpi : 0 ≤ F.singleTuranDensity := UniformHypergraph.singleTuranDensity_nonneg F
    have hbt : (F.maxBootstrapTime n : ℝ) ≤ 1 := by
      exact_mod_cast maxBootstrapTime_le_one_of_card_edges_le_one F hsmall n
    have hch_nonneg : (0 : ℝ) ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hF2 : 2 ≤ #F.edges := by omega
    have hv_ge : k + 1 ≤ Fintype.card U := card_le_of_two_le_edges hF2
    obtain ⟨δ, hδ, n₁, hsup⟩ := UniformHypergraph.exists_supersaturation_single.{0} F hε
    set C : ℕ := (Fintype.card U).descFactorial (k + 1)
    refine ⟨max (max n₁ (k + 1)) (Nat.ceil ((C : ℝ) / δ) + 1), fun n hn ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hn₁ : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn_pos : 0 < n := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
      omega
    have hn_C : (C : ℝ) / δ < (n : ℝ) := by
      have h1 : Nat.ceil ((C : ℝ) / δ) < n := by
        have := le_trans (le_max_right _ _) hn
        omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
    obtain ⟨H, hH⟩ := F.exists_bootstrapTime_eq_maxBootstrapTime n
    obtain ⟨e, he⟩ := exists_stepEdges_of_bootstrapTime H F
    set G := stepGraph e (stepEdges_card (U := U) he)
    have hG_edges : (F.singleTuranDensity + ε) * ((Fintype.card (Fin n)).choose k : ℝ) ≤
        (#G.edges : ℝ) := by
      rw [Fintype.card_fin, card_edges_stepGraph he, hH]
      exact le_of_lt hlt
    have hlow : δ * (n : ℝ) ^ Fintype.card U ≤ (#(F.copiesIn G) : ℝ) := by
      simpa [Fintype.card_fin] using (hsup G (by simpa using hn₁) hG_edges).1
    have hfiber : ∀ r ∈ Icc 2 (H.bootstrapTime F),
        #((F.copiesIn G).filter fun D ↦ maxCopyStep H F D = r) ≤
          C * n ^ (Fintype.card U - (k + 1)) := by
      intro r hr
      have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
      have hrτ : r ≤ H.bootstrapTime F := (mem_Icc.mp hr).2
      let i_cur : Fin (H.bootstrapTime F) := ⟨r - 1, by omega⟩
      let i_prev : Fin (H.bootstrapTime F) := ⟨r - 2, by omega⟩
      have hne_e : e i_prev ≠ e i_cur := fun hEq ↦ by
        have := stepEdges_injective he hEq
        have := congrArg Fin.val this
        dsimp only [i_prev, i_cur] at this
        omega
      have hc_prev : #(e i_prev) = k :=
        (H.bootstrapIter F (i_prev.1 + 1)).edge_card _ (he i_prev).1
      have hc_cur : #(e i_cur) = k :=
        (H.bootstrapIter F (i_cur.1 + 1)).edge_card _ (he i_cur).1
      have hnot_sub : ¬ e i_prev ⊆ e i_cur := fun hsub ↦
        hne_e (Finset.eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨v, hv_prev, hv_not_cur⟩ := Finset.not_subset.mp hnot_sub
      let T : Finset (Fin n) := insert v (e i_cur)
      have hT_card : k + 1 ≤ #T := by
        rw [card_insert_of_notMem hv_not_cur, hc_cur]
      have hsub_T :
          (F.copiesIn G).filter (fun D ↦ maxCopyStep H F D = r) ⊆
            (F.copiesIn G).filter (fun D ↦ T ⊆ D.1) := by
        intro D hD
        rcases mem_filter.mp hD with ⟨hDF, hDr⟩
        refine mem_filter.mpr ⟨hDF, ?_⟩
        obtain ⟨_, _, _, hmem_cur, hmem_prev⟩ := maxCopyStep_props hF2 he hDF
        obtain ⟨_, _, hsub_V⟩ := mem_copiesIn_props hDF
        have he_cur_mem : e i_cur ∈ D.2 := by
          have hidx : (⟨maxCopyStep H F D - 1, by omega⟩ : Fin (H.bootstrapTime F)) = i_cur :=
            Fin.ext (by simp [i_cur, hDr])
          exact hidx ▸ hmem_cur
        have he_prev_mem : e i_prev ∈ D.2 := by
          have hidx : (⟨maxCopyStep H F D - 2, by omega⟩ : Fin (H.bootstrapTime F)) = i_prev :=
            Fin.ext (by simp [i_prev, hDr])
          exact hidx ▸ hmem_prev
        exact insert_subset (hsub_V (e i_prev) he_prev_mem hv_prev) (hsub_V (e i_cur) he_cur_mem)
      simpa [C, Fintype.card_fin] using
        (card_le_card hsub_T).trans (card_copiesIn_containing_le F G hT_card)
    have hupper_nat : #(F.copiesIn G) ≤ C * n ^ (Fintype.card U - 1) := by
      have hpart : #(F.copiesIn G) =
          ∑ r ∈ Icc 2 (H.bootstrapTime F),
            #((F.copiesIn G).filter fun D ↦ maxCopyStep H F D = r) := by
        rw [← card_biUnion]
        · congr 1
          ext D
          simp only [mem_biUnion, mem_Icc, mem_filter]
          refine ⟨fun hD ↦ ?_, fun ⟨_, _, hD, _⟩ ↦ hD⟩
          obtain ⟨hge, hle, _⟩ := maxCopyStep_props hF2 he hD
          exact ⟨maxCopyStep H F D, ⟨hge, hle⟩, hD, rfl⟩
        · intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro D h₁ h₂
          exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
      have hbt_ch : H.bootstrapTime F ≤ n.choose k := by
        simpa [Fintype.card_fin] using H.bootstrapTime_le_choose F
      have hτ_le : H.bootstrapTime F ≤ n ^ k := hbt_ch.trans (choose_le_pow n k)
      calc
        #(F.copiesIn G)
            = ∑ r ∈ Icc 2 (H.bootstrapTime F),
                #((F.copiesIn G).filter fun D ↦ maxCopyStep H F D = r) := hpart
        _ ≤ ∑ _r ∈ Icc 2 (H.bootstrapTime F), C * n ^ (Fintype.card U - (k + 1)) :=
              Finset.sum_le_sum hfiber
        _ = #(Icc 2 (H.bootstrapTime F)) * (C * n ^ (Fintype.card U - (k + 1))) := by
              rw [sum_const, smul_eq_mul]
        _ ≤ n ^ k * (C * n ^ (Fintype.card U - (k + 1))) := by
              refine Nat.mul_le_mul_right _ ?_
              rw [Nat.card_Icc]
              omega
        _ = C * (n ^ k * n ^ (Fintype.card U - (k + 1))) := by ring
        _ = C * n ^ (k + (Fintype.card U - (k + 1))) := by rw [pow_add]
        _ = C * n ^ (Fintype.card U - 1) := by congr 2; omega
    have hupper : (#(F.copiesIn G) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (Fintype.card U - 1) := by
      exact_mod_cast hupper_nat
    have hpow_split : (n : ℝ) ^ Fintype.card U = (n : ℝ) * (n : ℝ) ^ (Fintype.card U - 1) := by
      conv_lhs => rw [show Fintype.card U = 1 + (Fintype.card U - 1) by omega, pow_add, pow_one]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (Fintype.card U - 1) := by positivity
    have hcomb : δ * (n : ℝ) * (n : ℝ) ^ (Fintype.card U - 1) ≤
        (C : ℝ) * (n : ℝ) ^ (Fintype.card U - 1) := by
      have := hlow.trans hupper
      rw [hpow_split] at this
      linarith
    have hδn_le : δ * (n : ℝ) ≤ (C : ℝ) := le_of_mul_le_mul_right hcomb hpow_pos
    have hδn_gt : (C : ℝ) < δ * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hn_C hδ
      rwa [mul_div_cancel₀ _ (ne_of_gt hδ)] at this
    linarith

end Papers.arxiv_2604_22630

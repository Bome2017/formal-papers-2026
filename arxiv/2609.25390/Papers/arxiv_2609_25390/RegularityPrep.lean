/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Raphael Steiner, Stéphan
   Thomassé, Yuval Wigderson, "Asymmetric Homomorphism Thresholds for Graphs of Large Odd
   Girth", arXiv:2609.25390v1, https://arxiv.org/abs/2609.25390v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25390.Defs
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Preliminary Regularity and Domination Lemmas

This module formalizes the three preliminary lemmas from Section 3 ("Existence of homomorphisms")
of Bourneuf, Steiner, Thomassé, and Wigderson (*Asymmetric Homomorphism Thresholds for Graphs of
Large Odd Girth*, `arXiv:2609.25390`) under standard Lean axioms:

1. `exists_almost_dominating_set`: Every $n$-vertex graph of minimum degree at least $\delta n$
   admits a set of at most $\lceil \log(1/\varepsilon)/\delta \rceil$ vertices dominating all but
   at most $\varepsilon n$ vertices.
2. `exists_degree_regular_partition`: Degree-form variant of Szemerédi's regularity lemma
   refining a given vertex coloring into at most $M_0$ colors.
3. `card_sparse_vertices_lt_of_isUniform`: In an $\varepsilon$-regular pair $(U, W)$ of density
   greater than $2\varepsilon$, fewer than $\varepsilon |U|$ vertices in $U$ have fewer than
   $\varepsilon |W|$ neighbors in $W$.
-/

@[expose] public section

namespace Papers.arxiv_2609_25390

open SimpleGraph Finset Function

/-! ### 1. Almost-Dominating Sets -/

section AlmostDom

private lemma sum_card_neighborFinset_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v : V, (G.neighborFinset v ∩ S).card = ∑ u ∈ S, G.degree u := by
  have hL : ∀ v : V, (G.neighborFinset v ∩ S).card = ∑ u ∈ S, if G.Adj v u then 1 else 0 := by
    intro v
    have hfilt : G.neighborFinset v ∩ S = S.filter (fun u ↦ G.Adj v u) := by
      ext u
      simp [and_comm]
    rw [hfilt, card_filter]
  have hR : ∀ u ∈ S, G.degree u = ∑ v : V, if G.Adj v u then 1 else 0 := by
    intro u _
    have hfilt : G.neighborFinset u = univ.filter (fun v ↦ G.Adj v u) := by
      ext v
      simp [adj_comm]
    rw [← card_neighborFinset_eq_degree, hfilt, card_filter]
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [hR u hu]

private lemma exists_vertex_large_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℝ}
    (hV : 0 < Fintype.card V)
    (hdeg : ∀ v : V, δ * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (S : Finset V) :
    ∃ v : V, δ * (S.card : ℝ) ≤ ((G.neighborFinset v ∩ S).card : ℝ) := by
  by_contra h
  push Not at h
  have huniv : (univ : Finset V).Nonempty := univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hV)
  have hsum_lt :
      ∑ v : V, ((G.neighborFinset v ∩ S).card : ℝ) < ∑ _v : V, δ * (S.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty huniv fun v _ ↦ h v
  have hsum_eq :
      ∑ v : V, ((G.neighborFinset v ∩ S).card : ℝ) = ∑ u ∈ S, (G.degree u : ℝ) := by
    exact_mod_cast sum_card_neighborFinset_inter G S
  have hsum_ge : ∑ _u ∈ S, δ * (Fintype.card V : ℝ) ≤ ∑ u ∈ S, (G.degree u : ℝ) :=
    Finset.sum_le_sum fun u _ ↦ hdeg u
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum_lt hsum_ge
  linarith

private lemma exists_iterated_dom_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℝ} (hδ1 : 0 ≤ 1 - δ)
    (hstep : ∀ S : Finset V, ∃ v : V, δ * (S.card : ℝ) ≤ ((G.neighborFinset v ∩ S).card : ℝ)) :
    ∀ k : ℕ, ∃ D : Finset V,
      D.card ≤ k ∧
      ((univ \ (D ∪ D.biUnion fun d ↦ G.neighborFinset d)).card : ℝ) ≤
        (1 - δ) ^ k * (Fintype.card V : ℝ)
  | 0 => ⟨∅, by simp⟩
  | k + 1 => by
    obtain ⟨D, hDcard, hRcard⟩ := exists_iterated_dom_step G hδ1 hstep k
    set R := univ \ (D ∪ D.biUnion fun d ↦ G.neighborFinset d)
    obtain ⟨v, hv⟩ := hstep R
    refine ⟨insert v D, ?_, ?_⟩
    · exact (card_insert_le v D).trans (Nat.succ_le_succ hDcard)
    · set R' := univ \ (insert v D ∪ (insert v D).biUnion fun d ↦ G.neighborFinset d)
      have hsub : R' ⊆ R \ G.neighborFinset v := by
        intro x hx
        simp only [R', R, mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_biUnion,
          not_or, not_exists, not_and] at hx ⊢
        exact ⟨⟨hx.1.2, fun d hd ↦ hx.2 d (Or.inr hd)⟩, hx.2 v (Or.inl rfl)⟩
      have hsplit : (R \ G.neighborFinset v).card + (G.neighborFinset v ∩ R).card = R.card := by
        rw [inter_comm]
        exact card_sdiff_add_card_inter R (G.neighborFinset v)
      have hsplitR :
          ((R \ G.neighborFinset v).card : ℝ) + ((G.neighborFinset v ∩ R).card : ℝ) =
            (R.card : ℝ) := by
        exact_mod_cast hsplit
      have hR'le : (R'.card : ℝ) ≤ ((R \ G.neighborFinset v).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
      calc
        (R'.card : ℝ) ≤ ((R \ G.neighborFinset v).card : ℝ) := hR'le
        _ = (R.card : ℝ) - ((G.neighborFinset v ∩ R).card : ℝ) := by linarith
        _ ≤ (R.card : ℝ) - δ * (R.card : ℝ) := by linarith
        _ = (1 - δ) * (R.card : ℝ) := by ring
        _ ≤ (1 - δ) * ((1 - δ) ^ k * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hRcard hδ1
        _ = (1 - δ) ^ (k + 1) * (Fintype.card V : ℝ) := by ring

/-- Every finite graph `G` with minimum degree at least `δ * |V(G)|` admits a vertex subset `D` of
size at most `⌈log(1 / ε) / δ⌉` dominating all but at most `ε * |V(G)|` vertices of `G`. -/
theorem exists_almost_dominating_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hdeg : ∀ v : V, δ * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    ∃ D : Finset V,
      D.card ≤ Nat.ceil (Real.log (1 / ε) / δ) ∧
      ((univ \ (D ∪ D.biUnion fun d ↦ G.neighborFinset d)).card : ℝ) ≤
        ε * (Fintype.card V : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · refine ⟨∅, Nat.zero_le _, ?_⟩
    simp [hV0]
  · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
    have hdeg_lt : G.degree v₀ < Fintype.card V := by
      rw [← card_neighborFinset_eq_degree, ← card_univ]
      refine card_lt_card ⟨subset_univ _, fun hsub ↦ ?_⟩
      have hadj : G.Adj v₀ v₀ := (SimpleGraph.mem_neighborFinset G v₀ v₀).mp (hsub (mem_univ v₀))
      exact G.loopless.irrefl v₀ hadj
    have hlt : (G.degree v₀ : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr hdeg_lt
    have hδlt : δ * (Fintype.card V : ℝ) < 1 * (Fintype.card V : ℝ) := by
      linarith [hdeg v₀]
    have hδ_lt_one : δ < 1 :=
      lt_of_mul_lt_mul_right hδlt (Nat.cast_nonneg _)
    have hδ1 : 0 ≤ 1 - δ := by linarith
    set ℓ := Nat.ceil (Real.log (1 / ε) / δ)
    obtain ⟨D, hDcard, hRcard⟩ :=
      exists_iterated_dom_step G hδ1 (exists_vertex_large_inter G hVpos hdeg) ℓ
    refine ⟨D, hDcard, ?_⟩
    have hexp1 : (1 - δ) ^ ℓ ≤ Real.exp (-δ * (ℓ : ℝ)) := by
      calc
        (1 - δ) ^ ℓ ≤ (Real.exp (-δ)) ^ ℓ :=
          pow_le_pow_left₀ hδ1 (Real.one_sub_le_exp_neg δ) ℓ
        _ = Real.exp ((ℓ : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) ℓ).symm
        _ = Real.exp (-δ * (ℓ : ℝ)) := by ring_nf
    have hceil : Real.log (1 / ε) ≤ (ℓ : ℝ) * δ :=
      (div_le_iff₀ hδ).mp (Nat.le_ceil _)
    have hexp2 : Real.exp (-δ * (ℓ : ℝ)) ≤ ε := by
      have hneg : -δ * (ℓ : ℝ) ≤ Real.log ε := by
        have hlog : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
        linarith
      calc
        Real.exp (-δ * (ℓ : ℝ)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hneg
        _ = ε := Real.exp_log hε
    calc
      ((univ \ (D ∪ D.biUnion fun d ↦ G.neighborFinset d)).card : ℝ)
        ≤ (1 - δ) ^ ℓ * (Fintype.card V : ℝ) := hRcard
      _ ≤ Real.exp (-δ * (ℓ : ℝ)) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right hexp1 (Nat.cast_nonneg _)
      _ ≤ ε * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right hexp2 (Nat.cast_nonneg _)

end AlmostDom

/-! ### 2. Sparse Vertices in Regular Pairs -/

section SparseVertices

private lemma card_interedges_eq_sum_neighbor_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :
    #(G.interedges U W) = ∑ u ∈ U, (G.neighborFinset u ∩ W).card := by
  rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [card_map]
    congr 1
    ext w
    simp [and_comm]
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := hx₁
    obtain ⟨_, _, h2⟩ := hx₂
    exact hne (Prod.mk.inj h2).1.symm

/-- In an `ε`-regular pair `(U, W)` of nonempty disjoint vertex subsets with edge density greater
than `2 * ε`, fewer than `ε * |U|` vertices in `U` have fewer than `ε * |W|` neighbors in `W`. -/
theorem card_sparse_vertices_lt_of_isUniform {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    {U W : Finset V} (hU : U.Nonempty) (hW : W.Nonempty) (hdisj : Disjoint U W)
    (hunif : G.IsUniform ε U W) (hdens : 2 * ε < (G.edgeDensity U W : ℝ)) :
    ((U.filter fun u ↦ ((G.neighborFinset u ∩ W).card : ℝ) < ε * (W.card : ℝ)).card : ℝ) <
      ε * (U.card : ℝ) := by
  set U' := U.filter fun u ↦ ((G.neighborFinset u ∩ W).card : ℝ) < ε * (W.card : ℝ)
  have hU'sub : U' ⊆ U :=
    (subset_sdiff.mpr ⟨filter_subset _ U, disjoint_of_subset_left (filter_subset _ U) hdisj⟩).trans
      sdiff_subset
  by_contra hge
  push Not at hge
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hU'pos : (0 : ℝ) < (U'.card : ℝ) := lt_of_lt_of_le (mul_pos hε hUpos) hge
  have hU'ne : U'.Nonempty := card_pos.mp (Nat.cast_pos.mp hU'pos)
  have hdens_le_one : (G.edgeDensity U W : ℝ) ≤ 1 := by
    exact_mod_cast G.edgeDensity_le_one U W
  have hε_lt_one : ε < 1 := by linarith
  have hW_size : (W.card : ℝ) * ε ≤ (W.card : ℝ) := by nlinarith
  have hU'_size : (U.card : ℝ) * ε ≤ (U'.card : ℝ) := by linarith
  have habs := hunif hU'sub Subset.rfl hU'_size hW_size
  have hdensU' : ε < (G.edgeDensity U' W : ℝ) := by
    have hsub := (abs_lt.mp habs).1
    linarith
  have hsum_lt :
      ∑ u ∈ U', ((G.neighborFinset u ∩ W).card : ℝ) < ∑ _u ∈ U', ε * (W.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hU'ne fun u hu ↦ (mem_filter.mp hu).2
  have hsum_eq :
      (#(G.interedges U' W) : ℝ) = ∑ u ∈ U', ((G.neighborFinset u ∩ W).card : ℝ) := by
    exact_mod_cast card_interedges_eq_sum_neighbor_inter G U' W
  simp only [sum_const, nsmul_eq_mul] at hsum_lt
  have hedge_lt : (#(G.interedges U' W) : ℝ) < ε * ((U'.card : ℝ) * (W.card : ℝ)) := by
    linarith
  have hdens_eq :
      (G.edgeDensity U' W : ℝ) = (#(G.interedges U' W) : ℝ) / ((U'.card : ℝ) * (W.card : ℝ)) := by
    rw [← G.card_interedges_div_card]
    push_cast
    rfl
  rw [hdens_eq, lt_div_iff₀ (mul_pos hU'pos hWpos)] at hdensU'
  linarith

end SparseVertices

/-! ### 3. Degree-Form Szemerédi Regularity Lemma -/

section DegreeRegularity

private lemma abs_edgeDensity_sub_lt_of_isUniform {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ε' : ℝ} (hε_le : ε ≤ 1)
    {U W A B : Finset V} (hAU : A ⊆ U) (hBW : B ⊆ W)
    (hA : (U.card : ℝ) * ε' ≤ (A.card : ℝ) * ε)
    (hB : (W.card : ℝ) * ε' ≤ (B.card : ℝ) * ε)
    (hunif : G.IsUniform ε' U W) :
    |(G.edgeDensity A B : ℝ) - (G.edgeDensity U W : ℝ)| < ε' := by
  have hA' : (U.card : ℝ) * ε' ≤ (A.card : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (A.card : ℝ) from Nat.cast_nonneg _]
  have hB' : (W.card : ℝ) * ε' ≤ (B.card : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (B.card : ℝ) from Nat.cast_nonneg _]
  exact hunif hAU hBW hA' hB'

private lemma isUniform_sub_of_isUniform {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ε' : ℝ} (hε_le : ε ≤ 1)
    (h2ε' : 2 * ε' ≤ ε) {U W A B : Finset V} (hAU : A ⊆ U) (hBW : B ⊆ W)
    (hA : (U.card : ℝ) * ε' ≤ (A.card : ℝ) * ε)
    (hB : (W.card : ℝ) * ε' ≤ (B.card : ℝ) * ε)
    (hunif : G.IsUniform ε' U W) :
    G.IsUniform ε A B := by
  have hAB : |(G.edgeDensity A B : ℝ) - (G.edgeDensity U W : ℝ)| < ε' :=
    abs_edgeDensity_sub_lt_of_isUniform G hε_le hAU hBW hA hB hunif
  intro A' hA'A B' hB'B hA'card hB'card
  have hA'U : (U.card : ℝ) * ε' ≤ (A'.card : ℝ) := hA.trans hA'card
  have hB'W : (W.card : ℝ) * ε' ≤ (B'.card : ℝ) := hB.trans hB'card
  have hA'B' : |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity U W : ℝ)| < ε' :=
    hunif (hA'A.trans hAU) (hB'B.trans hBW) hA'U hB'W
  have htri :
      |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| ≤
        |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity U W : ℝ)| +
          |(G.edgeDensity A B : ℝ) - (G.edgeDensity U W : ℝ)| := by
    simpa [abs_sub_comm] using
      abs_sub_le (G.edgeDensity A' B' : ℝ) (G.edgeDensity U W : ℝ) (G.edgeDensity A B : ℝ)
  linarith

private lemma exists_disjoint_slices {V : Type*} [DecidableEq V] {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∃ (q : ℕ) (f : Fin q → Finset V),
        q = S.card / m ∧
        (∀ r, f r ⊆ S) ∧
        (∀ r, (f r).card = m) ∧
        Pairwise (Disjoint on f) ∧
        (S \ univ.biUnion f).card = S.card % m := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hS
    by_cases hlt : S.card < m
    · refine ⟨0, Fin.elim0, ?_, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
        fun r ↦ Fin.elim0 r, ?_⟩
      · exact (Nat.div_eq_of_lt hlt).symm
      · simp [Nat.mod_eq_of_lt hlt]
    · push Not at hlt
      obtain ⟨A, hAS, hAcard⟩ := exists_subset_card_eq hlt
      have hSA_card : (S \ A).card = S.card - m := by
        rw [card_sdiff_of_subset hAS, hAcard]
      have hlt_k : (S \ A).card < k := by omega
      obtain ⟨q', f', hq', hf'sub, hf'card, hf'disj, hf'rem⟩ := ih _ hlt_k (S \ A) rfl
      refine ⟨q' + 1, Fin.cons A f', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hq', hSA_card, Nat.div_eq_sub_div hm hlt]
      · intro r
        refine Fin.cases hAS (fun r' ↦ (hf'sub r').trans sdiff_subset) r
      · intro r
        refine Fin.cases hAcard hf'card r
      · intro r₁ r₂ hne
        cases r₁ using Fin.cases with
        | zero =>
          cases r₂ using Fin.cases with
          | zero => exact absurd rfl hne
          | succ r₂' =>
            dsimp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
            exact disjoint_of_subset_right (hf'sub r₂') disjoint_sdiff
        | succ r₁' =>
          cases r₂ using Fin.cases with
          | zero =>
            dsimp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
            exact disjoint_of_subset_left (hf'sub r₁') disjoint_sdiff.symm
          | succ r₂' =>
            dsimp only [Function.onFun, Fin.cons_succ]
            exact hf'disj fun h ↦ hne (congrArg Fin.succ h)
      · have hbi :
            S \ univ.biUnion (Fin.cons A f') = (S \ A) \ univ.biUnion f' := by
          ext x
          simp only [mem_sdiff, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ,
            Fin.cons_zero, Fin.cons_succ, not_or]
          tauto
        rw [hbi, hf'rem, hSA_card, Nat.mod_eq_sub_mod hlt]

private def cleanedSubgraph {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ζ : ℝ} {p : ℕ}
    (V₀ : Finset V) (part : Fin p → Finset V) (parent : Fin p → Finset V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧
    (u ∈ V₀ ∨ w ∈ V₀ ∨
      ∃ (i j : Fin p), u ∈ part i ∧ w ∈ part j ∧
        i ≠ j ∧ parent i ≠ parent j ∧
        G.IsUniform ε (part i) (part j) ∧ ζ < (G.edgeDensity (part i) (part j) : ℝ))
  symm := ⟨by
    intro u w
    rintro ⟨hadj, hu | hw | ⟨i, j, hui, hwj, hij, hpar, hunif, hdens⟩⟩
    · exact ⟨hadj.symm, Or.inr (Or.inl hu)⟩
    · exact ⟨hadj.symm, Or.inl hw⟩
    · refine ⟨hadj.symm, Or.inr (Or.inr ⟨j, i, hwj, hui, hij.symm, hpar.symm, hunif.symm, ?_⟩)⟩
      rwa [edgeDensity_comm]⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

private lemma cleanedSubgraph_le {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ζ : ℝ} {p : ℕ}
    (V₀ : Finset V) (part : Fin p → Finset V) (parent : Fin p → Finset V) :
    cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent ≤ G :=
  fun _ _ h ↦ h.1

private lemma cleanedSubgraph_isIndepSet {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ζ : ℝ} {p : ℕ}
    {V₀ : Finset V} {part : Fin p → Finset V} {parent : Fin p → Finset V}
    (hV₀ : ∀ i, Disjoint V₀ (part i)) (hdisj : Pairwise (Disjoint on part)) (i : Fin p) :
    (cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent).IsIndepSet (part i : Set V) := by
  intro u hu v hv _ hadj
  rcases hadj.2 with hu₀ | hv₀ | ⟨i', j', hui', hvj', hij', _, _, _⟩
  · exact Finset.disjoint_left.mp (hV₀ i) hu₀ hu
  · exact Finset.disjoint_left.mp (hV₀ i) hv₀ hv
  · have hi : i = i' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hu hui'
    have hj : i = j' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hv hvj'
    exact hij' (hi.symm.trans hj)

private lemma cleanedSubgraph_uniform_and_density {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ζ : ℝ} (hε : 0 < ε) {p : ℕ}
    {V₀ : Finset V} {part : Fin p → Finset V} {parent : Fin p → Finset V}
    (hV₀ : ∀ i, Disjoint V₀ (part i)) (hdisj : Pairwise (Disjoint on part))
    [DecidableRel (cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent).Adj]
    {i j : Fin p} (hij : i ≠ j) :
    let G' := cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent
    G'.IsUniform ε (part i) (part j) ∧
      ((G'.edgeDensity (part i) (part j) : ℝ) = 0 ∨
        ζ < (G'.edgeDensity (part i) (part j) : ℝ)) := by
  classical
  intro G'
  have hiff : ∀ u ∈ part i, ∀ w ∈ part j,
      G'.Adj u w ↔ G.Adj u w ∧
        (parent i ≠ parent j ∧ G.IsUniform ε (part i) (part j) ∧
          ζ < (G.edgeDensity (part i) (part j) : ℝ)) := by
    intro u hu w hw
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      rcases h.2 with hu₀ | hw₀ | ⟨i', j', hui', hwj', _, hpar, hunif, hdens⟩
      · exact absurd hu (Finset.disjoint_left.mp (hV₀ i) hu₀)
      · exact absurd hw (Finset.disjoint_left.mp (hV₀ j) hw₀)
      · have hi : i = i' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hu hui'
        have hj : j = j' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hw hwj'
        subst hi; subst hj
        exact ⟨hpar, hunif, hdens⟩
    · rintro ⟨hadj, hpar, hunif, hdens⟩
      exact ⟨hadj, Or.inr (Or.inr ⟨i, j, hu, hw, hij, hpar, hunif, hdens⟩)⟩
  by_cases hcond :
      parent i ≠ parent j ∧ G.IsUniform ε (part i) (part j) ∧
        ζ < (G.edgeDensity (part i) (part j) : ℝ)
  · have hinter_eq : ∀ {A B : Finset V}, A ⊆ part i → B ⊆ part j →
        G'.interedges A B = G.interedges A B := by
      intro A B hA hB
      ext ⟨u, w⟩
      simp only [SimpleGraph.mem_interedges_iff]
      constructor
      · exact fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
      · intro h
        exact ⟨h.1, h.2.1, (hiff u (hA h.1) w (hB h.2.1)).mpr ⟨h.2.2, hcond⟩⟩
    have hdens_eq : ∀ {A B : Finset V}, A ⊆ part i → B ⊆ part j →
        G'.edgeDensity A B = G.edgeDensity A B := by
      intro A B hA hB
      simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
      rw [← SimpleGraph.interedges, ← SimpleGraph.interedges, hinter_eq hA hB]
    refine ⟨?_, Or.inr ?_⟩
    · intro A hA B hB hAc hBc
      rw [hdens_eq hA hB, hdens_eq Subset.rfl Subset.rfl]
      exact hcond.2.1 hA hB hAc hBc
    · rw [hdens_eq Subset.rfl Subset.rfl]
      exact hcond.2.2
  · have hinter_empty : ∀ {A B : Finset V}, A ⊆ part i → B ⊆ part j →
        G'.interedges A B = ∅ := by
      intro A B hA hB
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨u, w⟩ h
      rw [SimpleGraph.mem_interedges_iff] at h
      exact hcond ((hiff u (hA h.1) w (hB h.2.1)).mp h.2.2).2
    have hdens_zero : ∀ {A B : Finset V}, A ⊆ part i → B ⊆ part j →
        G'.edgeDensity A B = 0 := by
      intro A B hA hB
      simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
      rw [← SimpleGraph.interedges, hinter_empty hA hB, card_empty, Nat.cast_zero, zero_div]
    refine ⟨?_, Or.inl ?_⟩
    · intro A hA B hB _ _
      rw [hdens_zero hA hB, hdens_zero Subset.rfl Subset.rfl, sub_self, abs_zero]
      exact hε
    · rw [hdens_zero Subset.rfl Subset.rfl, Rat.cast_zero]

private lemma card_badClusters_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {η : ℝ} (hη : 0 < η)
    (Q : Finpartition (univ : Finset V)) (hQ_unif : Q.IsUniform G (η ^ 2)) :
    let nonUnif (U : Finset V) := {W ∈ Q.parts | U ≠ W ∧ ¬G.IsUniform (η ^ 2) U W}
    let bad := {U ∈ Q.parts | η * (#Q.parts : ℝ) < ((nonUnif U).card : ℝ)}
    (bad.card : ℝ) ≤ η * (#Q.parts : ℝ) := by
  intro nonUnif bad
  rcases Nat.eq_zero_or_pos #Q.parts with hk0 | hkpos
  · have hemp : Q.parts = ∅ := Finset.card_eq_zero.mp hk0
    simp [bad, hemp]
  · have hkR : (0 : ℝ) < (#Q.parts : ℝ) := Nat.cast_pos.mpr hkpos
    have hnonunif_eq :
        Q.nonUniforms G (η ^ 2) =
          Q.parts.biUnion (fun U ↦ (nonUnif U).image (fun W ↦ (U, W))) := by
      ext ⟨U, W⟩
      simp only [Finpartition.mk_mem_nonUniforms, mem_biUnion, mem_image, mem_filter, nonUnif,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hU, hW, hUW, hn⟩
        exact ⟨U, hU, W, ⟨hW, hUW, hn⟩, rfl, rfl⟩
      · rintro ⟨U', hU', W', ⟨hW', hUW', hn⟩, rfl, rfl⟩
        exact ⟨hU', hW', hUW', hn⟩
    have hcard_eq :
        #(Q.nonUniforms G (η ^ 2)) = ∑ U ∈ Q.parts, (nonUnif U).card := by
      rw [hnonunif_eq, card_biUnion]
      · refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [card_image_of_injective]
        intro W₁ W₂ h
        exact (Prod.mk.inj h).2
      · intro U₁ _ U₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [mem_image] at hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := hp₁
        obtain ⟨_, _, h2⟩ := hp₂
        exact hne (Prod.mk.inj h2).1.symm
    have hsum1 : (bad.card : ℝ) * (η * (#Q.parts : ℝ)) ≤ ∑ U ∈ bad, ((nonUnif U).card : ℝ) := by
      calc
        (bad.card : ℝ) * (η * (#Q.parts : ℝ)) = ∑ _U ∈ bad, η * (#Q.parts : ℝ) := by
          simp [nsmul_eq_mul]
        _ ≤ ∑ U ∈ bad, ((nonUnif U).card : ℝ) :=
          Finset.sum_le_sum fun U hU ↦ (mem_filter.mp hU).2.le
    have hsum2 : ∑ U ∈ bad, ((nonUnif U).card : ℝ) ≤ ∑ U ∈ Q.parts, ((nonUnif U).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have hsum3 : ∑ U ∈ Q.parts, ((nonUnif U).card : ℝ) = (#(Q.nonUniforms G (η ^ 2)) : ℝ) := by
      exact_mod_cast hcard_eq.symm
    have hsum4 :
        (#(Q.nonUniforms G (η ^ 2)) : ℝ) ≤ ((#Q.parts : ℝ) * (#Q.parts : ℝ)) * η ^ 2 := by
      have h1 : (#(Q.nonUniforms G (η ^ 2)) : ℝ) ≤ ((#Q.parts * (#Q.parts - 1) : ℕ) : ℝ) * η ^ 2 :=
        hQ_unif
      have h2 : (#Q.parts * (#Q.parts - 1) : ℕ) ≤ #Q.parts * #Q.parts :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2R : ((#Q.parts * (#Q.parts - 1) : ℕ) : ℝ) ≤ (#Q.parts : ℝ) * (#Q.parts : ℝ) := by
        exact_mod_cast h2
      nlinarith [sq_nonneg η]
    have hprod :
        (bad.card : ℝ) * (η * (#Q.parts : ℝ)) ≤ (η * (#Q.parts : ℝ)) * (η * (#Q.parts : ℝ)) := by
      linarith [show ((#Q.parts : ℝ) * (#Q.parts : ℝ)) * η ^ 2 =
        (η * (#Q.parts : ℝ)) * (η * (#Q.parts : ℝ)) by ring]
    exact le_of_mul_le_mul_right hprod (mul_pos hη hkR)

private lemma card_badDegVertsIn_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {η ζ : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (Q : Finpartition (univ : Finset V)) {U : Finset V} (hU : U ∈ Q.parts) :
    let lowDens :=
      {W ∈ Q.parts | U ≠ W ∧ G.IsUniform (η ^ 2) U W ∧ (G.edgeDensity U W : ℝ) ≤ ζ + η ^ 2}
    let badPartners (v : V) :=
      {W ∈ lowDens | (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}
    let badVerts := {v ∈ U | η * (#Q.parts : ℝ) < ((badPartners v).card : ℝ)}
    (badVerts.card : ℝ) ≤ η * (#U : ℝ) := by
  intro lowDens badPartners badVerts
  have hUne : U.Nonempty := Q.nonempty_of_mem_parts hU
  have : Nonempty V := ⟨hUne.choose⟩
  have hkpos : 0 < #Q.parts := (Q.parts_nonempty univ_nonempty.ne_empty).card_pos
  have hkR : (0 : ℝ) < (#Q.parts : ℝ) := Nat.cast_pos.mpr hkpos
  have hUpos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη
  have hη2_le : η ^ 2 ≤ 1 := by nlinarith
  have hAW : ∀ W ∈ lowDens,
      (({v ∈ U | (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}).card : ℝ) <
        η ^ 2 * (#U : ℝ) := by
    intro W hW
    obtain ⟨hWQ, _, hunif, hdens⟩ := mem_filter.mp hW
    set A := {v ∈ U | (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}
    by_contra hge
    push Not at hge
    have hApos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (mul_pos hη2_pos hUpos) hge
    have hAne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hApos)
    have hWpos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.mpr (Q.nonempty_of_mem_parts hWQ).card_pos
    have hWsize : (#W : ℝ) * η ^ 2 ≤ (#W : ℝ) := by nlinarith
    have hAsize : (#U : ℝ) * η ^ 2 ≤ (#A : ℝ) := by linarith
    have habs := hunif (filter_subset _ U) Subset.rfl hAsize hWsize
    have hdens_upper : (G.edgeDensity A W : ℝ) < ζ + 2 * η ^ 2 := by
      have h1 := (abs_lt.mp habs).2
      linarith
    have hsum_lt :
        ∑ _v ∈ A, (ζ + 2 * η ^ 2) * (#W : ℝ) < ∑ v ∈ A, ((G.neighborFinset v ∩ W).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hAne fun v hv ↦ (mem_filter.mp hv).2
    have hsum_eq :
        (#(G.interedges A W) : ℝ) = ∑ v ∈ A, ((G.neighborFinset v ∩ W).card : ℝ) := by
      exact_mod_cast card_interedges_eq_sum_neighbor_inter G A W
    simp only [sum_const, nsmul_eq_mul] at hsum_lt
    have hdens_eq :
        (G.edgeDensity A W : ℝ) = (#(G.interedges A W) : ℝ) / ((#A : ℝ) * (#W : ℝ)) := by
      rw [← G.card_interedges_div_card]
      push_cast
      rfl
    rw [hdens_eq, div_lt_iff₀ (mul_pos hApos hWpos)] at hdens_upper
    linarith
  have hdouble :
      ∑ v ∈ U, ((badPartners v).card : ℝ) =
        ∑ W ∈ lowDens,
          (({v ∈ U |
            (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}).card : ℝ) := by
    have hnat :
        ∑ v ∈ U, (badPartners v).card =
          ∑ W ∈ lowDens,
            ({v ∈ U | (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}).card := by
      simp_rw [badPartners, card_filter]
      rw [Finset.sum_comm]
    exact_mod_cast hnat
  have hsum1 :
      (badVerts.card : ℝ) * (η * (#Q.parts : ℝ)) ≤ ∑ v ∈ badVerts, ((badPartners v).card : ℝ) := by
    calc
      (badVerts.card : ℝ) * (η * (#Q.parts : ℝ)) = ∑ _v ∈ badVerts, η * (#Q.parts : ℝ) := by
        simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ badVerts, ((badPartners v).card : ℝ) :=
        Finset.sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
  have hsum2 :
      ∑ v ∈ badVerts, ((badPartners v).card : ℝ) ≤ ∑ v ∈ U, ((badPartners v).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have hsum3 :
      ∑ W ∈ lowDens,
        (({v ∈ U | (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}).card : ℝ) ≤
        ∑ _W ∈ lowDens, η ^ 2 * (#U : ℝ) :=
    Finset.sum_le_sum fun W hW ↦ (hAW W hW).le
  have hlow_card : (lowDens.card : ℝ) ≤ (#Q.parts : ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  simp only [sum_const, nsmul_eq_mul] at hsum3
  have hprod :
      (badVerts.card : ℝ) * (η * (#Q.parts : ℝ)) ≤ (η * (#U : ℝ)) * (η * (#Q.parts : ℝ)) := by
    nlinarith [mul_nonneg hη2_pos.le hUpos.le]
  exact le_of_mul_le_mul_right hprod (mul_pos hη hkR)

private lemma cleanedSubgraph_degree_bound_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε η ζ : ℝ} (hε : 0 < ε) (hε_lt1 : ε < 1)
    (hη : 0 < η) (hη_lt1 : η < 1) (hη_bound : 16 * η ≤ ε) (hζ : 0 ≤ ζ)
    (Q : Finpartition (univ : Finset V)) {L : ℕ} (hL_bound : 16 / ε ≤ (L : ℝ))
    (hk_low : L ≤ #Q.parts)
    (hpart_le : ∀ U ∈ Q.parts, (#U : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (#Q.parts : ℝ))
    {p m : ℕ} {V₀ : Finset V} {part parent : Fin p → Finset V}
    (hunion : V₀ ∪ univ.biUnion part = univ)
    (hsub_par : ∀ i : Fin p, part i ⊆ parent i)
    (hpar_mem : ∀ i : Fin p, parent i ∈ Q.parts)
    (hcard_part : ∀ i : Fin p, (part i).card = m)
    (hratio : ∀ U ∈ Q.parts, (#U : ℝ) * η ^ 2 ≤ (m : ℝ) * ε)
    [DecidableRel (cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent).Adj]
    {v : V} (hv₀ : v ∉ V₀)
    (hUnotBad : ∀ i : Fin p, v ∈ part i →
      ((({W ∈ Q.parts | parent i ≠ W ∧ ¬G.IsUniform (η ^ 2) (parent i) W}).card : ℝ)) ≤
        η * (#Q.parts : ℝ))
    (hvNotBadIn : ∀ i : Fin p, v ∈ part i →
      (({W ∈ {W ∈ Q.parts | parent i ≠ W ∧ G.IsUniform (η ^ 2) (parent i) W ∧
          (G.edgeDensity (parent i) W : ℝ) ≤ ζ + η ^ 2} |
        (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}).card : ℝ) ≤
        η * (#Q.parts : ℝ)) :
    (G.degree v : ℝ) - (ζ + ε) * (Fintype.card V : ℝ) ≤
      ((cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent).degree v : ℝ) := by
  have : Nonempty V := ⟨v⟩
  set n := Fintype.card V
  set k := #Q.parts
  have hkpos : 0 < k := (Q.parts_nonempty univ_nonempty.ne_empty).card_pos
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hη2_le_η : η ^ 2 ≤ η := by nlinarith
  let G' := cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent
  have hv_mem : v ∈ univ.biUnion part :=
    (mem_union.mp (hunion ▸ mem_univ v)).resolve_left hv₀
  obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv_mem
  let U := parent i
  have hUQ : U ∈ Q.parts := hpar_mem i
  let nonUnifU := {W ∈ Q.parts | U ≠ W ∧ ¬G.IsUniform (η ^ 2) U W}
  let lowDensU :=
    {W ∈ Q.parts | U ≠ W ∧ G.IsUniform (η ^ 2) U W ∧ (G.edgeDensity U W : ℝ) ≤ ζ + η ^ 2}
  let badPartnersUv :=
    {W ∈ lowDensU | (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}
  let lost := G.neighborFinset v \ G'.neighborFinset v
  have hlost_eq : G.degree v = G'.degree v + lost.card := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hsub : G'.neighborFinset v ⊆ G.neighborFinset v := by
      intro w hw
      exact (SimpleGraph.mem_neighborFinset G v w).mpr
        (cleanedSubgraph_le G V₀ part parent ((SimpleGraph.mem_neighborFinset G' v w).mp hw))
    exact (card_sdiff_add_card_eq_card hsub).symm.trans (add_comm _ _)
  have hlost_sub :
      lost ⊆ U ∪ nonUnifU.biUnion id ∪ badPartnersUv.biUnion id ∪
        (lowDensU \ badPartnersUv).biUnion (fun W ↦ G.neighborFinset v ∩ W) := by
    intro w hw
    simp only [lost, mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨hadj, hnadj⟩ := hw
    have hw₀ : w ∉ V₀ := fun hw₀ ↦ hnadj ⟨hadj, Or.inr (Or.inl hw₀)⟩
    have hw_mem : w ∈ univ.biUnion part :=
      (mem_union.mp (hunion ▸ mem_univ w)).resolve_left hw₀
    obtain ⟨j, _, hwj⟩ := mem_biUnion.mp hw_mem
    let W := parent j
    have hWQ : W ∈ Q.parts := hpar_mem j
    have hwW : w ∈ W := hsub_par j hwj
    by_cases hUW : U = W
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (hUW ▸ hwW))))))
    · have hij : i ≠ j := fun h ↦ hUW (congrArg parent h)
      by_cases hunifUW : G.IsUniform (η ^ 2) U W
      · by_cases hdensUW : (G.edgeDensity U W : ℝ) ≤ ζ + η ^ 2
        · have hWlow : W ∈ lowDensU := mem_filter.mpr ⟨hWQ, hUW, hunifUW, hdensUW⟩
          by_cases hWbad : W ∈ badPartnersUv
          · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
              (mem_biUnion.mpr ⟨W, hWbad, hwW⟩))))
          · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
              ⟨W, mem_sdiff.mpr ⟨hWlow, hWbad⟩,
                mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hadj, hwW⟩⟩))
        · push Not at hdensUW
          exfalso
          apply hnadj
          have hunif_ij : G.IsUniform ε (part i) (part j) :=
            isUniform_sub_of_isUniform G (ε := ε) (ε' := η ^ 2) hε_lt1.le (by nlinarith)
              (hsub_par i) (hsub_par j)
              (by rw [hcard_part i]; exact hratio U hUQ)
              (by rw [hcard_part j]; exact hratio W hWQ) hunifUW
          have habs := abs_edgeDensity_sub_lt_of_isUniform G (ε := ε) (ε' := η ^ 2) hε_lt1.le
            (hsub_par i) (hsub_par j)
            (by rw [hcard_part i]; exact hratio U hUQ)
            (by rw [hcard_part j]; exact hratio W hWQ) hunifUW
          have h1 := (abs_lt.mp habs).1
          exact ⟨hadj, Or.inr (Or.inr ⟨i, j, hvi, hwj, hij, hUW, hunif_ij, by linarith⟩)⟩
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_biUnion.mpr ⟨W, mem_filter.mpr ⟨hWQ, hUW, hunifUW⟩, hwW⟩))))))
  have hB1 : (#U : ℝ) ≤ (ε / 4) * (n : ℝ) := by
    have h1 := hpart_le U hUQ
    have hkL : (L : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_low
    have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_bound
    have h2 : 2 * (n : ℝ) / (k : ℝ) ≤ 2 * (n : ℝ) / (L : ℝ) := by gcongr
    have h3 : 2 * (n : ℝ) / (L : ℝ) ≤ (ε / 8) * (n : ℝ) := by
      rw [div_le_iff₀ hLpos]
      have := (div_le_iff₀ hε).mp hL_bound
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
  have hB2 : ((nonUnifU.biUnion id).card : ℝ) ≤ (ε / 4) * (n : ℝ) := by
    have hnu_le : (nonUnifU.card : ℝ) ≤ η * (k : ℝ) := hUnotBad i hvi
    calc
      ((nonUnifU.biUnion id).card : ℝ) ≤ ∑ W ∈ nonUnifU, (#W : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _W ∈ nonUnifU, 2 * (n : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum fun W hW ↦ hpart_le W (mem_filter.mp hW).1
      _ = (nonUnifU.card : ℝ) * (2 * (n : ℝ) / (k : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (η * (k : ℝ)) * (2 * (n : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hnu_le (by positivity)
      _ = 2 * η * (n : ℝ) := by field_simp
      _ ≤ (ε / 4) * (n : ℝ) := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
  have hB3 : ((badPartnersUv.biUnion id).card : ℝ) ≤ (ε / 4) * (n : ℝ) := by
    have hbp_le : (badPartnersUv.card : ℝ) ≤ η * (k : ℝ) := hvNotBadIn i hvi
    calc
      ((badPartnersUv.biUnion id).card : ℝ) ≤ ∑ W ∈ badPartnersUv, (#W : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _W ∈ badPartnersUv, 2 * (n : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum fun W hW ↦ hpart_le W (mem_filter.mp (mem_filter.mp hW).1).1
      _ = (badPartnersUv.card : ℝ) * (2 * (n : ℝ) / (k : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (η * (k : ℝ)) * (2 * (n : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hbp_le (by positivity)
      _ = 2 * η * (n : ℝ) := by field_simp
      _ ≤ (ε / 4) * (n : ℝ) := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
  have hB4 :
      (((lowDensU \ badPartnersUv).biUnion (fun W ↦ G.neighborFinset v ∩ W)).card : ℝ) ≤
        (ζ + ε / 4) * (n : ℝ) := by
    calc
      (((lowDensU \ badPartnersUv).biUnion
          (fun W ↦ G.neighborFinset v ∩ W)).card : ℝ)
        ≤ ∑ W ∈ lowDensU \ badPartnersUv, ((G.neighborFinset v ∩ W).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ W ∈ lowDensU \ badPartnersUv, (ζ + 2 * η ^ 2) * (#W : ℝ) := by
          refine Finset.sum_le_sum fun W hW ↦ ?_
          obtain ⟨hWlow, hWnotBad⟩ := mem_sdiff.mp hW
          by_contra hgt
          push Not at hgt
          exact hWnotBad (mem_filter.mpr ⟨hWlow, hgt⟩)
      _ = (ζ + 2 * η ^ 2) * ∑ W ∈ lowDensU \ badPartnersUv, (#W : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (ζ + 2 * η ^ 2) * ∑ W ∈ Q.parts, (#W : ℝ) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (sdiff_subset.trans (filter_subset _ _)) fun _ _ _ ↦ Nat.cast_nonneg _)
            (by nlinarith [sq_nonneg η])
      _ = (ζ + 2 * η ^ 2) * (n : ℝ) := by
          congr 1
          exact_mod_cast Q.sum_card_parts
      _ ≤ (ζ + ε / 4) * (n : ℝ) := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
  have hlost_card : (lost.card : ℝ) ≤ (ζ + ε) * (n : ℝ) := by
    have h1 :
        lost.card ≤ #U + (nonUnifU.biUnion id).card +
          (badPartnersUv.biUnion id).card +
          ((lowDensU \ badPartnersUv).biUnion (fun W ↦ G.neighborFinset v ∩ W)).card := by
      refine (card_le_card hlost_sub).trans ?_
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_union_le _ _
    have h1R :
        (lost.card : ℝ) ≤ (#U : ℝ) + ((nonUnifU.biUnion id).card : ℝ) +
          ((badPartnersUv.biUnion id).card : ℝ) +
          (((lowDensU \ badPartnersUv).biUnion
            (fun W ↦ G.neighborFinset v ∩ W)).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hdegR : (G.degree v : ℝ) = (G'.degree v : ℝ) + (lost.card : ℝ) := by
    exact_mod_cast hlost_eq
  linarith

private lemma cleanedSubgraph_degree_bound_all {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε η ζ : ℝ} (hε : 0 < ε) (hε_lt1 : ε < 1)
    (hη : 0 < η) (hη_lt1 : η < 1) (hη_bound : 16 * η ≤ ε) (hζ0 : 0 ≤ ζ)
    (Q : Finpartition (univ : Finset V)) {L : ℕ} (hL_bound : 16 / ε ≤ (L : ℝ))
    (hk_low : L ≤ #Q.parts)
    (hpart_le : ∀ U ∈ Q.parts, (#U : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (#Q.parts : ℝ))
    {p m : ℕ} {V₀ : Finset V} {part parent : Fin p → Finset V}
    (hunion : V₀ ∪ univ.biUnion part = univ)
    (hsub_par : ∀ i : Fin p, part i ⊆ parent i)
    (hpar_mem : ∀ i : Fin p, parent i ∈ Q.parts)
    (hcard_part : ∀ i : Fin p, (part i).card = m)
    (hratio : ∀ U ∈ Q.parts, (#U : ℝ) * η ^ 2 ≤ (m : ℝ) * ε)
    [DecidableRel (cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent).Adj]
    (hUnotBad : ∀ i : Fin p,
      ((({W ∈ Q.parts | parent i ≠ W ∧ ¬G.IsUniform (η ^ 2) (parent i) W}).card : ℝ)) ≤
        η * (#Q.parts : ℝ))
    (hvNotBadIn : ∀ (i : Fin p) (v : V), v ∈ part i →
      (({W ∈ {W ∈ Q.parts | parent i ≠ W ∧ G.IsUniform (η ^ 2) (parent i) W ∧
          (G.edgeDensity (parent i) W : ℝ) ≤ ζ + η ^ 2} |
        (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}).card : ℝ) ≤
        η * (#Q.parts : ℝ))
    (v : V) :
    (G.degree v : ℝ) - (ζ + ε) * (Fintype.card V : ℝ) ≤
      ((cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent).degree v : ℝ) := by
  let G' := cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent
  by_cases hv₀ : v ∈ V₀
  · have hsub : G.neighborFinset v ⊆ G'.neighborFinset v := by
      intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact ⟨hw, Or.inl hv₀⟩
    have hdeg_eq : G.degree v = G'.degree v := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine le_antisymm (card_le_card hsub) (card_le_card fun w hw ↦ ?_)
      exact (mem_neighborFinset G v w).mpr ((mem_neighborFinset G' v w).mp hw).1
    rw [hdeg_eq]
    have hloss_nonneg : 0 ≤ (ζ + ε) * (Fintype.card V : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  · exact cleanedSubgraph_degree_bound_of_not_mem G hε hε_lt1 hη hη_lt1 hη_bound hζ0 Q
      hL_bound hk_low hpart_le hunion hsub_par hpar_mem hcard_part hratio hv₀
      (fun i _ ↦ hUnotBad i) (fun i hvi ↦ hvNotBadIn i v hvi)

private lemma v0_card_le_of_parts {v0 b1 b2 b3 : ℕ} {ε n : ℝ}
    (hsub : v0 ≤ b1 + b2 + b3)
    (hb1 : (b1 : ℝ) ≤ (ε / 8) * n) (hb2 : (b2 : ℝ) ≤ (ε / 8) * n)
    (hb3 : (b3 : ℝ) ≤ (ε / 2) * n) :
    (v0 : ℝ) ≤ ε * n := by
  have hsubR : (v0 : ℝ) ≤ (b1 : ℝ) + (b2 : ℝ) + (b3 : ℝ) := by exact_mod_cast hsub
  have hsum : (b1 : ℝ) + (b2 : ℝ) + (b3 : ℝ) ≤ (ε / 8) * n + (ε / 8) * n + (ε / 2) * n :=
    add_le_add (add_le_add hb1 hb2) hb3
  have h34 : (ε / 8) * n + (ε / 8) * n + (ε / 2) * n ≤ ε * n := by nlinarith
  exact hsubR.trans (hsum.trans h34)

private lemma p_le_of_mul_m_le {p m M : ℕ} {k M₀ ε n : ℝ}
    (hε : 0 < ε) (hn_pos : 0 < n) (hk_pos : 0 < k) (hM₀_pos : 0 < M₀)
    (hpmR : (p : ℝ) * (m : ℝ) ≤ n)
    (hm_low : ε * n / (4 * k * M₀) ≤ (m : ℝ))
    (h4M : 4 * k * M₀ / ε ≤ (M : ℝ)) :
    p ≤ M := by
  have h1 : (p : ℝ) * (ε * n / (4 * k * M₀)) ≤ n :=
    (mul_le_mul_of_nonneg_left hm_low (Nat.cast_nonneg p)).trans hpmR
  have hpR : (p : ℝ) ≤ 4 * k * M₀ / ε := by
    rw [le_div_iff₀ hε]
    have h4kM : 0 ≤ 4 * k * M₀ := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 h4kM
    have hcancel : (p : ℝ) * (ε * n / (4 * k * M₀)) * (4 * k * M₀) = (p : ℝ) * ε * n := by
      field_simp
    have h2 : (p : ℝ) * ε * n ≤ (4 * k * M₀) * n := by linarith
    exact le_of_mul_le_mul_right h2 hn_pos
  exact Nat.cast_le.mp (hpR.trans h4M)

private lemma u_card_mul_eta_sq_le {u m : ℕ} {k M₀ ε η n : ℝ}
    (hε : 0 < ε) (hn0 : 0 ≤ n) (hk_pos : 0 < k) (hM₀1 : 1 ≤ M₀)
    (hη_eq : η = ε / (16 * M₀))
    (hu_le : (u : ℝ) ≤ 2 * n / k)
    (hm_low : ε * n / (4 * k * M₀) ≤ (m : ℝ)) :
    (u : ℝ) * η ^ 2 ≤ (m : ℝ) * ε := by
  have h1 : (2 * n / k) * η ^ 2 ≤ (ε * n / (4 * k * M₀)) * ε := by
    have hcalc : (2 * n / k) * η ^ 2 = (ε * n / (4 * k * M₀)) * ε / (32 * M₀) := by
      rw [hη_eq]
      field_simp
      ring
    rw [hcalc]
    exact div_le_self (by positivity) (by linarith)
  calc
    (u : ℝ) * η ^ 2 ≤ (2 * n / k) * η ^ 2 := mul_le_mul_of_nonneg_right hu_le (sq_nonneg η)
    _ ≤ (ε * n / (4 * k * M₀)) * ε := h1
    _ ≤ (m : ℝ) * ε := mul_le_mul_of_nonneg_right hm_low hε.le

private lemma exists_sliced_regular_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M₀ : ℕ} (hM₀_pos : 0 < M₀) (P : V → Fin M₀)
    {ε η ζ : ℝ} (hε : 0 < ε) (hε_lt1 : ε < 1)
    (hη : 0 < η) (hη_lt1 : η < 1) (hη_bound : 16 * η ≤ ε)
    (hη_eq : η = ε / (16 * (M₀ : ℝ)))
    {L T M : ℕ} (hL1 : 1 ≤ L)
    (hT1 : 1 ≤ T) (hM_bound : 16 * (T : ℝ) * (M₀ : ℝ) / ε ≤ (M : ℝ))
    (Q : Finpartition (univ : Finset V)) (hQ_eq : Q.IsEquipartition)
    (hk_low : L ≤ #Q.parts) (hk_up : #Q.parts ≤ T) (hQ_unif : Q.IsUniform G (η ^ 2))
    (hMn : (M : ℝ) ≤ (Fintype.card V : ℝ)) :
    ∃ (p : ℕ) (V₀ : Finset V) (part parent : Fin p → Finset V) (m : ℕ),
      p ≤ M ∧
      (∀ i : Fin p, Disjoint V₀ (part i)) ∧
      Pairwise (Disjoint on part) ∧
      V₀ ∪ univ.biUnion part = univ ∧
      (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
      (∀ i : Fin p, ∃ c : Fin M₀, ∀ v ∈ part i, P v = c) ∧
      (∀ i : Fin p, (part i).card = m) ∧
      (∀ i : Fin p, part i ⊆ parent i) ∧
      (∀ i : Fin p, parent i ∈ Q.parts) ∧
      (∀ U ∈ Q.parts, (#U : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (#Q.parts : ℝ)) ∧
      (∀ U ∈ Q.parts, (#U : ℝ) * η ^ 2 ≤ (m : ℝ) * ε) ∧
      (∀ i : Fin p,
        ((({W ∈ Q.parts | parent i ≠ W ∧ ¬G.IsUniform (η ^ 2) (parent i) W}).card : ℝ)) ≤
          η * (#Q.parts : ℝ)) ∧
      (∀ (i : Fin p) (v : V), v ∈ part i →
        (({W ∈ {W ∈ Q.parts | parent i ≠ W ∧ G.IsUniform (η ^ 2) (parent i) W ∧
            (G.edgeDensity (parent i) W : ℝ) ≤ ζ + η ^ 2} |
          (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}).card : ℝ) ≤
          η * (#Q.parts : ℝ)) := by
  set n := Fintype.card V
  set k := #Q.parts
  have hk1 : 1 ≤ k := hL1.trans hk_low
  have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hT_R : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT1
  have hM₀R : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM₀_pos
  have hnR : 16 * (T : ℝ) * (M₀ : ℝ) / ε ≤ (n : ℝ) := hM_bound.trans hMn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hnR
  have hTn : T ≤ n := by
    have h1 : (T : ℝ) ≤ 16 * (T : ℝ) * (M₀ : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [show (0 : ℝ) ≤ (T : ℝ) from Nat.cast_nonneg _]
    exact Nat.cast_le.mp (h1.trans hnR)
  have hkn : k ≤ n := hk_up.trans hTn
  have hη2_le_η : η ^ 2 ≤ η := by nlinarith
  -- Upper bound on every part size in Q.
  have hpart_le : ∀ U ∈ Q.parts, (#U : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := by
    intro U hU
    have h1 : (#U : ℝ) ≤ ((n / k : ℕ) : ℝ) + 1 := by
      have h := hQ_eq.card_part_le_average_add_one hU
      rw [card_univ] at h
      exact_mod_cast h
    have h2 : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := Nat.cast_div_le
    have h3 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
      (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hkn)
    have h4 : 2 * (n : ℝ) / (k : ℝ) = (n : ℝ) / (k : ℝ) + (n : ℝ) / (k : ℝ) := by ring
    linarith
  -- Irregular clusters and atypical-degree vertices.
  let nonUnif (U : Finset V) := {W ∈ Q.parts | U ≠ W ∧ ¬G.IsUniform (η ^ 2) U W}
  let badClusters := {U ∈ Q.parts | η * (k : ℝ) < ((nonUnif U).card : ℝ)}
  have hbadCl_card : (badClusters.card : ℝ) ≤ η * (k : ℝ) :=
    card_badClusters_le G hη Q hQ_unif
  let lowDens (U : Finset V) :=
    {W ∈ Q.parts | U ≠ W ∧ G.IsUniform (η ^ 2) U W ∧ (G.edgeDensity U W : ℝ) ≤ ζ + η ^ 2}
  let badPartners (U : Finset V) (v : V) :=
    {W ∈ lowDens U | (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}
  let badVertsIn (U : Finset V) :=
    {v ∈ U | η * (k : ℝ) < ((badPartners U v).card : ℝ)}
  let badDegVerts := Q.parts.biUnion badVertsIn
  have hbadDeg_le : (badDegVerts.card : ℝ) ≤ η * (n : ℝ) := by
    calc
      (badDegVerts.card : ℝ) ≤ ∑ U ∈ Q.parts, ((badVertsIn U).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ U ∈ Q.parts, η * (#U : ℝ) :=
        Finset.sum_le_sum fun U hU ↦ card_badDegVertsIn_le G hη hη_lt1.le Q hU
      _ = η * ∑ U ∈ Q.parts, (#U : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = η * (n : ℝ) := by
        congr 1
        exact_mod_cast Q.sum_card_parts
  -- Slice remaining vertices in good clusters into equal-sized parts of size m.
  set goodClusters := Q.parts \ badClusters
  set x₀ : ℝ := ε * (n : ℝ) / (2 * (k : ℝ) * (M₀ : ℝ))
  have hx₀_ge : 8 ≤ x₀ := by
    have hkT : (k : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hk_up
    have h1 : 8 * (2 * (k : ℝ) * (M₀ : ℝ)) ≤ 16 * (T : ℝ) * (M₀ : ℝ) := by nlinarith
    have h2 : 16 * (T : ℝ) * (M₀ : ℝ) ≤ ε * (n : ℝ) := by
      have := (div_le_iff₀ hε).mp hnR
      linarith [show (n : ℝ) * ε = ε * (n : ℝ) by ring]
    exact (le_div_iff₀ (by positivity)).mpr (h1.trans h2)
  set m : ℕ := Nat.floor x₀
  have hm_le : (m : ℝ) ≤ x₀ := Nat.floor_le (by linarith)
  have hm_gt : x₀ - 1 < (m : ℝ) := Nat.sub_one_lt_floor x₀
  have hm_ge_half : x₀ / 2 ≤ (m : ℝ) := by linarith
  have hm_pos : 0 < m := Nat.cast_pos.mp (show (0 : ℝ) < (m : ℝ) by linarith)
  let Idx := {Uc : Finset V × Fin M₀ // Uc.1 ∈ goodClusters}
  let S (x : Idx) : Finset V := (x.1.1 \ badDegVerts).filter (fun v ↦ P v = x.1.2)
  have hS_disj : Pairwise (Disjoint on S) := by
    intro x y hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvx hvy
    simp only [S, mem_filter, mem_sdiff] at hvx hvy
    have hUeq : x.1.1 = y.1.1 :=
      Q.eq_of_mem_parts (mem_sdiff.mp x.2).1 (mem_sdiff.mp y.2).1 hvx.1.1 hvy.1.1
    have hceq : x.1.2 = y.1.2 := hvx.2.symm.trans hvy.2
    exact hne (Subtype.ext (Prod.ext hUeq hceq))
  have hslice : ∀ x : Idx,
      ∃ (q : ℕ) (f : Fin q → Finset V),
        q = (S x).card / m ∧
        (∀ r, f r ⊆ S x) ∧
        (∀ r, (f r).card = m) ∧
        Pairwise (Disjoint on f) ∧
        (S x \ univ.biUnion f).card = (S x).card % m :=
    fun x ↦ exists_disjoint_slices hm_pos _ (S x) rfl
  let q (x : Idx) : ℕ := (hslice x).choose
  let f (x : Idx) : Fin (q x) → Finset V := (hslice x).choose_spec.choose
  have hq_eq : ∀ x, q x = (S x).card / m := fun x ↦ (hslice x).choose_spec.choose_spec.1
  have hf_sub : ∀ x r, f x r ⊆ S x := fun x ↦ (hslice x).choose_spec.choose_spec.2.1
  have hf_card : ∀ x r, (f x r).card = m := fun x ↦ (hslice x).choose_spec.choose_spec.2.2.1
  have hf_disj : ∀ x, Pairwise (Disjoint on f x) :=
    fun x ↦ (hslice x).choose_spec.choose_spec.2.2.2.1
  have hf_rem : ∀ x, (S x \ univ.biUnion (f x)).card = (S x).card % m :=
    fun x ↦ (hslice x).choose_spec.choose_spec.2.2.2.2
  let p : ℕ := Fintype.card (Σ x : Idx, Fin (q x))
  let eIdx : Fin p ≃ Σ x : Idx, Fin (q x) := (Fintype.equivFin _).symm
  let part (i : Fin p) : Finset V := f (eIdx i).1 (eIdx i).2
  let parent (i : Fin p) : Finset V := (eIdx i).1.1.1
  let V₀ : Finset V := univ \ univ.biUnion part
  have hpart_disj : Pairwise (Disjoint on part) := by
    intro i j hij
    dsimp only [Function.onFun, part]
    have heij : eIdx i ≠ eIdx j := eIdx.injective.ne hij
    generalize h1 : eIdx i = z₁ at heij ⊢
    generalize h2 : eIdx j = z₂ at heij ⊢
    rcases z₁ with ⟨x, r₁⟩
    rcases z₂ with ⟨y, r₂⟩
    by_cases hx : x = y
    · subst hx
      have hr : r₁ ≠ r₂ := fun h ↦ heij (congrArg (Sigma.mk x) h)
      exact hf_disj x hr
    · exact Disjoint.mono (hf_sub x r₁) (hf_sub y r₂) (hS_disj hx)
  have hV₀_disj : ∀ i : Fin p, Disjoint V₀ (part i) := by
    intro i
    rw [Finset.disjoint_left]
    intro v hv₀ hvi
    simp only [V₀, mem_sdiff, mem_univ, true_and, mem_biUnion] at hv₀
    exact hv₀ ⟨i, hvi⟩
  have hunion : V₀ ∪ univ.biUnion part = univ :=
    sdiff_union_of_subset (subset_univ _)
  have hV₀_eq :
      V₀ = badClusters.biUnion id ∪ badDegVerts ∪
        univ.biUnion (fun x : Idx ↦ S x \ univ.biUnion (f x)) := by
    ext v
    change v ∈ univ \ univ.biUnion part ↔
      v ∈ badClusters.biUnion id ∪ badDegVerts ∪
        univ.biUnion (fun x : Idx ↦ S x \ univ.biUnion (f x))
    simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_union, id_eq]
    constructor
    · intro hv
      obtain ⟨U, hU, hvU⟩ := Q.exists_mem (mem_univ v)
      by_cases hUbad : U ∈ badClusters
      · exact Or.inl (Or.inl ⟨U, hUbad, hvU⟩)
      · by_cases hvdeg : v ∈ badDegVerts
        · exact Or.inl (Or.inr hvdeg)
        · right
          have hUgood : U ∈ goodClusters := mem_sdiff.mpr ⟨hU, hUbad⟩
          let x : Idx := ⟨(U, P v), hUgood⟩
          refine ⟨x, ?_, ?_⟩
          · simp [S, x, hvU, hvdeg]
          · rintro ⟨r, hvr⟩
            refine hv ⟨eIdx.symm ⟨x, r⟩, ?_⟩
            change v ∈ f (eIdx (eIdx.symm ⟨x, r⟩)).1 (eIdx (eIdx.symm ⟨x, r⟩)).2
            rw [eIdx.apply_symm_apply]
            exact hvr
    · rintro ((⟨U, hUbad, hvU⟩ | hvdeg) | ⟨x, hvxS, hvxf⟩) ⟨i, hvi⟩
      · have hvS : v ∈ S (eIdx i).1 := hf_sub _ _ hvi
        simp only [S, mem_filter, mem_sdiff] at hvS
        have hUeq : U = (eIdx i).1.1.1 :=
          Q.eq_of_mem_parts (mem_filter.mp hUbad).1 (mem_sdiff.mp (eIdx i).1.2).1 hvU hvS.1.1
        exact (mem_sdiff.mp (eIdx i).1.2).2 (hUeq ▸ hUbad)
      · have hvS : v ∈ S (eIdx i).1 := hf_sub _ _ hvi
        simp only [S, mem_filter, mem_sdiff] at hvS
        exact hvS.1.2 hvdeg
      · have hvS : v ∈ S (eIdx i).1 := hf_sub _ _ hvi
        have hxeq : x = (eIdx i).1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hS_disj hne) hvxS hvS
        subst hxeq
        exact hvxf ⟨(eIdx i).2, hvi⟩
  have hpart_card : ∀ i, (part i).card = m := fun i ↦ hf_card _ _
  have hpart_color : ∀ i, ∃ c : Fin M₀, ∀ v ∈ part i, P v = c := fun i ↦
    ⟨(eIdx i).1.1.2, fun _ hv ↦ (mem_filter.mp (hf_sub _ _ hv)).2⟩
  have hpart_sub_parent : ∀ i, part i ⊆ parent i := fun i ↦
    (hf_sub _ _).trans ((filter_subset _ _).trans sdiff_subset)
  have hparent_good : ∀ i, parent i ∈ goodClusters := fun i ↦ (eIdx i).1.2
  have hUnotBad_goal : ∀ i : Fin p,
      ((({W ∈ Q.parts | parent i ≠ W ∧ ¬G.IsUniform (η ^ 2) (parent i) W}).card : ℝ)) ≤
        η * (#Q.parts : ℝ) := by
    intro i
    have hUnotBad : parent i ∉ badClusters := (mem_sdiff.mp (hparent_good i)).2
    by_contra hgt
    push Not at hgt
    exact hUnotBad (mem_filter.mpr ⟨(mem_sdiff.mp (hparent_good i)).1, hgt⟩)
  have hvNotBadIn_goal : ∀ (i : Fin p) (v : V), v ∈ part i →
      (({W ∈ {W ∈ Q.parts | parent i ≠ W ∧ G.IsUniform (η ^ 2) (parent i) W ∧
          (G.edgeDensity (parent i) W : ℝ) ≤ ζ + η ^ 2} |
        (ζ + 2 * η ^ 2) * (#W : ℝ) < ((G.neighborFinset v ∩ W).card : ℝ)}).card : ℝ) ≤
        η * (#Q.parts : ℝ) := by
    intro i v hvi
    have hvNotBadDeg : v ∉ badDegVerts :=
      (mem_sdiff.mp (mem_filter.mp (hf_sub _ _ hvi)).1).2
    have hvU : v ∈ parent i := hpart_sub_parent i hvi
    by_contra hgt
    push Not at hgt
    exact hvNotBadDeg (mem_biUnion.mpr
      ⟨parent i, (mem_sdiff.mp (hparent_good i)).1, mem_filter.mpr ⟨hvU, hgt⟩⟩)
  have hpar_mem_goal : ∀ i : Fin p, parent i ∈ Q.parts :=
    fun i ↦ (mem_sdiff.mp (hparent_good i)).1
  clear_value q eIdx f part parent V₀ S
  -- Bound #V₀.
  have hIdx_card : Fintype.card Idx ≤ k * M₀ := by
    let heq : Idx ≃ {U : Finset V // U ∈ goodClusters} × Fin M₀ :=
      { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun y ↦ ⟨(y.1.1, y.2), y.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h1 : Fintype.card Idx = #goodClusters * M₀ := by
      rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact h1 ▸ Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  have hm_low : ε * (n : ℝ) / (4 * (k : ℝ) * (M₀ : ℝ)) ≤ (m : ℝ) := by
    have : x₀ / 2 = ε * (n : ℝ) / (4 * (k : ℝ) * (M₀ : ℝ)) := by simp only [x₀]; ring
    linarith
  have hV₀_card : (V₀.card : ℝ) ≤ ε * (n : ℝ) := by
    have hsub_card :
        V₀.card ≤ (badClusters.biUnion id).card + badDegVerts.card +
          (univ.biUnion (fun x : Idx ↦ S x \ univ.biUnion (f x))).card := by
      rw [hV₀_eq]
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have hbadCl_verts : ((badClusters.biUnion id).card : ℝ) ≤ (ε / 8) * (n : ℝ) := by
      calc
        ((badClusters.biUnion id).card : ℝ) ≤ ∑ U ∈ badClusters, (#U : ℝ) := by
          exact_mod_cast card_biUnion_le
        _ ≤ ∑ _U ∈ badClusters, 2 * (n : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum fun U hU ↦ hpart_le U (mem_filter.mp hU).1
        _ = (badClusters.card : ℝ) * (2 * (n : ℝ) / (k : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ (η * (k : ℝ)) * (2 * (n : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hbadCl_card (by positivity)
        _ = 2 * η * (n : ℝ) := by field_simp
        _ ≤ (ε / 8) * (n : ℝ) := by nlinarith
    have hbadDeg_verts : (badDegVerts.card : ℝ) ≤ (ε / 8) * (n : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
    have hrem_verts :
        ((univ.biUnion (fun x : Idx ↦ S x \ univ.biUnion (f x))).card : ℝ) ≤
          (ε / 2) * (n : ℝ) := by
      have h1 :
          (univ.biUnion (fun x : Idx ↦ S x \ univ.biUnion (f x))).card ≤
            Fintype.card Idx * m := by
        have hsum : ∑ x : Idx, (S x \ univ.biUnion (f x)).card ≤ ∑ _x : Idx, m :=
          Finset.sum_le_sum fun x _ ↦ by rw [hf_rem]; exact (Nat.mod_lt _ hm_pos).le
        have hconst : (∑ _x : Idx, m) = Fintype.card Idx * m := by
          rw [sum_const, card_univ, smul_eq_mul]
        exact (card_biUnion_le).trans (hsum.trans hconst.le)
      have h1R :
          ((univ.biUnion (fun x : Idx ↦ S x \ univ.biUnion (f x))).card : ℝ) ≤
            (Fintype.card Idx : ℝ) * (m : ℝ) := by
        exact_mod_cast h1
      have hIdxR : (Fintype.card Idx : ℝ) ≤ (k : ℝ) * (M₀ : ℝ) := by
        exact_mod_cast hIdx_card
      have h2 : ((univ.biUnion (fun x : Idx ↦ S x \ univ.biUnion (f x))).card : ℝ) ≤
          (k : ℝ) * (M₀ : ℝ) * (m : ℝ) :=
        h1R.trans (mul_le_mul_of_nonneg_right hIdxR (Nat.cast_nonneg _))
      have h3 : (k : ℝ) * (M₀ : ℝ) * (m : ℝ) ≤ (k : ℝ) * (M₀ : ℝ) * x₀ :=
        mul_le_mul_of_nonneg_left hm_le
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have h4 : (k : ℝ) * (M₀ : ℝ) * x₀ = (ε / 2) * (n : ℝ) := by
        simp only [x₀]
        field_simp
      exact (h2.trans h3).trans_eq h4
    exact v0_card_le_of_parts hsub_card hbadCl_verts hbadDeg_verts hrem_verts
  -- Bound p ≤ M.
  have hp_le : p ≤ M := by
    have hbi_card : (univ.biUnion part).card = p * m := by
      rw [card_biUnion (fun i _ j _ hij ↦ hpart_disj hij),
        Finset.sum_congr rfl (fun i _ ↦ hpart_card i), sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hpm_le : p * m ≤ n := by
      rw [← hbi_card]
      exact card_le_univ _
    have hpmR : (p : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpm_le
    have hkT : (k : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hk_up
    have h4_le_16 : 4 * (k : ℝ) * (M₀ : ℝ) / ε ≤ 16 * (T : ℝ) * (M₀ : ℝ) / ε := by
      refine div_le_div_of_nonneg_right ?_ hε.le
      have h4k : 4 * (k : ℝ) ≤ 16 * (T : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h4k (Nat.cast_nonneg _)
    exact p_le_of_mul_m_le hε hn_pos (by positivity) (by positivity)
      hpmR hm_low (h4_le_16.trans hM_bound)
  -- Helper ratio bound for sub-parts of Q.
  have hratio : ∀ U ∈ Q.parts, (#U : ℝ) * η ^ 2 ≤ (m : ℝ) * ε :=
    fun U hU ↦ u_card_mul_eta_sq_le hε (Nat.cast_nonneg _) (by positivity) hM₀R hη_eq
      (hpart_le U hU) hm_low
  clear_value nonUnif badClusters lowDens badPartners badVertsIn badDegVerts goodClusters x₀ m p
  exact ⟨p, V₀, part, parent, m, hp_le, hV₀_disj, hpart_disj, hunion, hV₀_card,
    hpart_color, hpart_card, hpart_sub_parent, hpar_mem_goal, hpart_le, hratio,
    hUnotBad_goal, hvNotBadIn_goal⟩

private lemma exists_degree_regular_partition_large {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M₀ : ℕ} (hM₀_pos : 0 < M₀) (P : V → Fin M₀)
    {ε η ζ : ℝ} (hε : 0 < ε) (hε_lt1 : ε < 1)
    (hη : 0 < η) (hη_lt1 : η < 1) (hη_bound : 16 * η ≤ ε)
    (hη_eq : η = ε / (16 * (M₀ : ℝ))) (hζ : ζ ∈ Set.Icc (0 : ℝ) 1)
    {L T M : ℕ} (hL1 : 1 ≤ L) (hL_bound : 16 / ε ≤ (L : ℝ))
    (hT1 : 1 ≤ T) (hM_bound : 16 * (T : ℝ) * (M₀ : ℝ) / ε ≤ (M : ℝ))
    (Q : Finpartition (univ : Finset V)) (hQ_eq : Q.IsEquipartition)
    (hk_low : L ≤ #Q.parts) (hk_up : #Q.parts ≤ T) (hQ_unif : Q.IsUniform G (η ^ 2))
    (hMn : (M : ℝ) ≤ (Fintype.card V : ℝ)) :
    ∃ (p : ℕ) (V₀ : Finset V) (part : Fin p → Finset V) (m : ℕ)
      (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      p ≤ M ∧
      G' ≤ G ∧
      (∀ i : Fin p, Disjoint V₀ (part i)) ∧
      Pairwise (Disjoint on part) ∧
      V₀ ∪ univ.biUnion part = univ ∧
      (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
      (∀ i : Fin p, ∃ c : Fin M₀, ∀ v ∈ part i, P v = c) ∧
      (∀ i : Fin p, (part i).card = m) ∧
      (∀ v : V, (G.degree v : ℝ) - (ζ + ε) * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ)) ∧
      (∀ i : Fin p, G'.IsIndepSet (part i : Set V)) ∧
      (∀ {i j : Fin p}, i ≠ j →
        G'.IsUniform ε (part i) (part j) ∧
          ((G'.edgeDensity (part i) (part j) : ℝ) = 0 ∨
            ζ < (G'.edgeDensity (part i) (part j) : ℝ))) := by
  obtain ⟨p, V₀, part, parent, m, hp_le, hV₀_disj, hpart_disj, hunion, hV₀_card,
    hpart_color, hpart_card, hpart_sub_parent, hpar_mem_goal, hpart_le, hratio,
    hUnotBad_goal, hvNotBadIn_goal⟩ :=
    exists_sliced_regular_partition G hM₀_pos P hε hε_lt1 hη hη_lt1 hη_bound hη_eq
      hL1 hT1 hM_bound Q hQ_eq hk_low hk_up hQ_unif hMn
  let G' := cleanedSubgraph G (ε := ε) (ζ := ζ) V₀ part parent
  let _ : DecidableRel G'.Adj := Classical.decRel _
  refine ⟨p, V₀, part, m, G', Classical.decRel _, hp_le,
    cleanedSubgraph_le G V₀ part parent, hV₀_disj, hpart_disj, hunion, hV₀_card,
    hpart_color, hpart_card,
    cleanedSubgraph_degree_bound_all G hε hε_lt1 hη hη_lt1 hη_bound hζ.1 Q
      hL_bound hk_low hpart_le hunion hpart_sub_parent hpar_mem_goal
      hpart_card hratio hUnotBad_goal hvNotBadIn_goal,
    cleanedSubgraph_isIndepSet G hV₀_disj hpart_disj,
    fun hij ↦ cleanedSubgraph_uniform_and_density G hε hV₀_disj hpart_disj hij⟩

/-- Degree-form variant of Szemerédi's regularity lemma: for every `ε > 0` and `M₀ : ℕ`, there
exists `M` such that any finite graph `G` with a vertex coloring `P : V → Fin M₀` and any
`ζ ∈ [0, 1]` admits a partition `V₀, V₁, ..., Vₚ` (`p ≤ M`) and a spanning subgraph `G' ≤ G`
with `|V₀| ≤ ε |V(G)|`, equal-sized color-monochromatic independent parts `V₁, ..., Vₚ`, degree
loss at most `(ζ + ε) |V(G)|` at every vertex, and every pair `(Vᵢ, Vⱼ)` (`i ≠ j`) `ε`-regular
with density `0` or `> ζ` in `G'`. -/
theorem exists_degree_regular_partition {ε : ℝ} (hε : 0 < ε) (M₀ : ℕ) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Fin M₀) {ζ : ℝ},
      ζ ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (p : ℕ) (V₀ : Finset V) (part : Fin p → Finset V) (m : ℕ)
        (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        p ≤ M ∧
        G' ≤ G ∧
        (∀ i : Fin p, Disjoint V₀ (part i)) ∧
        Pairwise (Disjoint on part) ∧
        V₀ ∪ univ.biUnion part = univ ∧
        (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
        (∀ i : Fin p, ∃ c : Fin M₀, ∀ v ∈ part i, P v = c) ∧
        (∀ i : Fin p, (part i).card = m) ∧
        (∀ v : V, (G.degree v : ℝ) - (ζ + ε) * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ)) ∧
        (∀ i : Fin p, G'.IsIndepSet (part i : Set V)) ∧
        (∀ {i j : Fin p}, i ≠ j →
          G'.IsUniform ε (part i) (part j) ∧
            ((G'.edgeDensity (part i) (part j) : ℝ) = 0 ∨
              ζ < (G'.edgeDensity (part i) (part j) : ℝ))) := by
  by_cases htrivial : 1 ≤ ε ∨ M₀ = 0
  · refine ⟨0, fun {V} _ _ G _ P {ζ} hζ ↦ ?_⟩
    rcases htrivial with hε1 | rfl
    · refine ⟨0, univ, Fin.elim0, 0, ⊥, inferInstance, le_rfl, bot_le,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp, ?_,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_,
        fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩
      · simp only [card_univ]
        nlinarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _]
      · intro v
        have hdeg_le : (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) := by
          have h1 : G.degree v ≤ Fintype.card V := by
            rw [← card_neighborFinset_eq_degree, ← card_univ]
            exact card_le_univ _
          exact Nat.cast_le.mpr h1
        have hζ0 : 0 ≤ ζ := hζ.1
        simp only [SimpleGraph.bot_degree, Nat.cast_zero]
        nlinarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _]
    · have hemp : IsEmpty V := ⟨fun v ↦ Fin.elim0 (P v)⟩
      refine ⟨0, ∅, Fin.elim0, 0, ⊥, inferInstance, le_rfl, bot_le,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [univ_eq_empty], by simp,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun v ↦ IsEmpty.elim hemp v,
        fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩
  · push Not at htrivial
    obtain ⟨hε_lt1, hM₀_pos⟩ := htrivial
    have hM₀R : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hM₀_pos)
    set η : ℝ := ε / (16 * (M₀ : ℝ))
    have hη : 0 < η := div_pos hε (by positivity)
    have hη_bound : 16 * η ≤ ε := by
      have h1 : 16 * η = ε / (M₀ : ℝ) := by simp only [η]; ring
      rw [h1]
      exact div_le_self hε.le hM₀R
    have hη_lt1 : η < 1 := by linarith
    set L : ℕ := max (Nat.ceil (16 / ε)) 1
    have hL1 : 1 ≤ L := le_max_right _ _
    have hL_bound : 16 / ε ≤ (L : ℝ) :=
      (Nat.le_ceil (16 / ε)).trans (Nat.cast_le.mpr (le_max_left _ _))
    set T : ℕ := SzemerediRegularity.bound (η ^ 2) L
    have hLT : L ≤ T := SzemerediRegularity.le_bound (η ^ 2) L
    have hT1 : 1 ≤ T := hL1.trans hLT
    set M : ℕ := Nat.ceil (16 * (T : ℝ) * (M₀ : ℝ) / ε) + 1
    have hM_bound : 16 * (T : ℝ) * (M₀ : ℝ) / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    refine ⟨M, fun {V} _ _ G _ P {ζ} hζ ↦ ?_⟩
    set n := Fintype.card V
    by_cases hn_lt : n < M
    · -- Small graph: partition into singletons.
      let e : Fin n ≃ V := (Fintype.equivFin V).symm
      have hdisj : Pairwise (Disjoint on fun i : Fin n ↦ ({e i} : Finset V)) := by
        intro i j hij
        exact disjoint_singleton.mpr (e.injective.ne hij)
      have hunion : (∅ : Finset V) ∪ univ.biUnion (fun i : Fin n ↦ ({e i} : Finset V)) = univ := by
        ext v
        simp only [empty_union, mem_biUnion, mem_univ, true_and, mem_singleton]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm v, (e.apply_symm_apply v).symm⟩⟩
      by_cases hζ1 : ζ < 1
      · refine ⟨n, ∅, fun i ↦ {e i}, 1, G, inferInstance, hn_lt.le, le_rfl,
          fun _ ↦ disjoint_empty_left _, hdisj, hunion,
          by simp [mul_nonneg hε.le (Nat.cast_nonneg n)],
          fun i ↦ ⟨P (e i), by simp⟩, fun _ ↦ card_singleton _, ?_, ?_, ?_⟩
        · intro v
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _, hζ.1]
        · intro i u hu w hw hne
          simp only [coe_singleton, Set.mem_singleton_iff] at hu hw
          exact absurd (hu.trans hw.symm) hne
        · intro i j _
          refine ⟨(G.isUniform_singleton (ε := ε)).mpr hε, ?_⟩
          by_cases hadj : G.Adj (e i) (e j)
          · right
            have hinter : G.interedges {e i} {e j} = {(e i, e j)} := by
              ext ⟨u, w⟩
              simp only [SimpleGraph.mem_interedges_iff, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl, _⟩
                exact ⟨rfl, rfl⟩
              · rintro ⟨rfl, rfl⟩
                exact ⟨rfl, rfl, hadj⟩
            have hdens1 : (G.edgeDensity {e i} {e j} : ℝ) = 1 := by
              rw [← G.card_interedges_div_card, hinter]
              simp
            linarith
          · left
            have hinter : G.interedges {e i} {e j} = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              rintro ⟨u, w⟩ h
              rw [SimpleGraph.mem_interedges_iff, mem_singleton, mem_singleton] at h
              rcases h with ⟨rfl, rfl, h⟩
              exact hadj h
            simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
            rw [← SimpleGraph.interedges, hinter, card_empty, Nat.cast_zero, zero_div,
              Rat.cast_zero]
      · push Not at hζ1
        have hζeq : ζ = 1 := le_antisymm hζ.2 hζ1
        refine ⟨n, ∅, fun i ↦ {e i}, 1, ⊥, inferInstance, hn_lt.le, bot_le,
          fun _ ↦ disjoint_empty_left _, hdisj, hunion,
          by simp [mul_nonneg hε.le (Nat.cast_nonneg n)],
          fun i ↦ ⟨P (e i), by simp⟩, fun _ ↦ card_singleton _, ?_, ?_, ?_⟩
        · intro v
          have hdeg_le : (G.degree v : ℝ) ≤ (n : ℝ) := by
            have h1 : G.degree v ≤ n := by
              rw [← card_neighborFinset_eq_degree]
              exact card_le_univ _
            exact Nat.cast_le.mpr h1
          simp only [SimpleGraph.bot_degree, Nat.cast_zero, hζeq]
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _]
        · intro i u _ w _ _ h
          cases h
        · intro i j _
          refine ⟨((⊥ : SimpleGraph V).isUniform_singleton (ε := ε)).mpr hε, Or.inl ?_⟩
          simp [SimpleGraph.edgeDensity, Rel.edgeDensity, Rel.interedges]
    · push Not at hn_lt
      have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_lt
      have hTn : T ≤ n := by
        have h1 : (T : ℝ) ≤ 16 * (T : ℝ) * (M₀ : ℝ) / ε := by
          rw [le_div_iff₀ hε]
          nlinarith [show (0 : ℝ) ≤ (T : ℝ) from Nat.cast_nonneg _]
        exact Nat.cast_le.mp (h1.trans (hM_bound.trans hMn))
      have hLn : L ≤ n := hLT.trans hTn
      obtain ⟨Q, hQ_eq, hQ_low, hQ_up, hQ_unif⟩ :=
        szemeredi_regularity G (sq_pos_of_pos hη) hLn
      exact exists_degree_regular_partition_large G (Nat.pos_of_ne_zero hM₀_pos) P hε hε_lt1
        hη hη_lt1 hη_bound rfl hζ hL1 hL_bound hT1 hM_bound Q hQ_eq hQ_low hQ_up hQ_unif hMn

end DegreeRegularity

end Papers.arxiv_2609_25390

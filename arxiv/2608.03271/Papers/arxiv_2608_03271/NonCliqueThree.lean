module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Proving a conjecture
   concerning chromatic number, size and least eigenvalue", arXiv:2608.03271,
   https://arxiv.org/abs/2608.03271. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03271.AlgebraicReduction
public import Papers.arxiv_2608_03271.Defs
public import Papers.arxiv_2608_03271.Preliminaries

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Case 2.1 (`ω < χ = 3`) and Second-Moment Spectral Bound for `arXiv:2608.03271`

This module formalizes the second-moment bound `λ₁(G)^2 + λₙ(G)^2 ≤ 2 |E(G)|` (used in Case 2.2)
and Case 2.1 (`χ(G) = 3`, `ω(G) < 3`) of the proof of Theorem 1 in
`proofte.tex` (`arXiv:2608.03271`).

## Main declarations

- `Papers.arxiv_2608_03271.adjSpectralRadius_sq_add_leastAdjEigenvalue_sq_le`:
  `λ₁(G)^2 + λₙ(G)^2 ≤ 2 |E(G)|` for any finite simple graph `G` with at least one edge.
- `Papers.arxiv_2608_03271.exists_odd_isCycle_five_le`:
  every finite triangle-free `3`-chromatic graph contains an odd simple cycle of length at
  least `5`.
- `Papers.arxiv_2608_03271.triangleFree_nonBipartite_five_le_card_edgeFinset`:
  every finite triangle-free `3`-chromatic graph has at least `5` edges.
- `Papers.arxiv_2608_03271.iso_cycleGraph_five_sum_bot_of_card_edgeFinset_eq_five`:
  every finite triangle-free `3`-chromatic graph with `5` edges is isomorphic to
  `C₅ ⊔ (|V| - 5) K₁`.
- `Papers.arxiv_2608_03271.nonClique_three_bound`:
  strict spectral upper bound `λ(G)^2 < U₃(m - 3)` for every finite triangle-free `3`-chromatic
  graph.

## Source correspondence

Corresponds to `proofte.tex` (`arXiv:2608.03271`), Section 3,
Case 2.1 (lines 362--376), plus the second-moment bound used in Case 2.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03271

section SecondMoment

/-- For any finite simple graph `G` with at least one edge,
`λ₁(G)^2 + λₙ(G)^2 ≤ 2 |E(G)|`. -/
theorem adjSpectralRadius_sq_add_leastAdjEigenvalue_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    G.adjSpectralRadius ^ 2 + G.leastAdjEigenvalue ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by
  classical
  obtain ⟨e, he⟩ := hne
  have hUV : Nonempty V ∧ 2 ≤ Fintype.card V := by
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hcard : 2 ≤ Fintype.card V := by
        have hpair : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        rwa [Finset.card_pair he.ne] at hpair
      exact ⟨⟨u⟩, hcard⟩
  obtain ⟨hV, h2⟩ := hUV
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let iₙ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hi_ne : i₀ ≠ iₙ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₀, iₙ] at hv
    omega
  have hsum : G.adjSpectralRadius ^ 2 + G.leastAdjEigenvalue ^ 2 +
      ∑ i ∈ (Finset.univ.erase i₀).erase iₙ, G.adjEigenvalues i ^ 2 =
      2 * (G.edgeFinset.card : ℝ) := by
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, G.leastAdjEigenvalue_eq_adjEigenvalues_last,
      ← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
    have h1 : G.adjEigenvalues i₀ ^ 2 +
        ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2 =
        ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun i ↦ G.adjEigenvalues i ^ 2) (Finset.mem_univ i₀)
    have hiₙ_mem : iₙ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ iₙ⟩
    have h2_sum : G.adjEigenvalues iₙ ^ 2 +
        ∑ i ∈ (Finset.univ.erase i₀).erase iₙ, G.adjEigenvalues i ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2 :=
      Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ G.adjEigenvalues i ^ 2) hiₙ_mem
    linarith
  have hmid_nn : 0 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase iₙ, G.adjEigenvalues i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end SecondMoment

section NonCliqueThree

private lemma not_isBipartite_of_chromaticNumber_toNat_eq_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hχ : G.chromaticNumber.toNat = 3) : ¬ G.IsBipartite := by
  intro hbip
  have hle : G.chromaticNumber ≤ (2 : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_two_iff_isBipartite.mpr hbip
  rw [← chromaticNumber_eq_cast_toNat G, hχ] at hle
  have hnat : 3 ≤ 2 := Nat.cast_le.mp hle
  omega

private lemma cliqueFree_three_of_cliqueNum_lt_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hω : G.cliqueNum < 3) : G.CliqueFree 3 := by
  intro s hs
  have hle : s.card ≤ G.cliqueNum := hs.isClique.card_le_cliqueNum
  rw [hs.card_eq] at hle
  omega

/-- Every finite triangle-free `3`-chromatic simple graph contains an odd simple cycle of length
at least `5`. -/
theorem exists_odd_isCycle_five_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hχ : G.chromaticNumber.toNat = 3) (hω : G.cliqueNum < 3) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧ 5 ≤ c.length := by
  have hnb : ¬ G.IsBipartite := not_isBipartite_of_chromaticNumber_toNat_eq_three hχ
  have hcf : G.CliqueFree 3 := cliqueFree_three_of_cliqueNum_lt_three hω
  have h5 : (5 : ℕ∞) ≤ G.eoddGirth := SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth.mp hcf
  rw [← SimpleGraph.natCast_oddGirth_eq_eoddGirth hnb] at h5
  have h5nat : 5 ≤ G.oddGirth := by exact_mod_cast h5
  obtain ⟨u, c, hc, hodd, hlen⟩ := SimpleGraph.exists_oddGirth_eq_length hnb
  exact ⟨u, c, hc, hodd, hlen ▸ h5nat⟩

private lemma walk_edges_toFinset_subset_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (w : G.Walk u v) [DecidableEq (Sym2 V)] :
    w.edges.toFinset ⊆ G.edgeFinset := by
  intro e he
  rw [List.mem_toFinset] at he
  exact SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet he)

/-- Every finite triangle-free `3`-chromatic simple graph has at least `5` edges. -/
theorem triangleFree_nonBipartite_five_le_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hχ : G.chromaticNumber.toNat = 3)
    (hω : G.cliqueNum < 3) : 5 ≤ G.edgeFinset.card := by
  classical
  obtain ⟨u, c, hc, _, h5⟩ := exists_odd_isCycle_five_le hχ hω
  have hcard : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
  have hle : c.edges.toFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (walk_edges_toFinset_subset_edgeFinset c)
  omega

/-- Every finite triangle-free `3`-chromatic simple graph with exactly `5` edges has at least
`5` vertices and is isomorphic to `C₅ ⊔ (|V| - 5) K₁`. -/
theorem iso_cycleGraph_five_sum_bot_of_card_edgeFinset_eq_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hχ : G.chromaticNumber.toNat = 3)
    (hω : G.cliqueNum < 3) (hm : G.edgeFinset.card = 5) :
    5 ≤ Fintype.card V ∧
      Nonempty (G ≃g SimpleGraph.cycleGraph 5 ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - 5)))) := by
  classical
  obtain ⟨v₀, c, hc, _, h5⟩ := exists_odd_isCycle_five_le hχ hω
  have hcard_c : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
  have hle_c : c.edges.toFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (walk_edges_toFinset_subset_edgeFinset c)
  have hlen : c.length = 5 := by omega
  have hedges_eq : c.edges.toFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le (walk_edges_toFinset_subset_edgeFinset c) (by omega)
  cases c with
  | nil => simp at hlen
  | @cons _ v₁ _ h₀₁ c₁ =>
    cases c₁ with
    | nil => simp at hlen
    | @cons _ v₂ _ h₁₂ c₂ =>
      cases c₂ with
      | nil => simp at hlen
      | @cons _ v₃ _ h₂₃ c₃ =>
        cases c₃ with
        | nil => simp at hlen
        | @cons _ v₄ _ h₃₄ c₄ =>
          cases c₄ with
          | nil => simp at hlen
          | @cons _ v₅ _ h₄₀ c₅ =>
            cases c₅ with
            | cons _ _ => simp at hlen
            | nil =>
              have hnodup := hc.support_nodup
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or] at hnodup
              rcases hnodup with ⟨⟨hv₁₂, hv₁₃, hv₁₄, hv₁₀⟩, ⟨hv₂₃, hv₂₄, hv₂₀⟩,
                ⟨hv₃₄, hv₃₀⟩, hv₄₀, -⟩
              let f : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
              have hf_inj : Function.Injective f := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
                  first
                  | rfl
                  | exact absurd hij (by assumption)
                  | exact absurd hij.symm (by assumption)
              let S : Finset V := Finset.univ.image f
              have hS_card : S.card = 5 := by
                rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ,
                  Fintype.card_fin]
              have hcardV : 5 ≤ Fintype.card V := by
                rw [← hS_card]
                exact Finset.card_le_univ S
              have hSc_card : (Sᶜ : Finset V).card = Fintype.card V - 5 := by
                rw [Finset.card_compl, hS_card]
              let eSc : (Sᶜ : Finset V) ≃ Fin (Fintype.card V - 5) :=
                (Sᶜ : Finset V).equivFinOfCardEq hSc_card
              let g : Fin 5 ⊕ Fin (Fintype.card V - 5) → V :=
                Sum.elim f (fun j ↦ (eSc.symm j).1)
              have hg_inj : Function.Injective g := by
                rintro (i₁ | j₁) (i₂ | j₂) h
                · exact congrArg Sum.inl (hf_inj h)
                · change f i₁ = (eSc.symm j₂).1 at h
                  have hmem : f i₁ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i₁)
                  have hnot : (eSc.symm j₂).1 ∉ S := Finset.mem_compl.mp (eSc.symm j₂).2
                  exact absurd (h ▸ hmem) hnot
                · change (eSc.symm j₁).1 = f i₂ at h
                  have hmem : f i₂ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ i₂)
                  have hnot : (eSc.symm j₁).1 ∉ S := Finset.mem_compl.mp (eSc.symm j₁).2
                  exact absurd (h.symm ▸ hmem) hnot
                · exact congrArg Sum.inr (eSc.symm.injective (Subtype.ext h))
              have hg_bij : Function.Bijective g :=
                (Fintype.bijective_iff_injective_and_card g).mpr
                  ⟨hg_inj, by simp [Fintype.card_sum, Fintype.card_fin]; omega⟩
              have hadj_iff : ∀ x y : V, G.Adj x y ↔
                  s(x, y) = s(v₀, v₁) ∨ s(x, y) = s(v₁, v₂) ∨ s(x, y) = s(v₂, v₃) ∨
                    s(x, y) = s(v₃, v₄) ∨ s(x, y) = s(v₄, v₀) := by
                intro x y
                rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, ← hedges_eq,
                  List.mem_toFinset]
                simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
              have hadj_f : ∀ i j : Fin 5,
                  G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
                have hsym2 : ∀ a b c d : Fin 5,
                    s(f a, f b) = s(f c, f d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
                  fun a b c d ↦ by simp [hf_inj.eq_iff]
                intro i j
                rw [hadj_iff]
                change s(f i, f j) = s(f 0, f 1) ∨ s(f i, f j) = s(f 1, f 2) ∨
                  s(f i, f j) = s(f 2, f 3) ∨ s(f i, f j) = s(f 3, f 4) ∨
                  s(f i, f j) = s(f 4, f 0) ↔ (SimpleGraph.cycleGraph 5).Adj i j
                simp only [hsym2]
                revert i j
                decide
              have hnot_adj_compl : ∀ x y : V, x ∉ S → ¬ G.Adj x y := by
                intro x y hx hadj
                rw [hadj_iff] at hadj
                have hmem : ∀ k : Fin 5, f k ∈ S := fun k ↦
                  Finset.mem_image_of_mem f (Finset.mem_univ k)
                rcases hadj with h | h | h | h | h <;> rw [Sym2.eq_iff] at h <;>
                  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact hx (hmem 0)
                · exact hx (hmem 1)
                · exact hx (hmem 1)
                · exact hx (hmem 2)
                · exact hx (hmem 2)
                · exact hx (hmem 3)
                · exact hx (hmem 3)
                · exact hx (hmem 4)
                · exact hx (hmem 4)
                · exact hx (hmem 0)
              let isoInv : (SimpleGraph.cycleGraph 5 ⊕g
                  (⊥ : SimpleGraph (Fin (Fintype.card V - 5)))) ≃g G :=
                { toEquiv := Equiv.ofBijective g hg_bij
                  map_rel_iff' := by
                    rintro (i | j) (i' | j')
                    · change G.Adj (f i) (f i') ↔ (SimpleGraph.cycleGraph 5).Adj i i'
                      exact hadj_f i i'
                    · simp only [Equiv.ofBijective_apply, SimpleGraph.sum_adj, g, Sum.elim_inl,
                        Sum.elim_inr]
                      exact iff_of_false (fun h ↦ hnot_adj_compl _ _
                        (Finset.mem_compl.mp (eSc.symm j').2) h.symm) id
                    · simp only [Equiv.ofBijective_apply, SimpleGraph.sum_adj, g, Sum.elim_inr,
                        Sum.elim_inl]
                      exact iff_of_false (hnot_adj_compl _ _
                        (Finset.mem_compl.mp (eSc.symm j).2)) id
                    · simp only [Equiv.ofBijective_apply, SimpleGraph.sum_adj,
                        SimpleGraph.bot_adj, g, Sum.elim_inr]
                      exact iff_of_false (hnot_adj_compl _ _
                        (Finset.mem_compl.mp (eSc.symm j).2)) id }
              exact ⟨hcardV, ⟨isoInv.symm⟩⟩

/-- Strict spectral upper bound in Case 2.1 (`χ = 3`, `ω < 3`):
`λ(G)^2 < U₃(|E(G)| - 3)`. -/
theorem nonClique_three_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hχ : G.chromaticNumber.toNat = 3) (hω : G.cliqueNum < 3) :
    G.leastAdjEigenvalue ^ 2 <
      upperEigenSqBound 3 ((G.edgeFinset.card - Nat.choose 3 2 : ℕ) : ℝ) := by
  classical
  have hm5 : 5 ≤ G.edgeFinset.card := triangleFree_nonBipartite_five_le_card_edgeFinset hχ hω
  rw [show Nat.choose 3 2 = 3 by decide]
  rcases eq_or_lt_of_le hm5 with hm | hm
  · obtain ⟨_, ⟨e⟩⟩ := iso_cycleGraph_five_sum_bot_of_card_edgeFinset_eq_five hχ hω hm.symm
    rw [← hm, show (5 - 3 : ℕ) = 2 by decide, e.leastAdjEigenvalue_eq,
      (leastAdjEigenvalue_cycleGraph_five_sum_bot _).2, upperEigenSqBound_apply]
    push_cast
    have hsqrt5 : Real.sqrt 5 < 5 := by
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      nlinarith
    have hsqrt25 : Real.sqrt (((2 : ℝ) - 1) ^ 2 + 2 * 3 * (3 - 1) * 2) = 5 := by
      rw [show ((2 : ℝ) - 1) ^ 2 + 2 * 3 * (3 - 1) * 2 = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt25]
    linarith
  · have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    have hV : Nonempty V := by
      obtain ⟨e, _⟩ := hne
      induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
    obtain ⟨x, hx, heig⟩ := G.exists_eigenvector_leastAdjEigenvalue
    let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
    let H := G.between (X : Set V) (X : Set V)ᶜ
    obtain ⟨hHBip, hHle, _, hsq, _⟩ := leastAdjEigenvalue_sq_le_bipartite_cut G hx heig
    have hGnb : ¬ G.IsBipartite := not_isBipartite_of_chromaticNumber_toNat_eq_three hχ
    have hne_HG : H ≠ G := fun heq ↦ hGnb (heq ▸ hHBip)
    have hlt_card : H.edgeFinset.card < G.edgeFinset.card := by
      have hsub : H.edgeFinset ⊆ G.edgeFinset := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
          exact hHle he
      have hex : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
        by_contra! hall
        exact hne_HG (le_antisymm hHle fun u v huv ↦ hall u v huv)
      obtain ⟨u, v, huv, hnH⟩ := hex
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨s(u, v), ?_, ?_⟩)
      · exact SimpleGraph.mem_edgeFinset.mpr huv
      · intro hmem
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
        exact hnH hmem
    set s : ℕ := G.edgeFinset.card - 3
    have hs3 : 3 ≤ s := by omega
    have hm_eq : G.edgeFinset.card = s + 3 := by omega
    have hH_le_s : (H.edgeFinset.card : ℝ) ≤ (s : ℝ) + 2 := by
      have hnat : H.edgeFinset.card ≤ s + 2 := by omega
      exact_mod_cast hnat
    have hsq' : G.leastAdjEigenvalue ^ 2 ≤ (H.edgeFinset.card : ℝ) := by convert hsq
    have hlam_le : G.leastAdjEigenvalue ^ 2 ≤ (s : ℝ) + 2 := hsq'.trans hH_le_s
    have hs_real : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
    rw [upperEigenSqBound_apply]
    set R : ℝ :=
      Real.sqrt (((s : ℝ) - 1) ^ 2 + 2 * ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) * (s : ℝ))
    have hR : (s : ℝ) + 3 < R := Real.lt_sqrt_of_sq_lt (by norm_num; nlinarith)
    have hU : (s : ℝ) + 2 < ((s : ℝ) + 1 + R) / 2 := by linarith
    convert hlam_le.trans_lt hU

end NonCliqueThree

end Papers.arxiv_2608_03271

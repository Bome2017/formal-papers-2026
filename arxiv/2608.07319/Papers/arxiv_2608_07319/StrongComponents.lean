module

public import Papers.arxiv_2608_07319.SourceStates

import Papers.arxiv_2608_07319.LayerConnectivity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Chen, Jinbo Geng, Zerui Wu,
   "Reachability under arc crossing changes", arXiv:2608.07319,
   https://arxiv.org/abs/2608.07319v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Strongly Connected Components and Condensation Digraph

This module formalizes the strongly connected component decomposition and condensation digraph
structure on R1-reduced classical knot shadows with $s > 3$ crossings from
Bo Chen, Jinbo Geng, and Zerui Wu, *Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`): lower bound
$|N_\varepsilon| \ge 6$ for $s > 3$, singleton strong components $\{\alpha\}$ for every source
state $\alpha$, unification of all non-source states $N_\varepsilon$ of parity $\varepsilon$ into
a single sink component `KnotShadow.sinkSCC`, exhaustive classification of all strongly connected
components of $A_G$, and characterization of sources, sinks, and outgoing condensation arrows in
$\mathrm{SC}(A_G)$.

## Main declarations

* `Papers.arxiv_2608_07319.KnotShadow.instFintypeArcStateDigraphWCC`,
  `Papers.arxiv_2608_07319.KnotShadow.instFintypeArcStateDigraphSCC`.
* `Papers.arxiv_2608_07319.KnotShadow.six_le_card_nonSourceParityFinset`,
  `Papers.arxiv_2608_07319.KnotShadow.nonempty_nonSourceParityFinset`,
  `Papers.arxiv_2608_07319.KnotShadow.nonempty_nonSourceParitySet`,
  `Papers.arxiv_2608_07319.KnotShadow.carrier_toSCC_of_isSource`,
  `Papers.arxiv_2608_07319.KnotShadow.finset_toSCC_of_isSource`,
  `Papers.arxiv_2608_07319.KnotShadow.mem_nonSourceParitySet_of_adj`,
  `Papers.arxiv_2608_07319.KnotShadow.toSCC_eq_of_mem_nonSourceParitySet`,
  `Papers.arxiv_2608_07319.KnotShadow.existsUnique_scc_carrier_eq_nonSourceParitySet`.
* `Papers.arxiv_2608_07319.KnotShadow.sinkSCC`,
  `Papers.arxiv_2608_07319.KnotShadow.sinkSCC_def`,
  `Papers.arxiv_2608_07319.KnotShadow.carrier_sinkSCC`,
  `Papers.arxiv_2608_07319.KnotShadow.finset_sinkSCC`,
  `Papers.arxiv_2608_07319.KnotShadow.toSCC_eq_sinkSCC_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.sinkSCC_injective`,
  `Papers.arxiv_2608_07319.KnotShadow.sinkSCC_zero_ne_one`,
  `Papers.arxiv_2608_07319.KnotShadow.isStronglyConnected_induce_nonSourceParitySet`.
* `Papers.arxiv_2608_07319.KnotShadow.scc_carrier_classification_of_subset_parityStates`,
  `Papers.arxiv_2608_07319.KnotShadow.scc_carrier_classification`,
  `Papers.arxiv_2608_07319.KnotShadow.scc_in_parityStates_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.setOf_scc_subset_parityStates`,
  `Papers.arxiv_2608_07319.KnotShadow.isSink_sinkSCC`,
  `Papers.arxiv_2608_07319.KnotShadow.isSource_condensation_toSCC_of_isSource`,
  `Papers.arxiv_2608_07319.KnotShadow.isSource_condensation_toSCC`,
  `Papers.arxiv_2608_07319.KnotShadow.condensation_adj_toSCC_iff`,
  `Papers.arxiv_2608_07319.KnotShadow.isSink_iff_eq_sinkSCC_of_subset_parityStates`,
  `Papers.arxiv_2608_07319.KnotShadow.isSink_iff_eq_sinkSCC`,
  `Papers.arxiv_2608_07319.KnotShadow.setOf_singleton_source_sccs`,
  `Papers.arxiv_2608_07319.KnotShadow.card_singleton_source_sccs_le_two`.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (lines 444–455 and 734–764):
  * `\label{thm:strong}` (lines 444–452 and 734–764):
    `KnotShadow.six_le_card_nonSourceParityFinset`,
    `KnotShadow.nonempty_nonSourceParityFinset`, `KnotShadow.nonempty_nonSourceParitySet`,
    `KnotShadow.carrier_toSCC_of_isSource`, `KnotShadow.finset_toSCC_of_isSource`,
    `KnotShadow.mem_nonSourceParitySet_of_adj`, `KnotShadow.toSCC_eq_of_mem_nonSourceParitySet`,
    `KnotShadow.existsUnique_scc_carrier_eq_nonSourceParitySet`, `KnotShadow.sinkSCC`,
    `KnotShadow.carrier_sinkSCC`, `KnotShadow.finset_sinkSCC`,
    `KnotShadow.toSCC_eq_sinkSCC_iff`, `KnotShadow.sinkSCC_injective`,
    `KnotShadow.sinkSCC_zero_ne_one`, `KnotShadow.isStronglyConnected_induce_nonSourceParitySet`,
    `KnotShadow.scc_carrier_classification_of_subset_parityStates`,
    `KnotShadow.scc_carrier_classification`, `KnotShadow.scc_in_parityStates_iff`,
    `KnotShadow.setOf_scc_subset_parityStates`, `KnotShadow.isSink_sinkSCC`,
    `KnotShadow.isSource_condensation_toSCC_of_isSource`,
    `KnotShadow.isSource_condensation_toSCC`, `KnotShadow.condensation_adj_toSCC_iff`,
    `KnotShadow.isSink_iff_eq_sinkSCC_of_subset_parityStates`, `KnotShadow.isSink_iff_eq_sinkSCC`,
    `KnotShadow.setOf_singleton_source_sccs`, `KnotShadow.card_singleton_source_sccs_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

private lemma zmod2_eq_zero_or_one'' (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma mod_two_eq_of_natCast_zmod2_eq {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    a % 2 = b % 2 := by
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h

namespace KnotShadow

/-! ### Part 1: SCC Decomposition and Condensation Digraph -/

section ComponentFintype
variable {s : ℕ}

/-- Finite-type instance on weakly connected components of `G.arcStateDigraph`. -/
noncomputable instance instFintypeArcStateDigraphWCC (G : KnotShadow s) :
    Fintype G.arcStateDigraph.WCC :=
  Fintype.ofFinite _

/-- Finite-type instance on strongly connected components of `G.arcStateDigraph`. -/
noncomputable instance instFintypeArcStateDigraphSCC (G : KnotShadow s) :
    Fintype G.arcStateDigraph.SCC :=
  Fintype.ofFinite _

end ComponentFintype

section SCCDecomposition
variable {s : ℕ}

/-- On any knot shadow with $s > 3$ crossings, each non-source parity class $N_\varepsilon$
contains at least $6$ states. -/
theorem six_le_card_nonSourceParityFinset (G : KnotShadow s) (hs : 3 < s) (ε : ZMod 2) :
    6 ≤ (G.nonSourceParityFinset ε).card := by
  have hcard := G.card_nonSourceParityFinset (by omega) ε
  have hpow : 8 ≤ 2 ^ (s - 1) := by
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsrc : (G.sourceParityFinset ε).card ≤ 2 := by
    have hadd := G.card_sourceFinset_eq_add
    have hle := G.card_sourceFinset_le_two
    rcases zmod2_eq_zero_or_one'' ε with rfl | rfl <;> omega
  omega

/-- Whenever $s > 3$, the finite set $N_\varepsilon$ of non-source states of parity $\varepsilon$ is
nonempty. -/
theorem nonempty_nonSourceParityFinset (G : KnotShadow s) (hs : 3 < s) (ε : ZMod 2) :
    (G.nonSourceParityFinset ε).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6)
    (G.six_le_card_nonSourceParityFinset hs ε))

/-- Whenever $s > 3$, the set $N_\varepsilon$ of non-source states of parity $\varepsilon$ is
nonempty. -/
theorem nonempty_nonSourceParitySet (G : KnotShadow s) (hs : 3 < s) (ε : ZMod 2) :
    (G.nonSourceParitySet ε).Nonempty := by
  rw [← G.coe_nonSourceParityFinset]
  exact Finset.coe_nonempty.mpr (G.nonempty_nonSourceParityFinset hs ε)

/-- Every source state $\alpha$ of `G.arcStateDigraph` forms a singleton strongly connected
component $\{\alpha\}$. -/
theorem carrier_toSCC_of_isSource {G : KnotShadow s} {α : Fin s → ZMod 2}
    (hα : G.arcStateDigraph.IsSource α) :
    (G.arcStateDigraph.toSCC α).carrier = {α} := by
  ext β
  rw [Digraph.SCC.mem_carrier, Set.mem_singleton_iff, Digraph.toSCC_eq_iff]
  exact ⟨fun ⟨hβα, _⟩ ↦ hα.eq_of_reflTransGen hβα, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

/-- Finite-set form of `carrier_toSCC_of_isSource`: the SCC `finset` of any source state $\alpha$ is
$\{\alpha\}$. -/
theorem finset_toSCC_of_isSource {G : KnotShadow s} {α : Fin s → ZMod 2}
    (hα : G.arcStateDigraph.IsSource α) :
    (G.arcStateDigraph.toSCC α).finset = {α} := by
  rw [← Finset.coe_inj, Digraph.SCC.coe_finset, G.carrier_toSCC_of_isSource hα,
    Finset.coe_singleton]

/-- Every outgoing arrow $\alpha \to \beta$ in `G.arcStateDigraph` lands in the non-source parity
set $N_{p(\alpha)}$. -/
theorem mem_nonSourceParitySet_of_adj {G : KnotShadow s} {α β : Fin s → ZMod 2}
    (h : G.arcStateDigraph.Adj α β) :
    β ∈ G.nonSourceParitySet (stateParity α) :=
  G.mem_nonSourceParitySet_iff.mpr
    ⟨(stateParity_eq_of_adj h).symm, fun hsrc ↦ hsrc.not_adj α h⟩

private lemma exists_internal_hammingLayer_of_mem_nonSourceParitySet {G : KnotShadow s}
    (hR1 : G.IsR1Reduced) (hs : 3 < s) {ε : ZMod 2} {α : Fin s → ZMod 2}
    (hα : α ∈ G.nonSourceParitySet ε) :
    ∃ k, 1 ≤ k ∧ k ≤ s - 1 ∧ ∃ γ ∈ hammingLayer G.evenUnderAltState k,
      stateParity γ = ε ∧ G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC γ := by
  obtain ⟨hpar, hnsrc⟩ := G.mem_nonSourceParitySet_iff.mp hα
  let δ := G.evenUnderAltState
  by_cases hAlt : G.IsAlternatingState α
  · have hex : ∃ γ, G.arcStateDigraph.Adj γ α := by
      rw [Digraph.isSource_iff] at hnsrc; push Not at hnsrc; exact hnsrc
    obtain ⟨γ, hadj⟩ := hex
    have hadj_rev : G.arcStateDigraph.Adj α γ := G.adj_symm_of_isAlternatingState hR1 hAlt hadj
    have hscc : G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC γ :=
      Digraph.toSCC_eq_iff.mpr ⟨.single hadj_rev, .single hadj⟩
    have hγ_par : stateParity γ = ε := (stateParity_eq_of_adj hadj).trans hpar
    obtain ⟨i, j, hij, rfl⟩ := exists_lt_arcChangeState_of_adj hadj
    rcases (G.isAlternatingState_iff_eq_even_or_odd (by omega) α).mp hAlt with rfl | hodd
    · exact ⟨2, by omega, by omega, arcChangeState δ i j,
        arcChangeState_mem_hammingLayer_two δ hij.ne, hγ_par, hscc⟩
    · rw [G.oddUnderAltState_def] at hodd
      have hmem2 : arcChangeState α i j ∈ hammingLayer (δ + allOnesState s) 2 :=
        hodd ▸ arcChangeState_mem_hammingLayer_two (δ + allOnesState s) hij.ne
      have hmems2 : arcChangeState α i j ∈ hammingLayer δ (s - 2) :=
        (mem_hammingLayer_add_allOnesState_iff (by omega)).mp hmem2
      exact ⟨s - 2, by omega, by omega, arcChangeState α i j, hmems2, hγ_par, hscc⟩
  · let k := (diffSupport δ α).card
    have hk_le : k ≤ s := by simpa using (diffSupport δ α).card_le_univ
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      have h0 : α ∈ hammingLayer δ 0 := mem_hammingLayer_iff.mpr hk0
      rw [hammingLayer_zero, Set.mem_singleton_iff] at h0
      exact hAlt (h0 ▸ G.isAlternatingState_evenUnderAltState)
    have hk_nes : k ≠ s := by
      intro hks
      have hs' : α ∈ hammingLayer δ s := mem_hammingLayer_iff.mpr hks
      rw [hammingLayer_self, Set.mem_singleton_iff, ← G.oddUnderAltState_def] at hs'
      exact hAlt (hs' ▸ G.isAlternatingState_oddUnderAltState)
    exact ⟨k, by omega, by omega, α, mem_hammingLayer_iff.mpr rfl, hpar, rfl⟩

/-- On an R1-reduced shadow $G$ with $s > 3$ crossings, any two non-source states $\alpha, \beta$ of
equal parity $\varepsilon$ belong to the same strongly connected component of `G.arcStateDigraph`.
-/
theorem toSCC_eq_of_mem_nonSourceParitySet {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {ε : ZMod 2} {α β : Fin s → ZMod 2}
    (hα : α ∈ G.nonSourceParitySet ε) (hβ : β ∈ G.nonSourceParitySet ε) :
    G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC β := by
  obtain ⟨k₁, hk₁, hk₁', γ₁, hγ₁, hpar₁, hscc₁⟩ :=
    exists_internal_hammingLayer_of_mem_nonSourceParitySet hR1 hs hα
  obtain ⟨k₂, hk₂, hk₂', γ₂, hγ₂, hpar₂, hscc₂⟩ :=
    exists_internal_hammingLayer_of_mem_nonSourceParitySet hR1 hs hβ
  have hsum₁ := sum_eq_of_mem_hammingLayer hγ₁
  have hsum₂ := sum_eq_of_mem_hammingLayer hγ₂
  rw [← stateParity_def, ← stateParity_def, hpar₁] at hsum₁
  rw [← stateParity_def, ← stateParity_def, hpar₂] at hsum₂
  have hmod : k₁ % 2 = k₂ % 2 :=
    mod_two_eq_of_natCast_zmod2_eq (add_left_cancel (hsum₁.symm.trans hsum₂))
  exact hscc₁.trans ((G.toSCC_eq_of_mem_internal_hammingLayers hR1
    G.isAlternatingState_evenUnderAltState hk₁ hk₁' hk₂ hk₂' hmod hγ₁ hγ₂).trans hscc₂.symm)

/-- On an R1-reduced shadow $G$ with $s > 3$ crossings, there exists a unique strongly connected
component of `G.arcStateDigraph` whose carrier equals $N_\varepsilon$. -/
theorem existsUnique_scc_carrier_eq_nonSourceParitySet {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    (hs : 3 < s) (ε : ZMod 2) :
    ∃! C : G.arcStateDigraph.SCC, C.carrier = G.nonSourceParitySet ε := by
  obtain ⟨α₀, hα₀⟩ := G.nonempty_nonSourceParitySet hs ε
  have hstrong : ∀ u ∈ G.nonSourceParitySet ε, ∀ w ∈ G.nonSourceParitySet ε,
      Relation.ReflTransGen G.arcStateDigraph.Adj u w :=
    fun _ hu _ hw ↦
      (Digraph.toSCC_eq_iff.mp (G.toSCC_eq_of_mem_nonSourceParitySet hR1 hs hu hw)).1
  have hclosed : ∀ u ∈ G.nonSourceParitySet ε, ∀ w,
      G.arcStateDigraph.Adj u w → w ∈ G.nonSourceParitySet ε := by
    intro u hu w hadj
    rw [← (G.mem_nonSourceParitySet_iff.mp hu).1]
    exact G.mem_nonSourceParitySet_of_adj hadj
  obtain ⟨hcar, -⟩ := Digraph.isSink_of_closed_adj hstrong hclosed hα₀
  exact ⟨G.arcStateDigraph.toSCC α₀, hcar,
    fun _ hC ↦ Digraph.SCC.carrier_injective G.arcStateDigraph (hC.trans hcar.symm)⟩

/-- The unique non-source (sink) strongly connected component $N_\varepsilon$ of parity
$\varepsilon \in \mathbb{Z}/2\mathbb{Z}$ in `G.arcStateDigraph`, for an R1-reduced shadow $G$ with
$s > 3$ crossings. -/
noncomputable def sinkSCC {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) : G.arcStateDigraph.SCC :=
  (G.existsUnique_scc_carrier_eq_nonSourceParitySet hR1 hs ε).choose

theorem sinkSCC_def {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) (ε : ZMod 2) :
    G.sinkSCC hR1 hs ε =
      (G.existsUnique_scc_carrier_eq_nonSourceParitySet hR1 hs ε).choose := by rfl

@[simp, grind =] theorem carrier_sinkSCC {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) :
    (G.sinkSCC hR1 hs ε).carrier = G.nonSourceParitySet ε :=
  (G.existsUnique_scc_carrier_eq_nonSourceParitySet hR1 hs ε).choose_spec.1

@[simp, grind =] theorem finset_sinkSCC {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) :
    (G.sinkSCC hR1 hs ε).finset = G.nonSourceParityFinset ε := by
  rw [← Finset.coe_inj, Digraph.SCC.coe_finset, G.carrier_sinkSCC hR1 hs ε,
    G.coe_nonSourceParityFinset]

/-- A binary state $\alpha$ belongs to the strongly connected component `G.sinkSCC hR1 hs ε` if and
only if $\alpha \in N_\varepsilon$. -/
@[grind =] theorem toSCC_eq_sinkSCC_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {ε : ZMod 2} {α : Fin s → ZMod 2} :
    G.arcStateDigraph.toSCC α = G.sinkSCC hR1 hs ε ↔ α ∈ G.nonSourceParitySet ε := by
  rw [← Digraph.SCC.mem_carrier, G.carrier_sinkSCC hR1 hs ε]

/-- Distinct parities yield distinct sink components `G.sinkSCC hR1 hs 0` and
`G.sinkSCC hR1 hs 1`. -/
theorem sinkSCC_injective {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) :
    Function.Injective (G.sinkSCC hR1 hs) := by
  intro ε₁ ε₂ h
  obtain ⟨α, hα₁⟩ := G.nonempty_nonSourceParitySet hs ε₁
  have hα₂ : α ∈ G.nonSourceParitySet ε₂ := by
    rw [← G.carrier_sinkSCC hR1 hs ε₂, ← h, G.carrier_sinkSCC hR1 hs ε₁]; exact hα₁
  exact (G.mem_nonSourceParitySet_iff.mp hα₁).1.symm.trans
    (G.mem_nonSourceParitySet_iff.mp hα₂).1

/-- `G.sinkSCC hR1 hs 0` and `G.sinkSCC hR1 hs 1` are distinct strongly connected components. -/
theorem sinkSCC_zero_ne_one {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) :
    G.sinkSCC hR1 hs 0 ≠ G.sinkSCC hR1 hs 1 :=
  (G.sinkSCC_injective hR1 hs).ne (by decide)

/-- On an R1-reduced shadow $G$ with $s > 3$ crossings, the subdigraph of `G.arcStateDigraph`
induced on $N_\varepsilon$ is strongly connected. -/
theorem isStronglyConnected_induce_nonSourceParitySet {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    (hs : 3 < s) (ε : ZMod 2) :
    (G.arcStateDigraph.induce (G.nonSourceParitySet ε)).IsStronglyConnected := by
  rw [← G.carrier_sinkSCC hR1 hs ε]
  exact Digraph.isStronglyConnected_induce_scc _

/-- Classification of strongly connected components contained in a prescribed parity class
$V_\varepsilon$: every such component is either `G.sinkSCC hR1 hs ε` (with carrier $N_\varepsilon$)
or a singleton $\{\alpha\}$ for some $\alpha \in S_\varepsilon$. -/
theorem scc_carrier_classification_of_subset_parityStates {G : KnotShadow s}
    (hR1 : G.IsR1Reduced) (hs : 3 < s) {ε : ZMod 2} {C : G.arcStateDigraph.SCC}
    (hC : C.carrier ⊆ parityStates s ε) :
    (C = G.sinkSCC hR1 hs ε ∧ C.carrier = G.nonSourceParitySet ε) ∨
      ∃ α ∈ G.sourceParitySet ε, C = G.arcStateDigraph.toSCC α ∧ C.carrier = {α} := by
  obtain ⟨α, rfl⟩ := G.arcStateDigraph.toSCC_surjective C
  have hpar : stateParity α = ε := mem_parityStates_iff.mp (hC rfl)
  by_cases hsrc : G.arcStateDigraph.IsSource α
  · exact .inr ⟨α, G.mem_sourceParitySet_iff.mpr ⟨hpar, hsrc⟩, rfl,
      G.carrier_toSCC_of_isSource hsrc⟩
  · have hmem : α ∈ G.nonSourceParitySet ε := G.mem_nonSourceParitySet_iff.mpr ⟨hpar, hsrc⟩
    have hscc : G.arcStateDigraph.toSCC α = G.sinkSCC hR1 hs ε :=
      (G.toSCC_eq_sinkSCC_iff hR1 hs).mpr hmem
    exact .inl ⟨hscc, hscc ▸ G.carrier_sinkSCC hR1 hs ε⟩

/-- Exhaustive classification of all strongly connected components of `G.arcStateDigraph` on an
R1-reduced shadow $G$ with $s > 3$ crossings: every component lies in a single parity class
$V_\varepsilon$ and is either `G.sinkSCC hR1 hs ε` or a source singleton $\{\alpha\}$ with
$\alpha \in S_\varepsilon$. -/
theorem scc_carrier_classification {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (C : G.arcStateDigraph.SCC) :
    ∃ ε : ZMod 2, C.carrier ⊆ parityStates s ε ∧
      ((C = G.sinkSCC hR1 hs ε ∧ C.carrier = G.nonSourceParitySet ε) ∨
        ∃ α ∈ G.sourceParitySet ε, C = G.arcStateDigraph.toSCC α ∧ C.carrier = {α}) := by
  obtain ⟨α, rfl⟩ := G.arcStateDigraph.toSCC_surjective C
  have hsub : (G.arcStateDigraph.toSCC α).carrier ⊆ parityStates s (stateParity α) :=
    fun _ hβ ↦ mem_parityStates_iff.mpr (stateParity_eq_of_toSCC_eq hβ)
  exact ⟨stateParity α, hsub, G.scc_carrier_classification_of_subset_parityStates hR1 hs hsub⟩

/-- A strongly connected component $C$ of `G.arcStateDigraph` has carrier contained in
$V_\varepsilon$ if and only if $C = N_\varepsilon$ or $C = \{\alpha\}$ for some
$\alpha \in S_\varepsilon$. -/
theorem scc_in_parityStates_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {ε : ZMod 2} {C : G.arcStateDigraph.SCC} :
    C.carrier ⊆ parityStates s ε ↔
      C = G.sinkSCC hR1 hs ε ∨ C ∈ G.arcStateDigraph.toSCC '' G.sourceParitySet ε := by
  constructor
  · intro hC
    rcases G.scc_carrier_classification_of_subset_parityStates hR1 hs hC with
      ⟨rfl, -⟩ | ⟨α, hα, rfl, -⟩
    · exact .inl rfl
    · exact .inr ⟨α, hα, rfl⟩
  · rintro (rfl | ⟨α, hα, rfl⟩)
    · rw [G.carrier_sinkSCC hR1 hs ε, G.nonSourceParitySet_def]
      exact Set.sdiff_subset
    · obtain ⟨hpar, hsrc⟩ := G.mem_sourceParitySet_iff.mp hα
      rw [G.carrier_toSCC_of_isSource hsrc, Set.singleton_subset_iff, mem_parityStates_iff]
      exact hpar

/-- Set identity for the strongly connected components contained in $V_\varepsilon$: they are
precisely `G.sinkSCC hR1 hs ε` together with the singleton components of `G.sourceParitySet ε`. -/
theorem setOf_scc_subset_parityStates {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    (ε : ZMod 2) :
    {C : G.arcStateDigraph.SCC | C.carrier ⊆ parityStates s ε} =
      insert (G.sinkSCC hR1 hs ε) (G.arcStateDigraph.toSCC '' G.sourceParitySet ε) :=
  Set.ext fun _ ↦ G.scc_in_parityStates_iff hR1 hs

/-- In the condensation digraph $\mathrm{SC}(A_G)$, `G.sinkSCC hR1 hs ε` is a sink component. -/
theorem isSink_sinkSCC {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s) (ε : ZMod 2) :
    (G.sinkSCC hR1 hs ε).IsSink := by
  rw [Digraph.SCC.isSink_iff_forall_adj, G.carrier_sinkSCC hR1 hs ε]
  intro u hu v huv
  rw [← (G.mem_nonSourceParitySet_iff.mp hu).1]
  exact G.mem_nonSourceParitySet_of_adj huv

/-- Every source state $\alpha$ of `G.arcStateDigraph` induces a source vertex in the condensation
digraph $\mathrm{SC}(A_G)$. -/
theorem isSource_condensation_toSCC_of_isSource {G : KnotShadow s} {α : Fin s → ZMod 2}
    (hα : G.arcStateDigraph.IsSource α) :
    G.arcStateDigraph.condensation.IsSource (G.arcStateDigraph.toSCC α) := by
  rintro _ ⟨-, u, v, -, hv, huv⟩
  have hv_eq : v = α := by
    have hmem : v ∈ (G.arcStateDigraph.toSCC α).carrier := hv
    rwa [G.carrier_toSCC_of_isSource hα, Set.mem_singleton_iff] at hmem
  exact hα.not_adj u (hv_eq ▸ huv)

/-- For every source state $\alpha \in S_\varepsilon$, its singleton component is a source vertex in
the condensation digraph $\mathrm{SC}(A_G)$. -/
theorem isSource_condensation_toSCC {G : KnotShadow s} {ε : ZMod 2} {α : Fin s → ZMod 2}
    (hα : α ∈ G.sourceParitySet ε) :
    G.arcStateDigraph.condensation.IsSource (G.arcStateDigraph.toSCC α) :=
  G.isSource_condensation_toSCC_of_isSource (G.mem_sourceParitySet_iff.mp hα).2

/-- For every source state $\alpha \in S_\varepsilon$ on an R1-reduced shadow $G$ with $s > 3$
crossings, the unique outgoing condensation arrow from $\{\alpha\}$ enters $N_\varepsilon$. -/
theorem condensation_adj_toSCC_iff {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {ε : ZMod 2} {α : Fin s → ZMod 2} (hα : α ∈ G.sourceParitySet ε)
    {C : G.arcStateDigraph.SCC} :
    G.arcStateDigraph.condensation.Adj (G.arcStateDigraph.toSCC α) C ↔
      C = G.sinkSCC hR1 hs ε := by
  obtain ⟨hpar, hsrc⟩ := G.mem_sourceParitySet_iff.mp hα
  constructor
  · rintro ⟨-, u, v, hu, rfl, huv⟩
    have hu_eq : u = α := by
      have hmem : u ∈ (G.arcStateDigraph.toSCC α).carrier := hu
      rwa [G.carrier_toSCC_of_isSource hsrc, Set.mem_singleton_iff] at hmem
    have hv_mem : v ∈ G.nonSourceParitySet ε := by
      rw [← hpar]; exact G.mem_nonSourceParitySet_of_adj (hu_eq ▸ huv)
    exact (G.toSCC_eq_sinkSCC_iff hR1 hs).mpr hv_mem
  · rintro rfl
    have hout : 0 < G.arcStateDigraph.outDegree α := by
      rw [G.outDegree_arcStateDigraph (by omega) α]; omega
    obtain ⟨β, hadj⟩ := Digraph.outDegree_pos_iff.mp hout
    have hβ_mem : β ∈ G.nonSourceParitySet ε := by
      rw [← hpar]; exact G.mem_nonSourceParitySet_of_adj hadj
    have hβ_scc : G.arcStateDigraph.toSCC β = G.sinkSCC hR1 hs ε :=
      (G.toSCC_eq_sinkSCC_iff hR1 hs).mpr hβ_mem
    have hne : G.arcStateDigraph.toSCC α ≠ G.sinkSCC hR1 hs ε := fun heq ↦
      (G.mem_nonSourceParitySet_iff.mp ((G.toSCC_eq_sinkSCC_iff hR1 hs).mp heq)).2 hsrc
    exact ⟨hne, α, β, rfl, hβ_scc, hadj⟩

/-- Within a prescribed parity class $V_\varepsilon$, `G.sinkSCC hR1 hs ε` is the unique sink
strongly connected component. -/
theorem isSink_iff_eq_sinkSCC_of_subset_parityStates {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    (hs : 3 < s) {ε : ZMod 2} {C : G.arcStateDigraph.SCC}
    (hC : C.carrier ⊆ parityStates s ε) :
    C.IsSink ↔ C = G.sinkSCC hR1 hs ε := by
  refine ⟨fun hsink ↦ ?_, fun h ↦ h ▸ G.isSink_sinkSCC hR1 hs ε⟩
  rcases G.scc_carrier_classification_of_subset_parityStates hR1 hs hC with
    ⟨h, -⟩ | ⟨α, hα, rfl, -⟩
  · exact h
  · exact (hsink (G.sinkSCC hR1 hs ε) ((G.condensation_adj_toSCC_iff hR1 hs hα).mpr rfl)).elim

/-- On an R1-reduced shadow $G$ with $s > 3$ crossings, the sink components of `G.arcStateDigraph`
are precisely `G.sinkSCC hR1 hs 0` and `G.sinkSCC hR1 hs 1`. -/
theorem isSink_iff_eq_sinkSCC {G : KnotShadow s} (hR1 : G.IsR1Reduced) (hs : 3 < s)
    {C : G.arcStateDigraph.SCC} :
    C.IsSink ↔ C = G.sinkSCC hR1 hs 0 ∨ C = G.sinkSCC hR1 hs 1 := by
  refine ⟨fun hsink ↦ ?_, ?_⟩
  · obtain ⟨ε, hsub, -⟩ := G.scc_carrier_classification hR1 hs C
    have heq := (G.isSink_iff_eq_sinkSCC_of_subset_parityStates hR1 hs hsub).mp hsink
    rcases zmod2_eq_zero_or_one'' ε with rfl | rfl
    exacts [.inl heq, .inr heq]
  · rintro (rfl | rfl) <;> exact G.isSink_sinkSCC hR1 hs _

/-- The singleton source strongly connected components of `G.arcStateDigraph` are precisely the
images of `G.sourceFinset` under `G.arcStateDigraph.toSCC`. -/
theorem setOf_singleton_source_sccs (G : KnotShadow s) :
    {C : G.arcStateDigraph.SCC |
      C.finset.card = 1 ∧ G.arcStateDigraph.condensation.IsSource C} =
      G.arcStateDigraph.toSCC '' (G.sourceFinset : Set (Fin s → ZMod 2)) := by
  ext C
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, G.mem_sourceFinset_iff]
  constructor
  · rintro ⟨hcard, hcsrc⟩
    obtain ⟨α, hfin⟩ := Finset.card_eq_one.mp hcard
    have hαC : G.arcStateDigraph.toSCC α = C :=
      Digraph.SCC.mem_finset.mp (hfin ▸ Finset.mem_singleton_self α)
    refine ⟨α, fun u hu ↦ ?_, hαC⟩
    have huC : G.arcStateDigraph.toSCC u ≠ C := fun heq ↦ by
      have hu_mem : u ∈ C.finset := Digraph.SCC.mem_finset.mpr heq
      rw [hfin, Finset.mem_singleton] at hu_mem
      exact G.isLoopless_arcStateDigraph α (hu_mem ▸ hu)
    exact hcsrc (G.arcStateDigraph.toSCC u) ⟨huC, u, α, rfl, hαC, hu⟩
  · rintro ⟨α, hsrc, rfl⟩
    rw [G.finset_toSCC_of_isSource hsrc, Finset.card_singleton]
    exact ⟨rfl, G.isSource_condensation_toSCC_of_isSource hsrc⟩

/-- `G.arcStateDigraph` has at most $2$ singleton source strongly connected components. -/
theorem card_singleton_source_sccs_le_two (G : KnotShadow s) :
    {C : G.arcStateDigraph.SCC |
      C.finset.card = 1 ∧ G.arcStateDigraph.condensation.IsSource C}.ncard ≤ 2 := by
  rw [G.setOf_singleton_source_sccs]
  exact (Set.ncard_image_le (Set.toFinite _)).trans
    (by rw [Set.ncard_coe_finset]; exact G.card_sourceFinset_le_two)

end SCCDecomposition

end KnotShadow
end Papers.arxiv_2608_07319

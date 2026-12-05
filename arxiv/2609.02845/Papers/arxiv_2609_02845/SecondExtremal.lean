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

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2609_02845.Defs
public import Papers.arxiv_2609_02845.Multigraph

import Papers.arxiv_2609_02845.CleanEndpoint
import Papers.arxiv_2609_02845.Degeneracy
import Papers.arxiv_2609_02845.SharpGap
import Papers.arxiv_2609_02845.StarAndBipartite
import Papers.arxiv_2609_02845.ThreeDegenerate

/-!
# Second-Level Extremal Values $M_d(\Delta)$ and Intended-Domain Non-Vacuity Witnesses

Formalization of Section 4 (`\label{sec:conclusion}`) of Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang,
*Degeneracy bounds, stability, and a sharp gap for $B$-colorings* (`arXiv:2609.02845`), together
with explicit intended-domain non-vacuity witnesses for the nonbipartite regular clean-endpoint
theorem and the non-simple loopless multigraph sharp gap theorem.

## Main declarations

- **Second-level extremal function $M_d(\Delta)$**: `secondMaxBChromaticSet`,
  `secondMaxBChromatic`, `bChromaticNumber_mem_secondMaxBChromaticSet`,
  `secondMaxBChromatic_mem`, `bChromaticNumber_le_secondMaxBChromatic`,
  `secondMaxBChromatic_bounds`, `secondMaxBChromatic_one`, `secondMaxBChromatic_two`,
  `secondMaxBChromatic_self`, `secondMaxBChromatic_three_three`,
  `secondMaxBChromatic_three_bounds`, `secondMaxBChromatic_attaining_cores`.
- **Intended-domain non-vacuity witnesses**: `nonvacuity_clean_endpoint_topFinFour`,
  `doubleEdgePath`, `nonvacuity_multigraph_doubleEdgePath`.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`:
- `\label{sec:conclusion}` (lines 1387--1417): definition of $M_d(\Delta)$, general sandwich
  $d(\Delta - 1) \le M_d(\Delta) \le d\Delta - 1$, exact values $M_1(\Delta) = \Delta - 1$,
  $M_2(\Delta) = 2\Delta - 1$, $M_\Delta(\Delta) = \Delta(\Delta - 1)$ (including $M_3(3) = 6$),
  bounds $3\Delta - 3 \le M_3(\Delta) \le 3\Delta - 2$ for $\Delta \ge 4$, and presence of both
  $K_{d,\Delta-1}$ and $K_{d-1,\Delta}$ in any graph attaining $d\Delta - 1$ for $4 \le d < \Delta$.
-/

public section

open Finset SimpleGraph
open scoped Graph

namespace Papers.arxiv_2609_02845

/-! ### 1. The Second-Level Extremal Function $M_d(\Delta)$ -/

section SecondExtremal

private lemma isSubgraphDegenerate_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {d : ℕ} (f : G ≃g H) (hG : G.IsSubgraphDegenerate d) : H.IsSubgraphDegenerate d := by
  intro S hSfin hSne
  let S' : Set V := f.symm '' S
  have hS'fin : S'.Finite := hSfin.image f.symm
  have hS'ne : S'.Nonempty := hSne.image f.symm
  obtain ⟨v, ⟨w, hwS, rfl⟩, hv⟩ := hG S' hS'fin hS'ne
  refine ⟨w, hwS, ?_⟩
  have himg : f.symm '' {z ∈ S | H.Adj w z} = {z' ∈ S' | G.Adj (f.symm w) z'} := by
    ext z'
    simp only [Set.mem_image, Set.mem_ofPred_eq, S']
    refine ⟨fun ⟨z, ⟨hzS, hadj⟩, heq⟩ ↦ ⟨⟨z, hzS, heq⟩, ?_⟩,
      fun ⟨⟨z, hzS, heq⟩, hadj⟩ ↦ ⟨z, ⟨hzS, ?_⟩, heq⟩⟩
    · subst heq; exact f.symm.map_rel_iff.mpr hadj
    · subst heq; exact f.symm.map_rel_iff.mp hadj
  rw [← Set.ncard_image_of_injective _ f.symm.injective, himg]
  exact hv

private lemma isContained_iff_of_iso {U V W : Type*} {K : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) : (K ⊑ G) ↔ (K ⊑ H) :=
  ⟨fun ⟨e⟩ ↦ ⟨f.toCopy.comp e⟩, fun ⟨e⟩ ↦ ⟨f.symm.toCopy.comp e⟩⟩

private lemma forall_ncard_neighborSet_le_iff_maxDegree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} :
    (∀ v : V, (G.neighborSet v).ncard ≤ Δ) ↔ G.maxDegree ≤ Δ := by
  simp_rw [ncard_neighborSet]
  exact ⟨G.maxDegree_le_of_forall_degree_le Δ,
    fun h v ↦ (G.degree_le_maxDegree v).trans h⟩

/-- The set of values of `bChromaticNumber G` attained by finite simple `d`-subgraph-degenerate
graphs `G` of maximum degree at most `Δ` containing no copy of `K_{d, Δ}`. -/
def secondMaxBChromaticSet (d Δ : ℕ) : Set ℕ :=
  {q : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsSubgraphDegenerate d ∧ (∀ v, (G.neighborSet v).ncard ≤ Δ) ∧
    ¬ (completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G) ∧ bChromaticNumber G = q}

/-- Definitional expansion of `secondMaxBChromaticSet`. -/
theorem secondMaxBChromaticSet_def (d Δ : ℕ) :
    secondMaxBChromaticSet d Δ =
      {q : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsSubgraphDegenerate d ∧ (∀ v, (G.neighborSet v).ncard ≤ Δ) ∧
        ¬ (completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G) ∧ bChromaticNumber G = q} := (rfl)

@[simp, grind =]
theorem mem_secondMaxBChromaticSet_iff {d Δ q : ℕ} :
    q ∈ secondMaxBChromaticSet d Δ ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsSubgraphDegenerate d ∧ (∀ v, (G.neighborSet v).ncard ≤ Δ) ∧
        ¬ (completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G) ∧ bChromaticNumber G = q := Iff.rfl

/-- The second-level extremal parameter $M_d(\Delta)$, equal to the maximum of $q_B(G)$ over all
finite simple $d$-degenerate graphs $G$ with $\Delta(G) \le \Delta$ containing no copy of
$K_{d,\Delta}$ (`\label{sec:conclusion}`). -/
noncomputable def secondMaxBChromatic (d Δ : ℕ) : ℕ :=
  sSup (secondMaxBChromaticSet d Δ)

/-- Definitional expansion of `secondMaxBChromatic`. -/
theorem secondMaxBChromatic_def (d Δ : ℕ) :
    secondMaxBChromatic d Δ = sSup (secondMaxBChromaticSet d Δ) := (rfl)

/-- Every universe-polymorphic finite simple `d`-subgraph-degenerate graph `G` with
`G.maxDegree ≤ Δ` and no copy of `K_{d, Δ}` contributes `bChromaticNumber G` to
`secondMaxBChromaticSet d Δ`. -/
theorem bChromaticNumber_mem_secondMaxBChromaticSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d Δ : ℕ}
    (hdeg : G.IsSubgraphDegenerate d) (hΔ : G.maxDegree ≤ Δ)
    (hfree : ¬ (completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G)) :
    bChromaticNumber G ∈ secondMaxBChromaticSet d Δ := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let φ : G ≃g G' := Iso.map e G
  refine ⟨Fintype.card V, G', isSubgraphDegenerate_of_iso φ hdeg, ?_,
    fun hc ↦ hfree ((isContained_iff_of_iso φ).mpr hc),
    (bChromaticNumber_eq_of_iso φ).symm⟩
  rw [forall_ncard_neighborSet_le_iff_maxDegree_le, ← φ.maxDegree_eq]
  exact hΔ

/-- For `1 ≤ d ≤ Δ`, `d * (Δ - 1) ∈ secondMaxBChromaticSet d Δ`, witnessed by
$K_{d, \Delta - 1}$. -/
theorem mul_sub_one_mem_secondMaxBChromaticSet {d Δ : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ) :
    d * (Δ - 1) ∈ secondMaxBChromaticSet d Δ := by
  classical
  let K := completeBipartiteGraph (Fin d) (Fin (Δ - 1))
  have hdeg : K.IsSubgraphDegenerate d :=
    (isDegenerate_completeBipartiteGraph d (Δ - 1)).isSubgraphDegenerate
  have hmax : K.maxDegree ≤ Δ := by
    refine K.maxDegree_le_of_forall_degree_le Δ fun v ↦ ?_
    rw [← ncard_neighborSet]
    rcases v with i | j
    · rw [show K.neighborSet (.inl i) = Set.range .inr from by ext (a | b) <;> simp [K],
        Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
      omega
    · rw [show K.neighborSet (.inr j) = Set.range .inl from by ext (a | b) <;> simp [K],
        Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
      exact hdΔ
  have hfree : ¬ (completeBipartiteGraph (Fin d) (Fin Δ) ⊑ K) := fun ⟨f⟩ ↦ by
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_sum, Fintype.card_fin] at hle
    omega
  simpa [K, bChromaticNumber_completeBipartiteGraph] using
    bChromaticNumber_mem_secondMaxBChromaticSet hdeg hmax hfree

/-- For `1 ≤ d ≤ Δ`, every member of `secondMaxBChromaticSet d Δ` is at most `d * Δ - 1`. -/
theorem le_mul_sub_one_of_mem_secondMaxBChromaticSet {d Δ q : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ)
    (hq : q ∈ secondMaxBChromaticSet d Δ) : q ≤ d * Δ - 1 := by
  classical
  obtain ⟨n, G, hdeg, hncard, hfree, rfl⟩ := hq
  have hmax : G.maxDegree ≤ Δ := forall_ncard_neighborSet_le_iff_maxDegree_le.mp hncard
  have hbd := cor_Kdt_free hd hdΔ (hd.trans hdΔ) le_rfl hdeg hmax hfree
  have hmul : d * Δ = (d - 1) * Δ + Δ := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    simp [Nat.add_one_mul]
  omega

/-- For `1 ≤ d ≤ Δ`, `secondMaxBChromaticSet d Δ` is bounded above. -/
theorem bddAbove_secondMaxBChromaticSet {d Δ : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ) :
    BddAbove (secondMaxBChromaticSet d Δ) :=
  ⟨d * Δ - 1, fun _ hq ↦ le_mul_sub_one_of_mem_secondMaxBChromaticSet hd hdΔ hq⟩

/-- For `1 ≤ d ≤ Δ`, `secondMaxBChromatic d Δ` is attained by an actual finite simple graph in the
admissible family (`secondMaxBChromatic d Δ ∈ secondMaxBChromaticSet d Δ`). -/
theorem secondMaxBChromatic_mem {d Δ : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ) :
    secondMaxBChromatic d Δ ∈ secondMaxBChromaticSet d Δ :=
  Nat.sSup_mem ⟨d * (Δ - 1), mul_sub_one_mem_secondMaxBChromaticSet hd hdΔ⟩
    (bddAbove_secondMaxBChromaticSet hd hdΔ)

/-- For `1 ≤ d ≤ Δ`, every finite simple `d`-subgraph-degenerate graph `G` with `G.maxDegree ≤ Δ`
and no copy of `K_{d, Δ}` satisfies `bChromaticNumber G ≤ secondMaxBChromatic d Δ`. -/
theorem bChromaticNumber_le_secondMaxBChromatic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d Δ : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ)
    (hdeg : G.IsSubgraphDegenerate d) (hΔ : G.maxDegree ≤ Δ)
    (hfree : ¬ (completeBipartiteGraph (Fin d) (Fin Δ) ⊑ G)) :
    bChromaticNumber G ≤ secondMaxBChromatic d Δ :=
  le_csSup (bddAbove_secondMaxBChromaticSet hd hdΔ)
    (bChromaticNumber_mem_secondMaxBChromaticSet hdeg hΔ hfree)

/-- General sandwich for $M_d(\Delta)$ (`\label{sec:conclusion}`, TeX line 1396): for `1 ≤ d ≤ Δ`,
`d * (Δ - 1) ≤ secondMaxBChromatic d Δ ≤ d * Δ - 1`. -/
theorem secondMaxBChromatic_bounds {d Δ : ℕ} (hd : 1 ≤ d) (hdΔ : d ≤ Δ) :
    d * (Δ - 1) ≤ secondMaxBChromatic d Δ ∧ secondMaxBChromatic d Δ ≤ d * Δ - 1 :=
  ⟨le_csSup (bddAbove_secondMaxBChromaticSet hd hdΔ)
      (mul_sub_one_mem_secondMaxBChromaticSet hd hdΔ),
    le_mul_sub_one_of_mem_secondMaxBChromaticSet hd hdΔ (secondMaxBChromatic_mem hd hdΔ)⟩

/-- Exact value $M_1(\Delta) = \Delta - 1$ (`\label{sec:conclusion}`, TeX line 1400). -/
theorem secondMaxBChromatic_one {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    secondMaxBChromatic 1 Δ = Δ - 1 := by
  have hb := secondMaxBChromatic_bounds le_rfl hΔ
  omega

/-- Exact value $M_2(\Delta) = 2\Delta - 1$ for $\Delta \ge 2$ (`\label{sec:conclusion}`,
TeX line 1402). -/
theorem secondMaxBChromatic_two {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    secondMaxBChromatic 2 Δ = 2 * Δ - 1 := by
  obtain ⟨hdeg2, hmax, hfree, hq⟩ := twoDegSharpGraph_spec hΔ
  have hlo : 2 * Δ - 1 ≤ secondMaxBChromatic 2 Δ :=
    hq ▸ bChromaticNumber_le_secondMaxBChromatic (by omega) hΔ hdeg2 hmax hfree
  have hhi := (secondMaxBChromatic_bounds (by omega) hΔ).2
  omega

/-- Exact dense-endpoint value $M_\Delta(\Delta) = \Delta(\Delta - 1)$ for $\Delta \ge 3$
(`\label{sec:conclusion}`, TeX line 1405). -/
theorem secondMaxBChromatic_self {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    secondMaxBChromatic Δ Δ = Δ * (Δ - 1) := by
  classical
  have hlo : Δ * (Δ - 1) ≤ secondMaxBChromatic Δ Δ :=
    (secondMaxBChromatic_bounds (by omega) le_rfl).1
  obtain ⟨n, G, _, hncard, hfree, hq⟩ := secondMaxBChromatic_mem (by omega : 1 ≤ Δ) le_rfl
  have hmax : G.maxDegree ≤ Δ := forall_ncard_neighborSet_le_iff_maxDegree_le.mp hncard
  have hno_comp : ∀ C : G.ConnectedComponent,
      IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)) := fun C ↦ ⟨fun φ ↦
    hfree ⟨((Embedding.induce C.supp).comp φ.symm.toEmbedding).toCopy⟩⟩
  have hhi : secondMaxBChromatic Δ Δ ≤ Δ * (Δ - 1) :=
    hq ▸ thm_main_simple hΔ hmax hno_comp
  exact le_antisymm hhi hlo

/-- Exact value $M_3(3) = 6$ (TeX lines 680--681 and 1405). -/
theorem secondMaxBChromatic_three_three : secondMaxBChromatic 3 3 = 6 :=
  secondMaxBChromatic_self le_rfl

/-- Two-value window $3\Delta - 3 \le M_3(\Delta) \le 3\Delta - 2$ for $\Delta \ge 3$
(`\label{sec:conclusion}`, TeX line 1408). -/
theorem secondMaxBChromatic_three_bounds {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    3 * Δ - 3 ≤ secondMaxBChromatic 3 Δ ∧ secondMaxBChromatic 3 Δ ≤ 3 * Δ - 2 := by
  classical
  have hlo : 3 * Δ - 3 ≤ secondMaxBChromatic 3 Δ := by
    have hb := (secondMaxBChromatic_bounds (by omega : 1 ≤ 3) hΔ).1
    omega
  obtain ⟨n, G, hdeg, hncard, hfree, hq⟩ := secondMaxBChromatic_mem (by omega : 1 ≤ 3) hΔ
  have hmax : G.maxDegree ≤ Δ := forall_ncard_neighborSet_le_iff_maxDegree_le.mp hncard
  have hhi : secondMaxBChromatic 3 Δ ≤ 3 * Δ - 2 :=
    hq ▸ thm_three_degenerate_second hΔ hdeg hmax hfree
  exact ⟨hlo, hhi⟩

/-- Core containment for graphs attaining $M_d(\Delta) = d\Delta - 1$ when $4 \le d < \Delta$
(`\label{sec:conclusion}`, TeX lines 1412--1416): every attaining graph contains copies of both
$K_{d, \Delta - 1}$ and $K_{d - 1, \Delta}$. -/
theorem secondMaxBChromatic_attaining_cores {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d Δ : ℕ} (hd : 4 ≤ d) (hdΔ : d < Δ)
    (hM : secondMaxBChromatic d Δ = d * Δ - 1)
    (hdeg : G.IsSubgraphDegenerate d) (hΔ : G.maxDegree ≤ Δ)
    (hattain : bChromaticNumber G = secondMaxBChromatic d Δ) :
    completeBipartiteGraph (Fin d) (Fin (Δ - 1)) ⊑ G ∧
      completeBipartiteGraph (Fin (d - 1)) (Fin Δ) ⊑ G := by
  have hboth := thm_near_core_intro (s := 1) (by omega) hdΔ.le (by omega) hdeg hΔ
    (by omega : d * Δ - 1 ≤ bChromaticNumber G)
  exact ⟨hboth.1, hboth.2 (by omega)⟩

end SecondExtremal

/-! ### 2. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Intended-domain non-vacuity witness for `thm_clean_endpoint` and `thm_main_simple` on a
connected, nonbipartite, $3$-regular simple graph: $K_4$ (`⊤ : SimpleGraph (Fin 4)`) satisfies all
hypotheses of `thm_clean_endpoint` with $\Delta = 3$, has no $K_{3,3}$ component, admits a clean
endpoint, and attains the sharp gap bound $q_B(K_4) = 6 = 3 \cdot (3 - 1)$. -/
theorem nonvacuity_clean_endpoint_topFinFour :
    let K4 : SimpleGraph (Fin 4) := ⊤
    K4.Connected ∧ ¬ K4.IsBipartite ∧ K4.IsRegularOfDegree 3 ∧
      (∀ C : K4.ConnectedComponent,
        IsEmpty (K4.induce C.supp ≃g completeBipartiteGraph (Fin 3) (Fin 3))) ∧
      (∃ u v : Fin 4, K4.Adj u v ∧ 3 ≤ edgeDeficit K4 3 u v ∧
        ∀ x ∈ K4.neighborFinset u \ {v}, 2 ≤ edgeDeficit K4 3 u x) ∧
      bChromaticNumber K4 = 6 := by
  intro K4
  have hconn : K4.Connected := Connected.mk fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact Reachable.refl u
    · exact Adj.reachable (by simp [K4, huv])
  have hnb : ¬ K4.IsBipartite := fun ⟨c⟩ ↦ by
    have h01 : c 0 ≠ c 1 := c.valid (by decide : K4.Adj 0 1)
    have h12 : c 1 ≠ c 2 := c.valid (by decide : K4.Adj 1 2)
    have h02 : c 0 ≠ c 2 := c.valid (by decide : K4.Adj 0 2)
    rcases c 0 with ⟨_, _⟩; rcases c 1 with ⟨_, _⟩; rcases c 2 with ⟨_, _⟩
    simp_all only [ne_eq]; omega
  have hreg : K4.IsRegularOfDegree 3 := fun v ↦ by simp [K4]
  have hnoK : ∀ C : K4.ConnectedComponent,
      IsEmpty (K4.induce C.supp ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := fun C ↦ ⟨fun φ ↦ by
    classical
    have hle : Fintype.card C.supp ≤ Fintype.card (Fin 4) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have heq := Fintype.card_congr φ.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin] at hle heq
    omega⟩
  have hclean := thm_clean_endpoint K4 le_rfl hconn hnb hreg
  have htop : bConflictGraph K4 = ⊤ := by
    ext e₁ e₂
    simp only [top_adj, bConflictGraph_adj]
    refine ⟨fun h ↦ h.elim (fun hl ↦ hl.ne) areOppositeInFourCycle_ne, fun hne ↦ ?_⟩
    rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have hab : a ≠ b := (K4.mem_edgeSet).mp he₁
    have hcd : c ≠ d := (K4.mem_edgeSet).mp he₂
    by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
    · left
      rcases hshare with rfl | rfl | rfl | rfl
      · exact lineGraph_adj_iff_exists.mpr ⟨hne, a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      · exact lineGraph_adj_iff_exists.mpr ⟨hne, a, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      · exact lineGraph_adj_iff_exists.mpr ⟨hne, b, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · exact lineGraph_adj_iff_exists.mpr ⟨hne, b, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
    · right
      push Not at hshare
      rcases hshare with ⟨hac, had, hbc, hbd⟩
      exact areOppositeInFourCycle_iff.mpr
        ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl, rfl, hab, hbc, hcd, had.symm⟩
  have hcardE : Fintype.card K4.edgeSet = 6 := by decide
  have hq : bChromaticNumber K4 = 6 := by
    rw [bChromaticNumber_eq_chromaticNumber_toNat, htop, chromaticNumber_top_eq_enat_card,
      ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hcardE, ENat.toNat_natCast]
  exact ⟨hconn, hnb, hreg, hnoK, hclean, hq⟩

/-- Concrete loopless multigraph on three vertices `Fin 3` with three edges `Fin 3`: two parallel
edges `0, 1` joining vertices `0` and `1`, and one edge `2` joining vertices `1` and `2`. -/
def doubleEdgePath : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  IsLink e x y :=
    ((e = 0 ∨ e = 1) ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) ∨
      (e = 2 ∧ ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨he₁, hx₁⟩ | ⟨he₁, hx₁⟩ <;> rcases h₂ with ⟨he₂, hx₂⟩ | ⟨he₂, hx₂⟩ <;>
      omega
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink _ _ _ _ := trivial

/-- `doubleEdgePath` has no loops. -/
instance instLooplessDoubleEdgePath : doubleEdgePath.Loopless where
  not_isLoopAt e x h := by
    change (((e = 0 ∨ e = 1) ∧ ((x = 0 ∧ x = 1) ∨ (x = 1 ∧ x = 0))) ∨
      (e = 2 ∧ ((x = 1 ∧ x = 2) ∨ (x = 2 ∧ x = 1)))) at h
    omega

/-- Intended-domain non-vacuity witness for `thm_main` on a genuine non-simple loopless multigraph
with parallel edges (`¬ doubleEdgePath.Simple`, central vertex degree `3`, no $K_{3,3}$ component,
and $q_B \le 6$). -/
theorem nonvacuity_multigraph_doubleEdgePath :
    ¬ doubleEdgePath.Simple ∧
      (∀ v : Fin 3, doubleEdgePath.degree v ≤ 3) ∧
      doubleEdgePath.degree 1 = 3 ∧
      Multigraph.HasNoKDeltaDeltaComponent doubleEdgePath 3 ∧
      Multigraph.bChromaticNumber doubleEdgePath ≤ 6 := by
  have hl0 : doubleEdgePath.IsLink 0 0 1 := Or.inl ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hl1 : doubleEdgePath.IsLink 1 0 1 := Or.inl ⟨Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hl2 : doubleEdgePath.IsLink 2 1 2 := Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hnot_simple : ¬ doubleEdgePath.Simple := fun hs ↦ by
    have heq := hs.eq_of_isLink hl0 hl1
    omega
  have hinc0 : doubleEdgePath.incidenceSet 0 = {0, 1} := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun he ↦ ?_⟩
    · change (((e = 0 ∨ e = 1) ∧ ((0 = 0 ∧ y = 1) ∨ (0 = 1 ∧ y = 0))) ∨
        (e = 2 ∧ ((0 = 1 ∧ y = 2) ∨ (0 = 2 ∧ y = 1)))) at hy
      omega
    · rcases he with rfl | rfl
      · exact ⟨1, hl0⟩
      · exact ⟨1, hl1⟩
  have hinc1 : doubleEdgePath.incidenceSet 1 = {0, 1, 2} := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun he ↦ ?_⟩
    · change (((e = 0 ∨ e = 1) ∧ ((1 = 0 ∧ y = 1) ∨ (1 = 1 ∧ y = 0))) ∨
        (e = 2 ∧ ((1 = 1 ∧ y = 2) ∨ (1 = 2 ∧ y = 1)))) at hy
      omega
    · rcases he with rfl | rfl | rfl
      · exact ⟨0, hl0.symm⟩
      · exact ⟨0, hl1.symm⟩
      · exact ⟨2, hl2⟩
  have hinc2 : doubleEdgePath.incidenceSet 2 = {2} := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, Set.mem_singleton_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun he ↦ by subst he; exact ⟨1, hl2.symm⟩⟩
    change (((e = 0 ∨ e = 1) ∧ ((2 = 0 ∧ y = 1) ∨ (2 = 1 ∧ y = 0))) ∨
      (e = 2 ∧ ((2 = 1 ∧ y = 2) ∨ (2 = 2 ∧ y = 1)))) at hy
    omega
  have hdeg1 : doubleEdgePath.degree 1 = 3 := by
    rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def, hinc1]
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton]
  have hdeg_le : ∀ v : Fin 3, doubleEdgePath.degree v ≤ 3 := fun v ↦ by
    rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
    fin_cases v
    · change (doubleEdgePath.incidenceSet 0).ncard ≤ 3
      rw [hinc0, Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]; omega
    · change (doubleEdgePath.incidenceSet 1).ncard ≤ 3
      rw [hinc1, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
        Set.ncard_singleton]
    · change (doubleEdgePath.incidenceSet 2).ncard ≤ 3
      rw [hinc2, Set.ncard_singleton]; omega
  have hno : Multigraph.HasNoKDeltaDeltaComponent doubleEdgePath 3 := by
    rw [Multigraph.hasNoKDeltaDeltaComponent_def]
    intro C
    refine ⟨fun φ ↦ ?_⟩
    classical
    have hle : Fintype.card V(C.1) ≤ Fintype.card (Fin 3) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have heq := Fintype.card_congr φ.vertexEquiv
    have hK : Fintype.card V(Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))) = 6 := by
      simp
    simp only [Fintype.card_fin] at hle
    omega
  exact ⟨hnot_simple, hdeg_le, hdeg1, hno, thm_main (Δ := 3) le_rfl hdeg_le hno⟩

end NonVacuity

end Papers.arxiv_2609_02845

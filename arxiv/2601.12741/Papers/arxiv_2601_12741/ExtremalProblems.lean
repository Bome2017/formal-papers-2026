module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyeongwon Jeong, Seonghun Park, Hongseok
   Yang, "An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph
   Theory", arXiv:2601.12741 (v1), https://arxiv.org/abs/2601.12741. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12741.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Asymptotic Extremal Graph Problems and Non-Trivial Limiting Graphs

This module formalizes the asymptotic Turán-type problem $T(H, \mathcal{F})$ and the asymptotic
Ramsey multiplicity problem $M(s, t)$ in both their finite-graph sequence formulations
($\limsup_{n \to \infty}$ and $\liminf_{n \to \infty}$) and their limiting-graph formulations over
$\Phi$, together with the balanced complete bipartite graph sequence
$(K_{m+1, m+1})_{m \in \mathbb{N}}$ and its associated limiting graph
$\phi_{\mathrm{bip}} \in \Phi$.

## Main declarations

* `Papers.arxiv_2601_12741.bipartiteParityGraph`,
  `Papers.arxiv_2601_12741.bipartiteLimitingGraph`: balanced complete bipartite graphs on
  $[2(m+1)]$ with exact $K_3$, $K_2$, and $I_3$ densities and limiting values $0$, $1/2$, and
  $1/4$.
* `Papers.arxiv_2601_12741.exists_distinct_convergent_seqs_same_limit`: existence of distinct
  convergent graph sequences yielding the same limiting graph in $\Phi$.
* `Papers.arxiv_2601_12741.IsAvoidedBy`, `Papers.arxiv_2601_12741.IsLimitAvoidedBy`,
  `Papers.arxiv_2601_12741.turanSeq`, `Papers.arxiv_2601_12741.turanLimit`,
  `Papers.arxiv_2601_12741.turanSeq_le_turanLimit`: finite-graph and limiting-graph formulations
  of $T(H, \mathcal{F})$ and their asymptotic comparison under standard Lean axioms.
* `Papers.arxiv_2601_12741.ramseyOrderSet`, `Papers.arxiv_2601_12741.ramseyMultiplicitySeq`,
  `Papers.arxiv_2601_12741.ramseyLimitSet`, `Papers.arxiv_2601_12741.ramseyMultiplicityLimit`,
  `Papers.arxiv_2601_12741.ramseyMultiplicitySeq_eq_ramseyMultiplicityLimit`: finite-graph and
  limiting-graph formulations of $M(s, t)$ and their exact equality under standard Lean axioms.

## Source correspondence

* `paper.tex`, lines 313–340 (extremal problems in
  ) and lines 367–389 (limiting-graph properties and
  restatements in ) in `arXiv:2601.12741v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12741

open Filter SimpleGraph Topology

/-! ### 1. Balanced parity-bipartite graphs and a non-trivial limiting graph -/

/-- The balanced complete bipartite graph $K_{m+1, m+1}$ on vertex set $[2(m+1)]$, where two
vertices are adjacent if and only if they have opposite parity. -/
@[expose]
def bipartiteParityGraph (m : ℕ) : NatGraph where
  verts := natIcc (2 * (m + 1))
  graph := SimpleGraph.fromRel fun x y ↦ x.1 % 2 ≠ y.1 % 2

@[simp]
lemma bipartiteParityGraph_verts (m : ℕ) :
    (bipartiteParityGraph m).verts = natIcc (2 * (m + 1)) := by rfl

@[simp]
lemma bipartiteParityGraph_order (m : ℕ) :
    (bipartiteParityGraph m).order = 2 * (m + 1) := by simp [NatGraph.order_def]

@[simp]
lemma bipartiteParityGraph_adj {m : ℕ} (x y : ↥(natIcc (2 * (m + 1)))) :
    (bipartiteParityGraph m).graph.Adj x y ↔ x.1 % 2 ≠ y.1 % 2 := by
  change (SimpleGraph.fromRel fun a b : ↥(natIcc (2 * (m + 1))) ↦ a.1 % 2 ≠ b.1 % 2).Adj x y ↔ _
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2.elim id Ne.symm,
    fun h ↦ ⟨fun hxy ↦ h (congrArg (fun z : ↥(natIcc (2 * (m + 1))) ↦ z.1 % 2) hxy), Or.inl h⟩⟩

private def paritySumGraph (m : ℕ) : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1)) :=
  SimpleGraph.fromRel fun u v ↦ u.isLeft ≠ v.isLeft

private lemma paritySumGraph_adj {m : ℕ} (u v : Fin (m + 1) ⊕ Fin (m + 1)) :
    (paritySumGraph m).Adj u v ↔ u.isLeft ≠ v.isLeft := by
  rw [paritySumGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2.elim id Ne.symm, fun h ↦ ⟨fun huv ↦ h (congrArg Sum.isLeft huv), Or.inl h⟩⟩

private def paritySumEquiv (m : ℕ) :
    Fin (m + 1) ⊕ Fin (m + 1) ≃ ↥(natIcc (2 * (m + 1))) where
  toFun
    | Sum.inl i => ⟨2 * i.1 + 1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
    | Sum.inr i => ⟨2 * i.1 + 2, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
  invFun x :=
    if x.1 % 2 = 1 then Sum.inl ⟨(x.1 - 1) / 2, by have := mem_natIcc.mp x.2; omega⟩
    else Sum.inr ⟨(x.1 - 1) / 2, by have := mem_natIcc.mp x.2; omega⟩
  left_inv u := by
    rcases u with i | i
    · have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq]; ext; dsimp; omega
    · have hmod : (2 * i.1 + 2) % 2 ≠ 1 := by omega
      simp only [hmod, ↓reduceIte, Sum.inr.injEq]; ext; dsimp; omega
  right_inv x := by
    have hx := mem_natIcc.mp x.2
    by_cases hmod : x.1 % 2 = 1 <;> (simp only [hmod, ↓reduceIte]; ext; dsimp; omega)

private def paritySumGraphIso (m : ℕ) :
    paritySumGraph m ≃g (bipartiteParityGraph m).graph where
  toEquiv := paritySumEquiv m
  map_rel_iff' {u v} := by
    change (SimpleGraph.fromRel fun a b : ↥(natIcc (2 * (m + 1))) ↦ a.1 % 2 ≠ b.1 % 2).Adj
      (paritySumEquiv m u) (paritySumEquiv m v) ↔ (paritySumGraph m).Adj u v
    rw [SimpleGraph.fromRel_adj, paritySumGraph_adj]
    rcases u with i | i <;> rcases v with j | j <;>
      simp [paritySumEquiv, Subtype.ext_iff] <;> omega

private lemma mul_two_choose_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  simpa [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1

private lemma mul_six_choose_three (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  have h2 := mul_two_choose_two n
  have h3 := Nat.choose_succ_right_eq n 2
  linarith [show n.choose 3 * 6 = (n.choose 3 * 3) * 2 by ring,
    show (n.choose 2 * (n - 2)) * 2 = (n.choose 2 * 2) * (n - 2) by ring,
    congrArg (· * 2) h3, congrArg (· * (n - 2)) h2]

/-- Every balanced parity-bipartite graph is triangle-free: $p(K_3, K_{m+1, m+1}) = 0$. -/
theorem inducedDensity_complete_three_bipartiteParityGraph (m : ℕ) :
    inducedDensity (completeNatGraph 3) (bipartiteParityGraph m) = 0 := by
  classical
  have eH : (completeNatGraph 3).graph ≃g (⊤ : SimpleGraph (Fin 3)) :=
    ⟨(finEquivNatIcc 3).symm, fun {a b} ↦ (finEquivNatIcc 3).symm.injective.ne_iff⟩
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH (paritySumGraphIso m).symm,
    SimpleGraph.inducedSubgraphDensity_def, SimpleGraph.inducedSubgraphCount_def, Fintype.card_fin]
  suffices h0 :
      (((Finset.univ : Finset (Fin (m + 1) ⊕ Fin (m + 1))).powersetCard 3).filter
        fun S : Finset _ ↦
          Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g (paritySumGraph m).induce (S : Set _))).card =
        0 by simp [h0]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro S - ⟨e⟩
  have h01 := (paritySumGraph_adj _ _).mp (e.map_rel_iff.mpr (by decide : (0 : Fin 3) ≠ 1))
  have h02 := (paritySumGraph_adj _ _).mp (e.map_rel_iff.mpr (by decide : (0 : Fin 3) ≠ 2))
  have h12 := (paritySumGraph_adj _ _).mp (e.map_rel_iff.mpr (by decide : (1 : Fin 3) ≠ 2))
  cases hb0 : (e 0).1.isLeft <;> cases hb1 : (e 1).1.isLeft <;> cases hb2 : (e 2).1.isLeft <;>
    simp_all

private lemma inducedSubgraphCount_top_two_paritySumGraph (m : ℕ) :
    SimpleGraph.inducedSubgraphCount (⊤ : SimpleGraph (Fin 2)) (paritySumGraph m) =
      (m + 1) * (m + 1) := by
  classical
  rw [SimpleGraph.inducedSubgraphCount_def, Fintype.card_fin]
  have hbij :
      (((Finset.univ : Finset (Fin (m + 1) ⊕ Fin (m + 1))).powersetCard 2).filter
        fun S : Finset _ ↦
          Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g (paritySumGraph m).induce (S : Set _))).card =
      (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).card := by
    symm
    refine Finset.card_bij
      (fun (p : Fin (m + 1) × Fin (m + 1)) _ ↦
        ({Sum.inl p.1, Sum.inr p.2} : Finset (Fin (m + 1) ⊕ Fin (m + 1)))) ?_ ?_ ?_
    · intro p _
      let S : Finset (Fin (m + 1) ⊕ Fin (m + 1)) := {Sum.inl p.1, Sum.inr p.2}
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (by simp)⟩, ⟨{
          toFun := fun i ↦
            if i = 0 then ⟨Sum.inl p.1, by simp⟩ else ⟨Sum.inr p.2, by simp⟩
          invFun := fun x ↦ if x.1.isLeft then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := by
            rintro ⟨x, hx⟩
            rcases (by simpa [S] using hx : x = Sum.inl p.1 ∨ x = Sum.inr p.2) with rfl | rfl <;>
              rfl
          map_rel_iff' := fun {a b} ↦ by
            fin_cases a <;> fin_cases b <;> simp [paritySumGraph_adj] }⟩⟩
    · intro p _ q _ hEq
      have h1 : Sum.inl p.1 ∈ ({Sum.inl q.1, Sum.inr q.2} :
          Finset (Fin (m + 1) ⊕ Fin (m + 1))) := by rw [← hEq]; simp
      have h2 : Sum.inr p.2 ∈ ({Sum.inl q.1, Sum.inr q.2} :
          Finset (Fin (m + 1) ⊕ Fin (m + 1))) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or] at h1 h2
      exact Prod.ext h1 h2
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, ⟨φ⟩⟩
      have hadj : (paritySumGraph m).Adj (φ 0).1 (φ 1).1 := φ.map_rel_iff.mpr (by decide)
      have hsub : ({(φ 0).1, (φ 1).1} : Finset _) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (φ 0).2
        · exact Finset.mem_singleton.mp hx' ▸ (φ 1).2
      have hS_eq : ({(φ 0).1, (φ 1).1} : Finset _) = S :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair ((paritySumGraph m).ne_of_adj hadj),
            (Finset.mem_powersetCard.mp hSp).2])
      rw [paritySumGraph_adj] at hadj
      rcases h0 : (φ 0).1 with a | a <;> rcases h1 : (φ 1).1 with b | b
      · exact (hadj (by simp [h0, h1])).elim
      · exact ⟨(a, b), Finset.mem_univ _, by simpa [h0, h1] using hS_eq⟩
      · exact ⟨(b, a), Finset.mem_univ _, by rw [Finset.pair_comm]; simpa [h0, h1] using hS_eq⟩
      · exact (hadj (by simp [h0, h1])).elim
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Edge density of the balanced parity-bipartite graph $K_{m+1, m+1}$:
$p(K_2, K_{m+1, m+1}) = \frac{m+1}{2m+1}$. -/
theorem inducedDensity_complete_two_bipartiteParityGraph (m : ℕ) :
    inducedDensity (completeNatGraph 2) (bipartiteParityGraph m) =
      (m + 1 : ℝ) / (2 * (m : ℝ) + 1) := by
  have eH : (completeNatGraph 2).graph ≃g (⊤ : SimpleGraph (Fin 2)) :=
    ⟨(finEquivNatIcc 2).symm, fun {a b} ↦ (finEquivNatIcc 2).symm.injective.ne_iff⟩
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH (paritySumGraphIso m).symm,
    SimpleGraph.inducedSubgraphDensity_def, inducedSubgraphCount_top_two_paritySumGraph]
  have hcard : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = 2 * (m + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  rw [hcard, Fintype.card_fin]
  have hchoose_nat := mul_two_choose_two (2 * (m + 1))
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hchoose_nat
  have hchoose_real :
      (((2 * (m + 1)).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
    have hcast : (((2 * (m + 1)).choose 2 : ℕ) : ℝ) * 2 =
        (2 * ((m : ℝ) + 1)) * (2 * (m : ℝ) + 1) := by exact_mod_cast hchoose_nat
    linarith
  rw [hchoose_real]
  have : ((m : ℝ) + 1) ≠ 0 := by positivity
  have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

private def sumSideEmb (m : ℕ) : Bool → (Fin (m + 1) ↪ Fin (m + 1) ⊕ Fin (m + 1))
  | true => Function.Embedding.inl
  | false => Function.Embedding.inr

private lemma sumSideEmb_isLeft {m : ℕ} (b : Bool) (i : Fin (m + 1)) :
    (sumSideEmb m b i).isLeft = b := by cases b <;> rfl

private lemma inducedSubgraphCount_bot_three_paritySumGraph (m : ℕ) :
    SimpleGraph.inducedSubgraphCount (⊥ : SimpleGraph (Fin 3)) (paritySumGraph m) =
      2 * (m + 1).choose 3 := by
  classical
  rw [SimpleGraph.inducedSubgraphCount_def, Fintype.card_fin]
  let src : Finset (Bool × Finset (Fin (m + 1))) :=
    (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset (Fin (m + 1))).powersetCard 3)
  have hsrc : src.card = 2 * (m + 1).choose 3 := by simp [src, Finset.card_powersetCard]
  rw [← hsrc]
  symm
  refine Finset.card_bij (fun p _ ↦ p.2.map (sumSideEmb m p.1)) ?_ ?_ ?_
  · rintro ⟨b, T⟩ hp
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
    have hScard : (T.map (sumSideEmb m b)).card = 3 := by simp [hTcard]
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, ?_⟩
    have hcard_coe : Fintype.card (Fin 3) = Fintype.card ↥(T.map (sumSideEmb m b)) := by
      rw [Fintype.card_fin, Fintype.card_coe, hScard]
    let eqv := Fintype.equivOfCardEq hcard_coe
    refine ⟨⟨eqv, fun {x y} ↦ ?_⟩⟩
    change (paritySumGraph m).Adj (eqv x).1 (eqv y).1 ↔ (⊥ : SimpleGraph (Fin 3)).Adj x y
    rw [paritySumGraph_adj]
    simp only [SimpleGraph.bot_adj, iff_false, Classical.not_not]
    rcases Finset.mem_map.mp (eqv x).2 with ⟨i, _, hi⟩
    rcases Finset.mem_map.mp (eqv y).2 with ⟨j, _, hj⟩
    rw [← hi, ← hj, sumSideEmb_isLeft, sumSideEmb_isLeft]
  · rintro ⟨b₁, T₁⟩ hp₁ ⟨b₂, T₂⟩ _ hEq
    have hT₁pos : 0 < T₁.card := by
      rw [(Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).2).2]; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hT₁pos
    have hmem : sumSideEmb m b₁ i₀ ∈ T₂.map (sumSideEmb m b₂) :=
      hEq ▸ Finset.mem_map.mpr ⟨i₀, hi₀, rfl⟩
    rcases Finset.mem_map.mp hmem with ⟨j₀, _, hj₀⟩
    have hb : b₁ = b₂ := by
      have := congrArg Sum.isLeft hj₀
      rwa [sumSideEmb_isLeft, sumSideEmb_isLeft, eq_comm] at this
    subst hb
    exact Prod.ext rfl (Finset.map_injective (sumSideEmb m b₁) hEq)
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, ⟨φ⟩⟩
    have hScard : S.card = 3 := (Finset.mem_powersetCard.mp hSp).2
    have hsame : ∀ u ∈ S, ∀ v ∈ S, u.isLeft = v.isLeft := fun u hu v hv ↦ by
      by_contra hdiff
      have hadj : ((paritySumGraph m).induce (S : Set _)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        (paritySumGraph_adj u v).mpr hdiff
      exact φ.symm.map_rel_iff.mpr hadj
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let b := u₀.isLeft
    let T : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ sumSideEmb m b i ∈ S
    have hmap : T.map (sumSideEmb m b) = S := by
      ext x
      simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hiS, hix⟩ ↦ hix ▸ hiS, fun hxS ↦ ?_⟩
      have hbx : b = x.isLeft := hsame u₀ hu₀ x hxS
      rcases x with i | i
      · simp only [Sum.isLeft_inl] at hbx
        exact ⟨i, by simpa [sumSideEmb, hbx] using hxS, by simp [sumSideEmb, hbx]⟩
      · simp only [Sum.isLeft_inr] at hbx
        exact ⟨i, by simpa [sumSideEmb, hbx] using hxS, by simp [sumSideEmb, hbx]⟩
    have hTcard : T.card = 3 := by rw [← Finset.card_map (sumSideEmb m b), hmap, hScard]
    exact ⟨(b, T), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩, hmap⟩

/-- Density of independent triples $I_3$ in $K_{m+1, m+1}$ for $m \ge 2$:
$p(I_3, K_{m+1, m+1}) = \frac{m - 1}{2(2m + 1)}$. -/
theorem inducedDensity_edgeless_three_bipartiteParityGraph {m : ℕ} (hm : 2 ≤ m) :
    inducedDensity (edgelessNatGraph 3) (bipartiteParityGraph m) =
      ((m : ℝ) - 1) / (2 * (2 * (m : ℝ) + 1)) := by
  have eH : (edgelessNatGraph 3).graph ≃g (⊥ : SimpleGraph (Fin 3)) :=
    ⟨(finEquivNatIcc 3).symm, by simp⟩
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH (paritySumGraphIso m).symm,
    SimpleGraph.inducedSubgraphDensity_def, inducedSubgraphCount_bot_three_paritySumGraph]
  have hcard : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = 2 * (m + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  rw [hcard, Fintype.card_fin]
  have hnum_nat := mul_six_choose_three (m + 1)
  have hden_nat := mul_six_choose_three (2 * (m + 1))
  rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hnum_nat
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega] at hden_nat
  have hnum_real :
      (((m + 1).choose 3 : ℕ) : ℝ) * 6 = ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) := by
    have hcast : (((m + 1).choose 3 : ℕ) : ℝ) * 6 =
        ((m : ℝ) + 1) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hnum_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
  have hden_real :
      (((2 * (m + 1)).choose 3 : ℕ) : ℝ) * 6 =
        (2 * ((m : ℝ) + 1)) * (2 * (m : ℝ) + 1) * (2 * (m : ℝ)) := by exact_mod_cast hden_nat
  have hden_pos : (0 : ℝ) < (((2 * (m + 1)).choose 3 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h2m1_pos : (0 : ℝ) < 2 * (2 * (m : ℝ) + 1) := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_div_iff hden_pos.ne' h2m1_pos.ne']
  nlinarith [hnum_real, hden_real]

private lemma isIncreasingGraphSeq_bipartiteParityGraph :
    IsIncreasingGraphSeq bipartiteParityGraph := by
  rw [isIncreasingGraphSeq_def]
  intro m
  simp only [bipartiteParityGraph_order]
  omega

/-- Concrete non-trivial limiting graph extracted from the increasing sequence of balanced
complete bipartite graphs $(K_{m+1, m+1})_{m \in \mathbb{N}}$. -/
noncomputable def bipartiteLimitingGraph : LimitingGraph :=
  (exists_limitingGraph_extending_increasing isIncreasingGraphSeq_bipartiteParityGraph).choose

private lemma tendsto_inv_two_mul_add_one :
    Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  have h1 : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp (Filter.Tendsto.atTop_add h1 tendsto_const_nhds)

@[simp]
theorem bipartiteLimitingGraph_complete_three :
    bipartiteLimitingGraph (completeNatGraph 3) = 0 := by
  apply (exists_limitingGraph_extending_increasing
    isIncreasingGraphSeq_bipartiteParityGraph).choose_spec (completeNatGraph 3) 0
  simp [inducedDensity_complete_three_bipartiteParityGraph]

@[simp]
theorem bipartiteLimitingGraph_complete_two :
    bipartiteLimitingGraph (completeNatGraph 2) = 1 / 2 := by
  apply (exists_limitingGraph_extending_increasing
    isIncreasingGraphSeq_bipartiteParityGraph).choose_spec (completeNatGraph 2) (1 / 2)
  have heq :
      (fun m : ℕ ↦ inducedDensity (completeNatGraph 2) (bipartiteParityGraph m)) =
        fun m : ℕ ↦ (1 : ℝ) / 2 + ((1 : ℝ) / 2) * (2 * (m : ℝ) + 1)⁻¹ := by
    ext m
    rw [inducedDensity_complete_two_bipartiteParityGraph]
    have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  rw [heq]
  simpa using tendsto_const_nhds.add (tendsto_inv_two_mul_add_one.const_mul ((1 : ℝ) / 2))

@[simp]
theorem bipartiteLimitingGraph_edgeless_three :
    bipartiteLimitingGraph (edgelessNatGraph 3) = 1 / 4 := by
  apply (exists_limitingGraph_extending_increasing
    isIncreasingGraphSeq_bipartiteParityGraph).choose_spec (edgelessNatGraph 3) (1 / 4)
  have hev :
      (fun m : ℕ ↦ (1 : ℝ) / 4 - ((3 : ℝ) / 4) * (2 * (m : ℝ) + 1)⁻¹) =ᶠ[atTop]
        fun m : ℕ ↦ inducedDensity (edgelessNatGraph 3) (bipartiteParityGraph m) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    rw [inducedDensity_edgeless_three_bipartiteParityGraph hm]
    have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  have htend :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) / 4 - ((3 : ℝ) / 4) * (2 * (m : ℝ) + 1)⁻¹)
        atTop (𝓝 (1 / 4)) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_two_mul_add_one.const_mul ((3 : ℝ) / 4))
  exact htend.congr' hev

/-- The balanced bipartite limiting graph $\phi_{\mathrm{bip}}$ is distinct from the edgeless
limiting graph $\phi_{\mathrm{edgeless}}$. -/
theorem bipartiteLimitingGraph_ne_edgelessLimitingGraph :
    bipartiteLimitingGraph ≠ edgelessLimitingGraph := by
  intro h
  have hval := congrArg (fun φ : LimitingGraph ↦ φ (completeNatGraph 2)) h
  rw [bipartiteLimitingGraph_complete_two,
    edgelessLimitingGraph_complete_of_two_le (by omega)] at hval
  norm_num at hval

private lemma isConvergentGraphSeq_edgeless_add_one :
    IsConvergentGraphSeq (fun n ↦ edgelessNatGraph (n + 1)) := by
  rw [isConvergentGraphSeq_def]
  refine ⟨isIncreasingGraphSeq_def _ |>.mpr (fun n ↦ by simp), fun H ↦ ?_⟩
  by_cases hbot : H.graph = ⊥
  · have hiso : H.IsIso (edgelessNatGraph H.order) := by
      rw [NatGraph.isIso_def]
      have hcard : Fintype.card ↥H.verts = Fintype.card ↥(natIcc H.order) := by
        rw [Fintype.card_coe, Fintype.card_coe, card_natIcc, NatGraph.order_def]
      exact ⟨⟨Fintype.equivOfCardEq hcard, by simp [hbot]⟩⟩
    refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop H.order] with n hn
    symm
    rw [inducedDensity_congr hiso (NatGraph.IsIso.refl _), inducedDensity_def]
    apply SimpleGraph.inducedSubgraphDensity_bot
    simp only [Fintype.card_coe, edgelessNatGraph_verts, card_natIcc]
    omega
  · have hadj_ex : ∃ u v : ↥H.verts, H.graph.Adj u v := by
      by_contra hall; push Not at hall; exact hbot (by ext u v; simpa using hall u v)
    rcases hadj_ex with ⟨u, v, huv⟩
    have hzero : ∀ n : ℕ, inducedDensity H (edgelessNatGraph (n + 1)) = 0 := fun n ↦ by
      classical
      rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_def,
        SimpleGraph.inducedSubgraphCount_def]
      suffices h0 :
          (((Finset.univ : Finset ↥(edgelessNatGraph (n + 1)).verts).powersetCard
            (Fintype.card ↥H.verts)).filter fun S : Finset _ ↦
              Nonempty (H.graph ≃g (edgelessNatGraph (n + 1)).graph.induce (S : Set _))).card =
            0 by rw [h0]; simp
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro S - ⟨e⟩
      exact e.map_rel_iff.mpr huv
    exact ⟨0, by simp [hzero]⟩

/-- Distinct convergent graph sequences, such as $(I_{n+1})_{n \in \mathbb{N}}$ and
$(I_{n+2})_{n \in \mathbb{N}}$, can converge to the same limiting graph $\phi \in \Phi$. -/
theorem exists_distinct_convergent_seqs_same_limit :
    ∃ (G₁ G₂ : ℕ → NatGraph) (φ : LimitingGraph),
      G₁ ≠ G₂ ∧ IsConvergentGraphSeq G₁ ∧ IsConvergentGraphSeq G₂ ∧
        (∀ H : NatGraph, Tendsto (fun n ↦ inducedDensity H (G₁ n)) atTop (𝓝 (φ H))) ∧
        (∀ H : NatGraph, Tendsto (fun n ↦ inducedDensity H (G₂ n)) atTop (𝓝 (φ H))) := by
  let G₁ : ℕ → NatGraph := fun n ↦ edgelessNatGraph (n + 1)
  let G₂ : ℕ → NatGraph := fun n ↦ edgelessNatGraph (n + 2)
  have hne : G₁ ≠ G₂ := fun h ↦ by
    have h0 := congrArg (fun f : ℕ → NatGraph ↦ (f 0).order) h
    simp [G₁, G₂] at h0
  obtain ⟨φ, hlim₁, -⟩ :=
    existsUnique_limitingGraph_of_convergent isConvergentGraphSeq_edgeless_add_one
  have hlim₂ : ∀ H : NatGraph,
      Tendsto (fun n ↦ inducedDensity H (G₂ n)) atTop (𝓝 (φ H)) := fun H ↦ by
    simpa [G₁, G₂, Nat.add_assoc] using (tendsto_add_atTop_iff_nat 1).mpr (hlim₁ H)
  have hconv₂ : IsConvergentGraphSeq G₂ :=
    isConvergentGraphSeq_def _ |>.mpr
      ⟨isIncreasingGraphSeq_def _ |>.mpr (fun n ↦ by simp [G₂]), fun H ↦ ⟨φ H, hlim₂ H⟩⟩
  exact ⟨G₁, G₂, φ, hne, isConvergentGraphSeq_edgeless_add_one, hconv₂, hlim₁, hlim₂⟩

/-! ### 2. Asymptotic induced-subgraph Turán-type problem $T(H, \mathcal{F})$ -/

/-- A finite host graph $G \in \mathcal{G}$ avoids a finite forbidden family
$\mathcal{F} \subseteq \mathcal{G}$ if $p(F, G) = 0$ for every $F \in \mathcal{F}$. -/
def IsAvoidedBy (ℱ : Finset NatGraph) (G : NatGraph) : Prop :=
  ∀ F ∈ ℱ, inducedDensity F G = 0

lemma isAvoidedBy_def (ℱ : Finset NatGraph) (G : NatGraph) :
    IsAvoidedBy ℱ G ↔ ∀ F ∈ ℱ, inducedDensity F G = 0 := by rfl

@[simp]
lemma isAvoidedBy_iff (ℱ : Finset NatGraph) (G : NatGraph) :
    IsAvoidedBy ℱ G ↔ ∀ F ∈ ℱ, inducedDensity F G = 0 := by rfl

/-- A limiting graph $\phi \in \Phi$ avoids a finite forbidden family
$\mathcal{F} \subseteq \mathcal{G}$ if $\phi(F) = 0$ for every $F \in \mathcal{F}$. -/
def IsLimitAvoidedBy (ℱ : Finset NatGraph) (φ : LimitingGraph) : Prop :=
  ∀ F ∈ ℱ, φ F = 0

lemma isLimitAvoidedBy_def (ℱ : Finset NatGraph) (φ : LimitingGraph) :
    IsLimitAvoidedBy ℱ φ ↔ ∀ F ∈ ℱ, φ F = 0 := by rfl

@[simp]
lemma isLimitAvoidedBy_iff (ℱ : Finset NatGraph) (φ : LimitingGraph) :
    IsLimitAvoidedBy ℱ φ ↔ ∀ F ∈ ℱ, φ F = 0 := by rfl

/-- Set of $H$-densities attained by $\mathcal{F}$-free limiting graphs $\phi \in \Phi$. -/
def turanLimitSet (H : NatGraph) (ℱ : Finset NatGraph) : Set ℝ :=
  { x : ℝ | ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ ∧ x = φ H }

lemma turanLimitSet_def (H : NatGraph) (ℱ : Finset NatGraph) :
    turanLimitSet H ℱ = { x : ℝ | ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ ∧ x = φ H } := by
  rfl

@[simp]
lemma mem_turanLimitSet {H : NatGraph} {ℱ : Finset NatGraph} {x : ℝ} :
    x ∈ turanLimitSet H ℱ ↔ ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ ∧ x = φ H := by rfl

/-- Limiting-graph formulation of the asymptotic induced-subgraph Turán-type quantity:
$T(H, \mathcal{F}) = \sup \{ \phi(H) : \phi \in \Phi \text{ and } \forall F \in \mathcal{F},\,
\phi(F) = 0 \}$. -/
noncomputable def turanLimit (H : NatGraph) (ℱ : Finset NatGraph) : ℝ :=
  sSup (turanLimitSet H ℱ)

lemma turanLimit_def (H : NatGraph) (ℱ : Finset NatGraph) :
    turanLimit H ℱ = sSup (turanLimitSet H ℱ) := by rfl

lemma bddAbove_turanLimitSet (H : NatGraph) (ℱ : Finset NatGraph) :
    BddAbove (turanLimitSet H ℱ) :=
  ⟨1, by rintro _ ⟨φ, -, rfl⟩; exact φ.le_one H⟩

lemma le_turanLimit_of_avoided (H : NatGraph) {ℱ : Finset NatGraph} {φ : LimitingGraph}
    (hφ : IsLimitAvoidedBy ℱ φ) :
    φ H ≤ turanLimit H ℱ :=
  le_csSup (bddAbove_turanLimitSet H ℱ) ⟨φ, hφ, rfl⟩

lemma turanLimit_le_of_forall (H : NatGraph) {ℱ : Finset NatGraph} {c : ℝ}
    (hne : ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ)
    (hc : ∀ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ → φ H ≤ c) :
    turanLimit H ℱ ≤ c := by
  rcases hne with ⟨φ₀, hφ₀⟩
  exact csSup_le ⟨φ₀ H, φ₀, hφ₀, rfl⟩ (by rintro _ ⟨φ, hφ, rfl⟩; exact hc φ hφ)

/-- Set of $H$-densities attained by $n$-vertex finite graphs avoiding $\mathcal{F}$. -/
def turanOrderSet (H : NatGraph) (ℱ : Finset NatGraph) (n : ℕ) : Set ℝ :=
  { x : ℝ | ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G ∧ x = inducedDensity H G }

lemma turanOrderSet_def (H : NatGraph) (ℱ : Finset NatGraph) (n : ℕ) :
    turanOrderSet H ℱ n =
      { x : ℝ | ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G ∧ x = inducedDensity H G } := by
  rfl

@[simp]
lemma mem_turanOrderSet {H : NatGraph} {ℱ : Finset NatGraph} {n : ℕ} {x : ℝ} :
    x ∈ turanOrderSet H ℱ n ↔
      ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G ∧ x = inducedDensity H G := by rfl

lemma turanOrderSet_finite (H : NatGraph) (ℱ : Finset NatGraph) (n : ℕ) :
    (turanOrderSet H ℱ n).Finite := by
  refine ((Set.finite_Iic (n.choose H.order)).image
    fun k : ℕ ↦ (k : ℝ) / (n.choose H.order : ℝ)).subset ?_
  rintro x ⟨G, hGord, -, rfl⟩
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_def]
  have hcardG : Fintype.card ↥G.verts = n := by rw [Fintype.card_coe, ← NatGraph.order_def, hGord]
  have hcardH : Fintype.card ↥H.verts = H.order := by rw [Fintype.card_coe, ← NatGraph.order_def]
  refine ⟨SimpleGraph.inducedSubgraphCount H.graph G.graph, ?_, by rw [hcardG, hcardH]⟩
  simpa [hcardG, hcardH] using SimpleGraph.inducedSubgraphCount_le_choose H.graph G.graph

/-- Finite-graph sequence formulation of the asymptotic induced-subgraph Turán-type quantity:
$\limsup_{n \to \infty} \max \{ p(H, G) : v(G) = n \text{ and } p(F, G) = 0 \text{ for all }
F \in \mathcal{F} \}$. -/
noncomputable def turanSeq (H : NatGraph) (ℱ : Finset NatGraph) : ℝ :=
  Filter.limsup (fun n ↦ sSup (turanOrderSet H ℱ n)) atTop

lemma turanSeq_def (H : NatGraph) (ℱ : Finset NatGraph) :
    turanSeq H ℱ = Filter.limsup (fun n ↦ sSup (turanOrderSet H ℱ n)) atTop := by rfl

private lemma sSup_turanOrderSet_nonneg (H : NatGraph) (ℱ : Finset NatGraph) (n : ℕ) :
    0 ≤ sSup (turanOrderSet H ℱ n) := by
  rcases (turanOrderSet H ℱ n).eq_empty_or_nonempty with hemp | ⟨_, G, hGord, hGav, rfl⟩
  · simp [hemp]
  · have hbdd : BddAbove (turanOrderSet H ℱ n) :=
      ⟨1, by rintro _ ⟨G', -, -, rfl⟩; exact inducedDensity_le_one H G'⟩
    exact (inducedDensity_nonneg H G).trans (le_csSup hbdd ⟨G, hGord, hGav, rfl⟩)

/-- Sequential compactness bound relating the finite-graph $\limsup$ formulation to the
limiting-graph $\sup$ formulation: whenever $\mathcal{F}$-free graphs exist for all sufficiently
large orders, `turanSeq H ℱ ≤ turanLimit H ℱ`. -/
theorem turanSeq_le_turanLimit (H : NatGraph) (ℱ : Finset NatGraph)
    (hAdm : ∀ᶠ n in atTop, ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G) :
    turanSeq H ℱ ≤ turanLimit H ℱ := by
  by_contra hlt
  push Not at hlt
  let u : ℕ → ℝ := fun n ↦ sSup (turanOrderSet H ℱ n)
  let c : ℝ := (turanLimit H ℱ + turanSeq H ℱ) / 2
  have hc_gt : turanLimit H ℱ < c := by dsimp [c]; linarith
  have hc_lt : c < Filter.limsup u atTop := by change c < turanSeq H ℱ; dsimp [c]; linarith
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Filter.Eventually.of_forall fun n ↦ sSup_turanOrderSet_nonneg H ℱ n)
  have hnot_ev : ¬ (∀ᶠ n in atTop, u n ≤ c) :=
    fun hev ↦ (Filter.limsup_le_of_le hcobdd hev).not_gt hc_lt
  have hfreq : ∃ᶠ n in atTop, c < u n := by
    rw [Filter.not_eventually] at hnot_ev
    exact hnot_ev.mono fun _ hn ↦ not_le.mp hn
  obtain ⟨σ, hσ_mono, hσ⟩ := Filter.extraction_of_frequently_atTop (hfreq.and_eventually hAdm)
  have hmem : ∀ k : ℕ, u (σ k) ∈ turanOrderSet H ℱ (σ k) := fun k ↦ by
    rcases (hσ k).2 with ⟨G₀, hG₀ord, hG₀av⟩
    exact Set.Nonempty.csSup_mem ⟨inducedDensity H G₀, G₀, hG₀ord, hG₀av, rfl⟩
      (turanOrderSet_finite H ℱ (σ k))
  choose G hGord hGav hGdens using fun k ↦ mem_turanOrderSet.mp (hmem k)
  have hGinc : IsIncreasingGraphSeq G := isIncreasingGraphSeq_def _ |>.mpr fun k ↦ by
    rw [hGord k, hGord (k + 1)]; exact hσ_mono (Nat.lt_succ_self k)
  obtain ⟨τ, -, hconv⟩ := exists_convergent_subseq_of_increasing hGinc
  obtain ⟨φ, hφ_lim, -⟩ := existsUnique_limitingGraph_of_convergent hconv
  have hφ_av : IsLimitAvoidedBy ℱ φ := isLimitAvoidedBy_iff _ _ |>.mpr fun F hF ↦ by
    have ht0 : Tendsto (fun k : ℕ ↦ inducedDensity F ((G ∘ τ) k)) atTop (𝓝 (0 : ℝ)) := by
      simp [show ∀ k, inducedDensity F (G (τ k)) = 0 from
        fun k ↦ isAvoidedBy_iff _ _ |>.mp (hGav (τ k)) F hF]
    exact tendsto_nhds_unique (hφ_lim F) ht0
  have hc_le_φ : c ≤ φ H :=
    ge_of_tendsto (hφ_lim H) (Filter.Eventually.of_forall fun k ↦ by
      change c ≤ inducedDensity H (G (τ k))
      rw [← hGdens (τ k)]
      exact (hσ (τ k)).1.le)
  linarith [le_turanLimit_of_avoided H hφ_av]

/-- Concrete admissibility witness for Mantel's problem $\mathcal{F} = \{K_3\}$: for every order
$n \in \mathbb{N}$, the edgeless graph $I_n$ has order $n$ and avoids $K_3$. -/
theorem eventually_exists_avoidedBy_singleton_complete_three :
    ∀ n : ℕ, ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy {completeNatGraph 3} G := by
  intro n
  refine ⟨edgelessNatGraph n, edgelessNatGraph_order n, isAvoidedBy_iff _ _ |>.mpr fun F hF ↦ ?_⟩
  rw [Finset.mem_singleton.mp hF]
  classical
  have eH : (completeNatGraph 3).graph ≃g (⊤ : SimpleGraph (Fin 3)) :=
    ⟨(finEquivNatIcc 3).symm, fun {a b} ↦ (finEquivNatIcc 3).symm.injective.ne_iff⟩
  rw [inducedDensity_def,
    SimpleGraph.inducedSubgraphDensity_congr eH (SimpleGraph.Iso.refl),
    SimpleGraph.inducedSubgraphDensity_def, SimpleGraph.inducedSubgraphCount_def, Fintype.card_fin]
  suffices h0 :
      (((Finset.univ : Finset ↥(edgelessNatGraph n).verts).powersetCard 3).filter
        fun S : Finset _ ↦
          Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g
            (edgelessNatGraph n).graph.induce (S : Set _))).card = 0 by rw [h0]; simp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro S - ⟨e⟩
  exact e.map_rel_iff.mpr (by decide : (0 : Fin 3) ≠ 1)

/-- Concrete limiting admissibility witness for Mantel's problem $\mathcal{F} = \{K_3\}$: the
balanced bipartite limiting graph avoids $K_3$. -/
theorem exists_limitAvoidedBy_singleton_complete_three :
    ∃ φ : LimitingGraph, IsLimitAvoidedBy {completeNatGraph 3} φ :=
  ⟨bipartiteLimitingGraph, isLimitAvoidedBy_iff _ _ |>.mpr fun F hF ↦ by
    rw [Finset.mem_singleton.mp hF, bipartiteLimitingGraph_complete_three]⟩

/-! ### 3. Asymptotic Ramsey multiplicity $M(s, t)$ -/

/-- Set of combined monochromatic clique densities $p(K_s, G) + p(K_t, \overline{G})$ over all
$n$-vertex graphs $G \in \mathcal{G}$. -/
def ramseyOrderSet (s t n : ℕ) : Set ℝ :=
  { x : ℝ | ∃ G : NatGraph, G.order = n ∧
      x = inducedDensity (completeNatGraph s) G + inducedDensity (completeNatGraph t) G.compl }

lemma ramseyOrderSet_def (s t n : ℕ) :
    ramseyOrderSet s t n =
      { x : ℝ | ∃ G : NatGraph, G.order = n ∧
          x = inducedDensity (completeNatGraph s) G +
            inducedDensity (completeNatGraph t) G.compl } := by rfl

@[simp]
lemma mem_ramseyOrderSet {s t n : ℕ} {x : ℝ} :
    x ∈ ramseyOrderSet s t n ↔
      ∃ G : NatGraph, G.order = n ∧
        x = inducedDensity (completeNatGraph s) G +
          inducedDensity (completeNatGraph t) G.compl := by rfl

lemma ramseyOrderSet_nonempty (s t n : ℕ) : (ramseyOrderSet s t n).Nonempty :=
  ⟨_, edgelessNatGraph n, edgelessNatGraph_order n, rfl⟩

lemma ramseyOrderSet_finite (s t n : ℕ) : (ramseyOrderSet s t n).Finite := by
  refine (((Set.finite_Iic (n.choose s)).prod (Set.finite_Iic (n.choose t))).image
    fun p : ℕ × ℕ ↦ (p.1 : ℝ) / (n.choose s : ℝ) + (p.2 : ℝ) / (n.choose t : ℝ)).subset ?_
  rintro x ⟨G, hGord, rfl⟩
  rw [inducedDensity_complete_compl, inducedDensity_def, inducedDensity_def,
    SimpleGraph.inducedSubgraphDensity_def, SimpleGraph.inducedSubgraphDensity_def]
  have hcardG : Fintype.card ↥G.verts = n := by rw [Fintype.card_coe, ← NatGraph.order_def, hGord]
  have hcards : Fintype.card ↥(completeNatGraph s).verts = s := by simp
  have hcardt : Fintype.card ↥(edgelessNatGraph t).verts = t := by simp
  refine ⟨(SimpleGraph.inducedSubgraphCount (completeNatGraph s).graph G.graph,
    SimpleGraph.inducedSubgraphCount (edgelessNatGraph t).graph G.graph), ⟨?_, ?_⟩,
    by rw [hcardG, hcards, hcardt]⟩
  · simpa [hcardG, hcards] using
      SimpleGraph.inducedSubgraphCount_le_choose (completeNatGraph s).graph G.graph
  · simpa [hcardG, hcardt] using
      SimpleGraph.inducedSubgraphCount_le_choose (edgelessNatGraph t).graph G.graph

/-- Finite-graph sequence formulation of Ramsey multiplicity:
$M(s, t) = \liminf_{n \to \infty} \min \{ p(K_s, G) + p(K_t, \overline{G}) : v(G) = n \}$. -/
noncomputable def ramseyMultiplicitySeq (s t : ℕ) : ℝ :=
  Filter.liminf (fun n ↦ sInf (ramseyOrderSet s t n)) atTop

lemma ramseyMultiplicitySeq_def (s t : ℕ) :
    ramseyMultiplicitySeq s t = Filter.liminf (fun n ↦ sInf (ramseyOrderSet s t n)) atTop := by
  rfl

/-- Set of limiting monochromatic clique/independent-set density sums $\phi(K_s) + \phi(I_t)$ over
all limiting graphs $\phi \in \Phi$. -/
def ramseyLimitSet (s t : ℕ) : Set ℝ :=
  { x : ℝ | ∃ φ : LimitingGraph, x = φ (completeNatGraph s) + φ (edgelessNatGraph t) }

lemma ramseyLimitSet_def (s t : ℕ) :
    ramseyLimitSet s t =
      { x : ℝ | ∃ φ : LimitingGraph, x = φ (completeNatGraph s) + φ (edgelessNatGraph t) } := by
  rfl

@[simp]
lemma mem_ramseyLimitSet {s t : ℕ} {x : ℝ} :
    x ∈ ramseyLimitSet s t ↔
      ∃ φ : LimitingGraph, x = φ (completeNatGraph s) + φ (edgelessNatGraph t) := by rfl

lemma ramseyLimitSet_nonempty (s t : ℕ) : (ramseyLimitSet s t).Nonempty :=
  ⟨_, edgelessLimitingGraph, rfl⟩

lemma bddBelow_ramseyLimitSet (s t : ℕ) : BddBelow (ramseyLimitSet s t) :=
  ⟨0, by rintro _ ⟨φ, rfl⟩; exact add_nonneg (φ.nonneg _) (φ.nonneg _)⟩

/-- Limiting-graph formulation of Ramsey multiplicity:
$M(s, t) = \inf \{ \phi(K_s) + \phi(I_t) : \phi \in \Phi \}$. -/
noncomputable def ramseyMultiplicityLimit (s t : ℕ) : ℝ :=
  sInf (ramseyLimitSet s t)

lemma ramseyMultiplicityLimit_def (s t : ℕ) :
    ramseyMultiplicityLimit s t = sInf (ramseyLimitSet s t) := by rfl

lemma ramseyMultiplicityLimit_le (s t : ℕ) (φ : LimitingGraph) :
    ramseyMultiplicityLimit s t ≤ φ (completeNatGraph s) + φ (edgelessNatGraph t) :=
  csInf_le (bddBelow_ramseyLimitSet s t) ⟨φ, rfl⟩

lemma le_ramseyMultiplicityLimit_of_forall {s t : ℕ} {c : ℝ}
    (hc : ∀ φ : LimitingGraph, c ≤ φ (completeNatGraph s) + φ (edgelessNatGraph t)) :
    c ≤ ramseyMultiplicityLimit s t :=
  le_csInf (ramseyLimitSet_nonempty s t) (by rintro _ ⟨φ, rfl⟩; exact hc φ)

private lemma bddBelow_ramseyOrderSet (s t n : ℕ) : BddBelow (ramseyOrderSet s t n) :=
  ⟨0, by
    rintro _ ⟨G, -, rfl⟩
    exact add_nonneg (inducedDensity_nonneg _ _) (inducedDensity_nonneg _ _)⟩

private lemma sInf_ramseyOrderSet_mem_Icc (s t n : ℕ) :
    sInf (ramseyOrderSet s t n) ∈ Set.Icc (0 : ℝ) 2 := by
  have hmem := Set.Nonempty.csInf_mem (ramseyOrderSet_nonempty s t n) (ramseyOrderSet_finite s t n)
  rcases mem_ramseyOrderSet.mp hmem with ⟨G, -, hval⟩
  rw [hval]
  exact ⟨add_nonneg (inducedDensity_nonneg _ _) (inducedDensity_nonneg _ _), by
    linarith [inducedDensity_le_one (completeNatGraph s) G,
      inducedDensity_le_one (completeNatGraph t) G.compl]⟩

/-- Exact equivalence between the finite-graph $\liminf$ formulation and the limiting-graph $\inf$
formulation of Ramsey multiplicity: `ramseyMultiplicitySeq s t = ramseyMultiplicityLimit s t`. -/
theorem ramseyMultiplicitySeq_eq_ramseyMultiplicityLimit (s t : ℕ) :
    ramseyMultiplicitySeq s t = ramseyMultiplicityLimit s t := by
  let r : ℕ → ℝ := fun n ↦ sInf (ramseyOrderSet s t n)
  apply le_antisymm
  · refine le_ramseyMultiplicityLimit_of_forall fun φ ↦ ?_
    obtain ⟨G, hGconv, hGlim⟩ := φ.exists_convergent_seq
    rcases isConvergentGraphSeq_def G |>.mp hGconv with ⟨hGinc, -⟩
    have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop r :=
      Filter.isBoundedUnder_of_eventually_ge
        (Filter.Eventually.of_forall fun n ↦ (sInf_ramseyOrderSet_mem_Icc s t n).1)
    refine Filter.liminf_le_of_le hbdd_ge fun b hb ↦ ?_
    have hb_sub : ∀ᶠ k in atTop, b ≤ r (G k).order := hGinc.tendsto_order_atTop.eventually hb
    have hr_le : ∀ k : ℕ, r (G k).order ≤
        inducedDensity (completeNatGraph s) (G k) + inducedDensity (edgelessNatGraph t) (G k) :=
      fun k ↦ by
        rw [← inducedDensity_complete_compl t (G k)]
        exact csInf_le (bddBelow_ramseyOrderSet s t (G k).order) ⟨G k, rfl, rfl⟩
    have htend := (hGlim (completeNatGraph s)).add (hGlim (edgelessNatGraph t))
    exact ge_of_tendsto htend (hb_sub.mono fun k hk ↦ hk.trans (hr_le k))
  · by_contra hlt
    push Not at hlt
    let c : ℝ := (ramseyMultiplicitySeq s t + ramseyMultiplicityLimit s t) / 2
    have hc_gt : Filter.liminf r atTop < c := by
      change ramseyMultiplicitySeq s t < c; dsimp [c]; linarith
    have hc_lt : c < ramseyMultiplicityLimit s t := by dsimp [c]; linarith
    have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop r :=
      Filter.isCoboundedUnder_ge_of_eventually_le atTop
        (Filter.Eventually.of_forall fun n ↦ (sInf_ramseyOrderSet_mem_Icc s t n).2)
    have hnot_ev : ¬ (∀ᶠ n in atTop, c ≤ r n) :=
      fun hev ↦ (Filter.le_liminf_of_le hcobdd hev).not_gt hc_gt
    have hfreq : ∃ᶠ n in atTop, r n < c := by
      rw [Filter.not_eventually] at hnot_ev
      exact hnot_ev.mono fun _ hn ↦ not_le.mp hn
    obtain ⟨σ, hσ_mono, hσ⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hmem : ∀ k : ℕ, r (σ k) ∈ ramseyOrderSet s t (σ k) := fun k ↦
      Set.Nonempty.csInf_mem (ramseyOrderSet_nonempty s t (σ k))
        (ramseyOrderSet_finite s t (σ k))
    choose G hGord hGval using fun k ↦ mem_ramseyOrderSet.mp (hmem k)
    have hGinc : IsIncreasingGraphSeq G := isIncreasingGraphSeq_def _ |>.mpr fun k ↦ by
      rw [hGord k, hGord (k + 1)]; exact hσ_mono (Nat.lt_succ_self k)
    obtain ⟨τ, -, hconv⟩ := exists_convergent_subseq_of_increasing hGinc
    obtain ⟨φ, hφ_lim, -⟩ := existsUnique_limitingGraph_of_convergent hconv
    have htend := (hφ_lim (completeNatGraph s)).add (hφ_lim (edgelessNatGraph t))
    have hφ_le_c : φ (completeNatGraph s) + φ (edgelessNatGraph t) ≤ c :=
      le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ by
        change inducedDensity (completeNatGraph s) (G (τ k)) +
          inducedDensity (edgelessNatGraph t) (G (τ k)) ≤ c
        rw [← inducedDensity_complete_compl t (G (τ k)), ← hGval (τ k)]
        exact (hσ (τ k)).le)
    linarith [ramseyMultiplicityLimit_le s t φ]

end Papers.arxiv_2601_12741

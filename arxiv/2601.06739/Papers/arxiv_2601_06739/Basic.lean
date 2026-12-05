module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Munoz George, Humberto
   Muñoz-George, Kevin Muñoz George, "Probabilities of random monomial ideals associated to
   large graphs", arXiv:2601.06739v1, https://arxiv.org/abs/2601.06739v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import PaperLib.RingTheory.GradedResolution.VNumber
public import PaperLib.RingTheory.StanleyReisner.EdgeIdealNormality
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Random Monomial Ideals Associated to Large Graphs: Model and Structural Bridges

This module establishes the foundational definitions, finite-volume probability formulas, concrete
examples, and deterministic structural bridges for Erdős–Rényi random edge ideals $I(\mathcal{G})$
and vertex-cover ideals $I_c(\mathcal{G})$:

1. **Model graphs $T$ and $E_t$**:
   `graphT` (the disjoint union $K_3 \sqcup K_3$ on `Fin 6`, which admits a Hochster
   configuration) and `graphEt t` (the edgeless graph on `Fin t`).
2. **Erdős–Rényi edge-ideal distribution**:
   `pairMonomial`, `graphOfPairs`, `edgeIdeal_graphOfPairs`,
   `erdosRenyiMeasure_real_edgeIdeal_eq_of_pairs`, and `erdosRenyiMeasure_real_edgeIdeal_eq`,
   giving $\mathbb{P}(I(\mathcal{G}) = I(G_0)) = p^{|E(G_0)|} (1 - p)^{\binom{n}{2} - |E(G_0)|}$.
3. **Explicit five-vertex example**:
   `exampleFig6Graph` on `Fin 5` together with exact generator computations
   `exampleFig6Graph_edgeIdeal` and `exampleFig6Graph_coverIdeal`.
4. **Induced subgraph count random variables**:
   `inducedSubgraphCount H G` counting vertex subsets $S \subseteq \mathrm{Fin}\,n$ whose induced
   subgraph $G[S]$ is isomorphic to $H$, along with its indicator-sum decomposition, positivity
   characterization, measurability, and integrability under `erdosRenyiMeasure`.
5. **Structural bridges for normality, Krull dimension, regularity, and $v$-number**:
   deterministic links connecting `inducedSubgraphCount`, `HasHochsterConfig`, `IsAcyclic`,
   `IsNormalIdeal`, `ringKrullDim`, `TauCeti.polyReg`, and `Ideal.vNumber`.
6. **Source notation comparison (`paperGraphT`)**:
   verification that the literal edge list with edge `{2, 5}` (1-based `(6, 3)`) defines a
   connected graph `paperGraphT` admitting no Hochster configuration, in contrast to the
   disconnected two-triangle graph `graphT`.

## Main declarations

- `Papers.arxiv_2601_06739.graphT`, `Papers.arxiv_2601_06739.hasHochsterConfig_graphT`,
  `Papers.arxiv_2601_06739.graphEt`: model graphs $K_3 \sqcup K_3$ and $E_t$.
- `Papers.arxiv_2601_06739.pairMonomial`, `Papers.arxiv_2601_06739.graphOfPairs`,
  `Papers.arxiv_2601_06739.edgeIdeal_graphOfPairs`,
  `Papers.arxiv_2601_06739.erdosRenyiMeasure_real_edgeIdeal_eq_of_pairs`,
  `Papers.arxiv_2601_06739.erdosRenyiMeasure_real_edgeIdeal_eq`: finite-volume Erdős–Rényi
  edge-ideal probabilities.
- `Papers.arxiv_2601_06739.exampleFig6Graph`,
  `Papers.arxiv_2601_06739.exampleFig6Graph_edgeIdeal`,
  `Papers.arxiv_2601_06739.exampleFig6Graph_coverIdeal`: five-vertex edge and cover ideal
  example.
- `Papers.arxiv_2601_06739.inducedSubgraphCount`,
  `Papers.arxiv_2601_06739.inducedSubgraphCount_eq_sum`,
  `Papers.arxiv_2601_06739.zero_lt_inducedSubgraphCount_iff`,
  `Papers.arxiv_2601_06739.measurable_inducedSubgraphCount`,
  `Papers.arxiv_2601_06739.integrable_inducedSubgraphCount`: induced subgraph count $Y_H(n, p)$.
- `Papers.arxiv_2601_06739.not_isNormalIdeal_edgeIdeal_of_zero_lt_inducedSubgraphCount_graphT`,
  `Papers.arxiv_2601_06739.not_isAcyclic_of_not_isNormalIdeal_edgeIdeal`,
  `Papers.arxiv_2601_06739.isNormalIdeal_coverIdeal_of_isAcyclic`,
  `Papers.arxiv_2601_06739.not_isAcyclic_compl_of_not_isNormalIdeal_coverIdeal_and_indepNum_le_two`,
  `Papers.arxiv_2601_06739.le_ringKrullDim_quotient_edgeIdeal_iff`,
  `Papers.arxiv_2601_06739.ringKrullDim_quotient_edgeIdeal_eq_iff`,
  `Papers.arxiv_2601_06739.polyReg_edgeIdeal_le_sub_one_of_not_le_indepNum`,
  `Papers.arxiv_2601_06739.vNumber_edgeIdeal_le_sub_one_of_not_le_indepNum`: structural bridges.
- `Papers.arxiv_2601_06739.paperGraphT`, `Papers.arxiv_2601_06739.paperGraphT_connected`,
  `Papers.arxiv_2601_06739.not_connected_graphT`,
  `Papers.arxiv_2601_06739.not_hasHochsterConfig_paperGraphT`: literal notation witness.

## Source correspondence

- Section 2: Erdős–Rényi edge-ideal distribution
  (`erdosRenyiMeasure_real_edgeIdeal_eq_of_pairs`, `erdosRenyiMeasure_real_edgeIdeal_eq`).
- Section 3 and Example 3.2 (Figure 6): five-vertex edge and cover ideal example
  (`exampleFig6Graph`, `exampleFig6Graph_edgeIdeal`, `exampleFig6Graph_coverIdeal`).
- Section 4 and Notation 4.1 (Figure 4): `graphT`, `graphEt`, `inducedSubgraphCount`, and
  `paperGraphT`.
- Section 5: deterministic event inclusions and algebraic bridges.
-/

@[expose] public section

open MeasureTheory PaperLib ProbabilityTheory SimpleGraph unitInterval

namespace Papers.arxiv_2601_06739

/-! ### 1. Model Graphs `T` and `E_t` -/

section ModelGraphs

/-- Disjoint union $K_3 \sqcup K_3$ of two triangles on `Fin 6` (`{0, 1, 2}` and `{3, 4, 5}`). -/
def graphT : SimpleGraph (Fin 6) := SimpleGraph.k3DisjUnion

/-- Definitional formula for `graphT`. -/
theorem graphT_def : graphT = SimpleGraph.k3DisjUnion := rfl

instance decidableRelGraphTAdj : DecidableRel graphT.Adj :=
  fun u v ↦ decidable_of_iff' _ (SimpleGraph.k3DisjUnion_adj u v)

/-- Adjacency characterization for `graphT`. -/
@[simp, grind =]
theorem graphT_adj (u v : Fin 6) :
    graphT.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) := by
  rw [graphT_def, SimpleGraph.k3DisjUnion_adj]

/-- The two-triangle graph `graphT` admits a Hochster configuration. -/
theorem hasHochsterConfig_graphT : graphT.HasHochsterConfig := by
  rw [graphT_def]
  exact SimpleGraph.hasHochsterConfig_k3DisjUnion

/-- The edgeless graph $E_t$ on `Fin t` with `t` isolated vertices. -/
def graphEt (t : ℕ) : SimpleGraph (Fin t) := ⊥

/-- Definitional formula for `graphEt`. -/
theorem graphEt_def (t : ℕ) : graphEt t = ⊥ := rfl

/-- Adjacency characterization for `graphEt t`. -/
@[simp, grind =]
theorem graphEt_adj (t : ℕ) (u v : Fin t) : (graphEt t).Adj u v ↔ False := by
  rw [graphEt_def]
  simp

instance decidableRelGraphEtAdj (t : ℕ) : DecidableRel (graphEt t).Adj :=
  fun u v ↦ decidable_of_iff' False (graphEt_adj t u v)

end ModelGraphs

/-! ### 2. Erdős–Rényi Edge-Ideal Distribution -/

section EdgeIdealDistribution

/-- Quadratic squarefree monomial $X_u X_v$ attached to an off-diagonal unordered pair `s(u, v)`.
-/
noncomputable def pairMonomial {V : Type*} (R : Type*) [CommSemiring R]
    (e : {x : Sym2 V // ¬ x.IsDiag}) : MvPolynomial V R :=
  Sym2.lift ⟨fun u v ↦ MvPolynomial.X u * MvPolynomial.X v, fun _ _ ↦ mul_comm _ _⟩ e.1

/-- Definitional formula for `pairMonomial`. -/
theorem pairMonomial_def {V : Type*} (R : Type*) [CommSemiring R]
    (e : {x : Sym2 V // ¬ x.IsDiag}) :
    pairMonomial R e =
      Sym2.lift ⟨fun u v ↦ MvPolynomial.X u * MvPolynomial.X v, fun _ _ ↦ mul_comm _ _⟩ e.1 :=
  rfl

/-- Evaluating `pairMonomial R` on an off-diagonal pair `⟨s(u, v), h⟩` gives `X u * X v`. -/
@[simp]
theorem pairMonomial_mk {V : Type*} (R : Type*) [CommSemiring R]
    (u v : V) (h : ¬ (s(u, v)).IsDiag) :
    pairMonomial R ⟨s(u, v), h⟩ = MvPolynomial.X u * MvPolynomial.X v :=
  rfl

/-- Simple graph on `V` whose edges are the off-diagonal pairs in `B`. -/
def graphOfPairs {V : Type*} (B : Finset {x : Sym2 V // ¬ x.IsDiag}) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ B
  symm := ⟨fun _ _ ⟨h, hmem⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hmem⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional formula for `graphOfPairs`. -/
theorem graphOfPairs_def {V : Type*} (B : Finset {x : Sym2 V // ¬ x.IsDiag}) :
    graphOfPairs B =
      { Adj := fun u v ↦ ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ B
        symm := ⟨fun _ _ ⟨h, hmem⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hmem⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ } :=
  rfl

/-- Adjacency characterization for `graphOfPairs B`. -/
@[simp]
theorem graphOfPairs_adj {V : Type*} (B : Finset {x : Sym2 V // ¬ x.IsDiag}) (u v : V) :
    (graphOfPairs B).Adj u v ↔
      ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ B :=
  Iff.rfl

/-- The edge ideal of `graphOfPairs B` is generated by `{pairMonomial R e | e ∈ B}`. -/
theorem edgeIdeal_graphOfPairs {V : Type*} (R : Type*) [CommSemiring R]
    (B : Finset {x : Sym2 V // ¬ x.IsDiag}) :
    (graphOfPairs B).edgeIdeal R =
      Ideal.span ((pairMonomial R) '' (B : Set {x : Sym2 V // ¬ x.IsDiag})) := by
  rw [SimpleGraph.edgeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, graphOfPairs_adj, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨u, v, ⟨huv, hmem⟩, rfl⟩
    exact ⟨⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩, hmem, pairMonomial_mk R u v _⟩
  · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
    induction x using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hx
      exact ⟨u, v, ⟨huv, hmem⟩, (pairMonomial_mk R u v hx).symm⟩

private lemma card_edgeFinset_graphOfPairs {V : Type*}
    (B : Finset {x : Sym2 V // ¬ x.IsDiag}) [Fintype (graphOfPairs B).edgeSet] :
    (graphOfPairs B).edgeFinset.card = B.card := by
  refine Finset.card_bij (t := B)
    (fun (e : Sym2 V) (he : e ∈ (graphOfPairs B).edgeFinset) ↦
      (⟨e, (graphOfPairs B).not_isDiag_of_mem_edgeFinset he⟩ : {x : Sym2 V // ¬ x.IsDiag}))
    (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun (b : {x : Sym2 V // ¬ x.IsDiag}) hxB ↦ ?_)
  · induction e using Sym2.ind with
    | _ u v =>
      have hadj : (graphOfPairs B).Adj u v := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      obtain ⟨_, hmem⟩ := (graphOfPairs_adj B u v).mp hadj
      exact hmem
  · obtain ⟨x, hx⟩ := b
    induction x using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hx
      have hadj : (graphOfPairs B).Adj u v := (graphOfPairs_adj B u v).mpr ⟨huv, hxB⟩
      have hmem : s(u, v) ∈ (graphOfPairs B).edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((graphOfPairs B).mem_edgeSet.mpr hadj)
      exact ⟨s(u, v), hmem, rfl⟩

/-- Exact Erdős–Rényi probability that the random edge ideal `G.edgeIdeal K` equals `G₀.edgeIdeal K`
over a field `K`. -/
theorem erdosRenyiMeasure_real_edgeIdeal_eq (n : ℕ) (p : unitInterval) (K : Type*) [Field K]
    (G₀ : SimpleGraph (Fin n)) [Fintype G₀.edgeSet] :
    (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | G.edgeIdeal K = G₀.edgeIdeal K} =
      (p : ℝ) ^ G₀.edgeFinset.card * (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeFinset.card) := by
  classical
  let ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  have hset_eq : {G : SimpleGraph (Fin n) | G.edgeIdeal K = G₀.edgeIdeal K} =
      ({G₀} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact SimpleGraph.edgeIdeal_inj K
  let ω₀ : ι → Bool := (SimpleGraph.edgeBoolEquiv (Fin n)).symm G₀
  have hpre_eq : (SimpleGraph.edgeBoolEquiv (Fin n)) ⁻¹' ({G₀} : Set (SimpleGraph (Fin n))) =
      (({ω₀} : Finset (ι → Bool)) : Set (ι → Bool)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_singleton, ω₀]
    exact (Equiv.eq_symm_apply (SimpleGraph.edgeBoolEquiv (Fin n))).symm
  have hω₀_iff : ∀ e : ι, ω₀ e = true ↔ e.1 ∈ G₀.edgeFinset := fun e ↦ by
    have h1 := SimpleGraph.edgeBoolEquiv_mem_edgeSet (Fin n) ω₀ e
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm.trans SimpleGraph.mem_edgeFinset.symm
  have hcard_true : (∑ e : ι, (ω₀ e).toNat) = G₀.edgeFinset.card := by
    have hite : (∑ e : ι, (ω₀ e).toNat) =
        (Finset.univ.filter fun e : ι ↦ ω₀ e = true).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      cases ω₀ e <;> rfl
    rw [hite]
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
    · exact (hω₀_iff e).mp (Finset.mem_filter.mp he).2
    · have hx_not_diag : ¬ x.IsDiag := G₀.not_isDiag_of_mem_edgeFinset hx
      exact ⟨⟨x, hx_not_diag⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hω₀_iff ⟨x, hx_not_diag⟩).mpr hx⟩, rfl⟩
  have hcard_ι : Fintype.card ι = n.choose 2 := by
    simpa [ι] using (Sym2.card_subtype_not_diag (α := Fin n))
  have hcard_false : (∑ e : ι, (1 - (ω₀ e).toNat)) = n.choose 2 - G₀.edgeFinset.card := by
    have hsum_add : (∑ e : ι, (ω₀ e).toNat) + (∑ e : ι, (1 - (ω₀ e).toNat)) = n.choose 2 := by
      rw [← Finset.sum_add_distrib]
      have h1 : (∑ e : ι, ((ω₀ e).toNat + (1 - (ω₀ e).toNat))) = ∑ _ : ι, 1 :=
        Finset.sum_congr rfl fun e _ ↦ by cases ω₀ e <;> decide
      rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard_ι]
    omega
  rw [hset_eq, ProbabilityTheory.erdosRenyiMeasure_real_apply, hpre_eq,
    ProbabilityTheory.bernoulliHomMeasure_def,
    ProbabilityTheory.bernoulliProdMeasure_real_apply_finset, Finset.sum_singleton,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    hcard_true, hcard_false]

/-- Exact Erdős–Rényi probability that the random edge ideal `G.edgeIdeal K` equals the ideal
generated by the off-diagonal pair monomials in `B`. -/
theorem erdosRenyiMeasure_real_edgeIdeal_eq_of_pairs (n : ℕ) (p : unitInterval) (K : Type*)
    [Field K] (B : Finset {x : Sym2 (Fin n) // ¬ x.IsDiag}) :
    (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        G.edgeIdeal K =
          Ideal.span ((pairMonomial K) '' (B : Set {x : Sym2 (Fin n) // ¬ x.IsDiag}))} =
      (p : ℝ) ^ B.card * (1 - (p : ℝ)) ^ (n.choose 2 - B.card) := by
  classical
  rw [← edgeIdeal_graphOfPairs K B, erdosRenyiMeasure_real_edgeIdeal_eq n p K (graphOfPairs B),
    card_edgeFinset_graphOfPairs B]

end EdgeIdealDistribution

/-! ### 3. Example of Edge Ideal and Cover Ideal on Five Vertices -/

section FiveVertexExample

/-- Five-vertex graph with edges `{0,1}, {1,2}, {2,3}, {3,4}, {4,0}, {1,4}, {2,4}` on `Fin 5`. -/
def exampleFig6Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(1, 4), s(2, 4)} :
      Finset (Sym2 (Fin 5)))
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Definitional formula for `exampleFig6Graph`. -/
theorem exampleFig6Graph_def :
    exampleFig6Graph =
      { Adj := fun u v ↦
          s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(1, 4), s(2, 4)} :
            Finset (Sym2 (Fin 5)))
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun u h ↦ by revert u h; decide⟩ } :=
  rfl

instance decidableRelExampleFig6GraphAdj : DecidableRel exampleFig6Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(1, 4), s(2, 4)} :
      Finset (Sym2 (Fin 5)))))

/-- Adjacency characterization for `exampleFig6Graph`. -/
@[simp]
theorem exampleFig6Graph_adj (u v : Fin 5) :
    exampleFig6Graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(1, 4), s(2, 4)} :
        Finset (Sym2 (Fin 5))) :=
  Iff.rfl

private lemma adj_exampleFig6Graph_cases {u v : Fin 5} (h : exampleFig6Graph.Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := by
  revert u v h
  decide

/-- Explicit generators of the edge ideal of `exampleFig6Graph`. -/
theorem exampleFig6Graph_edgeIdeal (K : Type*) [CommSemiring K] :
    exampleFig6Graph.edgeIdeal K =
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 * MvPolynomial.X 2,
        MvPolynomial.X 2 * MvPolynomial.X 3, MvPolynomial.X 3 * MvPolynomial.X 4,
        MvPolynomial.X 4 * MvPolynomial.X 0, MvPolynomial.X 1 * MvPolynomial.X 4,
        MvPolynomial.X 2 * MvPolynomial.X 4} := by
  rw [SimpleGraph.edgeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    rcases adj_exampleFig6Graph_cases hadj with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mul_comm]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
    · exact ⟨2, 3, by decide, rfl⟩
    · exact ⟨3, 4, by decide, rfl⟩
    · exact ⟨4, 0, by decide, rfl⟩
    · exact ⟨1, 4, by decide, rfl⟩
    · exact ⟨2, 4, by decide, rfl⟩

private def fig6IsVCBool (f : Fin 5 → Bool) : Bool :=
  decide (∀ u v : Fin 5, exampleFig6Graph.Adj u v → f u = true ∨ f v = true)

private def fig6IsMinVCBool (f : Fin 5 → Bool) : Bool :=
  fig6IsVCBool f &&
    decide (∀ g : Fin 5 → Bool, (∀ i : Fin 5, g i = true → f i = true) →
      fig6IsVCBool g = true → ∀ i : Fin 5, f i = true → g i = true)

private lemma fig6IsMinVCBool_eq_true_iff (C : Finset (Fin 5)) :
    fig6IsMinVCBool (fun i ↦ decide (i ∈ C)) = true ↔
      exampleFig6Graph.IsMinimalVertexCover (C : Set (Fin 5)) := by
  simp only [fig6IsMinVCBool, fig6IsVCBool, SimpleGraph.IsVertexCover,
    SimpleGraph.isMinimalVertexCover_iff, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ ↦
    ⟨fun hmin ⦃D⦄ hD hDC i hiC ↦ ?_, fun hmin g hgsub hgVC i hiC ↦ ?_⟩
  · classical
    exact decide_eq_true_iff.mp (hmin (fun j ↦ decide (j ∈ D))
      (fun j hj ↦ Finset.mem_coe.mp (hDC (decide_eq_true_iff.mp hj)))
      (fun u v hadj ↦ (hD hadj).imp decide_eq_true decide_eq_true) i hiC)
  · exact hmin (D := {j | g j = true}) (fun u v hadj ↦ hgVC u v hadj)
      (fun j hj ↦ hgsub j hj) hiC

private lemma fig6IsMinVCBool_cases :
    ∀ f : Fin 5 → Bool, fig6IsMinVCBool f = true ↔
      (f = fun i ↦ decide (i ∈ ({0, 1, 2, 3} : Finset (Fin 5)))) ∨
      (f = fun i ↦ decide (i ∈ ({0, 2, 4} : Finset (Fin 5)))) ∨
      (f = fun i ↦ decide (i ∈ ({1, 2, 4} : Finset (Fin 5)))) ∨
      (f = fun i ↦ decide (i ∈ ({1, 3, 4} : Finset (Fin 5)))) := by
  decide

private lemma isMinimalVertexCover_exampleFig6Graph_iff (C : Finset (Fin 5)) :
    exampleFig6Graph.IsMinimalVertexCover (C : Set (Fin 5)) ↔
      C = {0, 1, 2, 3} ∨ C = {0, 2, 4} ∨ C = {1, 2, 4} ∨ C = {1, 3, 4} := by
  rw [← fig6IsMinVCBool_eq_true_iff C, fig6IsMinVCBool_cases]
  have hinj : ∀ A B : Finset (Fin 5),
      ((fun i : Fin 5 ↦ decide (i ∈ A)) = fun i : Fin 5 ↦ decide (i ∈ B)) ↔ A = B :=
    fun A B ↦ ⟨fun h ↦ Finset.ext fun i ↦ by simpa using congrFun h i, fun h ↦ h ▸ rfl⟩
  rw [hinj, hinj, hinj, hinj]

/-- Explicit generators of the vertex-cover ideal of `exampleFig6Graph`. -/
theorem exampleFig6Graph_coverIdeal (K : Type*) [Field K] :
    exampleFig6Graph.coverIdeal K =
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3,
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4,
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4,
        MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4} := by
  rw [exampleFig6Graph.coverIdeal_eq_span_isMinimalVertexCover K]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, isMinimalVertexCover_exampleFig6Graph_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hm0 : MvPolynomial.squarefreeMonomial K ({0, 1, 2, 3} : Finset (Fin 5)) =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
    rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    ring
  have hm1 : MvPolynomial.squarefreeMonomial K ({0, 2, 4} : Finset (Fin 5)) =
      MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 := by
    rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    ring
  have hm2 : MvPolynomial.squarefreeMonomial K ({1, 2, 4} : Finset (Fin 5)) =
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 := by
    rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    ring
  have hm3 : MvPolynomial.squarefreeMonomial K ({1, 3, 4} : Finset (Fin 5)) =
      MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 := by
    rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    ring
  constructor
  · rintro ⟨C, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl hm0
    · exact Or.inr (Or.inl hm1)
    · exact Or.inr (Or.inr (Or.inl hm2))
    · exact Or.inr (Or.inr (Or.inr hm3))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨{0, 1, 2, 3}, Or.inl rfl, hm0⟩
    · exact ⟨{0, 2, 4}, Or.inr (Or.inl rfl), hm1⟩
    · exact ⟨{1, 2, 4}, Or.inr (Or.inr (Or.inl rfl)), hm2⟩
    · exact ⟨{1, 3, 4}, Or.inr (Or.inr (Or.inr rfl)), hm3⟩

end FiveVertexExample

/-! ### 4. Induced Subgraph Count `Y_H(n, p)` -/

section InducedSubgraphCount

/-- Number of vertex subsets $S \subseteq \mathrm{Fin}\,n$ whose induced subgraph $G[S]$ is
isomorphic to $H$. -/
noncomputable def inducedSubgraphCount {W : Type*} (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {S : Finset (Fin n) // Nonempty (G.induce (S : Set (Fin n)) ≃g H)}

/-- Definitional formula for `inducedSubgraphCount`. -/
theorem inducedSubgraphCount_def {W : Type*} (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    inducedSubgraphCount H G =
      Nat.card {S : Finset (Fin n) // Nonempty (G.induce (S : Set (Fin n)) ≃g H)} :=
  rfl

/-- Indicator-sum expansion of `inducedSubgraphCount H G` over all vertex subsets
$S \subseteq \mathrm{Fin}\,n$. -/
theorem inducedSubgraphCount_eq_sum {W : Type*} (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    inducedSubgraphCount H G =
      ∑ S : Finset (Fin n),
        ({G' : SimpleGraph (Fin n) | Nonempty (G'.induce (S : Set (Fin n)) ≃g H)} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℕ) G := by
  classical
  rw [inducedSubgraphCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : Nonempty (G.induce (S : Set (Fin n)) ≃g H) <;> simp [hS]

/-- Real-valued indicator-sum expansion of `inducedSubgraphCount H G`. -/
theorem coe_inducedSubgraphCount_eq_sum {W : Type*} (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    (inducedSubgraphCount H G : ℝ) =
      ∑ S : Finset (Fin n),
        ({G' : SimpleGraph (Fin n) | Nonempty (G'.induce (S : Set (Fin n)) ≃g H)} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
  classical
  rw [inducedSubgraphCount_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : Nonempty (G.induce (S : Set (Fin n)) ≃g H) <;> simp [hS]

/-- `0 < inducedSubgraphCount H G` if and only if $G$ contains an induced subgraph isomorphic
to $H$. -/
theorem zero_lt_inducedSubgraphCount_iff {W : Type*} (H : SimpleGraph W) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    0 < inducedSubgraphCount H G ↔
      ∃ S : Finset (Fin n), Nonempty (G.induce (S : Set (Fin n)) ≃g H) := by
  rw [inducedSubgraphCount_def, Nat.card_pos_iff, and_iff_left Subtype.finite, nonempty_subtype]

/-- For every pattern graph $H$ and vertex count $n$, `inducedSubgraphCount H` is measurable on
`SimpleGraph (Fin n)`. -/
theorem measurable_inducedSubgraphCount {W : Type*} (H : SimpleGraph W) (n : ℕ) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ inducedSubgraphCount H G) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

/-- For every pattern graph $H$, vertex count $n$, and edge probability $p \in [0, 1]$, the
real-valued induced subgraph count `(inducedSubgraphCount H · : SimpleGraph (Fin n) → ℝ)` is
integrable with respect to `erdosRenyiMeasure (Fin n) p`. -/
theorem integrable_inducedSubgraphCount {W : Type*} (H : SimpleGraph W) (n : ℕ)
    (p : unitInterval) :
    MeasureTheory.Integrable
      (fun G : SimpleGraph (Fin n) ↦ (inducedSubgraphCount H G : ℝ))
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) p) :=
  MeasureTheory.Integrable.of_finite

end InducedSubgraphCount

/-! ### 5. Structural Bridges for Normality, Krull Dimension, Regularity, and `v`-Number -/

section StructuralBridges

/-- If $G$ contains an induced copy of `graphT` ($K_3 \sqcup K_3$), then $G$ admits a Hochster
configuration. -/
theorem hasHochsterConfig_of_zero_lt_inducedSubgraphCount_graphT {n : ℕ}
    {G : SimpleGraph (Fin n)} (h : 0 < inducedSubgraphCount graphT G) :
    G.HasHochsterConfig := by
  obtain ⟨S, ⟨e⟩⟩ := (zero_lt_inducedSubgraphCount_iff graphT G).mp h
  exact hasHochsterConfig_graphT.of_embedding
    ((SimpleGraph.Embedding.induce (S : Set (Fin n))).comp e.symm.toEmbedding)

/-- If $G$ contains an induced copy of `graphT`, then the edge ideal `G.edgeIdeal K` is not
normal. -/
theorem not_isNormalIdeal_edgeIdeal_of_zero_lt_inducedSubgraphCount_graphT {n : ℕ}
    (K : Type*) [Field K] {G : SimpleGraph (Fin n)} (h : 0 < inducedSubgraphCount graphT G) :
    ¬ (G.edgeIdeal K).IsNormalIdeal :=
  (SimpleGraph.not_isNormalIdeal_edgeIdeal_iff G).mpr
    (hasHochsterConfig_of_zero_lt_inducedSubgraphCount_graphT h)

/-- If the edge ideal `G.edgeIdeal K` is not normal, then $G$ contains a cycle (`¬ G.IsAcyclic`).
-/
theorem not_isAcyclic_of_not_isNormalIdeal_edgeIdeal {n : ℕ} (K : Type*) [Field K]
    {G : SimpleGraph (Fin n)} (h : ¬ (G.edgeIdeal K).IsNormalIdeal) :
    ¬ G.IsAcyclic :=
  ((SimpleGraph.not_isNormalIdeal_edgeIdeal_iff G).mp h).not_isAcyclic

/-- If $G$ is acyclic, then its vertex-cover ideal `G.coverIdeal K` is normal. -/
theorem isNormalIdeal_coverIdeal_of_isAcyclic {n : ℕ} (K : Type*) [Field K]
    {G : SimpleGraph (Fin n)} (h : G.IsAcyclic) :
    (G.coverIdeal K).IsNormalIdeal :=
  PaperLib.SimpleGraph.IsBipartite.isNormalIdeal_coverIdeal h.isBipartite

/-- If `G.coverIdeal K` is not normal and `G.indepNum ≤ 2`, then the complement graph $G^c$ is
not acyclic. -/
theorem not_isAcyclic_compl_of_not_isNormalIdeal_coverIdeal_and_indepNum_le_two {n : ℕ}
    (K : Type*) [Field K] {G : SimpleGraph (Fin n)}
    (h : ¬ (G.coverIdeal K).IsNormalIdeal ∧ G.indepNum ≤ 2) :
    ¬ Gᶜ.IsAcyclic :=
  (SimpleGraph.not_isNormalIdeal_coverIdeal_and_indepNum_le_two_imp h).not_isAcyclic

/-- `t ≤ G.indepNum` if and only if $G$ contains an induced copy of the edgeless graph
`graphEt t`. -/
theorem le_indepNum_iff_zero_lt_inducedSubgraphCount_graphEt {n : ℕ} (t : ℕ)
    (G : SimpleGraph (Fin n)) :
    t ≤ G.indepNum ↔ 0 < inducedSubgraphCount (graphEt t) G := by
  classical
  rw [zero_lt_inducedSubgraphCount_iff]
  constructor
  · intro ht
    obtain ⟨S₀, hS₀⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨S, hSS₀, hScard⟩ := Finset.exists_subset_card_eq (ht.trans hS₀.card_eq.symm.le)
    have hS : G.IsIndepSet (S : Set (Fin n)) :=
      hS₀.isIndepSet.mono (Finset.coe_subset.mpr hSS₀)
    let e : S ≃ Fin t := Fintype.equivOfCardEq (by simp [hScard])
    refine ⟨S, ⟨⟨e, fun {u v} ↦ ?_⟩⟩⟩
    rw [graphEt_adj]
    exact ⟨False.elim, fun hadj ↦ hS u.2 v.2 (G.ne_of_adj hadj) hadj⟩
  · rintro ⟨S, ⟨e⟩⟩
    have hScard : S.card = t := by
      simpa using (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin t)
    have hS : G.IsIndepSet (S : Set (Fin n)) := by
      intro u hu v hv _ hadj
      have hadj' : (graphEt t).Adj (e ⟨u, hu⟩) (e ⟨v, hv⟩) := e.map_adj_iff.mpr hadj
      exact (graphEt_adj t _ _).mp hadj'
    simpa [hScard] using hS.card_le_indepNum

/-- `(t : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ G.edgeIdeal K)` if and only if
`0 < inducedSubgraphCount (graphEt t) G`. -/
theorem le_ringKrullDim_quotient_edgeIdeal_iff {n : ℕ} (K : Type*) [Field K] (t : ℕ)
    (G : SimpleGraph (Fin n)) :
    (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K) ↔
      0 < inducedSubgraphCount (graphEt t) G := by
  have hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K) =
      (G.indepNum : WithBot ℕ∞) := SimpleGraph.ringKrullDim_edgeRing K G
  rw [hdim, Nat.cast_le, le_indepNum_iff_zero_lt_inducedSubgraphCount_graphEt]

/-- `ringKrullDim (S ⧸ G.edgeIdeal K) = t` if and only if $G$ contains an induced copy of
`graphEt t` and no induced copy of `graphEt (t + 1)`. -/
theorem ringKrullDim_quotient_edgeIdeal_eq_iff {n : ℕ} (K : Type*) [Field K] (t : ℕ)
    (G : SimpleGraph (Fin n)) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K) = (t : WithBot ℕ∞) ↔
      0 < inducedSubgraphCount (graphEt t) G ∧ ¬ 0 < inducedSubgraphCount (graphEt (t + 1)) G := by
  have hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ G.edgeIdeal K) =
      (G.indepNum : WithBot ℕ∞) := SimpleGraph.ringKrullDim_edgeRing K G
  rw [hdim, ← le_indepNum_iff_zero_lt_inducedSubgraphCount_graphEt,
    ← le_indepNum_iff_zero_lt_inducedSubgraphCount_graphEt, Nat.cast_inj]
  omega

/-- Jaramillo–Villarreal regularity upper bound on `Fin n`: if `G.indepNum ≤ t`, then
`polyReg (S / I(G)) ≤ t`. -/
theorem polyReg_edgeIdeal_le_of_le_indepNum {n : ℕ} (K : Type) [Field K] (t : ℕ)
    {G : SimpleGraph (Fin n)} (hG : G.indepNum ≤ t) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K (G.edgeIdeal K)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K
        ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet K).symm ▸
          MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal K
            G.indepLowerSet).isMonomialIdeal)) ≤ (t : WithBot ℤ) :=
  SimpleGraph.polyReg_quotientIdealObj_edgeIdeal_le_of_indepNum_le G hG

/-- If `1 ≤ t` and `¬ t ≤ G.indepNum`, then `polyReg (S / I(G)) ≤ t - 1`. -/
theorem polyReg_edgeIdeal_le_sub_one_of_not_le_indepNum {n : ℕ} (K : Type) [Field K] {t : ℕ}
    (ht : 1 ≤ t) {G : SimpleGraph (Fin n)} (hG : ¬ t ≤ G.indepNum) :
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K (G.edgeIdeal K)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K
        ((G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet K).symm ▸
          MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal K
            G.indepLowerSet).isMonomialIdeal)) ≤
      (((t - 1 : ℕ) : ℤ) : WithBot ℤ) :=
  polyReg_edgeIdeal_le_of_le_indepNum K (t - 1) (G := G) (by omega)

/-- If `1 ≤ t` and `¬ t ≤ G.indepNum`, then `(G.edgeIdeal K).vNumber ≤ t - 1`. -/
theorem vNumber_edgeIdeal_le_sub_one_of_not_le_indepNum {n : ℕ} (K : Type*) [Field K] {t : ℕ}
    (ht : 1 ≤ t) {G : SimpleGraph (Fin n)} (hG : ¬ t ≤ G.indepNum) :
    (G.edgeIdeal K).vNumber ≤ ((t - 1 : ℕ) : ℕ∞) :=
  (G.vNumber_edgeIdeal_le_indepNum (K := K)).trans (Nat.cast_le.mpr (by omega))

/-- If `1 ≤ t` and `¬ t ≤ G.indepNum`, then `(G.edgeIdeal K).vNumberNat ≤ t - 1`. -/
theorem vNumberNat_edgeIdeal_le_sub_one_of_not_le_indepNum {n : ℕ} (K : Type*) [Field K] {t : ℕ}
    (ht : 1 ≤ t) {G : SimpleGraph (Fin n)} (hG : ¬ t ≤ G.indepNum) :
    (G.edgeIdeal K).vNumberNat ≤ t - 1 :=
  (G.vNumberNat_edgeIdeal_le_indepNum (K := K)).trans (by omega)

end StructuralBridges

/-! ### 6. Source Notation Witness (`paperGraphT`) -/

section SourceNotationWitness

/-- Six-vertex graph on `Fin 6` with literal edges `{0,1}, {1,2}, {2,0}, {3,4}, {4,5}, {5,2}`
(a triangle `{0, 1, 2}` with an attached path `2 - 5 - 4 - 3`). -/
def paperGraphT : SimpleGraph (Fin 6) where
  Adj u v :=
    s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 2)} : Finset (Sym2 (Fin 6)))
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Definitional formula for `paperGraphT`. -/
theorem paperGraphT_def :
    paperGraphT =
      { Adj := fun u v ↦
          s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 2)} :
            Finset (Sym2 (Fin 6)))
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
        loopless := ⟨fun u h ↦ by revert u h; decide⟩ } :=
  rfl

instance decidableRelPaperGraphTAdj : DecidableRel paperGraphT.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 2)} :
      Finset (Sym2 (Fin 6)))))

/-- Adjacency characterization for `paperGraphT`. -/
@[simp]
theorem paperGraphT_adj (u v : Fin 6) :
    paperGraphT.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 2)} :
        Finset (Sym2 (Fin 6))) :=
  Iff.rfl

private lemma paperGraphT_reachable_zero (v : Fin 6) : paperGraphT.Reachable 0 v := by
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact (by decide : paperGraphT.Adj 0 1).reachable
  · exact (by decide : paperGraphT.Adj 0 2).reachable
  · exact (((by decide : paperGraphT.Adj 0 2).reachable.trans
      (by decide : paperGraphT.Adj 2 5).reachable).trans
      (by decide : paperGraphT.Adj 5 4).reachable).trans
      (by decide : paperGraphT.Adj 4 3).reachable
  · exact ((by decide : paperGraphT.Adj 0 2).reachable.trans
      (by decide : paperGraphT.Adj 2 5).reachable).trans
      (by decide : paperGraphT.Adj 5 4).reachable
  · exact (by decide : paperGraphT.Adj 0 2).reachable.trans
      (by decide : paperGraphT.Adj 2 5).reachable

/-- `paperGraphT` is connected (a triangle `{0, 1, 2}` with path `2 - 5 - 4 - 3`). -/
theorem paperGraphT_connected : paperGraphT.Connected :=
  ⟨fun u v ↦ (paperGraphT_reachable_zero u).symm.trans (paperGraphT_reachable_zero v)⟩

private lemma graphT_walk_lt_three {u v : Fin 6} (w : graphT.Walk u v) (hu : u.val < 3) :
    v.val < 3 := by
  induction w with
  | nil => exact hu
  | @cons x y z hxy _ ih =>
    have hy : y.val < 3 := by
      rcases (graphT_adj x y).mp hxy with ⟨_, hy, _⟩ | ⟨hx, _, _⟩
      · exact hy
      · omega
    exact ih hy

/-- `graphT` ($K_3 \sqcup K_3$) is disconnected (`¬ graphT.Connected`). -/
theorem not_connected_graphT : ¬ graphT.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 0 3
  have h3 : (3 : Fin 6).val < 3 := graphT_walk_lt_three w (by decide)
  omega

private lemma paperGraphT_triangle_eq {a b c : Fin 6}
    (hab : paperGraphT.Adj a b) (hbc : paperGraphT.Adj b c) (hac : paperGraphT.Adj a c) :
    ({a, b, c} : Finset (Fin 6)) = {0, 1, 2} := by
  revert a b c hab hbc hac
  decide

private lemma image_cycleGraph_eq_of_eq_three {k : ℕ} (hk : k = 3)
    (f : cycleGraph k ↪g paperGraphT) :
    Finset.univ.image f = {0, 1, 2} := by
  subst hk
  have hadj01 : paperGraphT.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
  have hadj12 : paperGraphT.Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
  have hadj02 : paperGraphT.Adj (f 0) (f 2) := f.map_adj_iff.mpr (by decide)
  have himg : Finset.univ.image f = {f 0, f 1, f 2} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff,
      or_false, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [himg]
  exact paperGraphT_triangle_eq hadj01 hadj12 hadj02

/-- `paperGraphT` admits no Hochster configuration. -/
theorem not_hasHochsterConfig_paperGraphT : ¬ paperGraphT.HasHochsterConfig := by
  rintro ⟨c⟩
  have hdisj : Disjoint (Finset.univ.image c.cycle₁) (Finset.univ.image c.cycle₂) :=
    Finset.disjoint_coe.mp (by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact c.disjoint)
  have hcard1 : (Finset.univ.image c.cycle₁).card = c.k₁ := by
    rw [Finset.card_image_of_injective _ c.cycle₁.injective, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.image c.cycle₂).card = c.k₂ := by
    rw [Finset.card_image_of_injective _ c.cycle₂.injective, Finset.card_univ, Fintype.card_fin]
  have hle : (Finset.univ.image c.cycle₁ ∪ Finset.univ.image c.cycle₂).card ≤ 6 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 6)
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hle
  have hk1_3 : c.k₁ = 3 := by have := c.three_le_k₁; have := c.three_le_k₂; omega
  have hk2_3 : c.k₂ = 3 := by have := c.three_le_k₁; have := c.three_le_k₂; omega
  have h1 := image_cycleGraph_eq_of_eq_three hk1_3 c.cycle₁
  have h2 := image_cycleGraph_eq_of_eq_three hk2_3 c.cycle₂
  rw [h1, h2] at hdisj
  exact absurd hdisj (by decide)

end SourceNotationWitness

end Papers.arxiv_2601_06739

end

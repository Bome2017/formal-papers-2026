module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30347.ExactPersistenceIdentity
public import Papers.arxiv_2609_30347.WheelPercolation

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bernoulli Component Sums and Deterministic Graph Contraction / Wedge-Sum Bounds

Develops the finite Bernoulli measure bridge and deterministic connected-component bounds used to
relate expected percolation component counts on `TriangulatedDisk` and $\{3, q\}$ `hyperbolicDisk`
triangulations to interior-ring contractions, `wheelPercolationGraph`, and $q$-fold wedge-sum
sector blocks.

## Main declarations

* `edgeBernoulliProb`, `edgeSubgraph`, `fromIndexedEdges`, `integral_pi_Icc_decide`,
  `expected_bettiZero_eq_bernoulli_sum`.
* `card_connectedComponent_mono`, `card_connectedComponent_sdiff_finset_le`,
  `card_fromIndexedEdges_sdiff_le`.
* `toContracted`, `contractEdgeSubgraph`, `contractEdgeSubgraph_card_sub_one_le`,
  `card_sub_one_sub_contractEdgeSubgraph_le`, `contractEdgeSubgraph_fromIndexedEdges`.
* `fiberGraph`, `wedgeSum_card_connectedComponent_sub_one`, `bernoulli_sum_wedge_eq`,
  `bernoulli_sum_fromIndexedEdges_iso`.
* `hyperbolicDisk_contractInterior_bettiZero_bounds`,
  `hyperbolicDisk_contractInterior_occupiedSubgraph_iso`, `wheelEdgeEndpts`,
  `wheelPercolationGraph_eq_fromIndexedEdges`, `bernoulli_sum_wheelEdgeEndpts_eq`,
  `bernoulli_sum_qfold_sector_wedge`.

## Source correspondence

* `curvature-percolation-homology.tex`, Section 4.3.

## Formalization notes

None.
-/

open MeasureTheory Filter Topology

public section

namespace Papers.arxiv_2609_30347

/-- Local decidable adjacency instance extracted from a `TriangulatedDisk`. -/
local instance instDecidableRelDiskAdjComp {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) : DecidableRel D.G.Adj :=
  D.decRel

section BernoulliBridge

/-- Product Bernoulli probability of a configuration `b : E → Bool`. -/
@[expose]
def edgeBernoulliProb {E : Type*} [Fintype E] (p : ℝ) (b : E → Bool) : ℝ :=
  ∏ e : E, if b e then p else 1 - p

theorem edgeBernoulliProb_def {E : Type*} [Fintype E] (p : ℝ) (b : E → Bool) :
    edgeBernoulliProb p b = ∏ e : E, if b e then p else 1 - p := rfl

theorem edgeBernoulliProb_nonneg {E : Type*} [Fintype E] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (b : E → Bool) : 0 ≤ edgeBernoulliProb p b := by
  refine Finset.prod_nonneg fun e _ ↦ ?_
  cases b e <;> simp [hp.1, sub_nonneg.mpr hp.2]

theorem sum_edgeBernoulliProb {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) :
    ∑ b : E → Bool, edgeBernoulliProb p b = 1 := by
  have h := Fintype.prod_sum (fun (_ : E) (c : Bool) ↦ if c then p else 1 - p)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
    Finset.prod_const_one] at h
  exact h.symm

theorem edgeBernoulliProb_equiv {E E' : Type*} [Fintype E] [Fintype E'] (e : E ≃ E') (p : ℝ)
    (b : E' → Bool) :
    edgeBernoulliProb p (b ∘ e) = edgeBernoulliProb p b :=
  Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

/-- Simple graph on `V` formed by the edges of `S` where `b` is `true`. -/
@[expose]
def edgeSubgraph {V : Type*} (S : Finset (Sym2 V)) (b : ↥S → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ S, b ⟨e, he⟩ = true}

theorem edgeSubgraph_def {V : Type*} (S : Finset (Sym2 V)) (b : ↥S → Bool) :
    edgeSubgraph S b = SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ S, b ⟨e, he⟩ = true} := rfl

/-- Simple graph on `V` formed by an edge-indexed multigraph `endpts : E → Sym2 V` at occupation
configuration `b : E → Bool`. -/
@[expose]
def fromIndexedEdges {V E : Type*} (endpts : E → Sym2 V) (b : E → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ i : E, b i = true ∧ endpts i = e}

theorem fromIndexedEdges_def {V E : Type*} (endpts : E → Sym2 V) (b : E → Bool) :
    fromIndexedEdges endpts b =
      SimpleGraph.fromEdgeSet {e | ∃ i : E, b i = true ∧ endpts i = e} := rfl

@[simp]
theorem fromIndexedEdges_adj {V E : Type*} (endpts : E → Sym2 V) (b : E → Bool) (u v : V) :
    (fromIndexedEdges endpts b).Adj u v ↔
      (∃ i : E, b i = true ∧ endpts i = s(u, v)) ∧ u ≠ v := by
  simp [fromIndexedEdges, SimpleGraph.fromEdgeSet_adj]

theorem edgeSubgraph_eq_fromIndexedEdges {V : Type*} (S : Finset (Sym2 V)) (b : ↥S → Bool) :
    edgeSubgraph S b = fromIndexedEdges (fun e : ↥S ↦ e.1) b := by
  rw [edgeSubgraph_def, fromIndexedEdges_def]
  congr 1; ext e
  exact ⟨fun ⟨he, hb⟩ ↦ ⟨⟨e, he⟩, hb, rfl⟩, fun ⟨⟨_, he⟩, hb, heq⟩ ↦ ⟨heq ▸ he, heq ▸ hb⟩⟩

theorem fromIndexedEdges_mono_bool {V E : Type*} (endpts : E → Sym2 V) {b₁ b₂ : E → Bool}
    (hle : ∀ i, b₁ i = true → b₂ i = true) :
    fromIndexedEdges endpts b₁ ≤ fromIndexedEdges endpts b₂ :=
  SimpleGraph.fromEdgeSet_mono (fun _ ⟨i, hi, heq⟩ ↦ ⟨i, hle i hi, heq⟩)

private instance instSigmaFiniteUniformIcc :
    SigmaFinite (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  inferInstance

/-- Expectation of any Boolean edge observable under i.i.d. $\mathrm{Uniform}[0, 1]$ weights
equals its finite Bernoulli sum. -/
theorem integral_pi_Icc_decide {E : Type*} [Fintype E] [DecidableEq E]
    (μ : Measure (E → ℝ)) [IsFiniteMeasure μ]
    (hpi_eq : ∀ s : E → Set ℝ, (∀ e, MeasurableSet (s e)) →
      μ (Set.univ.pi s) = ∏ e : E, (volume.restrict (Set.Icc (0 : ℝ) 1)) (s e))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : (E → Bool) → ℝ) :
    ∫ ω : E → ℝ, f (fun e ↦ decide (ω e ≤ p)) ∂μ =
      ∑ b : E → Bool, edgeBernoulliProb p b * f b := by
  let A (b : E → Bool) : Set (E → ℝ) :=
    Set.univ.pi (fun e ↦ if b e then Set.Iic p else Set.Ioi p)
  have hA_meas : ∀ b : E → Bool, MeasurableSet (A b) := fun b ↦
    MeasurableSet.univ_pi fun e ↦ by cases b e <;> simp [measurableSet_Iic, measurableSet_Ioi]
  have hmem_iff : ∀ (b : E → Bool) (ω : E → ℝ),
      ω ∈ A b ↔ (fun e ↦ decide (ω e ≤ p)) = b := by
    intro b ω
    simp only [A, Set.mem_univ_pi, funext_iff]
    exact forall_congr' fun e ↦ by cases b e <;> simp
  have hdecomp : (fun ω : E → ℝ ↦ f (fun e ↦ decide (ω e ≤ p))) =
      fun ω ↦ ∑ b : E → Bool, (A b).indicator (fun _ ↦ f b) ω := by
    ext ω
    let b₀ : E → Bool := fun e ↦ decide (ω e ≤ p)
    symm
    rw [Finset.sum_eq_single b₀]
    · rw [Set.indicator_of_mem ((hmem_iff b₀ ω).mpr rfl)]
    · intro b _ hne
      rw [Set.indicator_of_notMem (fun hm ↦ hne ((hmem_iff b ω).mp hm).symm)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
  rw [hdecomp, integral_finsetSum _ fun b _ ↦ (integrable_const (f b)).indicator (hA_meas b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_indicator (hA_meas b), integral_const, smul_eq_mul]
  congr 1
  have hpi : μ (Set.univ.pi fun e ↦ if b e then Set.Iic p else Set.Ioi p) =
      ∏ e : E, (volume.restrict (Set.Icc (0 : ℝ) 1))
        (if b e then Set.Iic p else Set.Ioi p) :=
    hpi_eq _ (fun e ↦ by cases b e <;> simp [measurableSet_Iic, measurableSet_Ioi])
  have hcoord : ∀ e : E,
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (if b e then Set.Iic p else Set.Ioi p) =
        ENNReal.ofReal (if b e then p else 1 - p) := by
    intro e
    cases b e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Measure.restrict_apply measurableSet_Ioi]
      have hinter : Set.Ioi p ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc p 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hp.1.trans h1.le, h3⟩⟩
      rw [hinter, Real.volume_Ioc]
    · simp only [↓reduceIte]
      rw [Measure.restrict_apply measurableSet_Iic]
      have hinter : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) p := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp.2⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]
  have hprod : (μ (A b)).toReal = edgeBernoulliProb p b := by
    rw [show A b = Set.univ.pi _ from rfl, hpi,
      Finset.prod_congr rfl (fun e _ ↦ hcoord e), ← ENNReal.ofReal_prod_of_nonneg]
    · exact ENNReal.toReal_ofReal (edgeBernoulliProb_nonneg hp b)
    · intro e _; cases b e <;> simp [hp.1, sub_nonneg.mpr hp.2]
  rw [Measure.real, Measure.restrict_apply_univ, hprod]

/-- On any `TriangulatedDisk`, the occupied subgraph `occupiedSubgraph D (extendThreshold D ω) p`
coincides with `edgeSubgraph D.G.edgeFinset (fun e ↦ decide (ω e ≤ p))`. -/
theorem occupiedSubgraph_eq_edgeSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) (ω : ↥D.G.edgeFinset → ℝ) (p : ℝ) :
    occupiedSubgraph D (extendThreshold D ω) p =
      edgeSubgraph D.G.edgeFinset (fun e ↦ decide (ω e ≤ p)) := by
  rw [occupiedSubgraph_def, edgeSubgraph_def]
  congr 1; ext e
  simp only [Finset.mem_coe, occupiedEdgeFinset_def, Finset.mem_filter, Set.mem_ofPred_eq,
    decide_eq_true_eq]
  exact ⟨fun ⟨he, hle⟩ ↦ ⟨he, (extendThreshold_of_mem ω he) ▸ hle⟩,
    fun ⟨he, hle⟩ ↦ ⟨he, by rwa [extendThreshold_of_mem ω he]⟩⟩

/-- **Measure-to-Bernoulli finite-sum bridge**: for any $p \in [0, 1]$, the expected value of
$\beta_0(p)$ under `uniformEdgeMeasure D` equals the Bernoulli sum over edge configurations. -/
theorem expected_bettiZero_eq_bernoulli_sum {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (bettiZero D (extendThreshold D ω) p : ℝ) ∂(uniformEdgeMeasure D) =
      ∑ b : ↥D.G.edgeFinset → Bool,
        edgeBernoulliProb p b *
          (Nat.card (edgeSubgraph D.G.edgeFinset b).ConnectedComponent : ℝ) := by
  have hfun : (fun ω : ↥D.G.edgeFinset → ℝ ↦ (bettiZero D (extendThreshold D ω) p : ℝ)) =
      fun ω ↦ (Nat.card
        (edgeSubgraph D.G.edgeFinset (fun e ↦ decide (ω e ≤ p))).ConnectedComponent : ℝ) := by
    ext ω; rw [bettiZero_def, occupiedSubgraph_eq_edgeSubgraph]
  rw [hfun]
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hpi : ∀ s : ↥D.G.edgeFinset → Set ℝ, (∀ e, MeasurableSet (s e)) →
      uniformEdgeMeasure D (Set.univ.pi s) =
        ∏ e : ↥D.G.edgeFinset, (volume.restrict (Set.Icc (0 : ℝ) 1)) (s e) :=
    fun s _ ↦ uniformEdgeMeasure_univ_pi D s
  exact integral_pi_Icc_decide (uniformEdgeMeasure D) hpi hp
    (fun b ↦ (Nat.card (edgeSubgraph D.G.edgeFinset b).ConnectedComponent : ℝ))

end BernoulliBridge

section DeterministicBounds

private lemma finite_connectedComponent {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk (fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩)

/-- Subgraph monotonicity for connected-component counts on finite vertex sets. -/
theorem card_connectedComponent_mono {V : Type*} [Finite V] {H G : SimpleGraph V}
    (hle : H ≤ G) :
    Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent := by
  have hsurj : Function.Surjective (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle))
    :=
    fun c ↦ c.ind fun v ↦ ⟨H.connectedComponentMk v, rfl⟩
  have hfinH : Finite H.ConnectedComponent := finite_connectedComponent H
  exact Nat.card_le_card_of_surjective _ hsurj

private lemma walk_sdiff_single_cases {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {x y : V}, G.Walk x y →
      let G' := G \ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
      G'.Reachable x y ∨
        (G'.Reachable x u ∧ G'.Reachable v y) ∨
        (G'.Reachable x v ∧ G'.Reachable u y) := by
  intro x y w
  induction w with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hadj _ ih =>
    let G' := G \ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨_, hvc⟩ | ⟨_, huc⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hbc⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hvc⟩)
        · exact Or.inl huc
      · rcases ih with hbc | ⟨_, hvc⟩ | ⟨_, huc⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, hbc⟩)
        · exact Or.inl hvc
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, huc⟩)
    · have hadj' : G'.Adj a b := ⟨hadj, fun h ↦ by
        rw [SimpleGraph.fromEdgeSet_adj] at h
        exact he (Set.mem_singleton_iff.mp h.1)⟩
      rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
      · exact Or.inl (hadj'.reachable.trans hbc)
      · exact Or.inr (Or.inl ⟨hadj'.reachable.trans hbu, hvc⟩)
      · exact Or.inr (Or.inr ⟨hadj'.reachable.trans hbv, huc⟩)

/-- Deleting a single edge from a finite simple graph increases its number of connected
components by at most `1`. -/
theorem card_connectedComponent_sdiff_single_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) :
    Nat.card (G \ SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))).ConnectedComponent ≤
      Nat.card G.ConnectedComponent + 1 := by
  classical
  induction e using Sym2.ind with | _ u v =>
  let G' := G \ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))
  let q : G'.ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE sdiff_le)
  let φ : G'.ConnectedComponent → G.ConnectedComponent ⊕ Unit := fun c ↦
    if c = G'.connectedComponentMk v then Sum.inr () else Sum.inl (q c)
  have hinj : Function.Injective φ := by
    intro c₁ c₂ hEq
    by_cases h1 : c₁ = G'.connectedComponentMk v <;>
      by_cases h2 : c₂ = G'.connectedComponentMk v
    · exact h1.trans h2.symm
    · simp [φ, h1, h2] at hEq
    · simp [φ, h1, h2] at hEq
    · simp only [φ, h1, h2, ↓reduceIte, Sum.inl.injEq] at hEq
      rcases c₁.exists_rep with ⟨x, rfl⟩
      rcases c₂.exists_rep with ⟨y, rfl⟩
      have hreach : G.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hEq
      rcases hreach with ⟨w⟩
      rcases walk_sdiff_single_cases w with hxy | ⟨_, hvy⟩ | ⟨hxv, _⟩
      · exact SimpleGraph.ConnectedComponent.eq.mpr hxy
      · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr hvy.symm) h2
      · exact absurd (SimpleGraph.ConnectedComponent.eq.mpr hxv) h1
  have hfinG : Finite G.ConnectedComponent := finite_connectedComponent G
  have hfinG' : Finite G'.ConnectedComponent := finite_connectedComponent G'
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_sum, Fintype.card_punit] at hle
  simpa only [Nat.card_eq_fintype_card] using hle

/-- Deleting a finite set `F` of edges from a finite simple graph increases its number of
connected components by at most `F.card`. -/
theorem card_connectedComponent_sdiff_finset_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    Nat.card (G \ SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent ≤
      Nat.card G.ConnectedComponent + F.card := by
  classical
  induction F using Finset.induction_on generalizing G with
  | empty =>
    simp only [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty, sdiff_bot, Finset.card_empty,
      add_zero, le_refl]
  | @insert e F' he ih =>
    have heq : G \ SimpleGraph.fromEdgeSet ((insert e F' : Finset (Sym2 V)) : Set (Sym2 V)) =
        (G \ SimpleGraph.fromEdgeSet (F' : Set (Sym2 V))) \
          SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V)) := by
      ext x y
      simp only [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_insert,
        Set.mem_insert_iff, Finset.mem_coe, not_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun h hne ↦ h2 (Or.inr h) hne⟩, fun h hne ↦ h2 (Or.inl h) hne⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun h hne ↦ h.elim (fun ha ↦ h3 ha hne) (fun hb ↦ h2 hb hne)⟩⟩
    rw [heq, Finset.card_insert_of_notMem he]
    exact (card_connectedComponent_sdiff_single_le _ e).trans (Nat.add_le_add_right (ih G) 1)

/-- Removing a finite subset `F` of edge indices from `fromIndexedEdges endpts b` increases the
component count by at most `F.card`. -/
theorem card_fromIndexedEdges_sdiff_le {V E : Type*} [Finite V] [DecidableEq E]
    (endpts : E → Sym2 V) (b : E → Bool) (F : Finset E) :
    Nat.card (fromIndexedEdges endpts (fun i ↦ if i ∈ F then false else b i)).ConnectedComponent ≤
      Nat.card (fromIndexedEdges endpts b).ConnectedComponent + F.card := by
  classical
  have hle : fromIndexedEdges endpts b \
        SimpleGraph.fromEdgeSet ((F.image endpts : Finset (Sym2 V)) : Set (Sym2 V)) ≤
      fromIndexedEdges endpts (fun i ↦ if i ∈ F then false else b i) := by
    intro u v huv
    rw [SimpleGraph.sdiff_adj, fromIndexedEdges_adj, SimpleGraph.fromEdgeSet_adj] at huv
    rcases huv with ⟨⟨⟨i, hi, heq⟩, hne⟩, hnot⟩
    rw [fromIndexedEdges_adj]
    refine ⟨⟨i, ?_, heq⟩, hne⟩
    have hiF : i ∉ F := fun hiF ↦ hnot ⟨by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨i, hiF, heq⟩, hne⟩
    simp [hiF, hi]
  have h1 := card_connectedComponent_mono hle
  have h2 := card_connectedComponent_sdiff_finset_le (fromIndexedEdges endpts b) (F.image endpts)
  have h3 : (F.image endpts).card ≤ F.card := Finset.card_image_le
  omega

end DeterministicBounds

section Contraction

/-- Contraction quotient map sending every vertex in `S` to `none` and `v ∉ S` to `some ⟨v, hv⟩`. -/
@[expose]
def toContracted {V : Type*} [DecidableEq V] (S : Finset V) (v : V) : Option {x : V // x ∉ S} :=
  if hv : v ∈ S then none else some ⟨v, hv⟩

theorem toContracted_of_mem {V : Type*} [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S) :
    toContracted S v = none := dite_eq_left hv

theorem toContracted_of_notMem {V : Type*} [DecidableEq V] {S : Finset V} {v : V} (hv : v ∉ S) :
    toContracted S v = some ⟨v, hv⟩ := dite_eq_right hv

private lemma toContracted_eq_some_iff {V : Type*} [DecidableEq V] {S : Finset V} {v : V}
    {x : {y : V // y ∉ S}} : toContracted S v = some x ↔ v = x.1 := by
  by_cases hv : v ∈ S
  · rw [toContracted_of_mem hv]
    exact iff_of_false (by simp) (fun h ↦ x.2 (h ▸ hv))
  · simp [toContracted_of_notMem hv, Subtype.ext_iff]

private lemma toContracted_eq_none_iff {V : Type*} [DecidableEq V] {S : Finset V} {v : V} :
    toContracted S v = none ↔ v ∈ S := by
  by_cases hv : v ∈ S <;> simp [toContracted, hv]

/-- Graph obtained from `G` by contracting a vertex subset `S` into the single vertex `none`. -/
@[expose]
def contractEdgeSubgraph {V : Type*} (S : Finset V) (G : SimpleGraph V) :
    SimpleGraph (Option {v : V // v ∉ S}) where
  Adj p q := match p, q with
    | some x, some y => G.Adj x.1 y.1
    | none, some x => ∃ s ∈ S, G.Adj s x.1
    | some x, none => ∃ s ∈ S, G.Adj x.1 s
    | none, none => False
  symm := ⟨fun p q h ↦ by
    rcases p with ⟨⟩ | x <;> rcases q with ⟨⟩ | y
    · exact h
    · rcases h with ⟨s, hs, hadj⟩; exact ⟨s, hs, hadj.symm⟩
    · rcases h with ⟨s, hs, hadj⟩; exact ⟨s, hs, hadj.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun p h ↦ by rcases p with ⟨⟩ | x; exacts [h, G.loopless.irrefl x.1 h]⟩

@[simp]
theorem contractEdgeSubgraph_adj_some_some {V : Type*} (S : Finset V) (G : SimpleGraph V)
    (x y : {v : V // v ∉ S}) :
    (contractEdgeSubgraph S G).Adj (some x) (some y) ↔ G.Adj x.1 y.1 := Iff.rfl

@[simp]
theorem contractEdgeSubgraph_adj_none_some {V : Type*} (S : Finset V) (G : SimpleGraph V)
    (x : {v : V // v ∉ S}) :
    (contractEdgeSubgraph S G).Adj none (some x) ↔ ∃ s ∈ S, G.Adj s x.1 := Iff.rfl

@[simp]
theorem contractEdgeSubgraph_adj_some_none {V : Type*} (S : Finset V) (G : SimpleGraph V)
    (x : {v : V // v ∉ S}) :
    (contractEdgeSubgraph S G).Adj (some x) none ↔ ∃ s ∈ S, G.Adj x.1 s := Iff.rfl

theorem contractEdgeSubgraph_adj_none_none {V : Type*} (S : Finset V) (G : SimpleGraph V) :
    (contractEdgeSubgraph S G).Adj none none ↔ False := Iff.rfl

private lemma sym2_map_toContracted_eq_iff {V : Type*} [DecidableEq V] (S : Finset V)
    (u v : V) (p q : Option {x : V // x ∉ S}) :
    Sym2.map (toContracted S) s(u, v) = s(p, q) ↔
      (toContracted S u = p ∧ toContracted S v = q) ∨
      (toContracted S u = q ∧ toContracted S v = p) := by
  rw [Sym2.map_mk, Sym2.eq_iff]

theorem contractEdgeSubgraph_fromIndexedEdges {V E : Type*} [DecidableEq V]
    (S : Finset V) (endpts : E → Sym2 V) (b : E → Bool) :
    contractEdgeSubgraph S (fromIndexedEdges endpts b) =
      fromIndexedEdges (fun i ↦ Sym2.map (toContracted S) (endpts i)) b := by
  ext p q
  rw [fromIndexedEdges_adj]
  rcases p with ⟨⟩ | x <;> rcases q with ⟨⟩ | y
  · simp
  · constructor
    · rintro ⟨s, hs, hadj⟩
      rcases (fromIndexedEdges_adj _ _ _ _).mp hadj with ⟨⟨i, hi, heq⟩, _⟩
      refine ⟨⟨i, hi, ?_⟩, by simp⟩
      rw [heq, Sym2.map_mk, toContracted_of_mem hs, toContracted_of_notMem y.2]
    · rintro ⟨⟨i, hi, heq⟩, _⟩
      induction h : endpts i using Sym2.ind with | _ u v =>
      rw [h, sym2_map_toContracted_eq_iff] at heq
      rcases heq with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · rw [toContracted_eq_none_iff] at hu; rw [toContracted_eq_some_iff] at hv; subst hv
        exact ⟨u, hu, (fromIndexedEdges_adj _ _ _ _).mpr
          ⟨⟨i, hi, h⟩, fun eq ↦ y.2 (eq ▸ hu)⟩⟩
      · rw [toContracted_eq_none_iff] at hu; rw [toContracted_eq_some_iff] at hv; subst hv
        exact ⟨v, hu, (fromIndexedEdges_adj _ _ _ _).mpr
          ⟨⟨i, hi, by rw [h, Sym2.eq_swap]⟩, fun eq ↦ y.2 (eq ▸ hu)⟩⟩
  · constructor
    · rintro ⟨s, hs, hadj⟩
      rcases (fromIndexedEdges_adj _ _ _ _).mp hadj with ⟨⟨i, hi, heq⟩, _⟩
      refine ⟨⟨i, hi, ?_⟩, by simp⟩
      rw [heq, Sym2.map_mk, toContracted_of_notMem x.2, toContracted_of_mem hs]
    · rintro ⟨⟨i, hi, heq⟩, _⟩
      induction h : endpts i using Sym2.ind with | _ u v =>
      rw [h, sym2_map_toContracted_eq_iff] at heq
      rcases heq with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · rw [toContracted_eq_some_iff] at hu; rw [toContracted_eq_none_iff] at hv; subst hu
        exact ⟨v, hv, (fromIndexedEdges_adj _ _ _ _).mpr
          ⟨⟨i, hi, h⟩, fun eq ↦ x.2 (eq ▸ hv)⟩⟩
      · rw [toContracted_eq_some_iff] at hu; rw [toContracted_eq_none_iff] at hv; subst hu
        exact ⟨u, hv, (fromIndexedEdges_adj _ _ _ _).mpr
          ⟨⟨i, hi, by rw [h, Sym2.eq_swap]⟩, fun eq ↦ x.2 (eq ▸ hv)⟩⟩
  · constructor
    · intro hadj
      rcases (fromIndexedEdges_adj _ _ _ _).mp hadj with ⟨⟨i, hi, heq⟩, hne⟩
      refine ⟨⟨i, hi, ?_⟩, fun eq ↦ hne (congrArg Subtype.val (Option.some.inj eq))⟩
      rw [heq, Sym2.map_mk, toContracted_of_notMem x.2, toContracted_of_notMem y.2]
    · rintro ⟨⟨i, hi, heq⟩, hne⟩
      rw [contractEdgeSubgraph_adj_some_some, fromIndexedEdges_adj]
      refine ⟨⟨i, hi, ?_⟩, fun eq ↦ hne (congrArg some (Subtype.ext eq))⟩
      induction h : endpts i using Sym2.ind with | _ u v =>
      rw [h, sym2_map_toContracted_eq_iff] at heq
      rcases heq with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · rw [toContracted_eq_some_iff] at hu hv; subst hu hv; rfl
      · rw [toContracted_eq_some_iff] at hu hv; subst hu hv; exact Sym2.eq_swap

private lemma toContracted_reachable_of_adj {V : Type*} [DecidableEq V] (S : Finset V)
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    (contractEdgeSubgraph S G).Reachable (toContracted S u) (toContracted S v) := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [toContracted_of_mem hu, toContracted_of_mem hv]
  · rw [toContracted_of_mem hu, toContracted_of_notMem hv]
    exact SimpleGraph.Adj.reachable ⟨u, hu, hadj⟩
  · rw [toContracted_of_notMem hu, toContracted_of_mem hv]
    exact SimpleGraph.Adj.reachable ⟨v, hv, hadj⟩
  · rw [toContracted_of_notMem hu, toContracted_of_notMem hv]
    exact SimpleGraph.Adj.reachable hadj

private lemma contract_walk_to_none {V : Type*} [DecidableEq V] (S : Finset V)
    (G : SimpleGraph V) {p q : Option {v : V // v ∉ S}}
    (w : (contractEdgeSubgraph S G).Walk p q) :
    ∀ v, p = toContracted S v → q = none → ∃ s ∈ S, G.Reachable v s := by
  induction w with
  | nil =>
    intro v hp hq
    rw [hq, eq_comm, toContracted_eq_none_iff] at hp
    exact ⟨v, hp, SimpleGraph.Reachable.refl v⟩
  | @cons a b c hadj _ ih =>
    intro v ha hc
    by_cases hv : v ∈ S
    · exact ⟨v, hv, SimpleGraph.Reachable.refl v⟩
    · rw [toContracted_of_notMem hv] at ha
      rcases b with ⟨⟩ | y
      · rw [ha] at hadj; rcases hadj with ⟨s, hs, hvs⟩; exact ⟨s, hs, hvs.reachable⟩
      · rw [ha] at hadj
        have hadjG : G.Adj v y.1 := hadj
        rcases ih y.1 (toContracted_of_notMem y.2).symm hc with ⟨s, hs, hys⟩
        exact ⟨s, hs, hadjG.reachable.trans hys⟩

private lemma contract_walk_some_some {V : Type*} (S : Finset V)
    (G : SimpleGraph V) {p q : Option {v : V // v ∉ S}}
    (w : (contractEdgeSubgraph S G).Walk p q) :
    ¬ (contractEdgeSubgraph S G).Reachable p none →
    ∀ x y : {v : V // v ∉ S}, p = some x → q = some y → G.Reachable x.1 y.1 := by
  induction w with
  | nil =>
    intro _ x y hp hq; rw [hp] at hq; cases Option.some.inj hq; exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
    intro hnot x y ha hc
    subst ha
    rcases b with ⟨⟩ | z
    · exact absurd hadj.reachable hnot
    · have hadjG : G.Adj x.1 z.1 := hadj
      exact hadjG.reachable.trans
        (ih (fun h ↦ hnot (hadj.reachable.trans h)) z y rfl hc)

private def contractCompProj {V : Type*} [DecidableEq V] (S : Finset V) (G : SimpleGraph V) :
    G.ConnectedComponent → (contractEdgeSubgraph S G).ConnectedComponent :=
  Quot.lift (fun v ↦ (contractEdgeSubgraph S G).connectedComponentMk (toContracted S v))
    (fun _ _ hreach ↦ by
      rcases hreach with ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b c hadj _ ih =>
        exact (SimpleGraph.ConnectedComponent.eq.mpr
          (toContracted_reachable_of_adj S G hadj)).trans ih)

private lemma contractCompProj_mk {V : Type*} [DecidableEq V] (S : Finset V)
    (G : SimpleGraph V) (v : V) :
    contractCompProj S G (G.connectedComponentMk v) =
      (contractEdgeSubgraph S G).connectedComponentMk (toContracted S v) := rfl

private lemma contractCompProj_quot_mk {V : Type*} [DecidableEq V] (S : Finset V)
    (G : SimpleGraph V) (v : V) :
    contractCompProj S G (Quot.mk G.Reachable v) =
      (contractEdgeSubgraph S G).connectedComponentMk (toContracted S v) := rfl

private lemma contractCompProj_surjective {V : Type*} [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) (G : SimpleGraph V) :
    Function.Surjective (contractCompProj S G) := by
  intro c
  refine c.ind (fun p ↦ ?_)
  rcases p with ⟨⟩ | x
  · obtain ⟨s, hs⟩ := hS
    exact ⟨G.connectedComponentMk s, by rw [contractCompProj_mk, toContracted_of_mem hs]⟩
  · exact ⟨G.connectedComponentMk x.1, by rw [contractCompProj_mk, toContracted_of_notMem x.2]⟩

private lemma card_filter_ne_eq_sub_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (Finset.univ.filter (fun x : α ↦ x ≠ a)).card = Nat.card α - 1 := by
  have heq : Finset.univ.filter (fun x : α ↦ x ≠ a) = Finset.univ.erase a := by
    ext x; simp [Finset.mem_erase]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Nat.card_eq_fintype_card]

/-- Contracting a nonempty vertex subset `S` can only decrease `Nat.card G.ConnectedComponent - 1`.
-/
theorem contractEdgeSubgraph_card_sub_one_le {V : Type*} [Finite V]
    {S : Finset V} (hS : S.Nonempty) (G : SimpleGraph V) :
    Nat.card (contractEdgeSubgraph S G).ConnectedComponent - 1 ≤
      Nat.card G.ConnectedComponent - 1 := by
  classical
  have hfinG : Finite G.ConnectedComponent := finite_connectedComponent G
  exact Nat.sub_le_sub_right
    (Nat.card_le_card_of_surjective _ (contractCompProj_surjective hS G)) 1

/-- Contracting a nonempty vertex subset `S` decreases `Nat.card G.ConnectedComponent - 1` by at
most `S.card - 1`. -/
theorem card_sub_one_sub_contractEdgeSubgraph_le {V : Type*} [Finite V]
    {S : Finset V} (hS : S.Nonempty) (G : SimpleGraph V) :
    (Nat.card G.ConnectedComponent - 1) -
        (Nat.card (contractEdgeSubgraph S G).ConnectedComponent - 1) ≤
      S.card - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let zeroFiber : Finset G.ConnectedComponent :=
    Finset.univ.filter (fun c ↦ contractCompProj S G c =
      (contractEdgeSubgraph S G).connectedComponentMk none)
  let nonZeroFiber : Finset G.ConnectedComponent :=
    Finset.univ.filter (fun c ↦ contractCompProj S G c ≠
      (contractEdgeSubgraph S G).connectedComponentMk none)
  have hcard_split : Nat.card G.ConnectedComponent = zeroFiber.card + nonZeroFiber.card := by
    have h := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset G.ConnectedComponent))
      (p := fun c ↦ contractCompProj S G c =
        (contractEdgeSubgraph S G).connectedComponentMk none)
    simpa [zeroFiber, nonZeroFiber, Finset.card_univ, Nat.card_eq_fintype_card] using h.symm
  have hzero_ge : 1 ≤ zeroFiber.card := by
    obtain ⟨s, hs⟩ := hS
    refine Finset.card_pos.mpr ⟨G.connectedComponentMk s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [contractCompProj_mk, toContracted_of_mem hs]⟩⟩
  have hzero_le : zeroFiber.card ≤ S.card := by
    have hsub : zeroFiber ⊆ S.image G.connectedComponentMk := by
      intro c hc
      rcases c.exists_rep with ⟨v, rfl⟩
      have hreach : (contractEdgeSubgraph S G).Reachable (toContracted S v) none :=
        SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp hc).2
      rcases contract_walk_to_none S G hreach.some v rfl rfl with ⟨s, hs, hvs⟩
      exact Finset.mem_image.mpr ⟨s, hs, SimpleGraph.ConnectedComponent.eq.mpr hvs.symm⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hnz_eq : nonZeroFiber.card =
      Nat.card (contractEdgeSubgraph S G).ConnectedComponent - 1 := by
    rw [← card_filter_ne_eq_sub_one ((contractEdgeSubgraph S G).connectedComponentMk none)]
    refine Finset.card_bij (fun c _ ↦ contractCompProj S G c) ?_ ?_ ?_
    · intro c hc; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    · intro c₁ hc₁ c₂ hc₂ hEq
      have hne1 : contractCompProj S G c₁ ≠
          (contractEdgeSubgraph S G).connectedComponentMk none := (Finset.mem_filter.mp hc₁).2
      rcases c₁.exists_rep with ⟨v₁, rfl⟩
      rcases c₂.exists_rep with ⟨v₂, rfl⟩
      have hv1 : v₁ ∉ S := fun h ↦ hne1 (by rw [contractCompProj_quot_mk, toContracted_of_mem h])
      have hv2 : v₂ ∉ S := fun h ↦
        hne1 (hEq ▸ by rw [contractCompProj_quot_mk, toContracted_of_mem h])
      have hreach : (contractEdgeSubgraph S G).Reachable (some ⟨v₁, hv1⟩) (some ⟨v₂, hv2⟩) := by
        have h1 : contractCompProj S G (Quot.mk G.Reachable v₁) =
            (contractEdgeSubgraph S G).connectedComponentMk (some ⟨v₁, hv1⟩) := by
          rw [contractCompProj_quot_mk, toContracted_of_notMem hv1]
        have h2 : contractCompProj S G (Quot.mk G.Reachable v₂) =
            (contractEdgeSubgraph S G).connectedComponentMk (some ⟨v₂, hv2⟩) := by
          rw [contractCompProj_quot_mk, toContracted_of_notMem hv2]
        exact SimpleGraph.ConnectedComponent.eq.mp (h1.symm.trans (hEq.trans h2))
      have hnot : ¬ (contractEdgeSubgraph S G).Reachable (some ⟨v₁, hv1⟩) none := fun h ↦ hne1 <| by
        rw [contractCompProj_quot_mk, toContracted_of_notMem hv1]
        exact SimpleGraph.ConnectedComponent.eq.mpr h
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (contract_walk_some_some S G hreach.some hnot _ _ rfl rfl)
    · intro c' hc'
      obtain ⟨c, rfl⟩ := contractCompProj_surjective hS G c'
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc').2⟩, rfl⟩
  have hH_pos : 1 ≤ Nat.card (contractEdgeSubgraph S G).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨(contractEdgeSubgraph S G).connectedComponentMk none⟩
  omega

end Contraction

section WedgeSum

/-- Induced fiber graph on `Option (W j)` of a graph `H` on `Option (Σ j : J, W j)`. -/
@[expose]
def fiberGraph {J : Type*} {W : J → Type*} (H : SimpleGraph (Option (Σ j : J, W j)))
    (j : J) : SimpleGraph (Option (W j)) where
  Adj a b := H.Adj (Option.map (Sigma.mk j) a) (Option.map (Sigma.mk j) b)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h⟩

@[simp]
theorem fiberGraph_adj {J : Type*} {W : J → Type*} (H : SimpleGraph (Option (Σ j : J, W j)))
    (j : J) (a b : Option (W j)) :
    (fiberGraph H j).Adj a b ↔
      H.Adj (Option.map (Sigma.mk j) a) (Option.map (Sigma.mk j) b) := Iff.rfl

private lemma fiberGraph_reachable_to_H {J : Type*} {W : J → Type*}
    (H : SimpleGraph (Option (Σ j : J, W j))) (j : J) {a b : Option (W j)}
    (h : (fiberGraph H j).Reachable a b) :
    H.Reachable (Option.map (Sigma.mk j) a) (Option.map (Sigma.mk j) b) := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons _ _ _ hadj _ ih =>
    exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) ih

private lemma H_walk_to_none_in_fiber {J : Type*} {W : J → Type*}
    (H : SimpleGraph (Option (Σ j : J, W j)))
    (hsep : ∀ j₁ w₁ j₂ w₂, H.Adj (some ⟨j₁, w₁⟩) (some ⟨j₂, w₂⟩) → j₁ = j₂)
    {p q : Option (Σ j : J, W j)} (w : H.Walk p q) :
    ∀ j x, p = some ⟨j, x⟩ → q = none → (fiberGraph H j).Reachable (some x) none := by
  induction w with
  | nil =>
    intro j x hp hq
    rw [hp] at hq
    exact False.elim (by cases hq)
  | @cons a b c hadj _ ih =>
    intro j x ha hc
    subst ha
    rcases b with ⟨⟩ | ⟨j', y⟩
    · exact SimpleGraph.Adj.reachable hadj
    · rcases hsep j x j' y hadj with rfl
      have hstep : (fiberGraph H j).Adj (some x) (some y) := hadj
      exact hstep.reachable.trans (ih j y rfl hc)

private lemma H_walk_not_none_same_fiber {J : Type*} {W : J → Type*}
    (H : SimpleGraph (Option (Σ j : J, W j)))
    (hsep : ∀ j₁ w₁ j₂ w₂, H.Adj (some ⟨j₁, w₁⟩) (some ⟨j₂, w₂⟩) → j₁ = j₂)
    {p q : Option (Σ j : J, W j)} (w : H.Walk p q) :
    ¬ H.Reachable p none →
    ∀ j₁ x₁ j₂ x₂, p = some ⟨j₁, x₁⟩ → q = some ⟨j₂, x₂⟩ →
      ∃ h : j₁ = j₂, (fiberGraph H j₁).Reachable (some x₁) (some (h ▸ x₂)) := by
  induction w with
  | nil =>
    intro _ j₁ x₁ j₂ x₂ hp hq; rw [hp] at hq
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj (Option.some.inj hq); cases hx
    exact ⟨rfl, SimpleGraph.Reachable.refl _⟩
  | @cons a b c hadj _ ih =>
    intro hnot j₁ x₁ j₂ x₂ ha hc
    subst ha
    rcases b with ⟨⟩ | ⟨j', y⟩
    · exact absurd hadj.reachable hnot
    · obtain rfl := hsep j₁ x₁ j' y hadj
      have hnot' : ¬ H.Reachable (some ⟨j₁, y⟩) none := fun h ↦
        hnot (hadj.reachable.trans h)
      rcases ih hnot' j₁ y j₂ x₂ rfl hc with ⟨rfl, hy⟩
      have hstep : (fiberGraph H j₁).Adj (some x₁) (some y) := hadj
      exact ⟨rfl, hstep.reachable.trans hy⟩

/-- Wedge-sum component additivity: if `H` on `Option (Σ j : J, W j)` has no edges between
distinct fibers, then `Nat.card H.ConnectedComponent - 1` is the sum over `j : J` of
`Nat.card (fiberGraph H j).ConnectedComponent - 1`. -/
theorem wedgeSum_card_connectedComponent_sub_one {J : Type*} [Fintype J]
    {W : J → Type*} [∀ j, Finite (W j)]
    (H : SimpleGraph (Option (Σ j : J, W j)))
    (hsep : ∀ j₁ w₁ j₂ w₂, H.Adj (some ⟨j₁, w₁⟩) (some ⟨j₂, w₂⟩) → j₁ = j₂) :
    Nat.card H.ConnectedComponent - 1 =
      ∑ j : J, (Nat.card (fiberGraph H j).ConnectedComponent - 1) := by
  classical
  have : ∀ j, Fintype (W j) := fun j ↦ Fintype.ofFinite (W j)
  let c₀ : H.ConnectedComponent := H.connectedComponentMk none
  let cJ (j : J) : (fiberGraph H j).ConnectedComponent :=
    (fiberGraph H j).connectedComponentMk none
  let nzH := Finset.univ.filter (fun c : H.ConnectedComponent ↦ c ≠ c₀)
  let nzJ (j : J) := Finset.univ.filter (fun c : (fiberGraph H j).ConnectedComponent ↦ c ≠ cJ j)
  rw [← card_filter_ne_eq_sub_one c₀]
  have hsum : (∑ j : J, (Nat.card (fiberGraph H j).ConnectedComponent - 1)) =
      (Finset.univ.sigma nzJ).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ (card_filter_ne_eq_sub_one (cJ j)).symm
  rw [hsum]
  let toH (j : J) : (fiberGraph H j).ConnectedComponent → H.ConnectedComponent :=
    Quot.lift (fun a ↦ H.connectedComponentMk (Option.map (Sigma.mk j) a))
      (fun _ _ h ↦ SimpleGraph.ConnectedComponent.eq.mpr (fiberGraph_reachable_to_H H j h))
  refine (Finset.card_bij (fun p _ ↦ toH p.1 p.2) ?_ ?_ ?_).symm
  · intro ⟨j, c⟩ hc
    have hne : c ≠ cJ j := (Finset.mem_filter.mp (Finset.mem_sigma.mp hc).2).2
    rcases c.exists_rep with ⟨a, rfl⟩
    rcases a with ⟨⟩ | x
    · exact absurd rfl hne
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hne ?_⟩
      have hreach : H.Reachable (some ⟨j, x⟩) none := SimpleGraph.ConnectedComponent.eq.mp heq
      exact SimpleGraph.ConnectedComponent.eq.mpr
        (H_walk_to_none_in_fiber H hsep hreach.some j x rfl rfl)
  · intro ⟨j₁, c₁⟩ hc₁ ⟨j₂, c₂⟩ hc₂ hEq
    have hne1 : c₁ ≠ cJ j₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hc₁).2).2
    have hne2 : c₂ ≠ cJ j₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hc₂).2).2
    rcases c₁.exists_rep with ⟨a₁, rfl⟩
    rcases c₂.exists_rep with ⟨a₂, rfl⟩
    rcases a₁ with ⟨⟩ | x₁; · exact absurd rfl hne1
    rcases a₂ with ⟨⟩ | x₂; · exact absurd rfl hne2
    have hreach : H.Reachable (some ⟨j₁, x₁⟩) (some ⟨j₂, x₂⟩) :=
      SimpleGraph.ConnectedComponent.eq.mp hEq
    have hnot : ¬ H.Reachable (some ⟨j₁, x₁⟩) none := fun h ↦ hne1 <|
      SimpleGraph.ConnectedComponent.eq.mpr
        (H_walk_to_none_in_fiber H hsep h.some j₁ x₁ rfl rfl)
    rcases H_walk_not_none_same_fiber H hsep hreach.some hnot j₁ x₁ j₂ x₂ rfl rfl with
      ⟨rfl, hfib⟩
    exact Sigma.ext rfl (heq_of_eq (SimpleGraph.ConnectedComponent.eq.mpr hfib))
  · intro c hc
    have hne : c ≠ c₀ := (Finset.mem_filter.mp hc).2
    rcases c.exists_rep with ⟨p, rfl⟩
    rcases p with ⟨⟩ | ⟨j, x⟩
    · exact absurd rfl hne
    · refine ⟨⟨j, (fiberGraph H j).connectedComponentMk (some x)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun heq ↦ hne (SimpleGraph.ConnectedComponent.eq.mpr
            (fiberGraph_reachable_to_H H j (SimpleGraph.ConnectedComponent.eq.mp heq)))⟩⟩, rfl⟩

/-- Invariance of the Bernoulli component sum under vertex and edge bijections preserving
endpoints. -/
theorem bernoulli_sum_fromIndexedEdges_iso
    {V₁ V₂ E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂] [DecidableEq E₁] [DecidableEq E₂]
    (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂)
    (endpts₁ : E₁ → Sym2 V₁) (endpts₂ : E₂ → Sym2 V₂)
    (hcomm : ∀ i : E₁, Sym2.map φ (endpts₁ i) = endpts₂ (ψ i)) (p : ℝ) :
    ∑ b₁ : E₁ → Bool, edgeBernoulliProb p b₁ *
        ((Nat.card (fromIndexedEdges endpts₁ b₁).ConnectedComponent - 1 : ℕ) : ℝ) =
      ∑ b₂ : E₂ → Bool, edgeBernoulliProb p b₂ *
        ((Nat.card (fromIndexedEdges endpts₂ b₂).ConnectedComponent - 1 : ℕ) : ℝ) := by
  let piEquiv : (E₂ → Bool) ≃ (E₁ → Bool) :=
    { toFun := fun b₂ ↦ b₂ ∘ ψ
      invFun := fun b₁ ↦ b₁ ∘ ψ.symm
      left_inv := fun b₂ ↦ by ext i; simp
      right_inv := fun b₁ ↦ by ext i; simp }
  refine (Fintype.sum_equiv piEquiv _ _ fun b₂ ↦ ?_).symm
  have hprob : edgeBernoulliProb p (b₂ ∘ ψ) = edgeBernoulliProb p b₂ :=
    edgeBernoulliProb_equiv ψ p b₂
  have hiso : fromIndexedEdges endpts₁ (b₂ ∘ ψ) ≃g fromIndexedEdges endpts₂ b₂ :=
    { toEquiv := φ
      map_rel_iff' := by
        intro u v
        simp only [fromIndexedEdges_adj, Function.comp_apply]
        constructor
        · rintro ⟨⟨i₂, hb, heq⟩, hne⟩
          refine ⟨⟨ψ.symm i₂, by simpa using hb, ?_⟩, fun h ↦ hne (congrArg φ h)⟩
          apply Sym2.map.injective φ.injective
          rw [hcomm, Equiv.apply_symm_apply, heq, Sym2.map_mk]
        · rintro ⟨⟨i₁, hb, heq⟩, hne⟩
          refine ⟨⟨ψ i₁, hb, ?_⟩, φ.injective.ne hne⟩
          rw [← hcomm, heq, Sym2.map_mk] }
  have hcard : Nat.card (fromIndexedEdges endpts₁ (b₂ ∘ ψ)).ConnectedComponent =
      Nat.card (fromIndexedEdges endpts₂ b₂).ConnectedComponent :=
    Nat.card_congr hiso.connectedComponentEquiv
  rw [show piEquiv b₂ = b₂ ∘ ψ from rfl, hprob, hcard]

private lemma option_map_sigma_mk_eq_map_iff {J : Type*} {W : J → Type*}
    {j' j : J} {a : Option (W j')} {u : Option (W j)} :
    Option.map (Sigma.mk j') a = Option.map (Sigma.mk j) u ↔
      (a = none ∧ u = none) ∨
      (∃ x : W j', ∃ y : W j, a = some x ∧ u = some y ∧ (⟨j', x⟩ : Σ k, W k) = ⟨j, y⟩) := by
  cases a <;> cases u <;> simp

private lemma fiberGraph_fromIndexedEdges {J : Type*} {W : J → Type*}
    {E_j : J → Type*} {E : Type*} (eEquiv : (Σ j : J, E_j j) ≃ E)
    (endpts : E → Sym2 (Option (Σ j : J, W j)))
    (fiberEndpts : ∀ j : J, E_j j → Sym2 (Option (W j)))
    (hcompat : ∀ j x,
      endpts (eEquiv ⟨j, x⟩) = Sym2.map (Option.map (Sigma.mk j)) (fiberEndpts j x))
    (b : E → Bool) (j : J) :
    fiberGraph (fromIndexedEdges endpts b) j =
      fromIndexedEdges (fiberEndpts j) (fun x ↦ b (eEquiv ⟨j, x⟩)) := by
  have hinj : Function.Injective (Option.map (Sigma.mk j) : Option (W j) → _) :=
    Option.map_injective (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  ext u v
  rw [fiberGraph_adj, fromIndexedEdges_adj, fromIndexedEdges_adj]
  constructor
  · rintro ⟨⟨e, hb, heq⟩, hne⟩
    obtain ⟨⟨j', x⟩, rfl⟩ := eEquiv.surjective e
    rw [hcompat] at heq
    have hj' : j' = j := by
      induction hfe : fiberEndpts j' x using Sym2.ind with | _ a b' =>
      rw [hfe, Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases option_map_sigma_mk_eq_map_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨_, _, _, _, hsig⟩
        · rcases option_map_sigma_mk_eq_map_iff.mp h2 with ⟨_, rfl⟩ | ⟨_, _, _, _, hsig⟩
          · exact absurd rfl hne
          · exact (Sigma.mk.inj_iff.mp hsig).1
        · exact (Sigma.mk.inj_iff.mp hsig).1
      · rcases option_map_sigma_mk_eq_map_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨_, _, _, _, hsig⟩
        · rcases option_map_sigma_mk_eq_map_iff.mp h2 with ⟨_, rfl⟩ | ⟨_, _, _, _, hsig⟩
          · exact absurd rfl hne
          · exact (Sigma.mk.inj_iff.mp hsig).1
        · exact (Sigma.mk.inj_iff.mp hsig).1
    subst hj'
    refine ⟨⟨x, hb, Sym2.map.injective hinj ?_⟩, fun huv ↦ hne (congrArg _ huv)⟩
    rw [Sym2.map_mk]
    exact heq
  · rintro ⟨⟨x, hb, heq⟩, hne⟩
    refine ⟨⟨eEquiv ⟨j, x⟩, hb, by rw [hcompat, heq, Sym2.map_mk]⟩, hinj.ne hne⟩

/-- Decoupling of the Bernoulli component-excess sum for an independent wedge sum of edge blocks
joined at `none`. -/
theorem bernoulli_sum_wedge_eq
    {J : Type*} [Fintype J]
    {W : J → Type*} [∀ j, Finite (W j)]
    {E_j : J → Type*} [∀ j, Fintype (E_j j)] [∀ j, DecidableEq (E_j j)]
    {E : Type*} [Fintype E] [DecidableEq E]
    (eEquiv : (Σ j : J, E_j j) ≃ E)
    (endpts : E → Sym2 (Option (Σ j : J, W j)))
    (fiberEndpts : ∀ j : J, E_j j → Sym2 (Option (W j)))
    (hcompat : ∀ j x,
      endpts (eEquiv ⟨j, x⟩) = Sym2.map (Option.map (Sigma.mk j)) (fiberEndpts j x))
    (p : ℝ) :
    ∑ b : E → Bool, edgeBernoulliProb p b *
        ((Nat.card (fromIndexedEdges endpts b).ConnectedComponent - 1 : ℕ) : ℝ) =
      ∑ j : J, ∑ b_j : E_j j → Bool, edgeBernoulliProb p b_j *
        ((Nat.card (fromIndexedEdges (fiberEndpts j) b_j).ConnectedComponent - 1 : ℕ) : ℝ) := by
  classical
  have hsep : ∀ (b : E → Bool) j₁ w₁ j₂ w₂,
      (fromIndexedEdges endpts b).Adj (some ⟨j₁, w₁⟩) (some ⟨j₂, w₂⟩) → j₁ = j₂ := by
    intro b j₁ w₁ j₂ w₂ hadj
    rcases (fromIndexedEdges_adj _ _ _ _).mp hadj with ⟨⟨e, _, heq⟩, _⟩
    obtain ⟨⟨j, x⟩, rfl⟩ := eEquiv.surjective e
    rw [hcompat] at heq
    induction hfe : fiberEndpts j x using Sym2.ind with | _ a b' =>
    rw [hfe, Sym2.map_mk] at heq
    rcases a with ⟨⟩ | wa <;> rcases b' with ⟨⟩ | wb <;>
      simp only [Option.map_none, Option.map_some, Sym2.eq_iff, reduceCtorEq,
        Option.some.injEq, and_false, false_and, or_self] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2)
    · exact (congrArg Sigma.fst h2).symm.trans (congrArg Sigma.fst h1)
  have hcast : ∀ b : E → Bool,
      ((Nat.card (fromIndexedEdges endpts b).ConnectedComponent - 1 : ℕ) : ℝ) =
        ∑ j : J, ((Nat.card (fromIndexedEdges (fiberEndpts j)
          (fun x ↦ b (eEquiv ⟨j, x⟩))).ConnectedComponent - 1 : ℕ) : ℝ) := fun b ↦ by
    rw [wedgeSum_card_connectedComponent_sub_one _ (hsep b), Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fiberGraph_fromIndexedEdges eEquiv endpts fiberEndpts hcompat b j]
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let R := Σ k : {k : J // k ≠ j}, E_j k.1
  let splitSum : E_j j ⊕ R ≃ (Σ k : J, E_j k) :=
    { toFun := Sum.elim (fun x ↦ ⟨j, x⟩) (fun ⟨k, x⟩ ↦ ⟨k.1, x⟩)
      invFun := fun ⟨k, x⟩ ↦ if h : k = j then Sum.inl (h ▸ x) else Sum.inr ⟨⟨k, h⟩, x⟩
      left_inv := fun p ↦ by rcases p with x | ⟨⟨k, hk⟩, x⟩ <;> simp [*]
      right_inv := fun ⟨k, x⟩ ↦ by
        by_cases h : k = j
        · subst h; simp
        · simp [h] }
  let totalEquiv : E_j j ⊕ R ≃ E := splitSum.trans eEquiv
  let splitEquiv : (E_j j → Bool) × (R → Bool) ≃ (E → Bool) :=
    { toFun := fun ⟨b_j, b_r⟩ e ↦ Sum.elim b_j b_r (totalEquiv.symm e)
      invFun := fun b ↦ (fun x ↦ b (totalEquiv (Sum.inl x)), fun y ↦ b (totalEquiv (Sum.inr y)))
      left_inv := fun ⟨b_j, b_r⟩ ↦ by
        ext x
        · change Sum.elim b_j b_r (totalEquiv.symm (totalEquiv (Sum.inl x))) = b_j x
          rw [Equiv.symm_apply_apply]; rfl
        · change Sum.elim b_j b_r (totalEquiv.symm (totalEquiv (Sum.inr x))) = b_r x
          rw [Equiv.symm_apply_apply]; rfl
      right_inv := fun b ↦ by
        ext e
        obtain ⟨s, hs⟩ := totalEquiv.surjective e
        subst hs
        change Sum.elim (fun x ↦ b (totalEquiv (Sum.inl x)))
          (fun y ↦ b (totalEquiv (Sum.inr y))) (totalEquiv.symm (totalEquiv s)) = b (totalEquiv s)
        rw [Equiv.symm_apply_apply]
        rcases s with x | y <;> rfl }
  rw [← Fintype.sum_equiv splitEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hfact : ∀ (b_j : E_j j → Bool) (b_r : R → Bool),
      edgeBernoulliProb p (splitEquiv (b_j, b_r)) *
        ((Nat.card (fromIndexedEdges (fiberEndpts j)
          (fun x ↦ splitEquiv (b_j, b_r) (eEquiv ⟨j, x⟩))).ConnectedComponent - 1 : ℕ) : ℝ) =
        edgeBernoulliProb p b_r *
          (edgeBernoulliProb p b_j *
            ((Nat.card (fromIndexedEdges (fiberEndpts j) b_j).ConnectedComponent -
              1 : ℕ) : ℝ)) := by
    intro b_j b_r
    have hprob : edgeBernoulliProb p (splitEquiv (b_j, b_r)) =
        edgeBernoulliProb p b_j * edgeBernoulliProb p b_r := by
      rw [← edgeBernoulliProb_equiv totalEquiv p (splitEquiv (b_j, b_r))]
      unfold edgeBernoulliProb
      rw [Fintype.prod_sum_type]
      congr 1 <;> refine Finset.prod_congr rfl fun z _ ↦ ?_
      · simp [splitEquiv]
      · simp [splitEquiv]
    have harg : (fun x ↦ splitEquiv (b_j, b_r) (eEquiv ⟨j, x⟩)) = b_j := by
      ext x
      have htot : totalEquiv (Sum.inl x) = eEquiv ⟨j, x⟩ := rfl
      rw [← htot]
      exact splitEquiv.left_inv (b_j, b_r) |> fun h ↦ congrArg (fun p ↦ p.1 x) h
    rw [hprob, harg, mul_comm (edgeBernoulliProb p b_j) (edgeBernoulliProb p b_r), mul_assoc]
  simp_rw [hfact]
  have hpull : ∀ b_j : E_j j → Bool,
      (∑ b_r : R → Bool, edgeBernoulliProb p b_r * (edgeBernoulliProb p b_j *
        ((Nat.card (fromIndexedEdges (fiberEndpts j) b_j).ConnectedComponent - 1 : ℕ) : ℝ))) =
      (∑ b_r : R → Bool, edgeBernoulliProb p b_r) * (edgeBernoulliProb p b_j *
        ((Nat.card (fromIndexedEdges (fiberEndpts j) b_j).ConnectedComponent - 1 : ℕ) : ℝ)) :=
    fun _ ↦ (Finset.sum_mul Finset.univ _ _).symm
  simp_rw [hpull, sum_edgeBernoulliProb p, one_mul]

end WedgeSum

section HyperbolicDiskSectorBounds

/-- Interior vertices of `HyperbolicDiskVertex q N`: the center `.inl ()` together with rings
$0, \dots, N - 2$ (all vertices strictly inside the outermost ring $N - 1$). -/
@[expose]
def diskInteriorVerts (q N : ℕ) : Finset (HyperbolicDiskVertex q N) :=
  Finset.univ.filter fun v ↦
    (match v with | .inl () => true | .inr ⟨k, _⟩ => decide (k.1 < N - 1)) = true

theorem mem_diskInteriorVerts (q N : ℕ) (v : HyperbolicDiskVertex q N) :
    v ∈ diskInteriorVerts q N ↔
      match v with | .inl () => True | .inr ⟨k, _⟩ => k.1 < N - 1 := by
  rw [diskInteriorVerts, Finset.mem_filter]
  rcases v with ⟨⟩ | ⟨k, i⟩ <;> simp

private lemma inr_eq_of_val_comp {q N : ℕ} {a b : Fin N} (hab : a.1 = b.1)
    (ia : Fin (ringCount q (a.1 + 1))) (ib : Fin (ringCount q (b.1 + 1)))
    (hi : ia.1 = ib.1) :
    (Sum.inr ⟨a, ia⟩ : HyperbolicDiskVertex q N) = .inr ⟨b, ib⟩ := by
  have hab' : a = b := Fin.ext hab
  subst hab'
  exact congrArg (fun x : Fin (ringCount q (a.1 + 1)) ↦
    (Sum.inr ⟨a, x⟩ : HyperbolicDiskVertex q N)) (Fin.ext hi)

private lemma diskInteriorVerts_nonempty (q N : ℕ) :
    (diskInteriorVerts q N).Nonempty :=
  ⟨.inl (), (mem_diskInteriorVerts q N (.inl ())).mpr trivial⟩

private lemma card_diskInteriorVerts (q N : ℕ) (hN : 1 ≤ N) :
    (diskInteriorVerts q N).card =
      Fintype.card (HyperbolicDiskVertex q N) - ringCount q N := by
  let S := diskInteriorVerts q N
  let kLast : Fin N := ⟨N - 1, by omega⟩
  have hkLast_eq : kLast.1 + 1 = N := by dsimp [kLast]; omega
  let outer : Fin (ringCount q N) → HyperbolicDiskVertex q N := fun i ↦
    .inr ⟨kLast, ⟨i.1, by convert i.2 using 2⟩⟩
  have hinj : Function.Injective outer := fun i₁ i₂ h ↦ by
    have h1 := congrArg (fun v : HyperbolicDiskVertex q N ↦
      match v with | .inl () => 0 | .inr ⟨_, i⟩ => i.1) h
    exact Fin.ext h1
  have hcomp : Finset.univ \ S = Finset.univ.image outer := by
    ext v
    rw [Finset.mem_sdiff, Finset.mem_image, mem_diskInteriorVerts]
    rcases v with ⟨⟩ | ⟨k, i⟩
    · simp [outer]
    · constructor
      · rintro ⟨_, hnot⟩
        refine ⟨⟨i.1, by convert i.2 using 2; omega⟩, Finset.mem_univ _, ?_⟩
        exact inr_eq_of_val_comp (by dsimp [kLast]; omega) _ _ rfl
      · rintro ⟨j, _, h⟩
        rw [← h]
        exact ⟨Finset.mem_univ _, by dsimp [outer, kLast]; omega⟩
  have hcard_sdiff : (Finset.univ \ S).card = ringCount q N := by
    rw [hcomp, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsub : S ⊆ (Finset.univ : Finset (HyperbolicDiskVertex q N)) := Finset.subset_univ _
  have hcard_add := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_univ, hcard_sdiff] at hcard_add
  exact Nat.eq_sub_of_add_eq' hcard_add

/-- Contracting the interior rings $0, \dots, N - 2$ of `hyperbolicDisk q N` (leaving the
outermost ring $N - 1$ uncontracted) can only decrease `bettiZero D u p - 1`, and reduces it by at
most `V_{N-1} - 1 = V_N - r_N - 1` (`\label{sec:bulk}`, lines 178–186). -/
theorem hyperbolicDisk_contractInterior_bettiZero_bounds {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (u : Sym2 (HyperbolicDiskVertex q N) → ℝ) (p : ℝ) :
    Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
        (occupiedSubgraph (hyperbolicDisk q N hq hN) u p)).ConnectedComponent - 1 ≤
      bettiZero (hyperbolicDisk q N hq hN) u p - 1 ∧
    (bettiZero (hyperbolicDisk q N hq hN) u p - 1) -
      (Nat.card (contractEdgeSubgraph (diskInteriorVerts q N)
        (occupiedSubgraph (hyperbolicDisk q N hq hN) u p)).ConnectedComponent - 1) ≤
      diskVertexCount q N - ringCount q N - 1 := by
  let D := hyperbolicDisk q N hq hN
  let S := diskInteriorVerts q N
  have hS := diskInteriorVerts_nonempty q N
  rw [bettiZero_def]
  refine ⟨contractEdgeSubgraph_card_sub_one_le hS _, ?_⟩
  have hbound := card_sub_one_sub_contractEdgeSubgraph_le hS (occupiedSubgraph D u p)
  rw [card_diskInteriorVerts q N hN, card_hyperbolicDiskVertex] at hbound
  exact hbound

/-- Explicit equivalence between vertices of `hyperbolicDisk q N` outside `diskInteriorVerts q N`
and `Fin (ringCount q N)`. -/
@[expose]
def outerRingEquiv (q N : ℕ) (hN : 1 ≤ N) :
    {v : HyperbolicDiskVertex q N // v ∉ diskInteriorVerts q N} ≃ Fin (ringCount q N) where
  toFun v := match v with
    | ⟨.inl (), hv⟩ => False.elim (hv ((mem_diskInteriorVerts q N (.inl ())).mpr trivial))
    | ⟨.inr ⟨k, i⟩, hv⟩ =>
      ⟨i.1, by
        have hk : ¬ k.1 < N - 1 := fun h ↦ hv ((mem_diskInteriorVerts q N _).mpr h)
        have hkeq : k.1 + 1 = N := by omega
        convert i.2 using 2
        exact hkeq.symm⟩
  invFun i :=
    let kLast : Fin N := ⟨N - 1, by omega⟩
    ⟨.inr ⟨kLast, ⟨i.1, by convert i.2 using 2; dsimp [kLast]; omega⟩⟩,
      fun h ↦ by rw [mem_diskInteriorVerts] at h; dsimp [kLast] at h; omega⟩
  left_inv v := by
    rcases v with ⟨⟨⟩ | ⟨k, i⟩, hv⟩
    · exact False.elim (hv ((mem_diskInteriorVerts q N (.inl ())).mpr trivial))
    · have hk : ¬ k.1 < N - 1 := fun h ↦ hv ((mem_diskInteriorVerts q N _).mpr h)
      have hk_eq : k.1 = N - 1 := by omega
      ext1
      exact inr_eq_of_val_comp hk_eq.symm _ _ rfl
  right_inv i := Fin.ext rfl

private lemma occupiedSubgraph_eq_fromIndexedEdges_disk {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) (ω : ↥D.G.edgeFinset → ℝ) (p : ℝ) :
    occupiedSubgraph D (extendThreshold D ω) p =
      fromIndexedEdges (fun e : ↥D.G.edgeFinset ↦ e.1) (fun e ↦ decide (ω e ≤ p)) := by
  rw [occupiedSubgraph_eq_edgeSubgraph, edgeSubgraph_eq_fromIndexedEdges]

/-- Contracting the interior rings $0, \dots, N - 2$ of `hyperbolicDisk q N` transforms the
occupied subgraph `occupiedSubgraph D (extendThreshold D ω) p` into the explicit indexed-edge
multigraph `fromIndexedEdges` on `Option (Fin (ringCount q N))`. -/
theorem hyperbolicDisk_contractInterior_occupiedSubgraph_iso {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N)
    (ω : ↥(hyperbolicDisk q N hq hN).G.edgeFinset → ℝ) (p : ℝ) :
    Nonempty
      (contractEdgeSubgraph (diskInteriorVerts q N)
        (occupiedSubgraph (hyperbolicDisk q N hq hN)
          (extendThreshold (hyperbolicDisk q N hq hN) ω) p) ≃g
      fromIndexedEdges
        (fun e : ↥(hyperbolicDisk q N hq hN).G.edgeFinset ↦
          Sym2.map (Option.map (outerRingEquiv q N hN))
            (Sym2.map (toContracted (diskInteriorVerts q N)) e.1))
        (fun e ↦ decide (ω e ≤ p))) := by
  let D := hyperbolicDisk q N hq hN
  let S := diskInteriorVerts q N
  let eOut := outerRingEquiv q N hN
  let φ : Option {v : HyperbolicDiskVertex q N // v ∉ S} ≃ Option (Fin (ringCount q N)) :=
    { toFun := Option.map eOut
      invFun := Option.map eOut.symm
      left_inv := fun x ↦ by cases x <;> simp
      right_inv := fun x ↦ by cases x <;> simp }
  have h1 : contractEdgeSubgraph S (occupiedSubgraph D (extendThreshold D ω) p) =
      fromIndexedEdges (fun e : ↥D.G.edgeFinset ↦ Sym2.map (toContracted S) e.1)
        (fun e ↦ decide (ω e ≤ p)) := by
    rw [occupiedSubgraph_eq_fromIndexedEdges_disk, contractEdgeSubgraph_fromIndexedEdges]
  rw [h1]
  refine ⟨{ toEquiv := φ, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  simp only [fromIndexedEdges_adj, φ, Equiv.coe_fn_mk]
  have hinj : Function.Injective (Option.map eOut) := Option.map_injective eOut.injective
  constructor
  · rintro ⟨⟨e, hb, heq⟩, hne⟩
    rw [← Sym2.map_mk (Option.map eOut) u v] at heq
    exact ⟨⟨e, hb, Sym2.map.injective hinj heq⟩, fun h ↦ hne (congrArg (Option.map eOut) h)⟩
  · rintro ⟨⟨e, hb, heq⟩, hne⟩
    refine ⟨⟨e, hb, ?_⟩, fun h ↦ hne (hinj h)⟩
    rw [← Sym2.map_mk (Option.map eOut) u v]
    exact congrArg (Sym2.map (Option.map eOut)) heq

/-- Edge-endpoint map for the one-ring wheel graph on `Option (Fin r)`. -/
@[expose]
def wheelEdgeEndpts (r : ℕ) : Fin r ⊕ Fin r → Sym2 (Option (Fin r))
  | .inl i => s(some i, some ⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩)
  | .inr i => s(none, some i)

theorem wheelEdgeEndpts_inl (r : ℕ) (i : Fin r) :
    wheelEdgeEndpts r (.inl i) = s(some i, some ⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩) := rfl

theorem wheelEdgeEndpts_inr (r : ℕ) (i : Fin r) :
    wheelEdgeEndpts r (.inr i) = s(none, some i) := rfl

/-- The one-ring wheel percolation graph `wheelPercolationGraph r rim noSpoke` is an instance of
`fromIndexedEdges` over `Fin r ⊕ Fin r`. -/
theorem wheelPercolationGraph_eq_fromIndexedEdges {r : ℕ}
    (rim noSpoke : Fin r → Bool) :
    wheelPercolationGraph r rim noSpoke =
      fromIndexedEdges (wheelEdgeEndpts r) (Sum.elim rim (fun i ↦ !(noSpoke i))) := by
  ext u v
  rw [fromIndexedEdges_adj]
  rcases u with ⟨⟩ | i <;> rcases v with ⟨⟩ | j
  · simp [wheelEdgeEndpts]
  · rw [wheelPercolationGraph_adj_none_some]
    constructor
    · intro h
      refine ⟨⟨.inr j, ?_, rfl⟩, by simp⟩
      simp [h]
    · rintro ⟨⟨k | k, hk, heq⟩, _⟩
      · simp [wheelEdgeEndpts] at heq
      · simp only [Sum.elim_inr, Bool.not_eq_true'] at hk
        simp only [wheelEdgeEndpts, Sym2.eq_iff, reduceCtorEq, Option.some.injEq, false_and] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨⟨⟩⟩
        exact hk
  · rw [wheelPercolationGraph_adj_some_none]
    constructor
    · intro h
      refine ⟨⟨.inr i, ?_, Sym2.eq_swap⟩, by simp⟩
      simp [h]
    · rintro ⟨⟨k | k, hk, heq⟩, _⟩
      · simp [wheelEdgeEndpts] at heq
      · simp only [Sum.elim_inr, Bool.not_eq_true'] at hk
        simp only [wheelEdgeEndpts, Sym2.eq_iff, reduceCtorEq, Option.some.injEq, false_and] at heq
        rcases heq with ⟨⟨⟩⟩ | ⟨_, rfl⟩
        exact hk
  · rw [wheelPercolationGraph_adj_some_some]
    constructor
    · rintro ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨⟨.inl i, h2, ?_⟩, fun h ↦ hne (Option.some.inj h)⟩
        have hj : (⟨(i.1 + 1) % r, Nat.mod_lt _ i.pos⟩ : Fin r) = j := Fin.ext h1.symm
        rw [wheelEdgeEndpts, hj]
      · refine ⟨⟨.inl j, h2, ?_⟩, fun h ↦ hne (Option.some.inj h)⟩
        have hi : (⟨(j.1 + 1) % r, Nat.mod_lt _ j.pos⟩ : Fin r) = i := Fin.ext h1.symm
        rw [wheelEdgeEndpts, hi, Sym2.eq_swap]
    · rintro ⟨⟨k | k, hk, heq⟩, hne⟩
      · simp only [Sum.elim_inl] at hk
        simp only [wheelEdgeEndpts, Sym2.eq_iff, Option.some.injEq] at heq
        refine ⟨fun h ↦ hne (congrArg some h), ?_⟩
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, hk⟩
        · exact Or.inr ⟨rfl, hk⟩
      · simp [wheelEdgeEndpts] at heq

/-- Under `fromIndexedEdges (wheelEdgeEndpts r)`, the Bernoulli component-excess sum over
`Fin r ⊕ Fin r` equals `expectedWheelComponents r p (1 - p)` for $r \ge 3$. -/
theorem bernoulli_sum_wheelEdgeEndpts_eq {r : ℕ} (hr : 3 ≤ r) (p : ℝ) :
    ∑ b : Fin r ⊕ Fin r → Bool, edgeBernoulliProb p b *
        ((Nat.card (fromIndexedEdges (wheelEdgeEndpts r) b).ConnectedComponent - 1 : ℕ) : ℝ) =
      expectedWheelComponents r p (1 - p) := by
  classical
  let e : ((Fin r → Bool) × (Fin r → Bool)) ≃ (Fin r ⊕ Fin r → Bool) :=
    { toFun := fun ⟨rim, noSpoke⟩ ↦ Sum.elim rim (fun i ↦ !(noSpoke i))
      invFun := fun b ↦ (fun i ↦ b (.inl i), fun i ↦ !(b (.inr i)))
      left_inv := fun ⟨rim, noSpoke⟩ ↦ Prod.ext rfl (funext fun i ↦ Bool.not_not _)
      right_inv := fun b ↦ funext fun
        | .inl _ => rfl
        | .inr i => Bool.not_not _ }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hterm : ∀ (rim noSpoke : Fin r → Bool),
      edgeBernoulliProb p (e (rim, noSpoke)) *
        ((Nat.card (fromIndexedEdges (wheelEdgeEndpts r) (e (rim, noSpoke))).ConnectedComponent -
          1 : ℕ) : ℝ) =
      wheelOutcomeProb r p (1 - p) (rim, noSpoke) *
        (wheelNewComponentCount r rim noSpoke : ℝ) := by
    intro rim noSpoke
    have hprob : edgeBernoulliProb p (e (rim, noSpoke)) =
        wheelOutcomeProb r p (1 - p) (rim, noSpoke) := by
      rw [edgeBernoulliProb_def, Fintype.prod_sum_type, wheelOutcomeProb_apply]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases h : noSpoke i <;> simp [e, h]
    have hgraph : fromIndexedEdges (wheelEdgeEndpts r) (e (rim, noSpoke)) =
        wheelPercolationGraph r rim noSpoke :=
      (wheelPercolationGraph_eq_fromIndexedEdges rim noSpoke).symm
    rw [hprob, hgraph, wheelNewComponentCount_def]
  simp_rw [hterm]
  have hsum :
      (∑ rim : Fin r → Bool, ∑ noSpoke : Fin r → Bool,
        wheelOutcomeProb r p (1 - p) (rim, noSpoke) *
          (wheelNewComponentCount r rim noSpoke : ℝ)) =
      ∑ ω : (Fin r → Bool) × (Fin r → Bool),
        wheelOutcomeProb r p (1 - p) ω * (wheelNewComponentCount r ω.1 ω.2 : ℝ) :=
    (Fintype.sum_prod_type (fun ω : (Fin r → Bool) × (Fin r → Bool) ↦
      wheelOutcomeProb r p (1 - p) ω * (wheelNewComponentCount r ω.1 ω.2 : ℝ))).symm
  rw [hsum]
  exact expected_wheelNewComponentCount hr p (1 - p)

/-- $q$-fold rotational sector decomposition: the wedge sum of $q$ independent single-sector edge
blocks has Bernoulli component-excess sum equal to $q$ times a single sector's Bernoulli
component-excess sum. -/
theorem bernoulli_sum_qfold_sector_wedge (q : ℕ)
    {W_sec : Type*} [Finite W_sec]
    {E_sec : Type*} [Fintype E_sec] [DecidableEq E_sec]
    (secEndpts : E_sec → Sym2 (Option W_sec)) (p : ℝ) :
    ∑ b : (Fin q × E_sec) → Bool, edgeBernoulliProb p b *
        ((Nat.card (fromIndexedEdges
          (fun x : Fin q × E_sec ↦
            Sym2.map (Option.map (fun w : W_sec ↦ (⟨x.1, w⟩ : Σ _ : Fin q, W_sec)))
              (secEndpts x.2)) b).ConnectedComponent - 1 : ℕ) : ℝ) =
      (q : ℝ) * ∑ b_sec : E_sec → Bool, edgeBernoulliProb p b_sec *
        ((Nat.card (fromIndexedEdges secEndpts b_sec).ConnectedComponent - 1 : ℕ) : ℝ) := by
  let eEquiv : (Σ _j : Fin q, E_sec) ≃ Fin q × E_sec :=
    ⟨fun ⟨j, x⟩ ↦ (j, x), fun ⟨j, x⟩ ↦ ⟨j, x⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hw := bernoulli_sum_wedge_eq (W := fun _ : Fin q ↦ W_sec) eEquiv
    (fun x : Fin q × E_sec ↦
      Sym2.map (Option.map (fun w : W_sec ↦ (⟨x.1, w⟩ : Σ _ : Fin q, W_sec))) (secEndpts x.2))
    (fun _ ↦ secEndpts) (fun _ _ ↦ rfl) p
  rw [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end HyperbolicDiskSectorBounds

end Papers.arxiv_2609_30347

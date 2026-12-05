module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.BooleanCubeGroupedMoments
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Design of a Nonlinear Process: Graph-Interaction Payoffs on the Boolean Cube

Formalizes the general graph-interaction payoff model of Section 5.3
(`\label{Sec:Design_DFT_example}`, lines 893–958) of Matthew A. Herman and Stephen Doro,
*Statistics of a multi-factor function from its Fourier transform* (`arXiv:2605.02248`), under
standard Lean axioms:

1. **Graph payoff spectrum & primal formula**: `graphPayoffSpectrum`, `graphPayoffFn`,
   Fourier-pair duality, real-valuedness, zero mean, and vertex/edge primal expansion.
2. **General graph moments**: `variance`, `centralMoment 3` (barbells and triangles), and
   `centralMoment 4` (wedges and $4$-cycles) for any `G : SimpleGraph (Fin n)`.

Concrete instantiations for the complete graph $K_n$, $n = 4, 14$ coin flips, and the Petersen
graph live in `Papers.arxiv_2605_02248.CompleteGraphDesignApps`.

## Main declarations

* `Papers.arxiv_2605_02248.graphPayoffSpectrum`, `Papers.arxiv_2605_02248.graphPayoffFn`
* `Papers.arxiv_2605_02248.graphOrderedEdges`, `Papers.arxiv_2605_02248.graphEdgeSets`,
  `Papers.arxiv_2605_02248.graphTriangles`, `Papers.arxiv_2605_02248.graphWedges`,
  `Papers.arxiv_2605_02248.graphFourCycles`
* `Papers.arxiv_2605_02248.graphPayoffFn_apply`,
  `Papers.arxiv_2605_02248.variance_graphPayoffFn`,
  `Papers.arxiv_2605_02248.centralMoment_three_graphPayoffFn`,
  `Papers.arxiv_2605_02248.centralMoment_four_graphPayoffFn`

## Source correspondence (`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`)

* Section 5.3 (`\label{Sec:Design_DFT_example}`, lines 939–958): `graphPayoffSpectrum`,
  `graphPayoffFn`, `graphPayoffFn_apply`, `variance_graphPayoffFn`,
  `centralMoment_three_graphPayoffFn`, `centralMoment_four_graphPayoffFn`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2605_02248

open scoped BigOperators BooleanCubeOrder symmDiff

/-! ### Section 5.3: Graph-Interaction Payoff Spectrum and Primal Formula -/

section GraphPayoffDefs

/-- Fourier spectrum `graphPayoffSpectrum n G d a` on `BooleanCube n` associated with a graph
`G : SimpleGraph (Fin n)`: equal to `d` on degree-`1` single-factor modes, `-a` on degree-`2`
modes corresponding to edges of `G`, and `0` elsewhere. -/
noncomputable def graphPayoffSpectrum (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ)
    (j : BooleanCube n) : ℂ := by
  classical
  exact if interactionDeg j = 1 then (d : ℂ)
    else if ∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ lociEquiv n j = {u, v} then (-a : ℂ) else 0

theorem graphPayoffSpectrum_eq_ite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) (j : BooleanCube n) :
    graphPayoffSpectrum n G d a j =
      if interactionDeg j = 1 then (d : ℂ)
      else if ∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ lociEquiv n j = {u, v} then (-a : ℂ)
      else 0 := by
  classical
  dsimp only [graphPayoffSpectrum]
  by_cases h1 : interactionDeg j = 1 <;>
    by_cases h2 : ∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ lociEquiv n j = {u, v} <;> simp [h1, h2]

theorem graphPayoffSpectrum_eq_d {n : ℕ} (G : SimpleGraph (Fin n)) (d a : ℝ)
    {j : BooleanCube n} (hj : interactionDeg j = 1) :
    graphPayoffSpectrum n G d a j = (d : ℂ) := by
  classical
  dsimp only [graphPayoffSpectrum]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

@[simp] theorem graphPayoffSpectrum_single {n : ℕ} (G : SimpleGraph (Fin n)) (d a : ℝ)
    (u : Fin n) : graphPayoffSpectrum n G d a (Pi.single u 1) = (d : ℂ) :=
  graphPayoffSpectrum_eq_d G d a (interactionDeg_single u)

theorem graphPayoffSpectrum_eq_neg_a {n : ℕ} (G : SimpleGraph (Fin n)) (d a : ℝ)
    {j : BooleanCube n} {u v : Fin n} (hadj : G.Adj u v) (hloci : lociEquiv n j = {u, v}) :
    graphPayoffSpectrum n G d a j = (-a : ℂ) := by
  classical
  have huv := G.ne_of_adj hadj
  have hdeg : interactionDeg j ≠ 1 := by
    rw [interactionDeg_def, hloci, Finset.card_pair huv]; decide
  dsimp only [graphPayoffSpectrum]
  rw [ite_eq_right_iff.mpr (absurd · hdeg),
    ite_eq_left_iff.mpr (absurd ⟨u, v, huv, hadj, hloci⟩ ·)]

theorem graphPayoffSpectrum_pair {n : ℕ} (G : SimpleGraph (Fin n)) (d a : ℝ)
    {u v : Fin n} (hadj : G.Adj u v) :
    graphPayoffSpectrum n G d a ((lociEquiv n).symm {u, v}) = (-a : ℂ) :=
  graphPayoffSpectrum_eq_neg_a G d a hadj ((lociEquiv n).apply_symm_apply {u, v})

theorem graphPayoffSpectrum_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) (d a : ℝ)
    {j : BooleanCube n} (h1 : interactionDeg j ≠ 1)
    (h2 : ¬ ∃ u v : Fin n, G.Adj u v ∧ lociEquiv n j = {u, v}) :
    graphPayoffSpectrum n G d a j = 0 := by
  classical
  dsimp only [graphPayoffSpectrum]
  rw [ite_eq_right_iff.mpr (absurd · h1),
    ite_eq_right_iff.mpr fun ⟨u, v, _, ha, hl⟩ ↦ False.elim (h2 ⟨u, v, ha, hl⟩)]

@[simp] theorem graphPayoffSpectrum_zero {n : ℕ} (G : SimpleGraph (Fin n)) (d a : ℝ) :
    graphPayoffSpectrum n G d a 0 = 0 :=
  graphPayoffSpectrum_eq_zero G d a (by rw [interactionDeg_zero]; decide)
    fun ⟨u, _, _, hl⟩ ↦ by
      rw [lociEquiv_zero] at hl
      exact Finset.notMem_empty u (hl ▸ Finset.mem_insert_self u _)

theorem graphPayoffSpectrum_eq_zero_of_two_lt_deg {n : ℕ} (G : SimpleGraph (Fin n)) (d a : ℝ)
    {j : BooleanCube n} (hdeg : 2 < interactionDeg j) :
    graphPayoffSpectrum n G d a j = 0 :=
  graphPayoffSpectrum_eq_zero G d a (by omega) fun ⟨_, _, hadj, hloci⟩ ↦ by
    have h2 : interactionDeg j = 2 := by
      rw [interactionDeg_def, hloci, Finset.card_pair (G.ne_of_adj hadj)]
    omega

theorem graphPayoffSpectrum_a_zero {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℝ)
    (j : BooleanCube n) :
    graphPayoffSpectrum n G d 0 j = if interactionDeg j = 1 then (d : ℂ) else 0 := by
  classical
  dsimp only [graphPayoffSpectrum]; split_ifs <;> simp

theorem star_graphPayoffSpectrum {n : ℕ} (G : SimpleGraph (Fin n)) (d a : ℝ) :
    star (graphPayoffSpectrum n G d a) = graphPayoffSpectrum n G d a := by
  classical
  funext j; simp only [Pi.star_apply, graphPayoffSpectrum]
  split_ifs <;> simp [RCLike.star_def]

/-- The graph-interaction payoff function
$\boldsymbol{f} = \mathcal{F}^{-1}(\hat{\boldsymbol{f}})$ on `BooleanCube n` associated with
`G : SimpleGraph (Fin n)`. -/
noncomputable def graphPayoffFn (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ) :
    BooleanCube n → ℂ := inverseDFT (graphPayoffSpectrum n G d a)

theorem graphPayoffFn_def (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ) :
    graphPayoffFn n G d a = inverseDFT (graphPayoffSpectrum n G d a) := by rfl

@[simp] theorem forwardDFT_graphPayoffFn (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ) :
    forwardDFT (graphPayoffFn n G d a) = graphPayoffSpectrum n G d a :=
  forwardDFT_inverseDFT (graphPayoffSpectrum n G d a)

theorem isFourierPair_graphPayoffFn (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ) :
    IsFourierPair (graphPayoffFn n G d a) (graphPayoffSpectrum n G d a) :=
  (isFourierPair_iff _ _).mpr (forwardDFT_graphPayoffFn n G d a).symm

theorem star_graphPayoffFn (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ) :
    star (graphPayoffFn n G d a) = graphPayoffFn n G d a :=
  star_inverseDFT_eq_self_of_star_eq (star_graphPayoffSpectrum G d a)

theorem graphPayoffFn_im_eq_zero (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ)
    (i : BooleanCube n) : (graphPayoffFn n G d a i).im = 0 := by
  have h := congr_fun (star_graphPayoffFn n G d a) i
  rwa [Pi.star_apply, RCLike.star_def, Complex.conj_eq_iff_im] at h

@[simp] theorem mean_graphPayoffFn (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ) :
    mean (graphPayoffFn n G d a) = 0 := by
  rw [← forwardDFT_zero_eq_mean, forwardDFT_graphPayoffFn, graphPayoffSpectrum_zero]

theorem centralMoment_two_graphPayoffFn (n : ℕ) (G : SimpleGraph (Fin n)) (d a : ℝ) :
    centralMoment 2 (graphPayoffFn n G d a) = (variance (graphPayoffFn n G d a) : ℂ) :=
  centralMoment_two_eq_variance_of_star_eq (star_graphPayoffFn n G d a)

end GraphPayoffDefs

/-! ### Graph Combinatorial Subgraphs, Primal Formula, and General Moments -/

section GraphSupportAndPrimal

/-- Ordered edges `(u, v)` with `u < v` and `G.Adj u v` in `G : SimpleGraph (Fin n)`. -/
def graphOrderedEdges (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2

theorem graphOrderedEdges_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphOrderedEdges n G =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 := by rfl

@[simp, grind =] theorem mem_graphOrderedEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (p : Fin n × Fin n) :
    p ∈ graphOrderedEdges n G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by simp [graphOrderedEdges_def]

/-- Unordered edge sets `{u, v}` in `G : SimpleGraph (Fin n)`. -/
def graphEdgeSets (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 2).filter fun P ↦ ∃ u v : Fin n, G.Adj u v ∧ P = {u, v}

theorem graphEdgeSets_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphEdgeSets n G =
      (Finset.univ.powersetCard 2).filter fun P ↦
        ∃ u v : Fin n, G.Adj u v ∧ P = {u, v} := by rfl

@[simp, grind =] theorem mem_graphEdgeSets {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (P : Finset (Fin n)) :
    P ∈ graphEdgeSets n G ↔ P.card = 2 ∧ ∃ u v : Fin n, G.Adj u v ∧ P = {u, v} := by
  simp [graphEdgeSets_def]

/-- Triangles ($3$-vertex cliques) in `G : SimpleGraph (Fin n)` as $3$-element vertex sets. -/
def graphTriangles (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 3).filter fun T ↦ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v

theorem graphTriangles_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphTriangles n G =
      (Finset.univ.powersetCard 3).filter fun T ↦
        ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v := by rfl

@[simp, grind =] theorem mem_graphTriangles {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (T : Finset (Fin n)) :
    T ∈ graphTriangles n G ↔ T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v := by
  simp [graphTriangles_def]

/-- Wedges ($2$-edge paths / $2$-stars) in `G : SimpleGraph (Fin n)` as pairs `⟨w, P⟩` with
center `w` and $2$-element neighbor subset `P ⊆ G.neighborFinset w`. -/
def graphWedges (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Σ _ : Fin n, Finset (Fin n)) :=
  Finset.univ.sigma fun w ↦ (G.neighborFinset w).powersetCard 2

theorem graphWedges_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphWedges n G = Finset.univ.sigma fun w ↦ (G.neighborFinset w).powersetCard 2 := by rfl

@[simp, grind =] theorem mem_graphWedges {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (z : Σ _ : Fin n, Finset (Fin n)) :
    z ∈ graphWedges n G ↔ z.2 ⊆ G.neighborFinset z.1 ∧ z.2.card = 2 := by simp [graphWedges_def]

/-- $4$-cycles ($C_4$ subgraphs) in `G : SimpleGraph (Fin n)` as $4$-edge collections spanning
$4$ vertices where every spanned vertex has degree $2$. -/
def graphFourCycles (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Finset (Finset (Fin n))) :=
  ((graphEdgeSets n G).powersetCard 4).filter fun C ↦
    (C.biUnion id).card = 4 ∧ ∀ u ∈ C.biUnion id, (C.filter fun P ↦ u ∈ P).card = 2

theorem graphFourCycles_def (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphFourCycles n G = ((graphEdgeSets n G).powersetCard 4).filter fun C ↦
      (C.biUnion id).card = 4 ∧
        ∀ u ∈ C.biUnion id, (C.filter fun P ↦ u ∈ P).card = 2 := by rfl

@[simp, grind =] theorem mem_graphFourCycles {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (C : Finset (Finset (Fin n))) :
    C ∈ graphFourCycles n G ↔ C ⊆ graphEdgeSets n G ∧ C.card = 4 ∧
      (C.biUnion id).card = 4 ∧ ∀ u ∈ C.biUnion id, (C.filter fun P ↦ u ∈ P).card = 2 := by
  simp [graphFourCycles_def, and_assoc]

theorem card_graphWedges_eq_sum_choose {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (graphWedges n G).card = ∑ w : Fin n, Nat.choose (G.degree w) 2 := by
  rw [graphWedges_def, Finset.card_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ by
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]

theorem card_graphOrderedEdges_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (graphOrderedEdges n G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ G.mem_edgeFinset.mpr ((mem_graphOrderedEdges p).mp hp).2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have h1 := ((mem_graphOrderedEdges p₁).mp hp₁).1
      have h2 := ((mem_graphOrderedEdges p₂).mp hp₂).1
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨_, _⟩
      exacts [Prod.ext ha hb, absurd h1 (by omega)])
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      rcases (G.ne_of_adj hadj).lt_or_gt with huv | hvu
      exacts [⟨(u, v), (mem_graphOrderedEdges _).mpr ⟨huv, hadj⟩, rfl⟩,
        ⟨(v, u), (mem_graphOrderedEdges _).mpr ⟨hvu, hadj.symm⟩, Sym2.eq_swap⟩])

theorem two_mul_card_graphOrderedEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    2 * (graphOrderedEdges n G).card = ∑ v : Fin n, G.degree v := by
  rw [card_graphOrderedEdges_eq_card_edgeFinset,
    (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm]

private lemma lt_pair_eq_imp {n : ℕ} {p₁ p₂ : Fin n × Fin n}
    (h1 : p₁.1 < p₁.2) (h2 : p₂.1 < p₂.2)
    (hs : ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2}) : p₁ = p₂ := by
  have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hs ▸ by simp
  have hm2 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := hs.symm ▸ by simp
  have hm3 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hs ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
  exact Prod.ext (by omega) (by omega)

private lemma adj_of_pair_eq {n : ℕ} {G : SimpleGraph (Fin n)} {u v a b : Fin n}
    (hadj : G.Adj a b) (hs : ({u, v} : Finset (Fin n)) = {a, b}) : G.Adj u v := by
  have hc : ({u, v} : Finset (Fin n)).card = 2 := hs ▸ Finset.card_pair (G.ne_of_adj hadj)
  have huv : u ≠ v := fun h ↦ by simp [h] at hc
  have hu : u ∈ ({a, b} : Finset (Fin n)) := hs ▸ by simp
  have hv : v ∈ ({a, b} : Finset (Fin n)) := hs ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    first | exact absurd rfl huv | exact hadj | exact hadj.symm

private lemma pair_eq_of_mem_erase {α : Type*} [DecidableEq α] {P : Finset α} {x y : α}
    (h2 : P.card = 2) (hx : x ∈ P) (hy : y ∈ P.erase x) : {x, y} = P :=
  Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨hx, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hy)⟩)
    (by rw [h2, Finset.card_pair (Finset.mem_erase.mp hy).1.symm])

private lemma pair_ne_of_notMem {α : Type*} [DecidableEq α] {a b : α} {S : Finset α}
    (ha : a ∉ S) : ({a, b} : Finset α) ≠ S := fun h ↦ ha (h ▸ by simp)

theorem card_graphEdgeSets_eq_card_graphOrderedEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (graphEdgeSets n G).card = (graphOrderedEdges n G).card := by
  symm; refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n)))
    (fun p hp ↦ have hp' := (mem_graphOrderedEdges p).mp hp
      (mem_graphEdgeSets _).mpr ⟨Finset.card_pair hp'.1.ne, p.1, p.2, hp'.2, rfl⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ lt_pair_eq_imp ((mem_graphOrderedEdges p₁).mp hp₁).1
      ((mem_graphOrderedEdges p₂).mp hp₂).1 heq)
    (fun P hP ↦ ?_)
  rcases ((mem_graphEdgeSets P).mp hP).2 with ⟨u, v, hadj, rfl⟩
  rcases (G.ne_of_adj hadj).lt_or_gt with huv | hvu
  exacts [⟨(u, v), (mem_graphOrderedEdges _).mpr ⟨huv, hadj⟩, rfl⟩,
    ⟨(v, u), (mem_graphOrderedEdges _).mpr ⟨hvu, hadj.symm⟩, Finset.pair_comm v u⟩]

private lemma booleanCube_eq_of_add_eq_zero {n : ℕ} {x y : BooleanCube n} (h : x + y = 0) :
    x = y := by simpa [add_assoc, two_nsmul_eq_zero] using congr_arg (· + y) h

private lemma booleanCube_two_eq_zero {n : ℕ} : (2 : BooleanCube n) = 0 :=
  funext fun _ ↦ (by decide : (2 : ZMod 2) = 0)

private def edgeMode {n : ℕ} (u v : Fin n) : BooleanCube n := (lociEquiv n).symm {u, v}

private lemma lociEquiv_edgeMode {n : ℕ} (u v : Fin n) :
    lociEquiv n (edgeMode u v) = {u, v} := (lociEquiv n).apply_symm_apply {u, v}

private lemma edgeMode_eq_single_add {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    edgeMode u v = Pi.single u (1 : ZMod 2) + Pi.single v 1 := by
  apply (lociEquiv n).injective
  rw [lociEquiv_edgeMode, lociEquiv_add, lociEquiv_single, lociEquiv_single]
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  exact ⟨by rintro (rfl | rfl) <;> simp [huv, huv.symm],
    by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp⟩

private lemma edgeMode_injective_on_lt {n : ℕ} {p₁ p₂ : Fin n × Fin n}
    (h1 : p₁.1 < p₁.2) (h2 : p₂.1 < p₂.2)
    (heq : edgeMode p₁.1 p₁.2 = edgeMode p₂.1 p₂.2) : p₁ = p₂ :=
  lt_pair_eq_imp h1 h2
    (by rw [← lociEquiv_edgeMode p₁.1 p₁.2, ← lociEquiv_edgeMode p₂.1 p₂.2, heq])

private lemma single_injective {n : ℕ} :
    Function.Injective (fun u : Fin n ↦ (Pi.single u (1 : ZMod 2) : BooleanCube n)) :=
  fun u _ huv ↦ by_contra fun hne ↦ by
    have h1 := congr_fun huv u; simp [Pi.single_eq_of_ne hne] at h1

private lemma single_ne_edgeMode {n : ℕ} {u a b : Fin n} (hab : a ≠ b) :
    (Pi.single u (1 : ZMod 2) : BooleanCube n) ≠ edgeMode a b := fun h ↦ by
  have := congr_arg interactionDeg h
  rw [interactionDeg_single, interactionDeg_def, lociEquiv_edgeMode, Finset.card_pair hab] at this
  omega

private lemma edgeMode_pair_ne {n : ℕ} {u v w : Fin n}
    (huv : u ≠ v) (hwu : w ≠ u) (_hwv : w ≠ v) : edgeMode u w ≠ edgeMode v w := fun h ↦ by
  have hs := congr_arg (lociEquiv n) h; rw [lociEquiv_edgeMode, lociEquiv_edgeMode] at hs
  have hu : u ∈ ({v, w} : Finset (Fin n)) := hs ▸ Finset.mem_insert_self u {w}
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  exact absurd hu (not_or.mpr ⟨huv, hwu.symm⟩)

private def vertexModes (n : ℕ) : Finset (BooleanCube n) :=
  Finset.univ.image fun u : Fin n ↦ Pi.single u (1 : ZMod 2)

private def edgeModes (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (BooleanCube n) := (graphOrderedEdges n G).image fun p ↦ edgeMode p.1 p.2

private def suppModes (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (BooleanCube n) := vertexModes n ∪ edgeModes n G

private lemma mem_vertexModes_iff {n : ℕ} (j : BooleanCube n) :
    j ∈ vertexModes n ↔ interactionDeg j = 1 := by
  simp only [vertexModes, Finset.mem_image, Finset.mem_univ, true_and]
  rw [interactionDeg_eq_one_iff]; simp only [eq_comm]

private lemma single_mem_vertexModes {n : ℕ} (u : Fin n) :
    Pi.single u (1 : ZMod 2) ∈ vertexModes n :=
  (mem_vertexModes_iff _).mpr (interactionDeg_single u)

private lemma card_vertexModes (n : ℕ) : (vertexModes n).card = n := by
  rw [vertexModes, ← filter_interactionDeg_eq_one, card_filter_interactionDeg_eq_one]

private lemma mem_edgeModes_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (j : BooleanCube n) :
    j ∈ edgeModes n G ↔ ∃ u v : Fin n, G.Adj u v ∧ lociEquiv n j = {u, v} := by
  simp only [edgeModes, Finset.mem_image, mem_graphOrderedEdges]
  refine ⟨fun ⟨⟨u, v⟩, ⟨_, ha⟩, h⟩ ↦ ⟨u, v, ha, h ▸ lociEquiv_edgeMode u v⟩,
    fun ⟨u, v, ha, hl⟩ ↦ ?_⟩
  rcases (G.ne_of_adj ha).lt_or_gt with huv | hvu
  exacts [⟨(u, v), ⟨huv, ha⟩, (lociEquiv n).injective (by rw [lociEquiv_edgeMode, hl])⟩,
    ⟨(v, u), ⟨hvu, ha.symm⟩, (lociEquiv n).injective
      (by rw [lociEquiv_edgeMode, hl, Finset.pair_comm])⟩]

private lemma edgeMode_mem_edgeModes {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (h : G.Adj u v) : edgeMode u v ∈ edgeModes n G :=
  (mem_edgeModes_iff _).mpr ⟨u, v, h, lociEquiv_edgeMode u v⟩

private lemma adj_of_edgeMode_mem {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {y : BooleanCube n} (hy : y ∈ edgeModes n G) {u v : Fin n} (hl : lociEquiv n y = {u, v}) :
    G.Adj u v :=
  let ⟨_, _, hadj, hl'⟩ := (mem_edgeModes_iff y).mp hy; adj_of_pair_eq hadj (hl.symm.trans hl')

private lemma mem_edgeModes_iff_loci {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (j : BooleanCube n) : j ∈ edgeModes n G ↔ lociEquiv n j ∈ graphEdgeSets n G := by
  rw [mem_edgeModes_iff, mem_graphEdgeSets]
  exact ⟨fun ⟨u, v, ha, hl⟩ ↦ ⟨by rw [hl, Finset.card_pair (G.ne_of_adj ha)], u, v, ha, hl⟩,
    fun ⟨_, u, v, ha, hl⟩ ↦ ⟨u, v, ha, hl⟩⟩

private lemma interactionDeg_of_mem_edgeModes {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {j : BooleanCube n} (hj : j ∈ edgeModes n G) :
    interactionDeg j = 2 := by
  rcases (mem_edgeModes_iff j).mp hj with ⟨u, v, ha, hl⟩
  rw [interactionDeg_def, hl, Finset.card_pair (G.ne_of_adj ha)]

private lemma card_loci_of_mem_edgeModes {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {j : BooleanCube n} (hj : j ∈ edgeModes n G) : (lociEquiv n j).card = 2 := by
  rw [← interactionDeg_def]; exact interactionDeg_of_mem_edgeModes hj

private lemma card_edgeModes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (edgeModes n G).card = (graphOrderedEdges n G).card :=
  Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ edgeMode_injective_on_lt
    ((mem_graphOrderedEdges p₁).mp hp₁).1 ((mem_graphOrderedEdges p₂).mp hp₂).1 heq

private lemma disjoint_vertexModes_edgeModes (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Disjoint (vertexModes n) (edgeModes n G) :=
  Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have := (mem_vertexModes_iff j).mp h1; have := interactionDeg_of_mem_edgeModes h2; omega

private lemma zero_notMem_suppModes (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (0 : BooleanCube n) ∉ suppModes n G := by
  simp only [suppModes, Finset.mem_union, mem_vertexModes_iff]
  rintro (h1 | h2)
  · rw [interactionDeg_zero] at h1; omega
  · have hd2 := interactionDeg_of_mem_edgeModes h2; rw [interactionDeg_zero] at hd2; omega

private lemma graphPayoffSpectrum_eq_zero_of_notMem {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {d a : ℝ} {j : BooleanCube n} (hj : j ∉ suppModes n G) :
    graphPayoffSpectrum n G d a j = 0 := by
  simp only [suppModes, Finset.mem_union, not_or, mem_vertexModes_iff, mem_edgeModes_iff] at hj
  exact graphPayoffSpectrum_eq_zero G d a hj.1 hj.2

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma sylvesterHadamard_single_left {n : ℕ} (u : Fin n) (i : BooleanCube n) :
    sylvesterHadamard n (Pi.single u 1) i = if i u = 1 then -1 else 1 := by
  rw [sylvesterHadamard_eq_neg_one_pow_card_inter, lociEquiv_single,
    show ({u} ∩ lociEquiv n i : Finset (Fin n)) = ({u} : Finset (Fin n)).filter fun x ↦ i x = 1 by
      ext x; simp [mem_lociEquiv], Finset.card_filter, Finset.sum_singleton]
  rcases zmod2_eq_zero_or_one' (i u) with hu | hu <;> simp [hu]

private lemma sylvesterHadamard_edgeMode_left {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (i : BooleanCube n) :
    sylvesterHadamard n (edgeMode u v) i = if i u = i v then 1 else -1 := by
  rw [sylvesterHadamard_eq_neg_one_pow_card_inter, lociEquiv_edgeMode,
    show ({u, v} ∩ lociEquiv n i : Finset (Fin n)) =
      ({u, v} : Finset (Fin n)).filter fun x ↦ i x = 1 by ext x; simp [mem_lociEquiv],
    Finset.card_filter, Finset.sum_pair huv]
  rcases zmod2_eq_zero_or_one' (i u) with hu | hu <;>
    rcases zmod2_eq_zero_or_one' (i v) with hv | hv <;> simp [hu, hv]

/-- Explicit primal formula for `graphPayoffFn n G d a`: each vertex $u$ contributes
$-d$ if $i_u = 1$ (else $+d$), and each edge $\{u, v\}$ contributes $-a$ when spins match
($i_u = i_v$) and $+a$ when spins mismatch ($i_u \neq i_v$). -/
theorem graphPayoffFn_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) (i : BooleanCube n) :
    graphPayoffFn n G d a i =
      (∑ u : Fin n, if i u = 1 then (-d : ℂ) else (d : ℂ)) +
        ∑ p ∈ graphOrderedEdges n G, if i p.1 = i p.2 then (-a : ℂ) else (a : ℂ) := by
  rw [graphPayoffFn_def, inverseDFT_booleanCube_apply,
    ← Finset.sum_subset (Finset.subset_univ (suppModes n G)) (fun j _ hj ↦ by
      rw [graphPayoffSpectrum_eq_zero_of_notMem hj, mul_zero]),
    suppModes, Finset.sum_union (disjoint_vertexModes_edgeModes n G)]
  congr 1
  · rw [vertexModes, Finset.sum_image (fun u _ v _ h ↦ single_injective h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sylvesterHadamard_single_left, graphPayoffSpectrum_single]; split_ifs <;> push_cast <;> ring
  · rw [edgeModes, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq ↦ edgeMode_injective_on_lt
      (mem_graphOrderedEdges p₁ |>.mp hp₁).1 (mem_graphOrderedEdges p₂ |>.mp hp₂).1 heq)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; have hp' := (mem_graphOrderedEdges p).mp hp
    rw [sylvesterHadamard_edgeMode_left hp'.1.ne,
      graphPayoffSpectrum_eq_neg_a G d a hp'.2 (lociEquiv_edgeMode p.1 p.2)]
    split_ifs <;> push_cast <;> ring

private lemma sum_nonDC_graphPayoffSpectrum_pow {n m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d a : ℝ) :
    (∑ j ∈ nonDC n, graphPayoffSpectrum n G d a j ^ m) =
      (n : ℂ) * (d : ℂ) ^ m + ((graphOrderedEdges n G).card : ℂ) * (-a : ℂ) ^ m := by
  have hsub : suppModes n G ⊆ nonDC n :=
    fun j hj ↦ (mem_nonDC j).mpr fun h0 ↦ zero_notMem_suppModes n G (h0 ▸ hj)
  have hv : ∑ j ∈ vertexModes n, graphPayoffSpectrum n G d a j ^ m = (n : ℂ) * (d : ℂ) ^ m := by
    rw [Finset.sum_congr rfl (fun j hj ↦
        congrArg (· ^ m) (graphPayoffSpectrum_eq_d G d a ((mem_vertexModes_iff j).mp hj))),
      Finset.sum_const, card_vertexModes, nsmul_eq_mul]
  have he : ∑ j ∈ edgeModes n G, graphPayoffSpectrum n G d a j ^ m =
      ((graphOrderedEdges n G).card : ℂ) * (-a : ℂ) ^ m := by
    rw [Finset.sum_congr rfl (fun j hj ↦ by
        rcases (mem_edgeModes_iff j).mp hj with ⟨u, v, ha, hl⟩
        rw [graphPayoffSpectrum_eq_neg_a G d a ha hl]),
      Finset.sum_const, card_edgeModes, nsmul_eq_mul]
  rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
      rw [graphPayoffSpectrum_eq_zero_of_notMem hj, zero_pow (by omega)]),
    suppModes, Finset.sum_union (disjoint_vertexModes_edgeModes n G), hv, he]

/-- General graph variance formula for `graphPayoffFn n G d a`:
$\sigma^2 = n d^2 + |E(G)| a^2$. -/
theorem variance_graphPayoffFn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) :
    variance (graphPayoffFn n G d a) =
      (n : ℝ) * d ^ 2 + ((graphOrderedEdges n G).card : ℝ) * a ^ 2 := by
  refine Complex.ofReal_injective ?_
  rw [← centralMoment_two_graphPayoffFn,
    (isFourierPair_graphPayoffFn n G d a).centralMoment_two_booleanCube,
    sum_nonDC_graphPayoffSpectrum_pow (by decide : 1 ≤ 2) G d a]; push_cast; ring

private lemma image_orderEmbOfFin {α : Type*} [LinearOrder α] [DecidableEq α] {k : ℕ}
    (A : Finset α) (hk : A.card = k) : Finset.univ.image (⇑(A.orderEmbOfFin hk)) = A := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin A hk]; rfl

private lemma sum_annihStrictTuples_eq_sum_powersetCard {n k : ℕ}
    (S : Finset (BooleanCube n)) (hS0 : (0 : BooleanCube n) ∉ S)
    (g : BooleanCube n → ℂ) (hg : ∀ j ∉ S, g j = 0) :
    (∑ t ∈ annihStrictTuples n k, ∏ i : Fin k, g (t i)) =
      ∑ A ∈ (S.powersetCard k).filter (fun A ↦ ∑ x ∈ A, x = 0), ∏ x ∈ A, g x := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun t ↦ ∀ i, t i ∈ S) _) (fun t _ ht ↦ by
    by_contra hnz; exact ht (Finset.mem_filter.mpr ⟨‹_›, fun i ↦ by
      by_contra hi; exact hnz (Finset.prod_eq_zero (Finset.mem_univ i) (hg (t i) hi))⟩))]
  refine Finset.sum_bij' (fun t _ ↦ Finset.univ.image t)
    (fun A hA ↦ ⇑(A.orderEmbOfFin (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2))
    (fun t ht ↦ ?_) (fun A hA ↦ ?_) (fun t ht ↦ ?_) (fun A hA ↦ ?_) (fun t ht ↦ ?_)
  · have htf := Finset.mem_filter.mp ht; have ht0 := (mem_annihStrictTuples t).mp htf.1
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨fun x hx ↦ let ⟨i, _, h⟩ := Finset.mem_image.mp hx; h ▸ htf.2 i,
        by rw [Finset.card_image_of_injective _ ht0.2.1.injective, Finset.card_fin]⟩,
      by rw [Finset.sum_image (fun a _ b _ h ↦ ht0.2.1.injective h), ht0.2.2]⟩
  · have hAf := Finset.mem_filter.mp hA; have hAp := Finset.mem_powersetCard.mp hAf.1
    rw [Finset.mem_filter, mem_annihStrictTuples]
    refine ⟨⟨fun i hi ↦ hS0 (hAp.1 (hi ▸ A.orderEmbOfFin_mem hAp.2 i)),
      (A.orderEmbOfFin hAp.2).strictMono, ?_⟩, fun i ↦ hAp.1 (A.orderEmbOfFin_mem hAp.2 i)⟩
    rw [← Finset.sum_image (f := fun x : BooleanCube n ↦ x)
      (fun a _ b _ h ↦ (A.orderEmbOfFin hAp.2).injective h)]
    simpa [image_orderEmbOfFin A hAp.2] using hAf.2
  · have ht0 := (mem_annihStrictTuples t).mp (Finset.mem_filter.mp ht).1
    exact (Finset.orderEmbOfFin_unique
      (by rw [Finset.card_image_of_injective _ ht0.2.1.injective, Finset.card_fin])
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) ht0.2.1).symm
  · convert image_orderEmbOfFin A (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  · have ht0 := (mem_annihStrictTuples t).mp (Finset.mem_filter.mp ht).1
    exact (Finset.prod_image (fun a _ b _ h ↦ ht0.2.1.injective h)).symm

private lemma suppModes_partition {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (BooleanCube n)} (hA : A ⊆ suppModes n G) :
    (A ∩ vertexModes n) ∪ (A ∩ edgeModes n G) = A ∧
      Disjoint (A ∩ vertexModes n) (A ∩ edgeModes n G) :=
  ⟨by rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.mpr hA,
    (disjoint_vertexModes_edgeModes n G).mono Finset.inter_subset_right Finset.inter_subset_right⟩

private lemma mem_of_inter_eq_pair {α : Type*} [DecidableEq α] {A B : Finset α} {x y : α}
    (h : A ∩ B = {x, y}) : x ∈ B ∧ y ∈ B :=
  ⟨(Finset.mem_inter.mp (h ▸ Finset.mem_insert_self _ _)).2,
    (Finset.mem_inter.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2⟩

private lemma subset_edgeModes_of_inter_eq_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Finset (BooleanCube n)} (hA : A ⊆ suppModes n G)
    (h0 : (A ∩ vertexModes n).card = 0) : A ⊆ edgeModes n G := fun x hx ↦
  (Finset.mem_union.mp (hA hx)).elim
    (fun hv ↦ absurd (Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hv⟩⟩) (by omega)) id

private lemma annih_subset_parity {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Finset (BooleanCube n)} (hA : A ⊆ suppModes n G) (hsum : ∑ x ∈ A, x = 0) :
    Even (A ∩ vertexModes n).card ∧
      (A ∩ vertexModes n).card + (A ∩ edgeModes n G).card = A.card := by
  rcases suppModes_partition hA with ⟨hunion, hdisj⟩
  have hev := even_sum_interactionDeg_of_sum_eq_zero A id hsum; dsimp only [id_eq] at hev
  have hdeg : ∑ x ∈ A, interactionDeg x =
      (A ∩ vertexModes n).card + 2 * (A ∩ edgeModes n G).card := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun x hx ↦ (mem_vertexModes_iff x).mp (Finset.mem_inter.mp hx).2),
      Finset.sum_congr rfl
        (fun x hx ↦ interactionDeg_of_mem_edgeModes (Finset.mem_inter.mp hx).2)]
    simp [mul_comm]
  rw [hdeg] at hev
  exact ⟨(Nat.even_add.mp hev).mpr (even_two_mul _),
    by rw [← Finset.card_union_of_disjoint hdisj, hunion]⟩

private lemma sum_annihStrict_split {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) (hk : ∀ A ∈ ((suppModes n G).powersetCard k).filter (fun A ↦ ∑ x ∈ A, x = 0),
      (A ∩ vertexModes n).card = 2 ∨ (A ∩ vertexModes n).card = 0) :
    (∑ t ∈ annihStrictTuples n k, ∏ i : Fin k, graphPayoffSpectrum n G d a (t i)) =
      (∑ A ∈ ((suppModes n G).powersetCard k).filter
          (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 2),
        ∏ x ∈ A, graphPayoffSpectrum n G d a x) +
      (∑ A ∈ ((suppModes n G).powersetCard k).filter
          (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 0),
        ∏ x ∈ A, graphPayoffSpectrum n G d a x) := by
  rw [sum_annihStrictTuples_eq_sum_powersetCard (suppModes n G) (zero_notMem_suppModes n G)
    (graphPayoffSpectrum n G d a) fun _ hj ↦ graphPayoffSpectrum_eq_zero_of_notMem hj,
    ← Finset.sum_filter_add_sum_filter_not
      (((suppModes n G).powersetCard k).filter (fun A ↦ ∑ x ∈ A, x = 0))
      (fun A ↦ (A ∩ vertexModes n).card = 2)]
  congr 1
  · refine Finset.sum_congr (by ext A; simp only [Finset.mem_filter]; tauto) fun _ _ ↦ rfl
  · refine Finset.sum_congr (by
      ext A; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hA, hn2⟩ ↦ ⟨hA.1, hA.2, (hk A (Finset.mem_filter.mpr hA)).resolve_left hn2⟩,
        fun ⟨h1, h2, h0⟩ ↦ ⟨⟨h1, h2⟩, by omega⟩⟩) fun _ _ ↦ rfl

private lemma sum_image_symm_loci_eq_zero {n : ℕ} (F : Finset (Finset (Fin n)))
    (heven : ∀ u : Fin n, Even (F.filter fun P ↦ u ∈ P).card) :
    ∑ x ∈ F.image (lociEquiv n).symm, x = 0 := by
  rw [sum_eq_zero_iff_even_card_loci]; intro u
  have heq : ((F.image (lociEquiv n).symm).filter fun x ↦ u ∈ lociEquiv n x).card =
      (F.filter fun P ↦ u ∈ P).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (lociEquiv n).symm.injective]
    congr 1; ext P; simp [(lociEquiv n).apply_symm_apply]
  exact heq ▸ heven u

private lemma image_symm_loci_disjoint_vertexModes {n : ℕ} (F : Finset (Finset (Fin n)))
    (h2 : ∀ P ∈ F, P.card = 2) : F.image (lociEquiv n).symm ∩ vertexModes n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; have hx' := Finset.mem_inter.mp hx
  rcases Finset.mem_image.mp hx'.1 with ⟨P, hP, rfl⟩
  have hd := (mem_vertexModes_iff _).mp hx'.2
  rw [interactionDeg_def, (lociEquiv n).apply_symm_apply, h2 P hP] at hd; omega

private lemma pair_symmDiff_pair_eq_pair {n : ℕ} {e₁ e₂ P : Finset (Fin n)}
    (h1 : e₁.card = 2) (h2 : e₂.card = 2) (hP : P.card = 2) (hsym : e₁ ∆ e₂ = P) :
    ∃ w a b : Fin n, a ≠ b ∧ w ≠ a ∧ w ≠ b ∧ P = {a, b} ∧ e₁ = {w, a} ∧ e₂ = {w, b} := by
  have hinter : (e₁ ∩ e₂).card = 1 := by
    have hsd : (e₁ ∆ e₂).card = (e₁ \ e₂).card + (e₂ \ e₁).card := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have ha := Finset.card_sdiff_add_card_inter e₁ e₂
    have hb := Finset.card_sdiff_add_card_inter e₂ e₁
    rw [Finset.inter_comm] at hb; rw [hsym, hP] at hsd; omega
  rcases Finset.card_eq_one.mp hinter with ⟨w, hw⟩
  have hw1 : w ∈ e₁ := (Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)).1
  have hw2 : w ∈ e₂ := (Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)).2
  rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hw1, h1]) with ⟨a, ha⟩
  rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hw2, h2]) with ⟨b, hb⟩
  have hwa : w ≠ a := fun h ↦ Finset.notMem_erase w e₁ (by rw [ha, h]; simp)
  have hwb : w ≠ b := fun h ↦ Finset.notMem_erase w e₂ (by rw [hb, h]; simp)
  have he1 : e₁ = {w, a} := by rw [← Finset.insert_erase hw1, ha]
  have he2 : e₂ = {w, b} := by rw [← Finset.insert_erase hw2, hb]
  have hab : a ≠ b := fun h ↦ by rw [he1, he2, h, symmDiff_self] at hsym; simp [← hsym] at hP
  refine ⟨w, a, b, hab, hwa, hwb, ?_, he1, he2⟩
  rw [← hsym, he1, he2]; ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (⟨rfl | rfl, h⟩ | ⟨rfl | rfl, h⟩) <;> simp_all,
    by rintro (rfl | rfl); exacts [Or.inl ⟨Or.inr rfl, by simp [hwa.symm, hab]⟩,
      Or.inr ⟨Or.inr rfl, by simp [hwb.symm, hab.symm]⟩]⟩

private lemma pair_of_loci_symmDiff_empty {n : ℕ} {e₁ e₂ e₃ : Finset (Fin n)}
    (h1 : e₁.card = 2) (h2 : e₂.card = 2) (h3 : e₃.card = 2) (hsym : e₁ ∆ e₂ ∆ e₃ = ∅) :
    (e₁ ∪ e₂ ∪ e₃).card = 3 ∧
      ∀ a ∈ e₁ ∪ e₂ ∪ e₃, ∀ b ∈ e₁ ∪ e₂ ∪ e₃, a ≠ b →
        ({a, b} : Finset (Fin n)) = e₁ ∨ ({a, b} : Finset (Fin n)) = e₂ ∨
          ({a, b} : Finset (Fin n)) = e₃ := by
  rcases pair_symmDiff_pair_eq_pair h1 h2 h3 (Finset.symmDiff_eq_empty.mp hsym) with
    ⟨v, u, w, huw, hvu, hvw, he3, he1, he2⟩
  have hunion : e₁ ∪ e₂ ∪ e₃ = {u, v, w} := by
    rw [he1, he2, he3]; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  refine ⟨by rw [hunion, Finset.card_insert_of_notMem (by simp [hvu.symm, huw]),
    Finset.card_pair hvw], fun a ha b hb hab ↦ ?_⟩
  rw [hunion] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rw [he1, he2, he3]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | simp [Finset.pair_comm]

private lemma sum_annih3_barbell {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) :
    (∑ A ∈ ((suppModes n G).powersetCard 3).filter
        (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 2),
      ∏ x ∈ A, graphPayoffSpectrum n G d a x) =
      -((graphOrderedEdges n G).card : ℂ) * (d : ℂ) ^ 2 * (a : ℂ) := by
  let mkB : Fin n × Fin n → Finset (BooleanCube n) := fun p ↦
    {Pi.single p.1 (1 : ZMod 2), Pi.single p.2 1, edgeMode p.1 p.2}
  have hV : ∀ {u v : Fin n}, u ≠ v →
      mkB (u, v) ∩ vertexModes n = {Pi.single u (1 : ZMod 2), Pi.single v 1} := fun {u v} huv ↦ by
    ext x; simp only [mkB, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      mem_vertexModes_iff]
    refine ⟨fun ⟨hx, hd⟩ ↦ ?_, by rintro (rfl | rfl); exacts
      [⟨Or.inl rfl, interactionDeg_single u⟩, ⟨Or.inr (Or.inl rfl), interactionDeg_single v⟩]⟩
    rcases hx with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr rfl,
      by rw [interactionDeg_def, lociEquiv_edgeMode, Finset.card_pair huv] at hd; omega]
  have hbij : (∑ A ∈ ((suppModes n G).powersetCard 3).filter
        (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 2),
      ∏ x ∈ A, graphPayoffSpectrum n G d a x) =
      ∑ p ∈ graphOrderedEdges n G, ∏ x ∈ mkB p, graphPayoffSpectrum n G d a x := by
    symm; refine Finset.sum_bij (fun p _ ↦ mkB p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp; have hp' := (mem_graphOrderedEdges p).mp hp; have huv := hp'.1.ne
      have h12 := single_injective.ne huv
      have h1e : Pi.single p.1 (1 : ZMod 2) ≠ edgeMode p.1 p.2 := single_ne_edgeMode huv
      have h2e : Pi.single p.2 (1 : ZMod 2) ≠ edgeMode p.1 p.2 := single_ne_edgeMode huv
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, ?_, ?_⟩
      · simp only [mkB, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [Finset.mem_union_left _ (single_mem_vertexModes _),
          Finset.mem_union_left _ (single_mem_vertexModes _),
          Finset.mem_union_right _ (edgeMode_mem_edgeModes hp'.2)]
      · dsimp only [mkB]
        rw [Finset.card_insert_of_notMem (by simp [h12, h1e]), Finset.card_pair h2e]
      · dsimp only [mkB]; rw [Finset.sum_insert (by simp [h12, h1e]), Finset.sum_pair h2e,
          edgeMode_eq_single_add huv, ← add_assoc, two_nsmul_eq_zero]
      · rw [hV huv, Finset.card_pair h12]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := ((mem_graphOrderedEdges p₁).mp hp₁).1
      have h2 := ((mem_graphOrderedEdges p₂).mp hp₂).1
      have hbi := congr_arg (fun S ↦ (S ∩ vertexModes n).biUnion (lociEquiv n)) heq
      have hb : ∀ u v : Fin n, u ≠ v →
          (mkB (u, v) ∩ vertexModes n).biUnion (lociEquiv n) = {u, v} := fun u v huv ↦ by
        rw [hV huv]; ext x; simp [lociEquiv_single]
      rw [hb p₁.1 p₁.2 h1.ne, hb p₂.1 p₂.2 h2.ne] at hbi; exact lt_pair_eq_imp h1 h2 hbi
    · intro A hA; have hAf := Finset.mem_filter.mp hA; have hAp := Finset.mem_powersetCard.mp hAf.1
      rcases Finset.card_eq_two.mp hAf.2.2 with ⟨x, y, hxy, hA1⟩
      have ⟨hxV, hyV⟩ := mem_of_inter_eq_pair hA1
      rcases (interactionDeg_eq_one_iff x).mp ((mem_vertexModes_iff x).mp hxV) with ⟨u, rfl⟩
      rcases (interactionDeg_eq_one_iff y).mp ((mem_vertexModes_iff y).mp hyV) with ⟨v, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (congrArg (fun t ↦ Pi.single t (1 : ZMod 2)) h)
      have hc_edge : (A ∩ edgeModes n G).card = 1 := by
        have hpar := annih_subset_parity hAp.1 hAf.2.1; rw [hAf.2.2, hAp.2] at hpar; omega
      rcases Finset.card_eq_one.mp hc_edge with ⟨z, hA2⟩
      have hzE : z ∈ edgeModes n G := (Finset.mem_inter.mp (hA2 ▸ Finset.mem_singleton_self _)).2
      have hAeq : A = {Pi.single u (1 : ZMod 2), Pi.single v 1, z} := by
        rw [← (suppModes_partition hAp.1).1, hA1, hA2, Finset.insert_union, Finset.singleton_union]
      have hd := Finset.disjoint_left.mp (disjoint_vertexModes_edgeModes n G)
      have hxz : Pi.single u (1 : ZMod 2) ≠ z := fun h ↦ hd (h ▸ hxV) hzE
      have hyz : Pi.single v (1 : ZMod 2) ≠ z := fun h ↦ hd (h ▸ hyV) hzE
      have hsum := hAf.2.1
      rw [hAeq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, ← add_assoc] at hsum
      have hz_eq : z = edgeMode u v := by
        rw [edgeMode_eq_single_add huv]; exact (booleanCube_eq_of_add_eq_zero hsum).symm
      have hadj_uv : G.Adj u v := adj_of_edgeMode_mem (hz_eq ▸ hzE) (lociEquiv_edgeMode u v)
      rcases huv.lt_or_gt with huv' | hvu'
      · exact ⟨(u, v), (mem_graphOrderedEdges _).mpr ⟨huv', hadj_uv⟩,
          by dsimp only [mkB]; rw [hAeq, hz_eq]⟩
      · refine ⟨(v, u), (mem_graphOrderedEdges _).mpr ⟨hvu', hadj_uv.symm⟩, ?_⟩
        have he : edgeMode v u = edgeMode u v := (lociEquiv n).injective
          (by rw [lociEquiv_edgeMode, lociEquiv_edgeMode, Finset.pair_comm])
        dsimp only [mkB]; rw [hAeq, hz_eq, he, Finset.insert_comm]
  have hterm : ∀ p ∈ graphOrderedEdges n G,
      ∏ x ∈ mkB p, graphPayoffSpectrum n G d a x = -(d : ℂ) ^ 2 * (a : ℂ) := fun p hp ↦ by
    have hp' := (mem_graphOrderedEdges p).mp hp; have huv := hp'.1.ne; dsimp only [mkB]
    rw [Finset.prod_insert (by simp [single_injective.ne huv, single_ne_edgeMode huv]),
      Finset.prod_pair (single_ne_edgeMode huv), graphPayoffSpectrum_single,
      graphPayoffSpectrum_single,
      graphPayoffSpectrum_eq_neg_a G d a hp'.2 (lociEquiv_edgeMode p.1 p.2)]; ring
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_annih3_triangle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) :
    (∑ A ∈ ((suppModes n G).powersetCard 3).filter
        (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 0),
      ∏ x ∈ A, graphPayoffSpectrum n G d a x) =
      -((graphTriangles n G).card : ℂ) * (a : ℂ) ^ 3 := by
  let mkT : Finset (Fin n) → Finset (BooleanCube n) := fun T ↦
    (T.powersetCard 2).image (lociEquiv n).symm
  have hmkT_card : ∀ T : Finset (Fin n), T.card = 3 → (mkT T).card = 3 := fun T hTc ↦ by
    dsimp only [mkT]; rw [Finset.card_image_of_injective _ (lociEquiv n).symm.injective,
      Finset.card_powersetCard, hTc]; decide
  have hbij : (∑ A ∈ ((suppModes n G).powersetCard 3).filter
        (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 0),
      ∏ x ∈ A, graphPayoffSpectrum n G d a x) =
      ∑ T ∈ graphTriangles n G, ∏ x ∈ mkT T, graphPayoffSpectrum n G d a x := by
    symm; refine Finset.sum_bij (fun T _ ↦ mkT T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro T hT; have hT' := (mem_graphTriangles T).mp hT
      have hsub : mkT T ⊆ suppModes n G := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
        have hPp := Finset.mem_powersetCard.mp hP
        rcases Finset.card_eq_two.mp hPp.2 with ⟨u, v, huv, rfl⟩
        exact Finset.mem_union_right _ ((mem_edgeModes_iff _).mpr ⟨u, v,
          hT'.2 u (hPp.1 (by simp)) v (hPp.1 (by simp)) huv, (lociEquiv n).apply_symm_apply _⟩)
      have hsum : ∑ x ∈ mkT T, x = 0 := by
        rcases Finset.card_eq_three.mp hT'.1 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
        have h12 : ({x, y} : Finset (Fin n)) ≠ {x, z} :=
          fun h ↦ (by simp [hxy.symm, hyz] : y ∉ ({x, z} : Finset (Fin n))) (h ▸ by simp)
        have h13 : ({x, y} : Finset (Fin n)) ≠ {y, z} := pair_ne_of_notMem (by simp [hxy, hxz])
        have h23 : ({x, z} : Finset (Fin n)) ≠ {y, z} := pair_ne_of_notMem (by simp [hxy, hxz])
        have hP3 : ({x, y, z} : Finset (Fin n)).powersetCard 2 = {{x, y}, {x, z}, {y, z}} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
              Finset.mem_powersetCard]
            exact ⟨⟨by simp, Finset.card_pair hxy⟩, ⟨by simp, Finset.card_pair hxz⟩,
              by simp, Finset.card_pair hyz⟩
          · rw [Finset.card_powersetCard, Finset.card_insert_of_notMem (by simp [hxy, hxz]),
              Finset.card_pair hyz, Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_pair h23]; decide
        dsimp only [mkT]; rw [Finset.sum_image (fun _ _ _ _ h ↦ (lociEquiv n).symm.injective h),
          hP3, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
        change edgeMode x y + (edgeMode x z + edgeMode y z) = 0
        rw [edgeMode_eq_single_add hxy, edgeMode_eq_single_add hxz, edgeMode_eq_single_add hyz]
        abel_nf; simp [booleanCube_two_eq_zero]
      have hdisj := image_symm_loci_disjoint_vertexModes (T.powersetCard 2)
        fun _ hP ↦ (Finset.mem_powersetCard.mp hP).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hmkT_card T hT'.1⟩,
        hsum, by rw [show mkT T ∩ vertexModes n = ∅ from hdisj, Finset.card_empty]⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hpow := Finset.image_injective (lociEquiv n).symm.injective heq
      refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_)
        (by rw [((mem_graphTriangles T₁).mp hT₁).1, ((mem_graphTriangles T₂).mp hT₂).1])
      rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu,
        ((mem_graphTriangles T₁).mp hT₁).1]; omega : 0 < (T₁.erase u).card) with ⟨v, hv⟩
      exact (Finset.mem_powersetCard.mp (hpow ▸ Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr
          (Finset.mem_erase.mp hv).2⟩, Finset.card_pair (Finset.mem_erase.mp hv).1.symm⟩)).1
        (Finset.mem_insert_self _ _)
    · intro A hA; have hAf := Finset.mem_filter.mp hA; have hAp := Finset.mem_powersetCard.mp hAf.1
      have hAE := subset_edgeModes_of_inter_eq_zero hAp.1 hAf.2.2
      rcases Finset.card_eq_three.mp hAp.2 with ⟨x₁, x₂, x₃, h12, h13, h23, hAeq⟩
      have hx1E : x₁ ∈ edgeModes n G := hAE (hAeq ▸ by simp)
      have hx2E : x₂ ∈ edgeModes n G := hAE (hAeq ▸ by simp)
      have hx3E : x₃ ∈ edgeModes n G := hAE (hAeq ▸ by simp)
      have hsum : x₁ + x₂ + x₃ = 0 := by
        have h0 := hAf.2.1
        rwa [hAeq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, ← add_assoc] at h0
      have hsym : lociEquiv n x₁ ∆ lociEquiv n x₂ ∆ lociEquiv n x₃ = ∅ := by
        rw [← lociEquiv_add, ← lociEquiv_add, hsum, lociEquiv_zero]
      rcases pair_of_loci_symmDiff_empty (card_loci_of_mem_edgeModes hx1E)
        (card_loci_of_mem_edgeModes hx2E) (card_loci_of_mem_edgeModes hx3E) hsym with
        ⟨huc, hadj_all⟩
      refine ⟨lociEquiv n x₁ ∪ lociEquiv n x₂ ∪ lociEquiv n x₃,
        (mem_graphTriangles _).mpr ⟨huc, fun u hu v hv huv ↦ by
          rcases hadj_all u hu v hv huv with h | h | h
          exacts [adj_of_edgeMode_mem hx1E h.symm, adj_of_edgeMode_mem hx2E h.symm,
            adj_of_edgeMode_mem hx3E h.symm]⟩,
        (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hmkT_card _ huc, hAp.2])).symm⟩
      refine Finset.mem_image.mpr ⟨lociEquiv n x, Finset.mem_powersetCard.mpr
        ⟨?_, card_loci_of_mem_edgeModes (hAE hx)⟩, (lociEquiv n).symm_apply_apply x⟩
      rw [hAeq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [Finset.subset_union_left.trans Finset.subset_union_left,
        Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right]
  have hterm : ∀ T ∈ graphTriangles n G,
      ∏ x ∈ mkT T, graphPayoffSpectrum n G d a x = -((a : ℂ) ^ 3) := fun T hT ↦ by
    have hT' := (mem_graphTriangles T).mp hT
    have hp : ∀ x ∈ mkT T, graphPayoffSpectrum n G d a x = (-a : ℂ) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
      have hPp := Finset.mem_powersetCard.mp hP
      rcases Finset.card_eq_two.mp hPp.2 with ⟨u, v, huv, rfl⟩
      exact graphPayoffSpectrum_pair G d a (hT'.2 u (hPp.1 (by simp)) v (hPp.1 (by simp)) huv)
    rw [Finset.prod_congr rfl hp, Finset.prod_const, hmkT_card T hT'.1]; ring
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring

/-- General graph third central moment formula for `graphPayoffFn n G d a`:
$\mu_3 = -6 |E(G)| d^2 a - 6 T(G) a^3$, where $T(G) = |\mathrm{graphTriangles}\ n\ G|$. -/
theorem centralMoment_three_graphPayoffFn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) :
    centralMoment 3 (graphPayoffFn n G d a) =
      ((-6 * ((graphOrderedEdges n G).card : ℝ) * d ^ 2 * a -
        6 * ((graphTriangles n G).card : ℝ) * a ^ 3 : ℝ) : ℂ) := by
  have hprod : ∀ t ∈ annihStrictTuples n 3,
      graphPayoffSpectrum n G d a (t 0) * graphPayoffSpectrum n G d a (t 1) *
        graphPayoffSpectrum n G d a (t 2) = ∏ i : Fin 3, graphPayoffSpectrum n G d a (t i) :=
    fun t _ ↦ by rw [Fin.prod_univ_three, mul_assoc]
  rw [(isFourierPair_graphPayoffFn n G d a).centralMoment_three_booleanCube,
    Finset.sum_congr rfl hprod, sum_annihStrict_split G d a (fun A hA ↦ by
      have hAf := Finset.mem_filter.mp hA; have hAp := Finset.mem_powersetCard.mp hAf.1
      have hpar := annih_subset_parity hAp.1 hAf.2; rw [hAp.2] at hpar
      rcases hpar.1 with ⟨k, hk⟩; omega),
    sum_annih3_barbell, sum_annih3_triangle]; push_cast; ring

theorem centralMoment_three_graphPayoffFn_of_triangleFree {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (htf : graphTriangles n G = ∅) (d a : ℝ) :
    centralMoment 3 (graphPayoffFn n G d a) =
      ((-6 * ((graphOrderedEdges n G).card : ℝ) * d ^ 2 * a : ℝ) : ℂ) := by
  rw [centralMoment_three_graphPayoffFn, htf, Finset.card_empty]; simp

private lemma annih4_all_vertex_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Finset (BooleanCube n)} (hA : A ∈ ((suppModes n G).powersetCard 4).filter
      (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 4)) : False := by
  have hAf := Finset.mem_filter.mp hA; have hAp := Finset.mem_powersetCard.mp hAf.1
  have hinter : A ∩ vertexModes n = A :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hAf.2.2, hAp.2])
  have hAV : A ⊆ vertexModes n := hinter ▸ Finset.inter_subset_right
  rcases Finset.card_pos.mp (by rw [hAp.2]; decide : 0 < A.card) with ⟨x, hxA⟩
  rcases (interactionDeg_eq_one_iff x).mp ((mem_vertexModes_iff x).mp (hAV hxA)) with ⟨u, rfl⟩
  have hfilt : A.filter (fun y ↦ u ∈ lociEquiv n y) = {Pi.single u (1 : ZMod 2)} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hyA, huy⟩ ↦ ?_, fun h ↦ h ▸ ⟨hxA, by simp [lociEquiv_single]⟩⟩
    rcases (interactionDeg_eq_one_iff y).mp ((mem_vertexModes_iff y).mp (hAV hyA)) with ⟨v, rfl⟩
    rw [lociEquiv_single, Finset.mem_singleton] at huy; rw [huy]
  have hev := (sum_eq_zero_iff_even_card_loci A (fun x ↦ x)).mp hAf.2.1 u
  rw [hfilt, Finset.card_singleton] at hev; exact absurd hev (by decide)

private def mkWedge {n : ℕ} (z : Σ _ : Fin n, Finset (Fin n)) : Finset (BooleanCube n) :=
  z.2.image (fun u ↦ Pi.single u (1 : ZMod 2)) ∪ z.2.image (fun u ↦ edgeMode u z.1)

private lemma mem_wedge_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w u v : Fin n} (h : ({u, v} : Finset (Fin n)) ⊆ G.neighborFinset w) :
    G.Adj w u ∧ G.Adj w v :=
  ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (h (Finset.mem_insert_self _ _)),
    (SimpleGraph.mem_neighborFinset _ _ _).mp (h (by simp))⟩

private lemma mkWedge_mem {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w u v : Fin n} (huv : u ≠ v) (hadju : G.Adj w u) (hadjv : G.Adj w v) (d a : ℝ) :
    mkWedge ⟨w, {u, v}⟩ ⊆ suppModes n G ∧ (mkWedge ⟨w, {u, v}⟩).card = 4 ∧
      ∑ x ∈ mkWedge ⟨w, {u, v}⟩, x = 0 ∧ (mkWedge ⟨w, {u, v}⟩ ∩ vertexModes n).card = 2 ∧
      (mkWedge ⟨w, {u, v}⟩ ∩ vertexModes n).biUnion (lociEquiv n) = {u, v} ∧
      ((mkWedge ⟨w, {u, v}⟩ ∩ edgeModes n G).biUnion (lociEquiv n)) \ {u, v} = {w} ∧
      ∏ x ∈ mkWedge ⟨w, {u, v}⟩, graphPayoffSpectrum n G d a x = (d : ℂ) ^ 2 * a ^ 2 := by
  have hwu := G.ne_of_adj hadju; have hwv := G.ne_of_adj hadjv
  have hx12 := single_injective.ne huv; have hy12 := edgeMode_pair_ne huv hwu hwv
  have hmk : mkWedge ⟨w, {u, v}⟩ =
      {Pi.single u (1 : ZMod 2), Pi.single v 1} ∪ {edgeMode u w, edgeMode v w} := by
    simp [mkWedge]
  have hVsub : ({Pi.single u (1 : ZMod 2), Pi.single v 1} : Finset (BooleanCube n)) ⊆
      vertexModes n := Finset.insert_subset_iff.mpr
    ⟨single_mem_vertexModes u, Finset.singleton_subset_iff.mpr (single_mem_vertexModes v)⟩
  have hEsub : ({edgeMode u w, edgeMode v w} : Finset (BooleanCube n)) ⊆ edgeModes n G :=
    Finset.insert_subset_iff.mpr ⟨edgeMode_mem_edgeModes hadju.symm,
      Finset.singleton_subset_iff.mpr (edgeMode_mem_edgeModes hadjv.symm)⟩
  have hdisj := (disjoint_vertexModes_edgeModes n G).mono hVsub hEsub
  have hV : mkWedge ⟨w, {u, v}⟩ ∩ vertexModes n = {Pi.single u (1 : ZMod 2), Pi.single v 1} := by
    rw [hmk, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hVsub,
      Finset.disjoint_iff_inter_eq_empty.mp
        ((disjoint_vertexModes_edgeModes n G).symm.mono_left hEsub), Finset.union_empty]
  have hE : mkWedge ⟨w, {u, v}⟩ ∩ edgeModes n G = {edgeMode u w, edgeMode v w} := by
    rw [hmk, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp
      ((disjoint_vertexModes_edgeModes n G).mono_left hVsub), Finset.empty_union,
      Finset.inter_eq_left.mpr hEsub]
  refine ⟨hmk ▸ Finset.union_subset (hVsub.trans Finset.subset_union_left)
      (hEsub.trans Finset.subset_union_right),
    by rw [hmk, Finset.card_union_of_disjoint hdisj,
      Finset.card_pair hx12, Finset.card_pair hy12],
    ?_, by rw [hV, Finset.card_pair hx12], by rw [hV]; ext x; simp [lociEquiv_single], ?_, ?_⟩
  · rw [hmk, Finset.sum_union hdisj, Finset.sum_pair hx12, Finset.sum_pair hy12,
      edgeMode_eq_single_add hwu.symm, edgeMode_eq_single_add hwv.symm]
    abel_nf; simp [booleanCube_two_eq_zero]
  · rw [hE]; ext t; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, lociEquiv_edgeMode]
    exact ⟨by rintro ⟨(rfl | rfl) | (rfl | rfl), hnt⟩ <;> simp_all,
      by rintro rfl; exact ⟨Or.inl (Or.inr rfl), not_or.mpr ⟨hwu, hwv⟩⟩⟩
  · rw [hmk, Finset.prod_union hdisj, Finset.prod_pair hx12, Finset.prod_pair hy12,
      graphPayoffSpectrum_single, graphPayoffSpectrum_single,
      graphPayoffSpectrum_eq_neg_a G d a hadju (by rw [lociEquiv_edgeMode, Finset.pair_comm]),
      graphPayoffSpectrum_eq_neg_a G d a hadjv (by rw [lociEquiv_edgeMode, Finset.pair_comm])]
    ring

private lemma sum_annih4_wedge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) :
    (∑ A ∈ ((suppModes n G).powersetCard 4).filter
        (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 2),
      ∏ x ∈ A, graphPayoffSpectrum n G d a x) =
      ((graphWedges n G).card : ℂ) * (d : ℂ) ^ 2 * (a : ℂ) ^ 2 := by
  have hbij : (∑ A ∈ ((suppModes n G).powersetCard 4).filter
        (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 2),
      ∏ x ∈ A, graphPayoffSpectrum n G d a x) =
      ∑ z ∈ graphWedges n G, ∏ x ∈ mkWedge z, graphPayoffSpectrum n G d a x := by
    symm; refine Finset.sum_bij (fun z _ ↦ mkWedge z) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨w, P⟩ hz; have hz' := (mem_graphWedges ⟨w, P⟩).mp hz
      rcases Finset.card_eq_two.mp hz'.2 with ⟨u, v, huv, rfl⟩
      rcases mem_wedge_adj hz'.1 with ⟨hadju, hadjv⟩
      rcases mkWedge_mem huv hadju hadjv d a with ⟨hsub, hcard, hsum, hcV, _, _, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hsum, hcV⟩
    · intro ⟨w₁, P₁⟩ hz₁ ⟨w₂, P₂⟩ hz₂ heq
      have h1 := (mem_graphWedges ⟨w₁, P₁⟩).mp hz₁; have h2 := (mem_graphWedges ⟨w₂, P₂⟩).mp hz₂
      rcases Finset.card_eq_two.mp h1.2 with ⟨u₁, v₁, huv₁, rfl⟩
      rcases Finset.card_eq_two.mp h2.2 with ⟨u₂, v₂, huv₂, rfl⟩
      rcases mem_wedge_adj h1.1 with ⟨hu₁, hv₁⟩; rcases mem_wedge_adj h2.1 with ⟨hu₂, hv₂⟩
      have m1 := mkWedge_mem huv₁ hu₁ hv₁ d a; have m2 := mkWedge_mem huv₂ hu₂ hv₂ d a
      have hV : ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} := by
        have h' := congr_arg (fun S ↦ (S ∩ vertexModes n).biUnion (lociEquiv n)) heq
        rwa [m1.2.2.2.2.1, m2.2.2.2.2.1] at h'
      have hW : ({w₁} : Finset (Fin n)) = {w₂} := by
        have h' := congr_arg (fun S ↦ ((S ∩ edgeModes n G).biUnion (lociEquiv n)) \ {u₁, v₁}) heq
        rw [m1.2.2.2.2.2.1] at h'; conv_rhs at h' => rw [hV, m2.2.2.2.2.2.1]
        exact h'
      have hw := Finset.singleton_injective hW; subst hw; rw [hV]
    · intro A hA; have hAf := Finset.mem_filter.mp hA; have hAp := Finset.mem_powersetCard.mp hAf.1
      have hc2 : (A ∩ edgeModes n G).card = 2 := by
        have hpar := annih_subset_parity hAp.1 hAf.2.1; rw [hAf.2.2, hAp.2] at hpar; omega
      rcases Finset.card_eq_two.mp hAf.2.2 with ⟨x₁, x₂, hx12, hA1⟩
      rcases Finset.card_eq_two.mp hc2 with ⟨y₁, y₂, hy12, hA2⟩
      have ⟨hx1V, hx2V⟩ := mem_of_inter_eq_pair hA1
      have ⟨hy1E, hy2E⟩ := mem_of_inter_eq_pair hA2
      rcases (interactionDeg_eq_one_iff x₁).mp ((mem_vertexModes_iff x₁).mp hx1V) with ⟨u₁, rfl⟩
      rcases (interactionDeg_eq_one_iff x₂).mp ((mem_vertexModes_iff x₂).mp hx2V) with ⟨u₂, rfl⟩
      have hu12 : u₁ ≠ u₂ := fun h ↦ hx12 (congrArg (fun t ↦ Pi.single t (1 : ZMod 2)) h)
      rcases suppModes_partition hAp.1 with ⟨hunion, hdisj⟩
      have hsum := hAf.2.1
      rw [← hunion, Finset.sum_union hdisj, hA1, hA2, Finset.sum_pair hx12,
        Finset.sum_pair hy12] at hsum
      have hsym : lociEquiv n y₁ ∆ lociEquiv n y₂ = {u₁, u₂} := by
        rw [← lociEquiv_add, (booleanCube_eq_of_add_eq_zero hsum).symm,
          lociEquiv_add, lociEquiv_single, lociEquiv_single]
        ext t; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp,
          by rintro (rfl | rfl); exacts [Or.inl ⟨rfl, hu12⟩, Or.inr ⟨rfl, hu12.symm⟩]⟩
      rcases pair_symmDiff_pair_eq_pair (card_loci_of_mem_edgeModes hy1E)
        (card_loci_of_mem_edgeModes hy2E) (Finset.card_pair hu12) hsym with
        ⟨w, b₁, b₂, hb12, _, _, hPab, he1, he2⟩
      have hAx : A ∩ vertexModes n = {Pi.single b₁ (1 : ZMod 2), Pi.single b₂ 1} := by
        simpa [hA1] using congr_arg (Finset.image fun t : Fin n ↦ Pi.single t (1 : ZMod 2)) hPab
      have hy1_eq : y₁ = edgeMode b₁ w :=
        (lociEquiv n).injective (by rw [he1, lociEquiv_edgeMode, Finset.pair_comm])
      have hy2_eq : y₂ = edgeMode b₂ w :=
        (lociEquiv n).injective (by rw [he2, lociEquiv_edgeMode, Finset.pair_comm])
      refine ⟨⟨w, {b₁, b₂}⟩, (mem_graphWedges ⟨w, {b₁, b₂}⟩).mpr ⟨fun t ht ↦ ?_,
        Finset.card_pair hb12⟩, ?_⟩
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (adj_of_edgeMode_mem hy1E he1)
        · rw [Finset.mem_singleton.mp ht]
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (adj_of_edgeMode_mem hy2E he2)
      · rw [mkWedge, Finset.image_insert, Finset.image_singleton, Finset.image_insert,
          Finset.image_singleton, Finset.insert_union, Finset.singleton_union, ← hunion, hAx, hA2,
          hy1_eq, hy2_eq, Finset.insert_union, Finset.singleton_union]
  have hterm : ∀ z ∈ graphWedges n G,
      ∏ x ∈ mkWedge z, graphPayoffSpectrum n G d a x = (d : ℂ) ^ 2 * (a : ℂ) ^ 2 := by
    rintro ⟨w, P⟩ hz; have hz' := (mem_graphWedges ⟨w, P⟩).mp hz
    rcases Finset.card_eq_two.mp hz'.2 with ⟨u, v, huv, rfl⟩
    rcases mem_wedge_adj hz'.1 with ⟨hadju, hadjv⟩
    exact (mkWedge_mem huv hadju hadjv d a).2.2.2.2.2.2
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring

private lemma sum_annih4_c4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) :
    (∑ A ∈ ((suppModes n G).powersetCard 4).filter
        (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 0),
      ∏ x ∈ A, graphPayoffSpectrum n G d a x) =
      ((graphFourCycles n G).card : ℂ) * (a : ℂ) ^ 4 := by
  have hbij : (∑ A ∈ ((suppModes n G).powersetCard 4).filter
        (fun A ↦ ∑ x ∈ A, x = 0 ∧ (A ∩ vertexModes n).card = 0),
      ∏ x ∈ A, graphPayoffSpectrum n G d a x) =
      ∑ C ∈ graphFourCycles n G, ∏ x ∈ C.image (lociEquiv n).symm,
        graphPayoffSpectrum n G d a x := by
    symm; refine Finset.sum_bij (fun C _ ↦ C.image (lociEquiv n).symm) ?_
      (fun _ _ _ _ h ↦ Finset.image_injective (lociEquiv n).symm.injective h) ?_ (fun _ _ ↦ rfl)
    · intro C hC; have hC' := (mem_graphFourCycles C).mp hC
      have hsub : C.image (lociEquiv n).symm ⊆ suppModes n G := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
        exact Finset.mem_union_right _ ((mem_edgeModes_iff_loci _).mpr
          (by rw [(lociEquiv n).apply_symm_apply]; exact hC'.1 hP))
      have hsum : ∑ x ∈ C.image (lociEquiv n).symm, x = 0 :=
        sum_image_symm_loci_eq_zero _ fun u ↦ by
          by_cases hu : u ∈ C.biUnion id
          · rw [hC'.2.2.2 u hu]; exact even_two
          · have hf : C.filter (fun P ↦ u ∈ P) = ∅ := Finset.filter_eq_empty_iff.mpr
              fun P hP hm ↦ hu (Finset.mem_biUnion.mpr ⟨P, hP, hm⟩)
            rw [hf, Finset.card_empty]; exact Even.zero
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub,
        by rw [Finset.card_image_of_injective _ (lociEquiv n).symm.injective, hC'.2.1]⟩, hsum,
        by rw [image_symm_loci_disjoint_vertexModes C
          fun P hP ↦ ((mem_graphEdgeSets P).mp (hC'.1 hP)).1, Finset.card_empty]⟩
    · intro A hA; have hAf := Finset.mem_filter.mp hA; have hAp := Finset.mem_powersetCard.mp hAf.1
      have hAE := subset_edgeModes_of_inter_eq_zero hAp.1 hAf.2.2
      let C := A.image (lociEquiv n)
      have hCsub : C ⊆ graphEdgeSets n G := fun P hP ↦
        let ⟨x, hx, h⟩ := Finset.mem_image.mp hP; h ▸ (mem_edgeModes_iff_loci x).mp (hAE hx)
      have hCcard : C.card = 4 := by
        rw [Finset.card_image_of_injective _ (lociEquiv n).injective, hAp.2]
      have heven : ∀ u : Fin n, Even (C.filter fun P ↦ u ∈ P).card := fun u ↦ by
        have heq : (C.filter fun P ↦ u ∈ P).card = (A.filter fun x ↦ u ∈ lociEquiv n x).card := by
          dsimp only [C]
          rw [Finset.filter_image, Finset.card_image_of_injective _ (lociEquiv n).injective]
        rw [heq]; simpa using (sum_eq_zero_iff_even_card_loci A (fun x ↦ x)).mp hAf.2.1 u
      let U := C.biUnion id
      have hdc : ∑ u ∈ U, (C.filter fun P ↦ u ∈ P).card = 8 := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc ∑ P ∈ C, ∑ u ∈ U, (if u ∈ P then 1 else 0)
            = ∑ P ∈ C, P.card := Finset.sum_congr rfl fun P hP ↦ by
              dsimp only [U]; rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr
                  (show P ⊆ C.biUnion id from Finset.subset_biUnion_of_mem id hP)]
          _ = ∑ _P ∈ C, 2 :=
              Finset.sum_congr rfl fun P hP ↦ ((mem_graphEdgeSets P).mp (hCsub hP)).1
          _ = 8 := by rw [Finset.sum_const, hCcard, smul_eq_mul]
      have hdeg2 : ∀ u ∈ U, (C.filter fun P ↦ u ∈ P).card = 2 := fun u huU ↦ by
        rcases Finset.mem_biUnion.mp huU with ⟨P₀, hP₀, huP₀⟩; dsimp only [id] at huP₀
        have hpos : 0 < (C.filter fun P ↦ u ∈ P).card :=
          Finset.card_pos.mpr ⟨P₀, Finset.mem_filter.mpr ⟨hP₀, huP₀⟩⟩
        have hlt4 : (C.filter fun P ↦ u ∈ P).card < 4 := by
          by_contra hge
          have heqC : C.filter (fun P ↦ u ∈ P) = C :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          have hP₀2 := ((mem_graphEdgeSets P₀).mp (hCsub hP₀)).1
          rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem huP₀, hP₀2]) with ⟨v, hv⟩
          have hvP₀ : v ∈ P₀ := Finset.mem_of_mem_erase (hv ▸ Finset.mem_singleton_self v)
          have hP₀_eq : P₀ = {u, v} := by rw [← Finset.insert_erase huP₀, hv]
          have hv_filt : C.filter (fun Q ↦ v ∈ Q) = {P₀} := by
            ext Q; simp only [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hQC, hvQ⟩ ↦ ?_, fun h ↦ h ▸ ⟨hP₀, hvP₀⟩⟩
            have huQ : u ∈ Q := by rw [← heqC] at hQC; exact (Finset.mem_filter.mp hQC).2
            exact (Finset.eq_of_subset_of_card_le (fun t ht ↦ by
              rw [hP₀_eq, Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl <;> assumption)
              (by rw [((mem_graphEdgeSets Q).mp (hCsub hQC)).1, hP₀2])).symm
          have hevv := heven v; rw [hv_filt, Finset.card_singleton] at hevv
          exact absurd hevv (by decide)
        rcases heven u with ⟨k, hk⟩; omega
      have hUcard : U.card = 4 := by
        have hs : ∑ u ∈ U, (C.filter fun P ↦ u ∈ P).card = 2 * U.card := by
          rw [Finset.sum_congr rfl fun u hu ↦ hdeg2 u hu, Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      refine ⟨C, (mem_graphFourCycles C).mpr ⟨hCsub, hCcard, hUcard, hdeg2⟩, ?_⟩
      dsimp only [C]; rw [Finset.image_image]; simp
  have hterm : ∀ C ∈ graphFourCycles n G,
      ∏ x ∈ C.image (lociEquiv n).symm, graphPayoffSpectrum n G d a x = (a : ℂ) ^ 4 :=
    fun C hC ↦ by
      have hC' := (mem_graphFourCycles C).mp hC
      have hp : ∀ x ∈ C.image (lociEquiv n).symm,
          graphPayoffSpectrum n G d a x = (-a : ℂ) := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
        rcases ((mem_graphEdgeSets P).mp (hC'.1 hP)).2 with ⟨u, v, hadj, rfl⟩
        exact graphPayoffSpectrum_pair G d a hadj
      rw [Finset.prod_congr rfl hp, Finset.prod_const,
        Finset.card_image_of_injective _ (lociEquiv n).symm.injective, hC'.2.1]; ring
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- General graph fourth central moment formula for `graphPayoffFn n G d a`:
$\mu_4 = 3(n d^2 + |E(G)| a^2)^2 - 2(n d^4 + |E(G)| a^4) + 24 W(G) d^2 a^2 + 24 C_4(G) a^4$,
where $W(G) = |\mathrm{graphWedges}\ n\ G|$ and $C_4(G) = |\mathrm{graphFourCycles}\ n\ G|$. -/
theorem centralMoment_four_graphPayoffFn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d a : ℝ) :
    centralMoment 4 (graphPayoffFn n G d a) =
      ((3 * ((n : ℝ) * d ^ 2 + ((graphOrderedEdges n G).card : ℝ) * a ^ 2) ^ 2 -
        2 * ((n : ℝ) * d ^ 4 + ((graphOrderedEdges n G).card : ℝ) * a ^ 4) +
        24 * ((graphWedges n G).card : ℝ) * d ^ 2 * a ^ 2 +
        24 * ((graphFourCycles n G).card : ℝ) * a ^ 4 : ℝ) : ℂ) := by
  have hrec : centralMoment 4 (graphPayoffFn n G d a) =
      3 * centralMoment 2 (graphPayoffFn n G d a) ^ 2 -
        2 * ∑ j ∈ nonDC n, graphPayoffSpectrum n G d a j ^ 4 +
        24 * ∑ t ∈ annihStrictTuples n 4, ∏ i : Fin 4, graphPayoffSpectrum n G d a (t i) := by
    have h4 := (isFourierPair_graphPayoffFn n G d a).centralMoment_four_eq_mu2_sq_add
    have hsq := sum_nonDC_sq_sq (graphPayoffSpectrum n G d a)
    rw [← (isFourierPair_graphPayoffFn n G d a).centralMoment_two_booleanCube] at hsq
    have hprod : ∀ t ∈ annihStrictTuples n 4,
        graphPayoffSpectrum n G d a (t 0) * graphPayoffSpectrum n G d a (t 1) *
          graphPayoffSpectrum n G d a (t 2) * graphPayoffSpectrum n G d a (t 3) =
          ∏ i : Fin 4, graphPayoffSpectrum n G d a (t i) :=
      fun t _ ↦ by rw [Fin.prod_univ_four]
    rw [Finset.sum_congr rfl hprod] at h4; linear_combination h4 - 2 * hsq
  have hannih4 :
      (∑ t ∈ annihStrictTuples n 4, ∏ i : Fin 4, graphPayoffSpectrum n G d a (t i)) =
      ((graphWedges n G).card : ℂ) * (d : ℂ) ^ 2 * (a : ℂ) ^ 2 +
        ((graphFourCycles n G).card : ℂ) * (a : ℂ) ^ 4 := by
    rw [sum_annihStrict_split G d a (fun A hA ↦ by
        have hAf := Finset.mem_filter.mp hA; have hAp := Finset.mem_powersetCard.mp hAf.1
        have hpar := annih_subset_parity hAp.1 hAf.2; rw [hAp.2] at hpar
        rcases hpar.1 with ⟨k, hk⟩
        rcases (by omega : (A ∩ vertexModes n).card = 4 ∨ (A ∩ vertexModes n).card = 2 ∨
            (A ∩ vertexModes n).card = 0) with h4 | h2 | h0
        · exact absurd (Finset.mem_filter.mpr ⟨hAf.1, hAf.2, h4⟩) (annih4_all_vertex_empty G)
        · exact Or.inl h2
        · exact Or.inr h0),
      sum_annih4_wedge, sum_annih4_c4]
  rw [hrec, centralMoment_two_graphPayoffFn, variance_graphPayoffFn,
    sum_nonDC_graphPayoffSpectrum_pow (by decide : 1 ≤ 4) G d a, hannih4]; push_cast; ring

end GraphSupportAndPrimal

end Papers.arxiv_2605_02248

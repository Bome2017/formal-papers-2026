module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, "Non-Adaptive Learning of Sparse
   Erdős--Rényi Graphs via Affine Splitting", arXiv:2609.33704 (v1),
   https://arxiv.org/abs/2609.33704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33704.AffineDesign
public import Papers.arxiv_2609_33704.Decoder
public import Papers.arxiv_2609_33704.Hierarchy

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.Basic

/-!
# One-Stage Survival and Separation Event Bounds (`arXiv:2609.33704v1`)

Formalization of the single-stage survival probability and separation event bounds from Hoang Ta,
*Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting* (`arXiv:2609.33704v1`),
under standard Lean axioms:

1. **Stage query outcome, retention event, and conditional collision positivity**:
   `stageQueryOutcome`, `retentionEvent`, `stageRetainsPair_iff_mem_retentionEvent`,
   `retentionInd`, `retentionProb`, and `condCollisionPosProb`, together with invariance of
   `condCollisionPosProb` across collision grid points (`condCollisionPosProb_eq`), the
   decomposition `retentionProb_eq`, and the comparison `condCollisionPosProb_le_retentionProb`.
2. **One-stage survival bound**: `condCollisionPosProb_le` and `retentionProb_le_one_div_24`,
   showing that every non-defective pair survives a stage with probability at most `1 / 24`.
3. **Separation event and bad-event bound**: `separationEvent` and
   `prob_compl_separationEvent_le`, bounding the complement probability by
   `(3 + #(symmDiff e.toFinset f.toFinset)) / p ≤ 7 / p`.

## Main declarations

- `Papers.arxiv_2609_33704.stageQueryOutcome`, `Papers.arxiv_2609_33704.retentionEvent`,
  `Papers.arxiv_2609_33704.stageRetainsPair_iff_mem_retentionEvent`,
  `Papers.arxiv_2609_33704.retentionInd`, `Papers.arxiv_2609_33704.memLp_retentionInd`,
  `Papers.arxiv_2609_33704.retentionProb`, `Papers.arxiv_2609_33704.condCollisionPosProb`,
  `Papers.arxiv_2609_33704.condCollisionPosProb_eq`,
  `Papers.arxiv_2609_33704.retentionProb_eq`,
  `Papers.arxiv_2609_33704.condCollisionPosProb_le_retentionProb`
- `Papers.arxiv_2609_33704.condCollisionPosProb_le_of_prime`,
  `Papers.arxiv_2609_33704.condCollisionPosProb_le`,
  `Papers.arxiv_2609_33704.retentionProb_le_one_div_24`
- `Papers.arxiv_2609_33704.separationEvent`,
  `Papers.arxiv_2609_33704.prob_compl_separationEvent_le`

## Source correspondence

- `\label{sec:stage}`, `\label{eq:survival-event}`: `stageQueryOutcome`, `retentionEvent`,
  `stageRetainsPair_iff_mem_retentionEvent`, `retentionInd`, `retentionProb`,
  `condCollisionPosProb`.
- `\label{eq:q-decomp}`, `\label{eq:rho-le-q}`: `condCollisionPosProb_eq`, `retentionProb_eq`,
  `condCollisionPosProb_le_retentionProb`.
- `\label{lem:survival}`, `\label{eq:event-A1}`--`\label{eq:bound-A3}`:
  `condCollisionPosProb_le_of_prime`, `condCollisionPosProb_le`, `retentionProb_le_one_div_24`.
- `\label{def:separation}`,
  `\label{app:sep-prob}`: `separationEvent`, `prob_compl_separationEvent_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2609_33704

private lemma prime_pos' (p : ℕ) [hp : Fact (Nat.Prime p)] : 0 < p := hp.out.pos
private lemma prime_one_lt' (p : ℕ) [hp : Fact (Nat.Prime p)] : 1 < p := hp.out.one_lt
private lemma prime_ne_zero' (p : ℕ) [hp : Fact (Nat.Prime p)] : p ≠ 0 := hp.out.ne_zero

/-! ### Stage Query Outcome, Retention Event, and Conditional Positivity -/

/-- Outcome of the stage query at grid point $(r, s) \in \mathbb{F}_p^2$: returns `1` if the union
of blocks `u` with $P_u(r) = s$ spans at least one edge of `G`, and `0` otherwise. -/
noncomputable def stageQueryOutcome (m : ℕ) (kbar : ℝ) (j p : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : AffineFamily (numBlocks kbar j) p)
    (r s : ZMod p) : ℕ :=
  edgeQueryFinset G
    (Finset.univ.biUnion fun u ↦ if affineEval ω u r = s then blockFinset m kbar j u else ∅)

/-- Definitional unfolding of `stageQueryOutcome`. -/
theorem stageQueryOutcome_def (m : ℕ) (kbar : ℝ) (j p : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : AffineFamily (numBlocks kbar j) p)
    (r s : ZMod p) :
    stageQueryOutcome m kbar j p G ω r s =
      edgeQueryFinset G (Finset.univ.biUnion fun u ↦
        if affineEval ω u r = s then blockFinset m kbar j u else ∅) := by
  rfl

/-- Filter-`biUnion` representation of `stageQueryOutcome`. -/
theorem stageQueryOutcome_eq_filter (m : ℕ) (kbar : ℝ) (j p : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : AffineFamily (numBlocks kbar j) p)
    (r s : ZMod p) :
    stageQueryOutcome m kbar j p G ω r s =
      edgeQueryFinset G
        ((Finset.univ.filter fun u ↦ affineEval ω u r = s).biUnion (blockFinset m kbar j)) := by
  rw [stageQueryOutcome_def]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨u, hx⟩
    split_ifs at hx with hu
    · exact ⟨u, hu, hx⟩
    · simp at hx
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, by simp [hu, hx]⟩

/-- Identification of `stageQueryOutcome` with `edgeQueryFinset G (affineGridVertices ...)`. -/
theorem stageQueryOutcome_eq_edgeQueryFinset_affineGridVertices (m : ℕ) (kbar : ℝ) (j p : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : AffineFamily (numBlocks kbar j) p)
    (r s : ZMod p) :
    stageQueryOutcome m kbar j p G ω r s =
      edgeQueryFinset G (affineGridVertices m kbar j p ω r s) := by
  rw [stageQueryOutcome_eq_filter]
  refine congrArg (edgeQueryFinset G) ?_
  ext x; simp

/-- Every `stageQueryOutcome` is at most `1`. -/
theorem stageQueryOutcome_le_one (m : ℕ) (kbar : ℝ) (j p : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : AffineFamily (numBlocks kbar j) p)
    (r s : ZMod p) :
    stageQueryOutcome m kbar j p G ω r s ≤ 1 := by
  rw [stageQueryOutcome_def]
  exact edgeQueryFinset_le_one G _

/-- `stageQueryOutcome` returns `1` iff some edge of `G` has both endpoints in blocks evaluating to
`s` at abscissa `r`. -/
@[simp, grind =]
theorem stageQueryOutcome_eq_one_iff (m : ℕ) (kbar : ℝ) (j p : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : AffineFamily (numBlocks kbar j) p)
    (r s : ZMod p) :
    stageQueryOutcome m kbar j p G ω r s = 1 ↔
      ∃ u, affineEval ω u r = s ∧ ∃ v, affineEval ω v r = s ∧
        ∃ x ∈ blockFinset m kbar j u, ∃ y ∈ blockFinset m kbar j v, G.Adj x y := by
  rw [stageQueryOutcome_eq_filter, edgeQueryFinset_eq_one_iff]
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, ⟨u, hu, hx⟩, y, ⟨v, hv, hy⟩, hxy⟩ ↦ ⟨u, hu, v, hv, x, hx, y, hy, hxy⟩,
    fun ⟨u, hu, v, hv, x, hx, y, hy, hxy⟩ ↦ ⟨x, ⟨u, hu, hx⟩, y, ⟨v, hv, hy⟩, hxy⟩⟩

/-- Retention event $\mathcal{E}_e$: pair `e` is retained if its blocks have equal slopes (`none`)
or its collision test has positive outcome (`1`). -/
def retentionEvent (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    Set (AffineFamily (numBlocks kbar j) p) :=
  {ω | collisionPointSym2 ω e = none ∨
    ∃ r s, collisionPointSym2 ω e = some (r, s) ∧ stageQueryOutcome m kbar j p G ω r s = 1}

/-- Definitional unfolding of `retentionEvent`. -/
theorem retentionEvent_def (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    retentionEvent m kbar j p G e =
      {ω | collisionPointSym2 ω e = none ∨
        ∃ r s, collisionPointSym2 ω e = some (r, s) ∧
          stageQueryOutcome m kbar j p G ω r s = 1} := by
  rfl

/-- Membership characterization for `retentionEvent`. -/
@[simp, grind =]
theorem mem_retentionEvent_iff (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j)))
    (ω : AffineFamily (numBlocks kbar j) p) :
    ω ∈ retentionEvent m kbar j p G e ↔
      collisionPointSym2 ω e = none ∨
        ∃ r s, collisionPointSym2 ω e = some (r, s) ∧
          stageQueryOutcome m kbar j p G ω r s = 1 := by
  rfl

/-- Equivalence between `stageRetainsPair` from the decoder and membership in `retentionEvent`. -/
theorem stageRetainsPair_iff_mem_retentionEvent {m : ℕ} {kbar : ℝ} {j p : ℕ}
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    (ω : AffineFamily (numBlocks kbar j) p) (e : Sym2 (Fin (numBlocks kbar j))) :
    stageRetainsPair G j ω e ↔ ω ∈ retentionEvent m kbar j p G e := by
  rw [stageRetainsPair_def, mem_retentionEvent_iff]
  simp only [stageQueryOutcome_eq_edgeQueryFinset_affineGridVertices]

/-- Real-valued `{0, 1}`-indicator $I_e(\omega)$ of the retention event $\mathcal{E}_e$. -/
noncomputable def retentionInd (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j)))
    (ω : AffineFamily (numBlocks kbar j) p) : ℝ := by
  classical exact if ω ∈ retentionEvent m kbar j p G e then 1 else 0

/-- Definitional unfolding of `retentionInd`. -/
theorem retentionInd_def (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j)))
    (ω : AffineFamily (numBlocks kbar j) p) :
    retentionInd m kbar j p G e ω =
      by classical exact if ω ∈ retentionEvent m kbar j p G e then 1 else 0 := by
  rfl

/-- `retentionInd` equals `1` iff `ω ∈ retentionEvent`. -/
@[simp, grind =]
theorem retentionInd_eq_one_iff (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j)))
    (ω : AffineFamily (numBlocks kbar j) p) :
    retentionInd m kbar j p G e ω = 1 ↔ ω ∈ retentionEvent m kbar j p G e := by
  classical
  rw [retentionInd_def]
  split_ifs with h <;> simp [h]

/-- `retentionInd` equals `0` iff `ω ∉ retentionEvent`. -/
@[simp, grind =]
theorem retentionInd_eq_zero_iff (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j)))
    (ω : AffineFamily (numBlocks kbar j) p) :
    retentionInd m kbar j p G e ω = 0 ↔ ω ∉ retentionEvent m kbar j p G e := by
  classical
  rw [retentionInd_def]
  split_ifs with h <;> simp [h]

private lemma retentionInd_eq_indicator (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    retentionInd m kbar j p G e = (retentionEvent m kbar j p G e).indicator 1 := by
  classical
  ext ω
  simp [retentionInd_def, Set.indicator]

/-- `retentionInd` is nonnegative. -/
theorem retentionInd_nonneg (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j)))
    (ω : AffineFamily (numBlocks kbar j) p) :
    0 ≤ retentionInd m kbar j p G e ω := by
  classical
  rw [retentionInd_def]
  split_ifs <;> norm_num

/-- `retentionInd` is at most `1`. -/
theorem retentionInd_le_one (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j)))
    (ω : AffineFamily (numBlocks kbar j) p) :
    retentionInd m kbar j p G e ω ≤ 1 := by
  classical
  rw [retentionInd_def]
  split_ifs <;> norm_num

/-- `retentionInd` is measurable on `AffineFamily (numBlocks kbar j) p`. -/
theorem measurable_retentionInd (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    Measurable (retentionInd m kbar j p G e) := by
  exact measurable_of_finite _

/-- `retentionInd` belongs to $L^2$ under `affineFamilyMeasure`. -/
theorem memLp_retentionInd (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    MemLp (retentionInd m kbar j p G e) 2 (affineFamilyMeasure (numBlocks kbar j) p) := by
  refine MemLp.of_bound (measurable_retentionInd m kbar j p G e).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (retentionInd_nonneg m kbar j p G e ω)]
  exact retentionInd_le_one m kbar j p G e ω

/-- Stage retention probability $q_e = \mathbb{P}[\mathcal{E}_e]$. -/
noncomputable def retentionProb (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) : ℝ :=
  (affineFamilyMeasure (numBlocks kbar j) p).real (retentionEvent m kbar j p G e)

/-- Definitional unfolding of `retentionProb`. -/
theorem retentionProb_def (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    retentionProb m kbar j p G e =
      (affineFamilyMeasure (numBlocks kbar j) p).real (retentionEvent m kbar j p G e) := by
  rfl

/-- `retentionProb` is nonnegative. -/
theorem retentionProb_nonneg (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    0 ≤ retentionProb m kbar j p G e := by
  exact measureReal_nonneg

/-- `retentionProb` is at most `1`. -/
theorem retentionProb_le_one (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    retentionProb m kbar j p G e ≤ 1 := by
  exact measureReal_le_one

/-- Expectation of `retentionInd` equals `retentionProb`. -/
@[simp]
theorem integral_retentionInd (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    ∫ ω, retentionInd m kbar j p G e ω ∂(affineFamilyMeasure (numBlocks kbar j) p) =
      retentionProb m kbar j p G e := by
  rw [retentionInd_eq_indicator, integral_indicator_one (Set.toFinite _).measurableSet,
    retentionProb_def]

/-- Conditional positivity probability $\rho_e$ of the collision query given a collision point. -/
noncomputable def condCollisionPosProb (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) : ℝ :=
  ((affineFamilyMeasure (numBlocks kbar j) p)[|
    {ω | collisionPointSym2 ω e = some (0, 0)}]).real
    {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1}

/-- Definitional unfolding of `condCollisionPosProb`. -/
theorem condCollisionPosProb_def (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    condCollisionPosProb m kbar j p G e =
      ((affineFamilyMeasure (numBlocks kbar j) p)[|
        {ω | collisionPointSym2 ω e = some (0, 0)}]).real
        {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1} := by
  rfl

/-- `condCollisionPosProb` is nonnegative. -/
theorem condCollisionPosProb_nonneg (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    0 ≤ condCollisionPosProb m kbar j p G e := by
  exact measureReal_nonneg

/-- `condCollisionPosProb` is at most `1`. -/
theorem condCollisionPosProb_le_one (m : ℕ) (kbar : ℝ) (j p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (e : Sym2 (Fin (numBlocks kbar j))) :
    condCollisionPosProb m kbar j p G e ≤ 1 := by
  rw [condCollisionPosProb_def]
  by_cases h0 : (affineFamilyMeasure (numBlocks kbar j) p)
      {ω | collisionPointSym2 ω e = some (0, 0)} = 0
  · simp [ProbabilityTheory.cond, h0]
  · have : IsProbabilityMeasure ((affineFamilyMeasure (numBlocks kbar j) p)[|
        {ω | collisionPointSym2 ω e = some (0, 0)}]) :=
      cond_isProbabilityMeasure h0
    exact measureReal_le_one

private noncomputable def stageOutcomeFromOther (m : ℕ) (kbar : ℝ) (j : ℕ)
    (G : SimpleGraph (Fin (2 ^ m))) (u v : Fin (numBlocks kbar j))
    (z : {w : Fin (numBlocks kbar j) // w ≠ u ∧ w ≠ v} → ℝ) : ℕ :=
  edgeQueryFinset G
    (blockFinset m kbar j u ∪ blockFinset m kbar j v ∪
      Finset.univ.biUnion fun w : {w : Fin (numBlocks kbar j) // w ≠ u ∧ w ≠ v} ↦
        if z w = 1 then blockFinset m kbar j w.1 else ∅)

private lemma stageQueryOutcome_eq_stageOutcomeFromOther {m : ℕ} {kbar : ℝ} {j p : ℕ}
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    {u v : Fin (numBlocks kbar j)} {ω : AffineFamily (numBlocks kbar j) p} {r s : ZMod p}
    (hcol : collisionPoint ω u v = some (r, s)) :
    stageQueryOutcome m kbar j p G ω r s =
      stageOutcomeFromOther m kbar j G u v
        (fun w ↦ if affineEval ω w.1 r = s then 1 else 0) := by
  have hspec := (collisionPoint_eq_some_iff ω u v r s).mp hcol
  rw [stageQueryOutcome_def, stageOutcomeFromOther]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨w, hx⟩
    by_cases hw : affineEval ω w r = s
    · simp only [hw, ↓reduceIte] at hx
      by_cases hwu : w = u
      · exact Or.inl (Or.inl (hwu ▸ hx))
      · by_cases hwv : w = v
        · exact Or.inl (Or.inr (hwv ▸ hx))
        · exact Or.inr ⟨⟨w, hwu, hwv⟩, by simp [hw, hx]⟩
    · simp only [hw, ↓reduceIte] at hx
      exact absurd hx (Finset.notMem_empty x)
  · rintro ((hxu | hxv) | ⟨w, hxw⟩)
    · exact ⟨u, by simp only [hspec.2.1, ↓reduceIte]; exact hxu⟩
    · exact ⟨v, by simp only [hspec.2.2, ↓reduceIte]; exact hxv⟩
    · by_cases hw : affineEval ω w.1 r = s
      · exact ⟨w.1, by simp only [hw, ↓reduceIte] at hxw ⊢; exact hxw⟩
      · simp only [hw, ↓reduceIte, zero_ne_one] at hxw
        exact absurd hxw (Finset.notMem_empty x)

/-- Invariance of the conditional collision positivity probability with respect to the realized
collision point $(r, s) \in \mathbb{F}_p^2$. -/
theorem condCollisionPosProb_eq {m : ℕ} {kbar : ℝ} {j p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} {e : Sym2 (Fin (numBlocks kbar j))}
    (he : ¬ e.IsDiag) (r s : ZMod p) :
    condCollisionPosProb m kbar j p G e =
      ((affineFamilyMeasure (numBlocks kbar j) p)[|
        {ω | collisionPointSym2 ω e = some (r, s)}]).real
        {ω | stageQueryOutcome m kbar j p G ω r s = 1} := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at he
    rw [condCollisionPosProb_def]
    simp only [collisionPointSym2_mk]
    let g := numBlocks kbar j
    let W := {w : Fin g // w ≠ u ∧ w ≠ v}
    let F : (W → ℝ) → ℕ := stageOutcomeFromOther m kbar j G u v
    let F_bool : (W → Bool) → ℕ := fun b ↦ F (fun w ↦ if b w then 1 else 0)
    let proj : (W → ℝ) → (W → Bool) := fun z w ↦ decide (z w = 1)
    have hproj_meas : Measurable proj := by
      refine measurable_pi_iff.mpr fun w ↦ ?_
      have hpre : (fun z : W → ℝ ↦ decide (z w = 1)) =
          fun z ↦ if z w = 1 then true else false := by
        ext z; by_cases h : z w = 1 <;> simp [h]
      rw [hpre]
      exact Measurable.ite ((measurable_pi_apply w) (measurableSet_singleton 1))
        measurable_const measurable_const
    have hF_eq : ∀ z : W → ℝ, F z = F_bool (proj z) := fun z ↦ by
      dsimp only [F_bool, F, stageOutcomeFromOther, proj]
      congr 2
      congr 1
      ext w
      by_cases h : z w = 1 <;> simp [h]
    let ind : ZMod p → ZMod p → AffineFamily g p → W → ℝ :=
      fun r₀ s₀ ω w ↦ if affineEval ω w.1 r₀ = s₀ then 1 else 0
    have hstep : ∀ r₀ s₀ : ZMod p,
        ((affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r₀, s₀)}]).real
          {ω | stageQueryOutcome m kbar j p G ω r₀ s₀ = 1} =
        (((affineFamilyMeasure g p)[| {ω | collisionPoint ω u v = some (r₀, s₀)}]).map
          (ind r₀ s₀)).real {z | F z = 1} := by
      intro r₀ s₀
      let C : Set (AffineFamily g p) := {ω | collisionPoint ω u v = some (r₀, s₀)}
      let μ := (affineFamilyMeasure g p)[| C]
      have hae : ({ω : AffineFamily g p | stageQueryOutcome m kbar j p G ω r₀ s₀ = 1} : Set _)
          =ᵐ[μ] {ω | F (ind r₀ s₀ ω) = 1} := by
        refine ae_cond_of_forall_mem (Set.toFinite C).measurableSet fun ω hω ↦ ?_
        rw [Set.mem_ofPred_eq] at hω
        simp only [Set.mem_ofPred_eq]
        dsimp only [F, ind]
        rw [stageQueryOutcome_eq_stageOutcomeFromOther G hω]
      rw [Measure.real_def, measure_congr hae]
      have hpre : {ω : AffineFamily g p | F (ind r₀ s₀ ω) = 1} =
          (ind r₀ s₀) ⁻¹' {z | F z = 1} := rfl
      have hmeas_F : MeasurableSet {z : W → ℝ | F z = 1} := by
        have hset : {z : W → ℝ | F z = 1} = proj ⁻¹' {b : W → Bool | F_bool b = 1} := by
          ext z; simp [hF_eq z]
        rw [hset]
        exact hproj_meas (Set.toFinite _).measurableSet
      rw [hpre, ← Measure.map_apply (measurable_of_finite _) hmeas_F, Measure.real_def]
    rw [hstep 0 0, hstep r s, collision_composition_map_eq g p he 0 0 r s]

private lemma measureReal_inter_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (C B : Set Ω) (hC : MeasurableSet C) (hC0 : P C ≠ 0) :
    P.real (C ∩ B) = P.real C * (P[| C]).real B := by
  rw [Measure.real_def, Measure.real_def, Measure.real_def, ← ENNReal.toReal_mul]
  congr 1
  rw [cond_apply hC, ← mul_assoc, ENNReal.mul_inv_cancel hC0 (measure_ne_top P C), one_mul]

private lemma prob_collisionPointSym2_eq_none (g p : ℕ) [Fact (Nat.Prime p)]
    {e : Sym2 (Fin g)} (he : ¬ e.IsDiag) :
    (affineFamilyMeasure g p).real {ω | collisionPointSym2 ω e = none} = 1 / (p : ℝ) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at he
    let P := affineFamilyMeasure g p
    let C : ZMod p × ZMod p → Set (AffineFamily g p) :=
      fun rs ↦ {ω | collisionPoint ω u v = some (rs.1, rs.2)}
    have hdisj_C : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (ZMod p × ZMod p)) : Set (ZMod p × ZMod p)) C := by
      intro rs₁ _ rs₂ _ hrs
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [C, Set.mem_ofPred_eq] at h1 h2
      exact hrs (Option.some.inj (h1.symm.trans h2))
    have hE_none_eq : {ω : AffineFamily g p | collisionPointSym2 ω s(u, v) = none} =
        (⋃ rs ∈ (Finset.univ : Finset (ZMod p × ZMod p)), C rs)ᶜ := by
      ext ω
      simp only [collisionPointSym2_mk, C, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_univ,
        exists_prop, true_and, Set.mem_ofPred_eq, Prod.exists]
      cases collisionPoint ω u v with
      | none => simp
      | some rs => rcases rs with ⟨r, s⟩; simp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prime_ne_zero' p)
    rw [hE_none_eq, Measure.real_def,
      measure_compl (Set.toFinite _).measurableSet (measure_ne_top P _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← Measure.real_def,
      measureReal_biUnion_finset hdisj_C (fun _ _ ↦ (Set.toFinite _).measurableSet)
        (fun _ _ ↦ measure_ne_top P _)]
    have hsum : (∑ rs : ZMod p × ZMod p, P.real (C rs)) =
        ((p : ℝ) * (p : ℝ)) * (((p : ℝ) - 1) / (p : ℝ) ^ 3) := by
      rw [Finset.sum_congr rfl (fun rs _ ↦ prob_collisionPoint_eq_some g p he rs.1 rs.2),
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum]
    field_simp
    ring

/-- Decomposition of the stage retention probability:
$q_e = \frac{1}{p} + \left(1 - \frac{1}{p}\right) \rho_e$ for every non-diagonal pair $e$. -/
theorem retentionProb_eq {m : ℕ} {kbar : ℝ} {j p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} {e : Sym2 (Fin (numBlocks kbar j))}
    (he : ¬ e.IsDiag) :
    retentionProb m kbar j p G e =
      1 / (p : ℝ) + (1 - 1 / (p : ℝ)) * condCollisionPosProb m kbar j p G e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hdiag : ¬ (s(u, v) : Sym2 (Fin (numBlocks kbar j))).IsDiag := he
    rw [Sym2.mk_isDiag_iff] at he
    let g := numBlocks kbar j
    let P := affineFamilyMeasure g p
    let E_none : Set (AffineFamily g p) := {ω | collisionPointSym2 ω s(u, v) = none}
    let C : ZMod p × ZMod p → Set (AffineFamily g p) :=
      fun rs ↦ {ω | collisionPoint ω u v = some (rs.1, rs.2)}
    let E_some : ZMod p × ZMod p → Set (AffineFamily g p) :=
      fun rs ↦ C rs ∩ {ω | stageQueryOutcome m kbar j p G ω rs.1 rs.2 = 1}
    have hunion : retentionEvent m kbar j p G s(u, v) =
        E_none ∪ ⋃ rs ∈ (Finset.univ : Finset (ZMod p × ZMod p)), E_some rs := by
      ext ω
      simp only [mem_retentionEvent_iff, collisionPointSym2_mk, Set.mem_union, Set.mem_iUnion,
        Finset.mem_univ, exists_prop, true_and, Set.mem_inter_iff, Prod.exists, E_none, E_some, C]
      tauto
    have hdisj_none : Disjoint E_none
        (⋃ rs ∈ (Finset.univ : Finset (ZMod p × ZMod p)), E_some rs) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [E_none, E_some, C, collisionPointSym2_mk, Set.mem_iUnion, Finset.mem_univ,
        exists_prop, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      rcases h2 with ⟨rs, h2, _⟩
      have hne := h1.symm.trans h2
      simp at hne
    have hdisj_some : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (ZMod p × ZMod p)) : Set (ZMod p × ZMod p)) E_some := by
      intro rs₁ _ rs₂ _ hrs
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [E_some, C, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      exact hrs (Option.some.inj (h1.1.symm.trans h2.1))
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prime_ne_zero' p)
    have hP_none : P.real E_none = 1 / (p : ℝ) :=
      prob_collisionPointSym2_eq_none g p hdiag
    have hP_some : ∀ rs : ZMod p × ZMod p, P.real (E_some rs) =
        (((p : ℝ) - 1) / (p : ℝ) ^ 3) * condCollisionPosProb m kbar j p G s(u, v) := by
      intro rs
      rw [measureReal_inter_cond P (C rs) _ (Set.toFinite _).measurableSet
        (prob_collisionPoint_eq_some_pos g p he rs.1 rs.2).ne',
        prob_collisionPoint_eq_some g p he rs.1 rs.2]
      have hcond := condCollisionPosProb_eq (G := G) hdiag rs.1 rs.2
      simp only [collisionPointSym2_mk] at hcond
      rw [← hcond]
    rw [retentionProb_def, hunion,
      measureReal_union hdisj_none (Set.toFinite _).measurableSet (measure_ne_top P _)
        (measure_ne_top P _),
      measureReal_biUnion_finset hdisj_some (fun _ _ ↦ (Set.toFinite _).measurableSet)
        (fun _ _ ↦ measure_ne_top P _),
      hP_none, Finset.sum_congr rfl (fun rs _ ↦ hP_some rs), Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp

/-- The conditional collision positivity probability is bounded above by the retention probability:
$\rho_e \le q_e$ for every non-diagonal pair $e$. -/
theorem condCollisionPosProb_le_retentionProb {m : ℕ} {kbar : ℝ} {j p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} {e : Sym2 (Fin (numBlocks kbar j))}
    (he : ¬ e.IsDiag) :
    condCollisionPosProb m kbar j p G e ≤ retentionProb m kbar j p G e := by
  rw [retentionProb_eq he]
  have h1 : condCollisionPosProb m kbar j p G e ≤ 1 := condCollisionPosProb_le_one m kbar j p G e
  have hp : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  nlinarith [mul_nonneg hp (sub_nonneg.mpr h1)]

/-! ### One-Stage Survival Bound -/

private lemma card_defectiveBlocks_le {m : ℕ} {kbar : ℝ} {j : ℕ}
    (G : SimpleGraph (Fin (2 ^ m))) (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar)
    (u v : Fin (numBlocks kbar j))
    (S₁ : Finset {w : Fin (numBlocks kbar j) // w ≠ u ∧ w ≠ v})
    (hS₁ : ∀ w ∈ S₁, IsDefectiveBlock m kbar j G w.1) :
    #S₁ ≤ internalEdgeCount m kbar 0 G := by
  classical
  let g := numBlocks kbar j
  let W := {w : Fin g // w ≠ u ∧ w ≠ v}
  let blockEdges : W → Finset (Sym2 (Fin (2 ^ m))) := fun w ↦
    G.edgeFinset.filter fun e' ↦ ∀ z ∈ e', z ∈ blockFinset m kbar j w.1
  have hdisj : Set.PairwiseDisjoint (↑S₁ : Set W) blockEdges := by
    intro w₁ _ w₂ _ hw12
    rw [Function.onFun, Finset.disjoint_left]
    intro e' he1 he2
    rw [Finset.mem_filter] at he1 he2
    induction e' using Sym2.ind with
    | _ x y =>
      exact Finset.disjoint_left.mp (disjoint_blockFinset (m := m) (Subtype.coe_ne_coe.mpr hw12))
        (he1.2 x (by simp)) (he2.2 x (by simp))
  have hle_j : #S₁ ≤ internalEdgeCount m kbar j G := by
    calc #S₁
        = ∑ _w ∈ S₁, 1 := by simp
      _ ≤ ∑ w ∈ S₁, #(blockEdges w) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          rcases hS₁ w hw with ⟨x, hxu, y, hyu, hxy⟩
          refine Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨?_, fun z hz ↦ ?_⟩⟩
          · exact SimpleGraph.mem_edgeFinset.mpr hxy
          · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      _ = #(S₁.biUnion blockEdges) := (Finset.card_biUnion hdisj).symm
      _ ≤ internalEdgeCount m kbar j G := by
          rw [internalEdgeCount_eq_card_filter]
          refine Finset.card_le_card fun e' he' ↦ ?_
          rcases Finset.mem_biUnion.mp he' with ⟨w, _, hew⟩
          rw [Finset.mem_filter] at hew ⊢
          exact ⟨hew.1, ⟨w.1, hew.2⟩⟩
  exact hle_j.trans (internalEdgeCount_le_base G hj hm)

private lemma card_adjacentBlocks_le {m : ℕ} {kbar : ℝ} {j : ℕ}
    (G : SimpleGraph (Fin (2 ^ m))) (a : Fin (numBlocks kbar j))
    (S : Finset {w : Fin (numBlocks kbar j) // w ≠ a})
    (hS : ∀ w ∈ S, ∃ x ∈ blockFinset m kbar j a, ∃ y ∈ blockFinset m kbar j w.1, G.Adj x y) :
    #S ≤ maxCrossingDegree m kbar j G := by
  classical
  let g := numBlocks kbar j
  let W := {w : Fin g // w ≠ a}
  let crossAll : Finset (Sym2 (Fin (2 ^ m))) :=
    G.edgeFinset.filter fun e' ↦
      Sym2.lift ⟨fun x y ↦ Xor (x ∈ blockFinset m kbar j a) (y ∈ blockFinset m kbar j a),
        fun _ _ ↦ propext (by dsimp only; rw [xor_comm])⟩ e'
  let crossOf : W → Finset (Sym2 (Fin (2 ^ m))) := fun w ↦
    crossAll.filter fun e' ↦ ∃ y ∈ blockFinset m kbar j w.1, y ∈ e'
  have hdisj : Set.PairwiseDisjoint (↑S : Set W) crossOf := by
    intro w₁ _ w₂ _ hw12
    rw [Function.onFun, Finset.disjoint_left]
    intro e' he1 he2
    simp only [crossOf, crossAll, Finset.mem_filter] at he1 he2
    rcases he1 with ⟨⟨_, hxor⟩, y₁, hy1, hy1e⟩
    rcases he2 with ⟨_, y₂, hy2, hy2e⟩
    induction e' using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk, Sym2.mem_iff] at hxor hy1e hy2e
      rcases hxor with ⟨hxa, hya⟩ | ⟨hya, hxa⟩
      · have hy1_eq : y₁ = y := by
          rcases hy1e with rfl | rfl
          · exact absurd hy1 (Finset.disjoint_right.mp (disjoint_blockFinset (m := m) w₁.2) hxa)
          · rfl
        have hy2_eq : y₂ = y := by
          rcases hy2e with rfl | rfl
          · exact absurd hy2 (Finset.disjoint_right.mp (disjoint_blockFinset (m := m) w₂.2) hxa)
          · rfl
        exact Finset.disjoint_left.mp (disjoint_blockFinset (m := m) (Subtype.coe_ne_coe.mpr hw12))
          (hy1_eq ▸ hy1) (hy2_eq ▸ hy2)
      · have hy1_eq : y₁ = x := by
          rcases hy1e with rfl | rfl
          · rfl
          · exact absurd hy1 (Finset.disjoint_right.mp (disjoint_blockFinset (m := m) w₁.2) hya)
        have hy2_eq : y₂ = x := by
          rcases hy2e with rfl | rfl
          · rfl
          · exact absurd hy2 (Finset.disjoint_right.mp (disjoint_blockFinset (m := m) w₂.2) hya)
        exact Finset.disjoint_left.mp (disjoint_blockFinset (m := m) (Subtype.coe_ne_coe.mpr hw12))
          (hy1_eq ▸ hy1) (hy2_eq ▸ hy2)
  have hle_cross : #S ≤ crossingEdgeCount m kbar j G a := by
    have hcard_eq : #crossAll = crossingEdgeCount m kbar j G a := by
      congr 1
    calc #S
        = ∑ _w ∈ S, 1 := by simp
      _ ≤ ∑ w ∈ S, #(crossOf w) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          rcases hS w hw with ⟨x, hxa, y, hyw, hxy⟩
          have hya : y ∉ blockFinset m kbar j a :=
            Finset.disjoint_left.mp (disjoint_blockFinset (m := m) w.2) hyw
          refine Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨?_, y, hyw, by simp⟩⟩
          exact Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr hxy, Or.inl ⟨hxa, hya⟩⟩
      _ = #(S.biUnion crossOf) := (Finset.card_biUnion hdisj).symm
      _ ≤ #crossAll := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
          Finset.filter_subset _ _)
      _ = crossingEdgeCount m kbar j G a := hcard_eq
  exact hle_cross.trans (crossingEdgeCount_le_maxCrossingDegree m kbar j G a)

/-- Conditional collision positivity bound for any prime $p$ and any non-defective pair $e$:
$\rho_e \le \frac{51 \sqrt{\bar{k}}}{p} + \frac{2 \bar{k}}{p^2}$. -/
theorem condCollisionPosProb_le_of_prime {m : ℕ} {q ε kbar : ℝ} {j p : ℕ}
    [Fact (Nat.Prime p)] {G : SimpleGraph (Fin (2 ^ m))}
    (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ))
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar)
    {e : Sym2 (Fin (numBlocks kbar j))} (hdiag : ¬ e.IsDiag)
    (hnd : ¬ IsDefectiveSym2 m kbar j G e) :
    condCollisionPosProb m kbar j p G e ≤
      51 * √kbar / (p : ℝ) + 2 * kbar / (p : ℝ) ^ 2 := by
  classical
  rcases (isTypicalGraph_iff m q ε G).mp hG with ⟨⟨_, hedge_ub⟩, hH0, hcross_all, hweighted⟩
  rw [← hkbar] at hedge_ub hH0 hcross_all hweighted
  have hk_nonneg : 0 ≤ kbar := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [hkbar]
    · by_contra! hk_neg
      have hsqrt0 : √kbar = 0 := Real.sqrt_eq_zero_of_nonpos hk_neg.le
      have hbase0 : baseBlockExp kbar = 0 := by simp [baseBlockExp_def, hsqrt0]
      have hL_pos : 0 < numLevels m kbar := by rw [numLevels_def]; omega
      have hsum_nonneg : 0 ≤ ∑ j' ∈ Finset.range (numLevels m kbar),
          (numBlocks kbar j' : ℝ) * (internalEdgeCount m kbar j' G : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      nlinarith
  have hedge_le : (#G.edgeFinset : ℝ) ≤ 2 * kbar := by nlinarith
  have hcross_le : (maxCrossingDegree m kbar j G : ℝ) ≤ 24 * √kbar := hcross_all j hj
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at hdiag
    rw [isDefectiveSym2_mk] at hnd
    rw [condCollisionPosProb_def]
    simp only [collisionPointSym2_mk]
    let g := numBlocks kbar j
    let C : Set (AffineFamily g p) := {ω | collisionPoint ω u v = some (0, 0)}
    let μ := (affineFamilyMeasure g p)[| C]
    have hC_pos : 0 < affineFamilyMeasure g p C := prob_collisionPoint_eq_some_pos g p hdiag 0 0
    have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hC_pos.ne'
    let W := {w : Fin g // w ≠ u ∧ w ≠ v}
    let X : W → AffineFamily g p → ℝ := fun w ω ↦ if affineEval ω w.1 0 = 0 then 1 else 0
    have hX_pre : ∀ w : W,
        ((affineFamilyMeasure g p)[| C]).real
          ((fun ω ↦ if affineEval ω w.1 0 = 0 then (1 : ℝ) else 0) ⁻¹' {1}) =
        1 / (p : ℝ) := fun w ↦
      ((collision_composition_bernoulli g p hdiag 0 0 w).measureReal_eq
        (measurableSet_singleton 1)).trans
        (bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1)
          (Set.mem_singleton 1) (by simp))
    have hX_prob : ∀ w : W, μ.real {ω | X w ω = 1} = 1 / (p : ℝ) := fun w ↦ hX_pre w
    have hX_pair : ∀ w₁ w₂ : W, w₁ ≠ w₂ →
        μ.real ({ω | X w₁ ω = 1} ∩ {ω | X w₂ ω = 1}) = 1 / (p : ℝ) ^ 2 := fun w₁ w₂ hw12 ↦ by
      have hind := (collision_composition_iIndepFun g p hdiag 0 0).indepFun hw12
      have hpre₁ : {ω : AffineFamily g p | X w₁ ω = 1} = X w₁ ⁻¹' {1} := rfl
      have hpre₂ : {ω : AffineFamily g p | X w₂ ω = 1} = X w₂ ⁻¹' {1} := rfl
      dsimp only [μ, X]
      rw [hpre₁, hpre₂, Measure.real_def,
        hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1)
          (measurableSet_singleton 1),
        ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, hX_pre w₁, hX_pre w₂]
      ring
    let S₁ : Finset W := Finset.univ.filter fun w : W ↦ IsDefectiveBlock m kbar j G w.1
    let S₂ : Finset W := Finset.univ.filter fun w : W ↦
      (∃ x ∈ blockFinset m kbar j u, ∃ y ∈ blockFinset m kbar j w.1, G.Adj x y) ∨
      (∃ x ∈ blockFinset m kbar j v, ∃ y ∈ blockFinset m kbar j w.1, G.Adj x y)
    let P3 := {xy : Fin (2 ^ m) × Fin (2 ^ m) //
      G.Adj xy.1 xy.2 ∧ xy.1 < xy.2 ∧
      blockOfVertex m kbar j hj hm xy.1 ≠ blockOfVertex m kbar j hj hm xy.2 ∧
      blockOfVertex m kbar j hj hm xy.1 ≠ u ∧ blockOfVertex m kbar j hj hm xy.1 ≠ v ∧
      blockOfVertex m kbar j hj hm xy.2 ≠ u ∧ blockOfVertex m kbar j hj hm xy.2 ≠ v}
    let S₃ : Finset P3 := Finset.univ
    have hS₁_card : (#S₁ : ℝ) ≤ 3 * √kbar := by
      have hnat : (#S₁ : ℝ) ≤ (internalEdgeCount m kbar 0 G : ℝ) := by
        exact_mod_cast card_defectiveBlocks_le G hm hj u v S₁
          (fun w hw ↦ (Finset.mem_filter.mp hw).2)
      exact hnat.trans hH0
    have hS₂_card : (#S₂ : ℝ) ≤ 48 * √kbar := by
      let S₂_u : Finset W := Finset.univ.filter fun w : W ↦
        ∃ x ∈ blockFinset m kbar j u, ∃ y ∈ blockFinset m kbar j w.1, G.Adj x y
      let S₂_v : Finset W := Finset.univ.filter fun w : W ↦
        ∃ x ∈ blockFinset m kbar j v, ∃ y ∈ blockFinset m kbar j w.1, G.Adj x y
      have hS₂_sub : S₂ ⊆ S₂_u ∪ S₂_v := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases hw.2 with h | h
        · exact Or.inl ⟨Finset.mem_univ w, h⟩
        · exact Or.inr ⟨Finset.mem_univ w, h⟩
      have hS₂_u_le : #S₂_u ≤ maxCrossingDegree m kbar j G := by
        let f : W → {w : Fin g // w ≠ u} := fun w ↦ ⟨w.1, w.2.1⟩
        have hf_inj : Function.Injective f := fun a b h ↦
          Subtype.ext (congrArg (fun x : {w : Fin g // w ≠ u} ↦ x.1) h)
        calc #S₂_u
            = #(S₂_u.image f) := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ maxCrossingDegree m kbar j G := by
              refine card_adjacentBlocks_le G u (S₂_u.image f) fun w' hw' ↦ ?_
              rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
              exact (Finset.mem_filter.mp hw).2
      have hS₂_v_le : #S₂_v ≤ maxCrossingDegree m kbar j G := by
        let f : W → {w : Fin g // w ≠ v} := fun w ↦ ⟨w.1, w.2.2⟩
        have hf_inj : Function.Injective f := fun a b h ↦
          Subtype.ext (congrArg (fun x : {w : Fin g // w ≠ v} ↦ x.1) h)
        calc #S₂_v
            = #(S₂_v.image f) := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ maxCrossingDegree m kbar j G := by
              refine card_adjacentBlocks_le G v (S₂_v.image f) fun w' hw' ↦ ?_
              rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
              exact (Finset.mem_filter.mp hw).2
      have hnat : #S₂ ≤ 2 * maxCrossingDegree m kbar j G := by
        calc #S₂
            ≤ #(S₂_u ∪ S₂_v) := Finset.card_le_card hS₂_sub
          _ ≤ #S₂_u + #S₂_v := Finset.card_union_le _ _
          _ ≤ maxCrossingDegree m kbar j G + maxCrossingDegree m kbar j G :=
              Nat.add_le_add hS₂_u_le hS₂_v_le
          _ = 2 * maxCrossingDegree m kbar j G := by ring
      have hreal : (#S₂ : ℝ) ≤ 2 * (maxCrossingDegree m kbar j G : ℝ) := by exact_mod_cast hnat
      linarith
    have hS₃_card : (#S₃ : ℝ) ≤ 2 * kbar := by
      let f3 : P3 → Sym2 (Fin (2 ^ m)) := fun z ↦ s(z.1.1, z.1.2)
      have hf3_inj : Function.Injective f3 := by
        intro a b hab
        have h1 : a.1.1 < a.1.2 := a.2.2.1
        have h2 : b.1.1 < b.1.2 := b.2.2.1
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Subtype.ext (Prod.ext hx hy)
        · omega
      have hnat : #S₃ ≤ #G.edgeFinset := by
        calc #S₃
            = #(S₃.image f3) := (Finset.card_image_of_injective _ hf3_inj).symm
          _ ≤ #G.edgeFinset := by
              refine Finset.card_le_card fun e' he' ↦ ?_
              rcases Finset.mem_image.mp he' with ⟨z, _, rfl⟩
              exact SimpleGraph.mem_edgeFinset.mpr z.2.1
      have hreal : (#S₃ : ℝ) ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hnat
      exact hreal.trans hedge_le
    let E₃ : P3 → Set (AffineFamily g p) := fun z ↦
      {ω | X ⟨blockOfVertex m kbar j hj hm z.1.1, z.2.2.2.2.1, z.2.2.2.2.2.1⟩ ω = 1} ∩
      {ω | X ⟨blockOfVertex m kbar j hj hm z.1.2, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2⟩ ω = 1}
    have hE₃_prob : ∀ z ∈ S₃, μ.real (E₃ z) = 1 / (p : ℝ) ^ 2 := fun z _ ↦
      hX_pair _ _ (fun hsub ↦ z.2.2.2.1 (congrArg Subtype.val hsub))
    have hcover : {ω : AffineFamily g p | stageQueryOutcome m kbar j p G ω 0 0 = 1} ⊆
        (⋃ w ∈ S₁, {ω | X w ω = 1}) ∪
        (⋃ w ∈ S₂, {ω | X w ω = 1}) ∪
        (⋃ z ∈ S₃, E₃ z) := by
      intro ω hω
      rw [Set.mem_ofPred_eq, stageQueryOutcome_eq_one_iff] at hω
      rcases hω with ⟨wx, hwx, wy, hwy, x, hx, y, hy, hadj⟩
      have hwx_eq : wx = blockOfVertex m kbar j hj hm x :=
        ((mem_blockFinset_iff_blockOfVertex_eq hj hm wx x).mp hx).symm
      have hwy_eq : wy = blockOfVertex m kbar j hj hm y :=
        ((mem_blockFinset_iff_blockOfVertex_eq hj hm wy y).mp hy).symm
      subst hwx_eq hwy_eq
      set bx := blockOfVertex m kbar j hj hm x
      set by_ := blockOfVertex m kbar j hj hm y
      have hnot_both : ¬ ((bx = u ∨ bx = v) ∧ (by_ = u ∨ by_ = v)) := by
        rintro ⟨hbx, hby⟩
        refine hnd ⟨hdiag, x, ?_, y, ?_, hadj⟩
        · rcases hbx with rfl | rfl
          · exact Finset.mem_union_left _ hx
          · exact Finset.mem_union_right _ hx
        · rcases hby with rfl | rfl
          · exact Finset.mem_union_left _ hy
          · exact Finset.mem_union_right _ hy
      by_cases hbxy : bx = by_
      · have hbx_ne : bx ≠ u ∧ bx ≠ v := by
          constructor <;> intro h <;> apply hnot_both
          · exact ⟨Or.inl h, Or.inl (hbxy.symm.trans h)⟩
          · exact ⟨Or.inr h, Or.inr (hbxy.symm.trans h)⟩
        let w : W := ⟨bx, hbx_ne⟩
        refine Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨w, ?_, ?_⟩))
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, y, ?_, hadj⟩
          dsimp only [w]
          rw [hbxy]
          exact hy
        · simp [X, w, hwx]
      · by_cases hbx_uv : bx = u ∨ bx = v
        · have hby_ne : by_ ≠ u ∧ by_ ≠ v := by
            constructor <;> intro h
            · exact hnot_both ⟨hbx_uv, Or.inl h⟩
            · exact hnot_both ⟨hbx_uv, Or.inr h⟩
          let w : W := ⟨by_, hby_ne⟩
          refine Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨w, ?_, ?_⟩))
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hbx_uv with rfl | rfl
            · exact Or.inl ⟨x, hx, y, hy, hadj⟩
            · exact Or.inr ⟨x, hx, y, hy, hadj⟩
          · simp [X, w, hwy]
        · by_cases hby_uv : by_ = u ∨ by_ = v
          · have hbx_ne : bx ≠ u ∧ bx ≠ v := by
              constructor <;> intro h
              · exact hnot_both ⟨Or.inl h, hby_uv⟩
              · exact hnot_both ⟨Or.inr h, hby_uv⟩
            let w : W := ⟨bx, hbx_ne⟩
            refine Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨w, ?_, ?_⟩))
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hby_uv with rfl | rfl
              · exact Or.inl ⟨y, hy, x, hx, (G.adj_comm x y).mp hadj⟩
              · exact Or.inr ⟨y, hy, x, hx, (G.adj_comm x y).mp hadj⟩
            · simp [X, w, hwx]
          · push Not at hbx_uv hby_uv
            have hne_xy : x ≠ y := G.ne_of_adj hadj
            rcases lt_or_gt_of_ne hne_xy with hlt | hlt
            · let z : P3 := ⟨(x, y), hadj, hlt, hbxy,
                hbx_uv.1, hbx_uv.2, hby_uv.1, hby_uv.2⟩
              refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_univ z, ?_⟩)
              simp [E₃, X, z, bx, by_, hwx, hwy]
            · let z : P3 := ⟨(y, x), (G.adj_comm x y).mp hadj, hlt, Ne.symm hbxy,
                hby_uv.1, hby_uv.2, hbx_uv.1, hbx_uv.2⟩
              refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_univ z, ?_⟩)
              simp [E₃, X, z, bx, by_, hwx, hwy]
    have hμ_F1 : μ.real (⋃ w ∈ S₁, {ω | X w ω = 1}) ≤ (#S₁ : ℝ) / (p : ℝ) := by
      calc μ.real (⋃ w ∈ S₁, {ω | X w ω = 1})
          ≤ ∑ w ∈ S₁, μ.real {ω | X w ω = 1} :=
            measureReal_biUnion_finset_le S₁ _
        _ = ∑ _w ∈ S₁, (1 / (p : ℝ)) :=
            Finset.sum_congr rfl fun w _ ↦ hX_prob w
        _ = (#S₁ : ℝ) / (p : ℝ) := by simp [div_eq_mul_inv]
    have hμ_F2 : μ.real (⋃ w ∈ S₂, {ω | X w ω = 1}) ≤ (#S₂ : ℝ) / (p : ℝ) := by
      calc μ.real (⋃ w ∈ S₂, {ω | X w ω = 1})
          ≤ ∑ w ∈ S₂, μ.real {ω | X w ω = 1} :=
            measureReal_biUnion_finset_le S₂ _
        _ = ∑ _w ∈ S₂, (1 / (p : ℝ)) :=
            Finset.sum_congr rfl fun w _ ↦ hX_prob w
        _ = (#S₂ : ℝ) / (p : ℝ) := by simp [div_eq_mul_inv]
    have hμ_F3 : μ.real (⋃ z ∈ S₃, E₃ z) ≤ (#S₃ : ℝ) / (p : ℝ) ^ 2 := by
      calc μ.real (⋃ z ∈ S₃, E₃ z)
          ≤ ∑ z ∈ S₃, μ.real (E₃ z) :=
            measureReal_biUnion_finset_le S₃ _
        _ = ∑ _z ∈ S₃, (1 / (p : ℝ) ^ 2) :=
            Finset.sum_congr rfl fun z hz ↦ hE₃_prob z hz
        _ = (#S₃ : ℝ) / (p : ℝ) ^ 2 := by simp [div_eq_mul_inv]
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hp2_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ 2 := by positivity
    have hcov_le : μ.real {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1} ≤
        μ.real ((⋃ w ∈ S₁, {ω | X w ω = 1}) ∪ (⋃ w ∈ S₂, {ω | X w ω = 1}) ∪
          (⋃ z ∈ S₃, E₃ z)) :=
      measureReal_mono hcover (measure_ne_top μ _)
    have hunion1 : μ.real ((⋃ w ∈ S₁, {ω | X w ω = 1}) ∪ (⋃ w ∈ S₂, {ω | X w ω = 1}) ∪
        (⋃ z ∈ S₃, E₃ z)) ≤
        μ.real ((⋃ w ∈ S₁, {ω | X w ω = 1}) ∪ (⋃ w ∈ S₂, {ω | X w ω = 1})) +
          μ.real (⋃ z ∈ S₃, E₃ z) :=
      measureReal_union_le _ _
    have hunion2 : μ.real ((⋃ w ∈ S₁, {ω | X w ω = 1}) ∪ (⋃ w ∈ S₂, {ω | X w ω = 1})) ≤
        μ.real (⋃ w ∈ S₁, {ω | X w ω = 1}) + μ.real (⋃ w ∈ S₂, {ω | X w ω = 1}) :=
      measureReal_union_le _ _
    have hb1 : (#S₁ : ℝ) / (p : ℝ) ≤ (3 * √kbar) / (p : ℝ) :=
      div_le_div_of_nonneg_right hS₁_card hp_nonneg
    have hb2 : (#S₂ : ℝ) / (p : ℝ) ≤ (48 * √kbar) / (p : ℝ) :=
      div_le_div_of_nonneg_right hS₂_card hp_nonneg
    have hb3 : (#S₃ : ℝ) / (p : ℝ) ^ 2 ≤ (2 * kbar) / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hS₃_card hp2_nonneg
    have hsum_eq : (3 * √kbar) / (p : ℝ) + (48 * √kbar) / (p : ℝ) + (2 * kbar) / (p : ℝ) ^ 2 =
        51 * √kbar / (p : ℝ) + 2 * kbar / (p : ℝ) ^ 2 := by ring
    have hfinal : μ.real {ω | stageQueryOutcome m kbar j p G ω 0 0 = 1} ≤
        51 * √kbar / (p : ℝ) + 2 * kbar / (p : ℝ) ^ 2 := by
      linarith
    exact hfinal

/-- Conditional collision positivity bound for `p = designPrime kbar`:
$\rho_e \le \frac{51 \sqrt{\bar{k}}}{p} + \frac{2 \bar{k}}{p^2} \le \frac{51}{2000} +
\frac{2}{2000^2}$. -/
theorem condCollisionPosProb_le {m : ℕ} {q ε kbar : ℝ} {j p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) (hp : p = designPrime kbar)
    {e : Sym2 (Fin (numBlocks kbar j))} (hdiag : ¬ e.IsDiag)
    (hnd : ¬ IsDefectiveSym2 m kbar j G e) :
    condCollisionPosProb m kbar j p G e ≤
      51 * √kbar / (p : ℝ) + 2 * kbar / (p : ℝ) ^ 2 ∧
    51 * √kbar / (p : ℝ) + 2 * kbar / (p : ℝ) ^ 2 ≤ 51 / 2000 + 2 / 2000 ^ 2 := by
  have h1 := condCollisionPosProb_le_of_prime (p := p) hG hε hkbar hm hj hdiag hnd
  refine ⟨h1, ?_⟩
  have hp_ge : (2000 : ℝ) * √kbar ≤ (p : ℝ) := by
    have hge := designPrime_ge kbar
    have hc : (C1Const : ℝ) = 2000 := rfl
    rw [hc] at hge
    rw [hp]
    exact hge
  have hsqrt_ge : 1 ≤ √kbar := Real.one_le_sqrt.mpr hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hratio1 : √kbar / (p : ℝ) ≤ 1 / 2000 := by
    rw [div_le_div_iff₀ hp_pos (by norm_num)]
    linarith
  have hratio2 : kbar / (p : ℝ) ^ 2 ≤ 1 / 2000 ^ 2 := by
    have hsq : kbar / (p : ℝ) ^ 2 = (√kbar / (p : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
    rw [hsq]
    have hnonneg : 0 ≤ √kbar / (p : ℝ) := by positivity
    nlinarith
  calc 51 * √kbar / (p : ℝ) + 2 * kbar / (p : ℝ) ^ 2
      = 51 * (√kbar / (p : ℝ)) + 2 * (kbar / (p : ℝ) ^ 2) := by ring
    _ ≤ 51 * (1 / 2000) + 2 * (1 / 2000 ^ 2) := by gcongr
    _ = 51 / 2000 + 2 / 2000 ^ 2 := by ring

/-- One-stage survival probability bound: for a typical graph `G` with `ε ≤ 1`
and `1 ≤ kbar`, every non-defective pair `e` satisfies $q_e \le \frac{1}{24}$. -/
theorem retentionProb_le_one_div_24 {m : ℕ} {q ε kbar : ℝ} {j p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hj : j ≤ numLevels m kbar) (hp : p = designPrime kbar)
    {e : Sym2 (Fin (numBlocks kbar j))} (hdiag : ¬ e.IsDiag)
    (hnd : ¬ IsDefectiveSym2 m kbar j G e) :
    retentionProb m kbar j p G e ≤ 1 / 24 := by
  have hrho := condCollisionPosProb_le hG hε hkbar hk hm hj hp hdiag hnd
  have hrho_le : condCollisionPosProb m kbar j p G e ≤ 51 / 2000 + 2 / 2000 ^ 2 :=
    hrho.1.trans hrho.2
  have hp_ge : (2000 : ℝ) ≤ (p : ℝ) := by
    have hge := designPrime_ge kbar
    have hc : (C1Const : ℝ) = 2000 := rfl
    rw [hc] at hge
    have hsqrt_ge : 1 ≤ √kbar := Real.one_le_sqrt.mpr hk
    rw [hp]
    nlinarith
  have hp_inv : 1 / (p : ℝ) ≤ 1 / 2000 :=
    one_div_le_one_div_of_le (by norm_num) hp_ge
  have hrho_nonneg : 0 ≤ condCollisionPosProb m kbar j p G e :=
    condCollisionPosProb_nonneg m kbar j p G e
  have hp_inv_nonneg : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  rw [retentionProb_eq hdiag]
  have hmul : (1 - 1 / (p : ℝ)) * condCollisionPosProb m kbar j p G e ≤
      condCollisionPosProb m kbar j p G e := by
    nlinarith
  linarith

/-! ### Separation Event and Bad-Event Probability Bound -/

/-- Separation event $\Omega_{ef}$ for two pairs `e` and `f`: both collision points exist, have
distinct first coordinates, and every block belonging to only one pair is excluded from the other
pair's collision test. -/
def separationEvent (g p : ℕ) [Fact (Nat.Prime p)] (e f : Sym2 (Fin g)) :
    Set (AffineFamily g p) :=
  {ω | (collisionPointSym2 ω e).isSome ∧
    (collisionPointSym2 ω f).isSome ∧
    firstCoordSym2 ω e ≠ firstCoordSym2 ω f ∧
    (∀ w : Fin g, w ∈ e → w ∉ f → ¬ memCollisionSym2 ω f w) ∧
    (∀ w : Fin g, w ∈ f → w ∉ e → ¬ memCollisionSym2 ω e w)}

/-- Definitional unfolding of `separationEvent`. -/
theorem separationEvent_def (g p : ℕ) [Fact (Nat.Prime p)] (e f : Sym2 (Fin g)) :
    separationEvent g p e f =
      {ω | (collisionPointSym2 ω e).isSome ∧
        (collisionPointSym2 ω f).isSome ∧
        firstCoordSym2 ω e ≠ firstCoordSym2 ω f ∧
        (∀ w : Fin g, w ∈ e → w ∉ f → ¬ memCollisionSym2 ω f w) ∧
        (∀ w : Fin g, w ∈ f → w ∉ e → ¬ memCollisionSym2 ω e w)} := by
  rfl

/-- Membership characterization for `separationEvent`. -/
@[simp, grind =]
theorem mem_separationEvent_iff (g p : ℕ) [Fact (Nat.Prime p)] (e f : Sym2 (Fin g))
    (ω : AffineFamily g p) :
    ω ∈ separationEvent g p e f ↔
      (collisionPointSym2 ω e).isSome ∧
      (collisionPointSym2 ω f).isSome ∧
      firstCoordSym2 ω e ≠ firstCoordSym2 ω f ∧
      (∀ w : Fin g, w ∈ e → w ∉ f → ¬ memCollisionSym2 ω f w) ∧
      (∀ w : Fin g, w ∈ f → w ∉ e → ¬ memCollisionSym2 ω e w) := by
  rfl

private lemma firstCoordSym2_of_eq_some {g p : ℕ} [Fact (Nat.Prime p)]
    {ω : AffineFamily g p} {e : Sym2 (Fin g)} {r s : ZMod p}
    (h : collisionPointSym2 ω e = some (r, s)) :
    firstCoordSym2 ω e = r := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [collisionPointSym2_mk] at h
    rw [firstCoordSym2_mk, firstCoord_def, h]
    rfl

private lemma prob_firstCoordSym2_eq_le (g p : ℕ) [Fact (Nat.Prime p)]
    {e f : Sym2 (Fin g)} (hef : e ≠ f) (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) :
    (affineFamilyMeasure g p).real
      {ω | (collisionPointSym2 ω e).isSome ∧ (collisionPointSym2 ω f).isSome ∧
        firstCoordSym2 ω e = firstCoordSym2 ω f} ≤ 1 / (p : ℝ) := by
  have hset :
      {ω : AffineFamily g p | (collisionPointSym2 ω e).isSome ∧
        (collisionPointSym2 ω f).isSome ∧ firstCoordSym2 ω e = firstCoordSym2 ω f} =
      {ω : AffineFamily g p | (collisionPointSym2 ω e).isSome ∧
        (collisionPointSym2 ω f).isSome ∧
        (collisionPointSym2 ω e).map Prod.fst = (collisionPointSym2 ω f).map Prod.fst} := by
    ext ω
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro h1 h2
    rw [Option.isSome_iff_exists] at h1 h2
    rcases h1 with ⟨⟨r₁, s₁⟩, h1⟩
    rcases h2 with ⟨⟨r₂, s₂⟩, h2⟩
    rw [firstCoordSym2_of_eq_some h1, firstCoordSym2_of_eq_some h2, h1, h2]
    simp
  rw [hset]
  exact prob_collision_first_coord_eq_le g p hef he hf

private lemma prob_memCollisionSym2_le (g p : ℕ) [Fact (Nat.Prime p)]
    {f : Sym2 (Fin g)} (hf : ¬ f.IsDiag) {w : Fin g} (hw : w ∉ f) :
    (affineFamilyMeasure g p).real {ω | memCollisionSym2 ω f w} ≤ 1 / (p : ℝ) := by
  induction f using Sym2.ind with
  | _ u' v' =>
    rw [Sym2.mk_isDiag_iff] at hf
    rw [Sym2.mem_iff, not_or] at hw
    let P := affineFamilyMeasure g p
    let C : ZMod p × ZMod p → Set (AffineFamily g p) :=
      fun rs ↦ {ω | collisionPoint ω u' v' = some (rs.1, rs.2)}
    let B : ZMod p × ZMod p → Set (AffineFamily g p) :=
      fun rs ↦ C rs ∩ {ω | affineEval ω w rs.1 = rs.2}
    have hunion : {ω : AffineFamily g p | memCollisionSym2 ω s(u', v') w} =
        ⋃ rs ∈ (Finset.univ : Finset (ZMod p × ZMod p)), B rs := by
      ext ω
      simp only [memCollisionSym2_mk, memCollision_iff, Set.mem_iUnion, Finset.mem_univ,
        exists_prop, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.exists, B, C]
    have hdisj_B : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (ZMod p × ZMod p)) : Set (ZMod p × ZMod p)) B := by
      intro rs₁ _ rs₂ _ hrs
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [B, C, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      exact hrs (Option.some.inj (h1.1.symm.trans h2.1))
    have hdisj_C : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (ZMod p × ZMod p)) : Set (ZMod p × ZMod p)) C := by
      intro rs₁ _ rs₂ _ hrs
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [C, Set.mem_ofPred_eq] at h1 h2
      exact hrs (Option.some.inj (h1.symm.trans h2))
    have hB_eq : ∀ rs : ZMod p × ZMod p, P.real (B rs) = P.real (C rs) * (1 / (p : ℝ)) := by
      intro rs
      rw [measureReal_inter_cond P (C rs) _ (Set.toFinite _).measurableSet
        (prob_collisionPoint_eq_some_pos g p hf rs.1 rs.2).ne']
      congr 1
      let w' : {x : Fin g // x ≠ u' ∧ x ≠ v'} := ⟨w, hw⟩
      have hlaw := collision_composition_bernoulli g p hf rs.1 rs.2 w'
      have hpre : {ω : AffineFamily g p | affineEval ω w rs.1 = rs.2} =
          (fun ω : AffineFamily g p ↦ if affineEval ω w'.1 rs.1 = rs.2 then (1 : ℝ) else 0) ⁻¹'
            {1} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, w']
        split_ifs with h <;> simp [h]
      dsimp only [P, C]
      rw [hpre]
      exact (hlaw.measureReal_eq (measurableSet_singleton 1)).trans
        (bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1)
          (Set.mem_singleton 1) (by simp))
    have hsum_le : (∑ rs : ZMod p × ZMod p, P.real (C rs)) ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj_C (fun _ _ ↦ (Set.toFinite _).measurableSet)
        (fun _ _ ↦ measure_ne_top P _)]
      exact measureReal_le_one
    rw [hunion,
      measureReal_biUnion_finset hdisj_B (fun _ _ ↦ (Set.toFinite _).measurableSet)
        (fun _ _ ↦ measure_ne_top P _),
      Finset.sum_congr rfl (fun rs _ ↦ hB_eq rs), ← Finset.sum_mul]
    have hp_nonneg : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    nlinarith

/-- Upper bound on the complement of the separation event:
$\mathbb{P}[\Omega_{ef}^c] \le \frac{3 + |e \triangle f|}{p} \le \frac{7}{p}$. -/
theorem prob_compl_separationEvent_le (g p : ℕ) [Fact (Nat.Prime p)]
    {e f : Sym2 (Fin g)} (hef : e ≠ f) (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) :
    (affineFamilyMeasure g p).real (separationEvent g p e f)ᶜ ≤
      (3 + #(symmDiff e.toFinset f.toFinset) : ℝ) / (p : ℝ) ∧
    (3 + #(symmDiff e.toFinset f.toFinset) : ℝ) / (p : ℝ) ≤ 7 / (p : ℝ) := by
  let P := affineFamilyMeasure g p
  let A₁ : Set (AffineFamily g p) := {ω | collisionPointSym2 ω e = none}
  let A₂ : Set (AffineFamily g p) := {ω | collisionPointSym2 ω f = none}
  let A₃ : Set (AffineFamily g p) := {ω | (collisionPointSym2 ω e).isSome ∧
    (collisionPointSym2 ω f).isSome ∧ firstCoordSym2 ω e = firstCoordSym2 ω f}
  let A₄ : Set (AffineFamily g p) :=
    ⋃ w ∈ e.toFinset \ f.toFinset, {ω | memCollisionSym2 ω f w}
  let A₅ : Set (AffineFamily g p) :=
    ⋃ w ∈ f.toFinset \ e.toFinset, {ω | memCollisionSym2 ω e w}
  have hcover : (separationEvent g p e f)ᶜ ⊆ A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ := by
    intro ω hω
    rw [Set.mem_compl_iff, mem_separationEvent_iff] at hω
    by_cases h1 : (collisionPointSym2 ω e).isSome
    · by_cases h2 : (collisionPointSym2 ω f).isSome
      · by_cases h3 : firstCoordSym2 ω e ≠ firstCoordSym2 ω f
        · by_cases h4 : ∀ w : Fin g, w ∈ e → w ∉ f → ¬ memCollisionSym2 ω f w
          · have h5 : ∃ w : Fin g, w ∈ f ∧ w ∉ e ∧ memCollisionSym2 ω e w := by
              by_contra! h5'
              exact hω ⟨h1, h2, h3, h4, h5'⟩
            rcases h5 with ⟨w, hwf, hwe, hmem⟩
            refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨w, ?_, hmem⟩)
            exact Finset.mem_sdiff.mpr ⟨Sym2.mem_toFinset.mpr hwf,
              fun h ↦ hwe (Sym2.mem_toFinset.mp h)⟩
          · push Not at h4
            rcases h4 with ⟨w, hwe, hwf, hmem⟩
            refine Set.mem_union_left _ (Set.mem_union_right _
              (Set.mem_iUnion₂.mpr ⟨w, ?_, hmem⟩))
            exact Finset.mem_sdiff.mpr ⟨Sym2.mem_toFinset.mpr hwe,
              fun h ↦ hwf (Sym2.mem_toFinset.mp h)⟩
        · push Not at h3
          exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨h1, h2, h3⟩))
      · rw [Option.not_isSome_iff_eq_none] at h2
        exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_right _ h2)))
    · rw [Option.not_isSome_iff_eq_none] at h1
      exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ h1)))
  have hP₁ : P.real A₁ = 1 / (p : ℝ) := prob_collisionPointSym2_eq_none g p he
  have hP₂ : P.real A₂ = 1 / (p : ℝ) := prob_collisionPointSym2_eq_none g p hf
  have hP₃ : P.real A₃ ≤ 1 / (p : ℝ) := prob_firstCoordSym2_eq_le g p hef he hf
  have hP₄ : P.real A₄ ≤ (#(e.toFinset \ f.toFinset) : ℝ) * (1 / (p : ℝ)) := by
    calc P.real A₄
        ≤ ∑ w ∈ e.toFinset \ f.toFinset, P.real {ω | memCollisionSym2 ω f w} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _w ∈ e.toFinset \ f.toFinset, (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          simp only [Finset.mem_sdiff, Sym2.mem_toFinset] at hw
          exact prob_memCollisionSym2_le g p hf hw.2
      _ = (#(e.toFinset \ f.toFinset) : ℝ) * (1 / (p : ℝ)) := by simp
  have hP₅ : P.real A₅ ≤ (#(f.toFinset \ e.toFinset) : ℝ) * (1 / (p : ℝ)) := by
    calc P.real A₅
        ≤ ∑ w ∈ f.toFinset \ e.toFinset, P.real {ω | memCollisionSym2 ω e w} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _w ∈ f.toFinset \ e.toFinset, (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          simp only [Finset.mem_sdiff, Sym2.mem_toFinset] at hw
          exact prob_memCollisionSym2_le g p he hw.2
      _ = (#(f.toFinset \ e.toFinset) : ℝ) * (1 / (p : ℝ)) := by simp
  have hcard_symm : #(symmDiff e.toFinset f.toFinset) =
      #(e.toFinset \ f.toFinset) + #(f.toFinset \ e.toFinset) := by
    rw [symmDiff_def, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hbound1 : P.real (separationEvent g p e f)ᶜ ≤
      (3 + #(symmDiff e.toFinset f.toFinset) : ℝ) / (p : ℝ) := by
    have hmono : P.real (separationEvent g p e f)ᶜ ≤
        P.real A₁ + P.real A₂ + P.real A₃ + P.real A₄ + P.real A₅ := by
      have hcov' : P.real (separationEvent g p e f)ᶜ ≤ P.real (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) :=
        measureReal_mono hcover (measure_ne_top P _)
      linarith [hcov', measureReal_union_le (μ := P) (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅,
        measureReal_union_le (μ := P) (A₁ ∪ A₂ ∪ A₃) A₄,
        measureReal_union_le (μ := P) (A₁ ∪ A₂) A₃,
        measureReal_union_le (μ := P) A₁ A₂]
    have hcast : ((3 + #(symmDiff e.toFinset f.toFinset) : ℕ) : ℝ) =
        3 + (#(e.toFinset \ f.toFinset) : ℝ) + (#(f.toFinset \ e.toFinset) : ℝ) := by
      rw [hcard_symm]
      push_cast
      ring
    rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_add, hcast]
    have hdiv : (3 + (#(e.toFinset \ f.toFinset) : ℝ) + (#(f.toFinset \ e.toFinset) : ℝ)) /
        (p : ℝ) =
        1 / (p : ℝ) + 1 / (p : ℝ) + 1 / (p : ℝ) +
          (#(e.toFinset \ f.toFinset) : ℝ) * (1 / (p : ℝ)) +
          (#(f.toFinset \ e.toFinset) : ℝ) * (1 / (p : ℝ)) := by
      ring
    linarith [hmono, hP₁, hP₂, hP₃, hP₄, hP₅, hdiv]
  refine ⟨hbound1, ?_⟩
  have hle4 : #(symmDiff e.toFinset f.toFinset) ≤ 4 := by
    have h1 : #(e.toFinset \ f.toFinset) ≤ 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans (Sym2.card_toFinset_of_not_isDiag e he).le
    have h2 : #(f.toFinset \ e.toFinset) ≤ 2 :=
      (Finset.card_le_card Finset.sdiff_subset).trans (Sym2.card_toFinset_of_not_isDiag f hf).le
    omega
  have hnum : (3 + #(symmDiff e.toFinset f.toFinset) : ℝ) ≤ 7 := by
    exact_mod_cast (by omega : 3 + #(symmDiff e.toFinset f.toFinset) ≤ 7)
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p)

end Papers.arxiv_2609_33704

end

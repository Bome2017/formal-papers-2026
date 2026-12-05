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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2609_33704.AffineDesign
public import Papers.arxiv_2609_33704.Hierarchy

import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Testing Procedure and Binary Splitting Decoder (`arXiv:2609.33704v1`)

This module formalizes the non-adaptive affine testing design and deterministic binary splitting
decoder from Hoang Ta, *Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine Splitting*
(`arXiv:2609.33704v1`), under standard Lean axioms:

1. **Stage parameters and design trace space**: final round count `finalRounds`, general ceiling
   round count `generalFinalRounds`, total stage count `totalStages`, stage block count
   `stageNumBlocks`, full design trace space `DesignTrace`, product probability measure
   `designTraceMeasure`, and total query count `queryCount` with upper bound `queryCount_le`.
2. **Affine grid queries and stage retention**: queried vertex subsets `affineGridVertices`,
   pair retention predicate `stageRetainsPair`, graph monotonicity `stageRetainsPair_mono_graph`,
   and guaranteed retention of edge-containing pairs `stageRetainsPair_of_contains_edge`.
3. **Binary child generation and candidate sets**: six child pairs `childrenPairs` with cardinality
   bound `card_childrenPairs_le`, irreflexivity preservation `childrenPairs_not_isDiag`, and
   edge containment `exists_childPair_contains_edge`; recursive candidate sets `candidateSet` and
   output `decoderOutput` with non-diagonality, prefix measurability
   `candidateSet_dependsOn_prefix`, graph monotonicity, and deterministic edge preservation
   `edgeFinset_subset_decoderOutput`.
4. **Workload, word-RAM operation count, and non-adaptive outcome factorization**: stage candidate
   counts `stageCandidateCount`, total workload `totalWorkload`, graph monotonicity
   `totalWorkload_mono_graph`, primitive word-RAM operation count `decoderOps` (`decoderOps_le`),
   the `G`-independent query batch `queryBatch` indexed by `QueryIndex` (`card_queryIndex`), and
   outcome-driven decoders `decoderOutputFromOutcomes` and `decoderOpsFromOutcomes` with exact
   factorization theorems `decoderOutput_eq_fromOutcomes` and `decoderOps_eq_fromOutcomes`.

## Main declarations

- `Papers.arxiv_2609_33704.finalRounds`, `Papers.arxiv_2609_33704.generalFinalRounds`,
  `Papers.arxiv_2609_33704.generalFinalRounds_pow_two`, `Papers.arxiv_2609_33704.totalStages`,
  `Papers.arxiv_2609_33704.stageNumBlocks`, `Papers.arxiv_2609_33704.DesignTrace`,
  `Papers.arxiv_2609_33704.designTraceMeasure`, `Papers.arxiv_2609_33704.queryCount`,
  `Papers.arxiv_2609_33704.queryCount_le`
- `Papers.arxiv_2609_33704.affineGridVertices`, `Papers.arxiv_2609_33704.stageRetainsPair`,
  `Papers.arxiv_2609_33704.stageRetainsPair_mono_graph`,
  `Papers.arxiv_2609_33704.stageRetainsPair_of_contains_edge`
- `Papers.arxiv_2609_33704.childrenPairs`, `Papers.arxiv_2609_33704.card_childrenPairs_le`,
  `Papers.arxiv_2609_33704.childrenPairs_not_isDiag`,
  `Papers.arxiv_2609_33704.exists_childPair_contains_edge`
- `Papers.arxiv_2609_33704.candidateSet`, `Papers.arxiv_2609_33704.candidateSet_not_isDiag`,
  `Papers.arxiv_2609_33704.candidateSet_dependsOn_prefix`,
  `Papers.arxiv_2609_33704.candidateSet_mono_graph`, `Papers.arxiv_2609_33704.decoderOutput`,
  `Papers.arxiv_2609_33704.decoderOutput_mono_graph`,
  `Papers.arxiv_2609_33704.edgeFinset_subset_decoderOutput`
- `Papers.arxiv_2609_33704.stageCandidateCount`, `Papers.arxiv_2609_33704.totalWorkload`,
  `Papers.arxiv_2609_33704.totalWorkload_mono_graph`, `Papers.arxiv_2609_33704.decoderOps`,
  `Papers.arxiv_2609_33704.decoderOps_le`
- `Papers.arxiv_2609_33704.QueryIndex`, `Papers.arxiv_2609_33704.card_queryIndex`,
  `Papers.arxiv_2609_33704.queryBatch`,
  `Papers.arxiv_2609_33704.decoderOutputFromOutcomes`,
  `Papers.arxiv_2609_33704.decoderOutput_eq_fromOutcomes`,
  `Papers.arxiv_2609_33704.decoderOpsFromOutcomes`,
  `Papers.arxiv_2609_33704.decoderOps_eq_fromOutcomes`

## Source correspondence

Corresponds to `main.tex`, Sections 3 and 4.3:
- `\label{sec:testdesign}`, `\label{alg:test}`: `finalRounds`,
  `generalFinalRounds`, `totalStages`, `stageNumBlocks`, `DesignTrace`, `designTraceMeasure`,
  `queryCount`, `queryCount_le`, `affineGridVertices`, `QueryIndex`, `card_queryIndex`,
  `queryBatch`.
- `\label{sec:decoder}`, `\label{alg:decoder}`: `stageRetainsPair`,
  `childrenPairs`, `candidateSet`, `decoderOutput`, `decoderOps`, `decoderOps_le`,
  `decoderOutputFromOutcomes`, `decoderOutput_eq_fromOutcomes`, `decoderOpsFromOutcomes`,
  `decoderOps_eq_fromOutcomes`.
- `\label{eq:workload-def}`: `stageCandidateCount`, `totalWorkload`, `totalWorkload_mono_graph`.
- `\label{sec:main}`, `\label{thm:main}`: `queryCount_le`, `edgeFinset_subset_decoderOutput`,
  `decoderOps_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators Finset

namespace Papers.arxiv_2609_33704

/-! ### Stage Parameters, Design Trace Space, and Query Count -/

/-- Number of final singleton rounds `R = m` for `n = 2 ^ m` vertices. -/
def finalRounds (m : ℕ) : ℕ := m

/-- Definitional unfolding of `finalRounds`. -/
@[simp]
theorem finalRounds_def (m : ℕ) : finalRounds m = m := rfl

/-- General final round count `⌈log₂ n⌉` for an arbitrary vertex count `n`. -/
def generalFinalRounds (n : ℕ) : ℕ := Nat.clog 2 n

/-- Definitional unfolding of `generalFinalRounds`. -/
theorem generalFinalRounds_def (n : ℕ) : generalFinalRounds n = Nat.clog 2 n := rfl

/-- For power-of-two vertex counts `n = 2 ^ m`, `generalFinalRounds (2 ^ m) = m`. -/
@[simp]
theorem generalFinalRounds_pow_two (m : ℕ) : generalFinalRounds (2 ^ m) = m :=
  Nat.clog_pow 2 m one_lt_two

/-- Total number of decoder stages `M = L + R`. -/
noncomputable def totalStages (m : ℕ) (kbar : ℝ) : ℕ :=
  numLevels m kbar + finalRounds m

/-- Definitional unfolding of `totalStages`. -/
theorem totalStages_def (m : ℕ) (kbar : ℝ) :
    totalStages m kbar = numLevels m kbar + finalRounds m :=
  rfl

/-- Non-final level count `L` is at most `totalStages m kbar`. -/
theorem numLevels_le_totalStages (m : ℕ) (kbar : ℝ) :
    numLevels m kbar ≤ totalStages m kbar :=
  Nat.le_add_right _ _

/-- Total stage count satisfies `totalStages m kbar ≤ 2 * m`. -/
theorem totalStages_le_two_mul (m : ℕ) (kbar : ℝ) :
    totalStages m kbar ≤ 2 * m := by
  have hL : numLevels m kbar ≤ m := Nat.sub_le m (baseBlockExp kbar)
  rw [totalStages_def, finalRounds_def]
  omega

/-- Number of blocks active at global stage `t`: `g_t` for `t < L` and `g_L` for `t ≥ L`. -/
noncomputable def stageNumBlocks (m : ℕ) (kbar : ℝ) (t : ℕ) : ℕ :=
  if t < numLevels m kbar then numBlocks kbar t else numBlocks kbar (numLevels m kbar)

/-- At a non-final stage `t < numLevels m kbar`, `stageNumBlocks m kbar t = numBlocks kbar t`. -/
@[simp]
theorem stageNumBlocks_of_lt {m : ℕ} {kbar : ℝ} {t : ℕ} (ht : t < numLevels m kbar) :
    stageNumBlocks m kbar t = numBlocks kbar t := by
  unfold stageNumBlocks
  split_ifs
  rfl

/-- At a final-round stage `numLevels m kbar ≤ t`,
`stageNumBlocks m kbar t = numBlocks kbar (numLevels m kbar)`. -/
@[simp]
theorem stageNumBlocks_of_le {m : ℕ} {kbar : ℝ} {t : ℕ} (ht : numLevels m kbar ≤ t) :
    stageNumBlocks m kbar t = numBlocks kbar (numLevels m kbar) := by
  unfold stageNumBlocks
  split_ifs with h
  · exact absurd h (not_lt_of_ge ht)
  · rfl

/-- At stage `0`, `stageNumBlocks m kbar 0 = numBlocks kbar 0`. -/
@[simp]
theorem stageNumBlocks_zero (m : ℕ) (kbar : ℝ) :
    stageNumBlocks m kbar 0 = numBlocks kbar 0 := by
  by_cases h : 0 < numLevels m kbar
  · exact stageNumBlocks_of_lt h
  · have hle : numLevels m kbar ≤ 0 := not_lt.mp h
    have h0 : numLevels m kbar = 0 := Nat.eq_zero_of_le_zero hle
    rw [stageNumBlocks_of_le hle, h0]

/-- At stage `totalStages m kbar`, `stageNumBlocks` equals `numBlocks kbar (numLevels m kbar)`. -/
@[simp]
theorem stageNumBlocks_totalStages (m : ℕ) (kbar : ℝ) :
    stageNumBlocks m kbar (totalStages m kbar) = numBlocks kbar (numLevels m kbar) :=
  stageNumBlocks_of_le (numLevels_le_totalStages m kbar)

/-- After one non-final step `t < numLevels m kbar`,
`stageNumBlocks m kbar (t + 1) = numBlocks kbar (t + 1)`. -/
theorem stageNumBlocks_succ_of_lt {m : ℕ} {kbar : ℝ} {t : ℕ} (ht : t < numLevels m kbar) :
    stageNumBlocks m kbar (t + 1) = numBlocks kbar (t + 1) := by
  unfold stageNumBlocks
  split_ifs with h
  · rfl
  · have heq : t + 1 = numLevels m kbar := by omega
    rw [heq]

/-- Every stage has strictly positive block count. -/
theorem stageNumBlocks_pos (m : ℕ) (kbar : ℝ) (t : ℕ) :
    0 < stageNumBlocks m kbar t := by
  unfold stageNumBlocks
  split_ifs <;> exact numBlocks_pos _ _

/-- Full trace of independent affine families across all `totalStages m kbar` stages. -/
abbrev DesignTrace (m : ℕ) (kbar : ℝ) (p : ℕ) : Type :=
  ∀ t : Fin (totalStages m kbar), AffineFamily (stageNumBlocks m kbar t.val) p

/-- Product probability measure on `DesignTrace m kbar p` across all stages. -/
noncomputable def designTraceMeasure (m : ℕ) (kbar : ℝ) (p : ℕ) [NeZero p] :
    Measure (DesignTrace m kbar p) :=
  Measure.pi fun t ↦ affineFamilyMeasure (stageNumBlocks m kbar t.val) p

/-- Definitional unfolding of `designTraceMeasure`. -/
theorem designTraceMeasure_def (m : ℕ) (kbar : ℝ) (p : ℕ) [NeZero p] :
    designTraceMeasure m kbar p =
      Measure.pi fun t ↦ affineFamilyMeasure (stageNumBlocks m kbar t.val) p :=
  rfl

/-- `designTraceMeasure m kbar p` is a probability measure. -/
instance instIsProbabilityMeasureDesignTrace (m : ℕ) (kbar : ℝ) (p : ℕ) [NeZero p] :
    IsProbabilityMeasure (designTraceMeasure m kbar p) := by
  rw [designTraceMeasure_def]
  infer_instance

/-- Total number of non-adaptive edge-detecting queries issued across all stages:
`M * p ^ 2`. -/
noncomputable def queryCount (m : ℕ) (kbar : ℝ) : ℕ :=
  totalStages m kbar * (designPrime kbar) ^ 2

/-- Definitional unfolding of `queryCount`. -/
theorem queryCount_def (m : ℕ) (kbar : ℝ) :
    queryCount m kbar = totalStages m kbar * (designPrime kbar) ^ 2 :=
  rfl

private lemma designPrime_lt_two_mul_mul_sqrt {kbar : ℝ} (hk : 1 ≤ kbar) :
    (designPrime kbar : ℝ) < 2 * (C1Const : ℝ) * √kbar := by
  set N : ℕ := ⌈(C1Const : ℝ) * √kbar⌉₊
  have hsqrt : (1 : ℝ) ≤ √kbar := Real.one_le_sqrt.mpr hk
  have hmul : (2000 : ℝ) ≤ (C1Const : ℝ) * √kbar := by
    have hc : (C1Const : ℝ) = 2000 := rfl
    nlinarith
  have hN_ge : 2000 ≤ N := by exact_mod_cast hmul.trans (Nat.le_ceil _)
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (N - 1) (by omega)
  have hfind_le : designPrime kbar ≤ q :=
    Nat.find_min' (Nat.exists_infinite_primes N) ⟨by omega, hq_prime⟩
  have hnat : designPrime kbar ≤ 2 * (N - 1) := le_trans hfind_le hq_le
  have hcast : (designPrime kbar : ℝ) ≤ 2 * ((N : ℝ) - 1) := by
    have h1 : 1 ≤ N := by omega
    have hreal : ((designPrime kbar : ℕ) : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one] at hreal
  have hceil : (N : ℝ) < (C1Const : ℝ) * √kbar + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-- Upper bounds on the total query count for `1 ≤ kbar` and `baseBlockExp kbar ≤ m`:
`queryCount m kbar ≤ 2 * m * (2 * C1Const * √kbar + 2) ^ 2` and
`queryCount m kbar ≤ 32008008 * kbar * m`. -/
theorem queryCount_le {m : ℕ} {kbar : ℝ} (hk : 1 ≤ kbar) (hm : baseBlockExp kbar ≤ m) :
    (queryCount m kbar : ℝ) ≤ 2 * (m : ℝ) * (2 * (C1Const : ℝ) * √kbar + 2) ^ 2 ∧
      (queryCount m kbar : ℝ) ≤ 32008008 * kbar * m := by
  have hk0 : 0 ≤ kbar := le_trans zero_le_one hk
  have hp0 : (0 : ℝ) ≤ (designPrime kbar : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hstages : (totalStages m kbar : ℝ) ≤ 2 * (m : ℝ) := by
    have hL : numLevels m kbar = m - baseBlockExp kbar := rfl
    rw [totalStages_def, hL, finalRounds_def, Nat.cast_add, Nat.cast_sub hm]
    linarith [Nat.cast_nonneg (α := ℝ) (baseBlockExp kbar)]
  have hp_lt1 : (designPrime kbar : ℝ) < 2 * (C1Const : ℝ) * √kbar + 2 :=
    designPrime_lt hk
  have hp_sq1 : (designPrime kbar : ℝ) ^ 2 ≤ (2 * (C1Const : ℝ) * √kbar + 2) ^ 2 := by
    nlinarith
  have hbound1 :
      (queryCount m kbar : ℝ) ≤ 2 * (m : ℝ) * (2 * (C1Const : ℝ) * √kbar + 2) ^ 2 := by
    rw [queryCount_def, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul hstages hp_sq1 (sq_nonneg _) (by positivity)
  have hp_lt2 : (designPrime kbar : ℝ) < 2 * (C1Const : ℝ) * √kbar :=
    designPrime_lt_two_mul_mul_sqrt hk
  have hp_sq2 : (designPrime kbar : ℝ) ^ 2 ≤ 16000000 * kbar := by
    have hc : (C1Const : ℝ) = 2000 := rfl
    have h4000 : (designPrime kbar : ℝ) < 4000 * √kbar := by
      rw [hc] at hp_lt2
      linarith
    have hsq : (designPrime kbar : ℝ) ^ 2 ≤ (4000 * √kbar) ^ 2 := by nlinarith
    have hsqrt_sq : (4000 * √kbar) ^ 2 = 16000000 * kbar := by
      rw [mul_pow, Real.sq_sqrt hk0]
      norm_num
    linarith
  have hbound2 : (queryCount m kbar : ℝ) ≤ 32008008 * kbar * m := by
    rw [queryCount_def, Nat.cast_mul, Nat.cast_pow]
    have hmul : (totalStages m kbar : ℝ) * (designPrime kbar : ℝ) ^ 2 ≤
        (2 * (m : ℝ)) * (16000000 * kbar) :=
      mul_le_mul hstages hp_sq2 (sq_nonneg _) (by positivity)
    have hkm0 : 0 ≤ kbar * (m : ℝ) := mul_nonneg hk0 hm0
    nlinarith
  exact ⟨hbound1, hbound2⟩

/-! ### Affine Grid Queries and Stage Retention -/

/-- Queried vertex subset `S_{r,s}` at level `j`: union of all level-`j` blocks `u` whose
affine map satisfies `P_u(r) = s`. -/
noncomputable def affineGridVertices (m : ℕ) (kbar : ℝ) (j p : ℕ)
    (ω : AffineFamily (numBlocks kbar j) p) (r s : ZMod p) : Finset (Fin (2 ^ m)) :=
  (Finset.univ.filter (fun u : Fin (numBlocks kbar j) ↦ affineEval ω u r = s)).biUnion
    (blockFinset m kbar j)

/-- Membership characterization of `affineGridVertices`. -/
@[simp]
theorem mem_affineGridVertices_iff {m : ℕ} {kbar : ℝ} {j p : ℕ}
    {ω : AffineFamily (numBlocks kbar j) p} {r s : ZMod p} {x : Fin (2 ^ m)} :
    x ∈ affineGridVertices m kbar j p ω r s ↔
      ∃ u : Fin (numBlocks kbar j), affineEval ω u r = s ∧ x ∈ blockFinset m kbar j u := by
  simp [affineGridVertices]

/-- Stage retention predicate for a block pair `e`: retained if its two blocks share the same
slope (`collisionPointSym2 ω e = none`) or if their unique collision grid query returns `1`. -/
def stageRetainsPair {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (j : ℕ)
    (ω : AffineFamily (numBlocks kbar j) p)
    (e : Sym2 (Fin (numBlocks kbar j))) : Prop :=
  collisionPointSym2 ω e = none ∨
    ∃ r s, collisionPointSym2 ω e = some (r, s) ∧
      edgeQueryFinset G (affineGridVertices m kbar j p ω r s) = 1

/-- Definitional unfolding of `stageRetainsPair`. -/
theorem stageRetainsPair_def {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (j : ℕ)
    (ω : AffineFamily (numBlocks kbar j) p)
    (e : Sym2 (Fin (numBlocks kbar j))) :
    stageRetainsPair G j ω e ↔
      collisionPointSym2 ω e = none ∨
        ∃ r s, collisionPointSym2 ω e = some (r, s) ∧
          edgeQueryFinset G (affineGridVertices m kbar j p ω r s) = 1 :=
  Iff.rfl

/-- Evaluation of `stageRetainsPair` on an unordered pair `s(u, v)`. -/
@[simp]
theorem stageRetainsPair_mk {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (j : ℕ)
    (ω : AffineFamily (numBlocks kbar j) p) (u v : Fin (numBlocks kbar j)) :
    stageRetainsPair G j ω s(u, v) ↔
      collisionPoint ω u v = none ∨
        ∃ r s, collisionPoint ω u v = some (r, s) ∧
          edgeQueryFinset G (affineGridVertices m kbar j p ω r s) = 1 :=
  Iff.rfl

/-- `edgeQueryFinset` is monotone with respect to subgraph inclusion `G ≤ G'`. -/
theorem edgeQueryFinset_mono_graph {V : Type*} {G G' : SimpleGraph V} (hGG' : G ≤ G')
    (S : Finset V) :
    edgeQueryFinset G S ≤ edgeQueryFinset G' S := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (edgeQueryFinset_le_one G S) with h0 | h1
  · rw [h0]
    exact Nat.zero_le _
  · rw [edgeQueryFinset_eq_one_iff] at h1
    rcases h1 with ⟨x, hx, y, hy, hxy⟩
    rw [(edgeQueryFinset_eq_one_iff G' S).mpr ⟨x, hx, y, hy, hGG' hxy⟩]
    exact edgeQueryFinset_le_one G S

/-- Pair retention is monotone with respect to subgraph inclusion `G ≤ G'`. -/
theorem stageRetainsPair_mono_graph {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G G' : SimpleGraph (Fin (2 ^ m))} (hGG' : G ≤ G') (j : ℕ)
    (ω : AffineFamily (numBlocks kbar j) p)
    (e : Sym2 (Fin (numBlocks kbar j))) :
    stageRetainsPair G j ω e → stageRetainsPair G' j ω e := by
  rintro (hnone | ⟨r, s, hsome, hq⟩)
  · exact Or.inl hnone
  · refine Or.inr ⟨r, s, hsome, ?_⟩
    have hle := edgeQueryFinset_mono_graph hGG' (affineGridVertices m kbar j p ω r s)
    have hle1 := edgeQueryFinset_le_one G' (affineGridVertices m kbar j p ω r s)
    omega

/-- If `e = s(u, v)` and `G` contains an edge `{x, y}` inside `blockFinset u ∪ blockFinset v`,
then `stageRetainsPair G j ω e` holds for every affine family `ω`. -/
theorem stageRetainsPair_of_contains_edge {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (j : ℕ)
    (ω : AffineFamily (numBlocks kbar j) p)
    {e : Sym2 (Fin (numBlocks kbar j))} {u v : Fin (numBlocks kbar j)}
    (he : e = s(u, v)) {x y : Fin (2 ^ m)}
    (hx : x ∈ blockFinset m kbar j u ∪ blockFinset m kbar j v)
    (hy : y ∈ blockFinset m kbar j u ∪ blockFinset m kbar j v)
    (hxy : G.Adj x y) :
    stageRetainsPair G j ω e := by
  subst he
  rw [stageRetainsPair_mk]
  cases hcp : collisionPoint ω u v with
  | none => exact Or.inl rfl
  | some rs =>
    rcases rs with ⟨r, s⟩
    rw [collisionPoint_eq_some_iff] at hcp
    refine Or.inr ⟨r, s, rfl, (edgeQueryFinset_eq_one_iff _ _).mpr ⟨x, ?_, y, ?_, hxy⟩⟩
    · rw [mem_affineGridVertices_iff]
      rcases Finset.mem_union.mp hx with hxu | hxv
      · exact ⟨u, hcp.2.1, hxu⟩
      · exact ⟨v, hcp.2.2, hxv⟩
    · rw [mem_affineGridVertices_iff]
      rcases Finset.mem_union.mp hy with hyu | hyv
      · exact ⟨u, hcp.2.1, hyu⟩
      · exact ⟨v, hcp.2.2, hyv⟩

/-! ### Six Child Pairs and Binary Splitting Candidate Sets -/

/-- The six child block pairs generated by a retained pair `e` at level `j`. -/
noncomputable def childrenPairs (kbar : ℝ) (j : ℕ)
    (e : Sym2 (Fin (numBlocks kbar j))) : Finset (Sym2 (Fin (numBlocks kbar (j + 1)))) :=
  Sym2.lift ⟨fun u v ↦
    {s(leftChild kbar j u, leftChild kbar j v),
     s(leftChild kbar j u, rightChild kbar j v),
     s(rightChild kbar j u, leftChild kbar j v),
     s(rightChild kbar j u, rightChild kbar j v),
     s(leftChild kbar j u, rightChild kbar j u),
     s(leftChild kbar j v, rightChild kbar j v)},
    fun u v ↦ by
      ext c
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h1 : s(leftChild kbar j v, leftChild kbar j u) =
          s(leftChild kbar j u, leftChild kbar j v) := Sym2.eq_swap
      have h2 : s(leftChild kbar j v, rightChild kbar j u) =
          s(rightChild kbar j u, leftChild kbar j v) := Sym2.eq_swap
      have h3 : s(rightChild kbar j v, leftChild kbar j u) =
          s(leftChild kbar j u, rightChild kbar j v) := Sym2.eq_swap
      have h4 : s(rightChild kbar j v, rightChild kbar j u) =
          s(rightChild kbar j u, rightChild kbar j v) := Sym2.eq_swap
      rw [h1, h2, h3, h4]
      tauto⟩ e

/-- Evaluation of `childrenPairs` on an explicit pair `s(u, v)`. -/
@[simp]
theorem childrenPairs_mk (kbar : ℝ) (j : ℕ) (u v : Fin (numBlocks kbar j)) :
    childrenPairs kbar j s(u, v) =
      {s(leftChild kbar j u, leftChild kbar j v),
       s(leftChild kbar j u, rightChild kbar j v),
       s(rightChild kbar j u, leftChild kbar j v),
       s(rightChild kbar j u, rightChild kbar j v),
       s(leftChild kbar j u, rightChild kbar j u),
       s(leftChild kbar j v, rightChild kbar j v)} :=
  rfl

/-- Each parent pair generates at most `6` child pairs. -/
theorem card_childrenPairs_le (kbar : ℝ) (j : ℕ) (e : Sym2 (Fin (numBlocks kbar j))) :
    #(childrenPairs kbar j e) ≤ 6 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [childrenPairs_mk]
    repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Finset.card_singleton _).le

/-- All child pairs of a non-diagonal pair are non-diagonal. -/
theorem childrenPairs_not_isDiag {kbar : ℝ} {j : ℕ} {e : Sym2 (Fin (numBlocks kbar j))}
    (he : ¬ e.IsDiag) :
    ∀ c ∈ childrenPairs kbar j e, ¬ c.IsDiag := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at he
    have huv : u.val ≠ v.val := fun h ↦ he (Fin.ext h)
    intro c hc
    rw [childrenPairs_mk] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [Sym2.mk_isDiag_iff, Fin.ext_iff] <;>
      simp only [val_leftChild, val_rightChild] <;>
      omega

/-- Every pair of vertices `x, y` in the union of two level-`j` blocks `{u, v}` belongs to the
union of at least one child pair in `childrenPairs kbar j e`. -/
theorem exists_childPair_contains_edge {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hj : j < numLevels m kbar) (hm : baseBlockExp kbar ≤ m)
    {e : Sym2 (Fin (numBlocks kbar j))} {u v : Fin (numBlocks kbar j)}
    (he : e = s(u, v)) {x y : Fin (2 ^ m)}
    (hx : x ∈ blockFinset m kbar j u ∪ blockFinset m kbar j v)
    (hy : y ∈ blockFinset m kbar j u ∪ blockFinset m kbar j v) :
    ∃ e' ∈ childrenPairs kbar j e,
      ∃ u' v' : Fin (numBlocks kbar (j + 1)),
        e' = s(u', v') ∧
        x ∈ blockFinset m kbar (j + 1) u' ∪ blockFinset m kbar (j + 1) v' ∧
        y ∈ blockFinset m kbar (j + 1) u' ∪ blockFinset m kbar (j + 1) v' := by
  subst he
  set uL := leftChild kbar j u
  set uR := rightChild kbar j u
  set vL := leftChild kbar j v
  set vR := rightChild kbar j v
  have hbu : blockFinset m kbar j u =
      blockFinset m kbar (j + 1) uL ∪ blockFinset m kbar (j + 1) uR :=
    blockFinset_eq_union_children hj hm u
  have hbv : blockFinset m kbar j v =
      blockFinset m kbar (j + 1) vL ∪ blockFinset m kbar (j + 1) vR :=
    blockFinset_eq_union_children hj hm v
  have hx_cases :
      (∃ bx, (bx = uL ∨ bx = uR) ∧ x ∈ blockFinset m kbar (j + 1) bx) ∨
      (∃ bx, (bx = vL ∨ bx = vR) ∧ x ∈ blockFinset m kbar (j + 1) bx) := by
    rcases Finset.mem_union.mp hx with hxu | hxv
    · rw [hbu, Finset.mem_union] at hxu
      rcases hxu with h1 | h2
      · exact Or.inl ⟨uL, Or.inl rfl, h1⟩
      · exact Or.inl ⟨uR, Or.inr rfl, h2⟩
    · rw [hbv, Finset.mem_union] at hxv
      rcases hxv with h1 | h2
      · exact Or.inr ⟨vL, Or.inl rfl, h1⟩
      · exact Or.inr ⟨vR, Or.inr rfl, h2⟩
  have hy_cases :
      (∃ by_, (by_ = uL ∨ by_ = uR) ∧ y ∈ blockFinset m kbar (j + 1) by_) ∨
      (∃ by_, (by_ = vL ∨ by_ = vR) ∧ y ∈ blockFinset m kbar (j + 1) by_) := by
    rcases Finset.mem_union.mp hy with hyu | hyv
    · rw [hbu, Finset.mem_union] at hyu
      rcases hyu with h1 | h2
      · exact Or.inl ⟨uL, Or.inl rfl, h1⟩
      · exact Or.inl ⟨uR, Or.inr rfl, h2⟩
    · rw [hbv, Finset.mem_union] at hyv
      rcases hyv with h1 | h2
      · exact Or.inr ⟨vL, Or.inl rfl, h1⟩
      · exact Or.inr ⟨vR, Or.inr rfl, h2⟩
  rcases hx_cases with ⟨bx, hbx, hxmem⟩ | ⟨bx, hbx, hxmem⟩ <;>
    rcases hy_cases with ⟨by_, hby, hymem⟩ | ⟨by_, hby, hymem⟩
  · refine ⟨s(uL, uR), ?_, uL, uR, rfl, ?_, ?_⟩
    · rw [childrenPairs_mk]
      simp [uL, uR]
    · rcases hbx with rfl | rfl <;> simp [hxmem]
    · rcases hby with rfl | rfl <;> simp [hymem]
  · refine ⟨s(bx, by_), ?_, bx, by_, rfl, Finset.mem_union_left _ hxmem,
      Finset.mem_union_right _ hymem⟩
    rw [childrenPairs_mk]
    rcases hbx with rfl | rfl <;> rcases hby with rfl | rfl <;> simp [uL, uR, vL, vR]
  · refine ⟨s(by_, bx), ?_, by_, bx, rfl, Finset.mem_union_right _ hxmem,
      Finset.mem_union_left _ hymem⟩
    rw [childrenPairs_mk]
    rcases hby with rfl | rfl <;> rcases hbx with rfl | rfl <;> simp [uL, uR, vL, vR]
  · refine ⟨s(vL, vR), ?_, vL, vR, rfl, ?_, ?_⟩
    · rw [childrenPairs_mk]
      simp [vL, vR]
    · rcases hbx with rfl | rfl <;> simp [hxmem]
    · rcases hby with rfl | rfl <;> simp [hymem]

/-- Mapping unordered pairs along `Fin.cast` is injective. -/
theorem sym2_map_fin_cast_injective {a b : ℕ} (h : a = b) :
    Function.Injective (Sym2.map (Fin.cast h)) := by
  intro e₁ e₂ he
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff, Fin.ext_iff, Fin.val_cast] at he ⊢
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩

private lemma sym2_map_fin_cast_isDiag {a b : ℕ} (h : a = b) (e : Sym2 (Fin a)) :
    (Sym2.map (Fin.cast h) e).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | _ x y =>
    simp [Fin.ext_iff]

/-- Extract the level-`t` affine family from a design trace at non-final stage
`t < numLevels m kbar`. -/
noncomputable def stageNonFinalFamily {m : ℕ} {kbar : ℝ} {p : ℕ}
    (ω : DesignTrace m kbar p) {t : ℕ} (ht : t < numLevels m kbar) :
    AffineFamily (numBlocks kbar t) p :=
  fun u ↦ ω ⟨t, lt_of_lt_of_le ht (numLevels_le_totalStages m kbar)⟩
    (u.cast (stageNumBlocks_of_lt ht).symm)

/-- Definitional unfolding of `stageNonFinalFamily`. -/
theorem stageNonFinalFamily_def {m : ℕ} {kbar : ℝ} {p : ℕ}
    (ω : DesignTrace m kbar p) {t : ℕ} (ht : t < numLevels m kbar)
    (u : Fin (numBlocks kbar t)) :
    stageNonFinalFamily ω ht u =
      ω ⟨t, lt_of_lt_of_le ht (numLevels_le_totalStages m kbar)⟩
        (u.cast (stageNumBlocks_of_lt ht).symm) :=
  rfl

/-- Extract the singleton-level affine family from a design trace at final-round stage
`numLevels m kbar ≤ t < totalStages m kbar`. -/
noncomputable def stageFinalFamily {m : ℕ} {kbar : ℝ} {p : ℕ}
    (ω : DesignTrace m kbar p) {t : ℕ}
    (htL : numLevels m kbar ≤ t) (htM : t < totalStages m kbar) :
    AffineFamily (numBlocks kbar (numLevels m kbar)) p :=
  fun u ↦ ω ⟨t, htM⟩ (u.cast (stageNumBlocks_of_le htL).symm)

/-- Definitional unfolding of `stageFinalFamily`. -/
theorem stageFinalFamily_def {m : ℕ} {kbar : ℝ} {p : ℕ}
    (ω : DesignTrace m kbar p) {t : ℕ}
    (htL : numLevels m kbar ≤ t) (htM : t < totalStages m kbar)
    (u : Fin (numBlocks kbar (numLevels m kbar))) :
    stageFinalFamily ω htL htM u =
      ω ⟨t, htM⟩ (u.cast (stageNumBlocks_of_le htL).symm) :=
  rfl

/-- Candidate set `PD_t` entering global stage `t` (`0 ≤ t ≤ totalStages m kbar`). -/
noncomputable def candidateSet (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    (t : ℕ) → Finset (Sym2 (Fin (stageNumBlocks m kbar t)))
  | 0 => by
      classical
      exact (⊤ : SimpleGraph (Fin (numBlocks kbar 0))).edgeFinset.map
        ⟨Sym2.map (Fin.cast (stageNumBlocks_zero m kbar).symm),
          sym2_map_fin_cast_injective _⟩
  | t + 1 => by
      classical
      let prev := candidateSet m kbar p G ω t
      if htM : t < totalStages m kbar then
        if htL : t < numLevels m kbar then
          let prev' : Finset (Sym2 (Fin (numBlocks kbar t))) :=
            prev.map ⟨Sym2.map (Fin.cast (stageNumBlocks_of_lt htL)),
              sym2_map_fin_cast_injective _⟩
          let next : Finset (Sym2 (Fin (numBlocks kbar (t + 1)))) :=
            (prev'.filter (stageRetainsPair G t (stageNonFinalFamily ω htL))).biUnion
              (childrenPairs kbar t)
          exact next.map ⟨Sym2.map (Fin.cast (stageNumBlocks_succ_of_lt htL).symm),
            sym2_map_fin_cast_injective _⟩
        else
          have htL' : numLevels m kbar ≤ t := le_of_not_gt htL
          let L := numLevels m kbar
          let prev' : Finset (Sym2 (Fin (numBlocks kbar L))) :=
            prev.map ⟨Sym2.map (Fin.cast (stageNumBlocks_of_le htL')),
              sym2_map_fin_cast_injective _⟩
          let next : Finset (Sym2 (Fin (numBlocks kbar L))) :=
            prev'.filter (stageRetainsPair G L (stageFinalFamily ω htL' htM))
          exact next.map
            ⟨Sym2.map (Fin.cast (stageNumBlocks_of_le (Nat.le_succ_of_le htL')).symm),
              sym2_map_fin_cast_injective _⟩
      else
        have htL' : numLevels m kbar ≤ t :=
          le_trans (numLevels_le_totalStages m kbar) (le_of_not_gt htM)
        exact prev.map ⟨Sym2.map (Fin.cast
          ((stageNumBlocks_of_le htL').trans
            (stageNumBlocks_of_le (Nat.le_succ_of_le htL')).symm)),
          sym2_map_fin_cast_injective _⟩

/-- Membership in `candidateSet` at stage `0`. -/
theorem mem_candidateSet_zero {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} {ω : DesignTrace m kbar p}
    {e : Sym2 (Fin (stageNumBlocks m kbar 0))} :
    e ∈ candidateSet m kbar p G ω 0 ↔ ¬ e.IsDiag := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    rw [candidateSet, Finset.mem_map]
    constructor
    · rintro ⟨e₀, he₀, heq⟩
      have hnd := (⊤ : SimpleGraph (Fin (numBlocks kbar 0))).not_isDiag_of_mem_edgeFinset he₀
      dsimp only [Function.Embedding.coeFn_mk] at heq
      rw [← heq, sym2_map_fin_cast_isDiag]
      exact hnd
    · intro hnd
      rw [Sym2.mk_isDiag_iff] at hnd
      refine ⟨s(u.cast (stageNumBlocks_zero m kbar), v.cast (stageNumBlocks_zero m kbar)), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        intro hcast
        exact hnd (Fin.ext (by simpa using congrArg Fin.val hcast))
      · simp

/-- Membership in `candidateSet` after a non-final stage `t < numLevels m kbar`. -/
theorem mem_candidateSet_succ_of_lt {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} {ω : DesignTrace m kbar p} {t : ℕ}
    (ht : t < numLevels m kbar)
    {e' : Sym2 (Fin (stageNumBlocks m kbar (t + 1)))} :
    e' ∈ candidateSet m kbar p G ω (t + 1) ↔
      ∃ e ∈ candidateSet m kbar p G ω t,
        stageRetainsPair G t (stageNonFinalFamily ω ht)
          (Sym2.map (Fin.cast (stageNumBlocks_of_lt ht)) e) ∧
        Sym2.map (Fin.cast (stageNumBlocks_succ_of_lt ht)) e' ∈
          childrenPairs kbar t (Sym2.map (Fin.cast (stageNumBlocks_of_lt ht)) e) := by
  classical
  have htM : t < totalStages m kbar := lt_of_lt_of_le ht (numLevels_le_totalStages m kbar)
  rw [candidateSet]
  dsimp only
  rw [dite_eq_left htM, dite_eq_left ht]
  constructor
  · intro hmem
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨c, hc_bi, rfl⟩
    rw [Finset.mem_biUnion] at hc_bi
    rcases hc_bi with ⟨e₀, he₀_filt, hc⟩
    rw [Finset.mem_filter, Finset.mem_map] at he₀_filt
    rcases he₀_filt with ⟨⟨e, he, rfl⟩, hret⟩
    refine ⟨e, he, hret, ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    have hinv : Sym2.map (Fin.cast (stageNumBlocks_succ_of_lt ht))
        (Sym2.map (Fin.cast (stageNumBlocks_succ_of_lt ht).symm) c) = c := by
      induction c using Sym2.ind with | _ a b => simp
    rwa [hinv]
  · rintro ⟨e, he, hret, hc⟩
    rw [Finset.mem_map]
    refine ⟨Sym2.map (Fin.cast (stageNumBlocks_succ_of_lt ht)) e', ?_, ?_⟩
    · rw [Finset.mem_biUnion]
      refine ⟨Sym2.map (Fin.cast (stageNumBlocks_of_lt ht)) e, ?_, hc⟩
      rw [Finset.mem_filter, Finset.mem_map]
      exact ⟨⟨e, he, rfl⟩, hret⟩
    · induction e' using Sym2.ind with | _ a b => simp

/-- Membership in `candidateSet` after a final-round stage
`numLevels m kbar ≤ t < totalStages m kbar`. -/
theorem mem_candidateSet_succ_of_le {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} {ω : DesignTrace m kbar p} {t : ℕ}
    (htL : numLevels m kbar ≤ t) (htM : t < totalStages m kbar)
    {e' : Sym2 (Fin (stageNumBlocks m kbar (t + 1)))} :
    e' ∈ candidateSet m kbar p G ω (t + 1) ↔
      ∃ e ∈ candidateSet m kbar p G ω t,
        stageRetainsPair G (numLevels m kbar) (stageFinalFamily ω htL htM)
          (Sym2.map (Fin.cast (stageNumBlocks_of_le htL)) e) ∧
        Sym2.map (Fin.cast (stageNumBlocks_of_le (Nat.le_succ_of_le htL))) e' =
          Sym2.map (Fin.cast (stageNumBlocks_of_le htL)) e := by
  classical
  have hnot : ¬ (t < numLevels m kbar) := not_lt_of_ge htL
  rw [candidateSet]
  dsimp only
  rw [dite_eq_left htM, dite_eq_right hnot]
  constructor
  · intro hmem
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨e₀, he₀_filt, rfl⟩
    rw [Finset.mem_filter, Finset.mem_map] at he₀_filt
    rcases he₀_filt with ⟨⟨e, he, rfl⟩, hret⟩
    refine ⟨e, he, hret, ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    induction e using Sym2.ind with | _ a b => simp
  · rintro ⟨e, he, hret, heq⟩
    rw [Finset.mem_map]
    refine ⟨Sym2.map (Fin.cast (stageNumBlocks_of_le htL)) e, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_map]
      exact ⟨⟨e, he, rfl⟩, hret⟩
    · dsimp only [Function.Embedding.coeFn_mk]
      rw [← heq]
      induction e' using Sym2.ind with | _ a b => simp

/-- Every element in `candidateSet m kbar p G ω t` is non-diagonal. -/
theorem candidateSet_not_isDiag (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    ∀ e ∈ candidateSet m kbar p G ω t, ¬ e.IsDiag := by
  induction t with
  | zero =>
    intro e he
    exact mem_candidateSet_zero.mp he
  | succ t ih =>
    intro e' he'
    by_cases htM : t < totalStages m kbar
    · by_cases htL : t < numLevels m kbar
      · rw [mem_candidateSet_succ_of_lt htL] at he'
        rcases he' with ⟨e, he, _, hc⟩
        have he_nd : ¬ (Sym2.map (Fin.cast (stageNumBlocks_of_lt htL)) e).IsDiag := by
          rw [sym2_map_fin_cast_isDiag]
          exact ih e he
        have hc_nd := childrenPairs_not_isDiag he_nd _ hc
        rw [sym2_map_fin_cast_isDiag] at hc_nd
        exact hc_nd
      · have htL' : numLevels m kbar ≤ t := le_of_not_gt htL
        rw [mem_candidateSet_succ_of_le htL' htM] at he'
        rcases he' with ⟨e, he, _, heq⟩
        have he_nd : ¬ (Sym2.map (Fin.cast (stageNumBlocks_of_le htL')) e).IsDiag := by
          rw [sym2_map_fin_cast_isDiag]
          exact ih e he
        rw [← heq, sym2_map_fin_cast_isDiag] at he_nd
        exact he_nd
    · rw [candidateSet] at he'
      dsimp only at he'
      rw [dite_eq_right htM, Finset.mem_map] at he'
      rcases he' with ⟨e, he, rfl⟩
      dsimp only [Function.Embedding.coeFn_mk]
      rw [sym2_map_fin_cast_isDiag]
      exact ih e he

/-- `candidateSet m kbar p G ω t` depends only on the prefix of stage families strictly before
stage `t`. -/
theorem candidateSet_dependsOn_prefix (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (t : ℕ) :
    ∀ ω ω' : DesignTrace m kbar p,
      (∀ s : Fin (totalStages m kbar), s.val < t → ω s = ω' s) →
      candidateSet m kbar p G ω t = candidateSet m kbar p G ω' t := by
  induction t with
  | zero =>
    intro ω ω' _
    rfl
  | succ t ih =>
    intro ω ω' hprefix
    have hprev : candidateSet m kbar p G ω t = candidateSet m kbar p G ω' t :=
      ih ω ω' fun s hs ↦ hprefix s (Nat.lt_succ_of_lt hs)
    by_cases htM : t < totalStages m kbar
    · have hstage : ω ⟨t, htM⟩ = ω' ⟨t, htM⟩ :=
        hprefix ⟨t, htM⟩ (Nat.lt_succ_self t)
      by_cases htL : t < numLevels m kbar
      · have hfam : stageNonFinalFamily ω htL = stageNonFinalFamily ω' htL := by
          funext u
          simp only [stageNonFinalFamily, hstage]
        ext e'
        rw [mem_candidateSet_succ_of_lt htL, mem_candidateSet_succ_of_lt htL, hprev, hfam]
      · have htL' : numLevels m kbar ≤ t := le_of_not_gt htL
        have hfam : stageFinalFamily ω htL' htM = stageFinalFamily ω' htL' htM := by
          funext u
          simp only [stageFinalFamily, hstage]
        ext e'
        rw [mem_candidateSet_succ_of_le htL' htM, mem_candidateSet_succ_of_le htL' htM,
          hprev, hfam]
    · rw [candidateSet, candidateSet]
      dsimp only
      rw [dite_eq_right htM, dite_eq_right htM, hprev]

/-- `candidateSet m kbar p G ω t` is monotone with respect to subgraph inclusion `G ≤ G'`. -/
theorem candidateSet_mono_graph {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G G' : SimpleGraph (Fin (2 ^ m))} (hGG' : G ≤ G')
    (ω : DesignTrace m kbar p) (t : ℕ) :
    candidateSet m kbar p G ω t ⊆ candidateSet m kbar p G' ω t := by
  induction t with
  | zero =>
    intro e he
    rw [mem_candidateSet_zero] at he ⊢
    exact he
  | succ t ih =>
    intro e' he'
    by_cases htM : t < totalStages m kbar
    · by_cases htL : t < numLevels m kbar
      · rw [mem_candidateSet_succ_of_lt htL] at he' ⊢
        rcases he' with ⟨e, he, hret, hc⟩
        exact ⟨e, ih he, stageRetainsPair_mono_graph hGG' t _ _ hret, hc⟩
      · have htL' : numLevels m kbar ≤ t := le_of_not_gt htL
        rw [mem_candidateSet_succ_of_le htL' htM] at he' ⊢
        rcases he' with ⟨e, he, hret, heq⟩
        exact ⟨e, ih he, stageRetainsPair_mono_graph hGG' _ _ _ hret, heq⟩
    · rw [candidateSet] at he' ⊢
      dsimp only at he' ⊢
      rw [dite_eq_right htM, Finset.mem_map] at he' ⊢
      rcases he' with ⟨e, he, rfl⟩
      exact ⟨e, ih he, rfl⟩

/-- Output edge set `Ehat := PD_M` cast to `Finset (Sym2 (Fin (2 ^ m)))` via
`numBlocks_numLevels`. -/
noncomputable def decoderOutput (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    Finset (Sym2 (Fin (2 ^ m))) :=
  if hm : baseBlockExp kbar ≤ m then
    (candidateSet m kbar p G ω (totalStages m kbar)).map
      ⟨Sym2.map (Fin.cast ((stageNumBlocks_totalStages m kbar).trans
        (numBlocks_numLevels hm))), sym2_map_fin_cast_injective _⟩
  else
    ∅

/-- Unfolding of `decoderOutput` when `baseBlockExp kbar ≤ m`. -/
theorem decoderOutput_eq_of_le {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (hm : baseBlockExp kbar ≤ m)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    decoderOutput m kbar p G ω =
      (candidateSet m kbar p G ω (totalStages m kbar)).map
        ⟨Sym2.map (Fin.cast ((stageNumBlocks_totalStages m kbar).trans
          (numBlocks_numLevels hm))), sym2_map_fin_cast_injective _⟩ :=
  dite_eq_left hm

/-- Membership characterization of `decoderOutput` when `baseBlockExp kbar ≤ m`. -/
theorem mem_decoderOutput_iff {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (hm : baseBlockExp kbar ≤ m)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p)
    (x y : Fin (2 ^ m)) :
    s(x, y) ∈ decoderOutput m kbar p G ω ↔
      s(x.cast ((stageNumBlocks_totalStages m kbar).trans (numBlocks_numLevels hm)).symm,
        y.cast ((stageNumBlocks_totalStages m kbar).trans (numBlocks_numLevels hm)).symm) ∈
          candidateSet m kbar p G ω (totalStages m kbar) := by
  set hM := (stageNumBlocks_totalStages m kbar).trans (numBlocks_numLevels hm)
  rw [decoderOutput_eq_of_le hm, Finset.mem_map]
  constructor
  · rintro ⟨e, he, heq⟩
    dsimp only [Function.Embedding.coeFn_mk] at heq
    have hinv := congrArg (Sym2.map (Fin.cast hM.symm)) heq
    have hleft : Sym2.map (Fin.cast hM.symm) (Sym2.map (Fin.cast hM) e) = e := by
      induction e using Sym2.ind with | _ a b => simp
    rw [hleft, Sym2.map_mk] at hinv
    subst hinv
    exact he
  · intro hmem
    refine ⟨s(x.cast hM.symm, y.cast hM.symm), hmem, ?_⟩
    simp

/-- Every pair in `decoderOutput m kbar p G ω` is non-diagonal. -/
theorem decoderOutput_not_isDiag (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    ∀ e ∈ decoderOutput m kbar p G ω, ¬ e.IsDiag := by
  intro e he
  by_cases hm : baseBlockExp kbar ≤ m
  · rw [decoderOutput_eq_of_le hm, Finset.mem_map] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [sym2_map_fin_cast_isDiag]
    exact candidateSet_not_isDiag m kbar p G ω (totalStages m kbar) e₀ he₀
  · unfold decoderOutput at he
    rw [dite_eq_right hm] at he
    exact absurd he (Finset.notMem_empty e)

/-- `decoderOutput` is monotone with respect to subgraph inclusion `G ≤ G'`. -/
theorem decoderOutput_mono_graph {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G G' : SimpleGraph (Fin (2 ^ m))} (hGG' : G ≤ G')
    (ω : DesignTrace m kbar p) :
    decoderOutput m kbar p G ω ⊆ decoderOutput m kbar p G' ω := by
  by_cases hm : baseBlockExp kbar ≤ m
  · rw [decoderOutput_eq_of_le hm, decoderOutput_eq_of_le hm]
    exact Finset.map_subset_map.mpr (candidateSet_mono_graph hGG' ω (totalStages m kbar))
  · unfold decoderOutput
    rw [dite_eq_right hm, dite_eq_right hm]

private lemma stageNumBlocks_of_le_numLevels {m : ℕ} {kbar : ℝ} {j : ℕ}
    (hj : j ≤ numLevels m kbar) :
    stageNumBlocks m kbar j = numBlocks kbar j := by
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · exact stageNumBlocks_of_lt hlt
  · exact stageNumBlocks_of_le le_rfl

private lemma candidateSet_nonFinal_contains_edge {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (hg0 : 2 ≤ numBlocks kbar 0) (hm : baseBlockExp kbar ≤ m)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p)
    {x y : Fin (2 ^ m)} (hxy : G.Adj x y) :
    ∀ j (hj : j ≤ numLevels m kbar),
      ∃ e ∈ candidateSet m kbar p G ω j,
        ∃ u v : Fin (numBlocks kbar j),
          Sym2.map (Fin.cast (stageNumBlocks_of_le_numLevels hj)) e = s(u, v) ∧
          x ∈ blockFinset m kbar j u ∪ blockFinset m kbar j v ∧
          y ∈ blockFinset m kbar j u ∪ blockFinset m kbar j v := by
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨u₀, _, hxu₀⟩ := Finset.mem_biUnion.mp
      ((biUnion_blockFinset (Nat.zero_le _) hm).symm ▸ Finset.mem_univ x)
    obtain ⟨v₀, _, hyv₀⟩ := Finset.mem_biUnion.mp
      ((biUnion_blockFinset (Nat.zero_le _) hm).symm ▸ Finset.mem_univ y)
    have hpartner : ∃ u v : Fin (numBlocks kbar 0),
        u ≠ v ∧
        x ∈ blockFinset m kbar 0 u ∪ blockFinset m kbar 0 v ∧
        y ∈ blockFinset m kbar 0 u ∪ blockFinset m kbar 0 v := by
      by_cases huv : u₀ = v₀
      · subst huv
        have hw : ∃ w : Fin (numBlocks kbar 0), u₀ ≠ w := by
          by_cases hu0 : u₀.val = 0
          · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
            have hv : u₀.val = 1 := congrArg Fin.val h
            omega
          · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
            have hv : u₀.val = 0 := congrArg Fin.val h
            omega
        rcases hw with ⟨w, huw⟩
        exact ⟨u₀, w, huw, Finset.mem_union_left _ hxu₀, Finset.mem_union_left _ hyv₀⟩
      · exact ⟨u₀, v₀, huv, Finset.mem_union_left _ hxu₀, Finset.mem_union_right _ hyv₀⟩
    rcases hpartner with ⟨u, v, huv, hxuv, hyuv⟩
    let e₀ : Sym2 (Fin (stageNumBlocks m kbar 0)) :=
      s(u.cast (stageNumBlocks_of_le_numLevels hj).symm,
        v.cast (stageNumBlocks_of_le_numLevels hj).symm)
    refine ⟨e₀, ?_, u, v, by simp [e₀], hxuv, hyuv⟩
    rw [mem_candidateSet_zero, Sym2.mk_isDiag_iff]
    intro hcast
    exact huv (Fin.ext (by simpa using congrArg Fin.val hcast))
  | succ j ih =>
    intro hj1
    have hj_lt : j < numLevels m kbar := hj1
    have hj_le : j ≤ numLevels m kbar := le_of_lt hj_lt
    rcases ih hj_le with ⟨e, he, u, v, heuv, hxuv, hyuv⟩
    have he_eq : Sym2.map (Fin.cast (stageNumBlocks_of_lt hj_lt)) e = s(u, v) := heuv
    have hret : stageRetainsPair G j (stageNonFinalFamily ω hj_lt)
        (Sym2.map (Fin.cast (stageNumBlocks_of_lt hj_lt)) e) :=
      stageRetainsPair_of_contains_edge G j (stageNonFinalFamily ω hj_lt)
        he_eq hxuv hyuv hxy
    obtain ⟨e', he'_child, u', v', he'uv, hxu'v', hyu'v'⟩ :=
      exists_childPair_contains_edge hj_lt hm he_eq hxuv hyuv
    let e_next : Sym2 (Fin (stageNumBlocks m kbar (j + 1))) :=
      Sym2.map (Fin.cast (stageNumBlocks_of_le_numLevels hj1).symm) e'
    refine ⟨e_next, ?_, u', v', ?_, hxu'v', hyu'v'⟩
    · rw [mem_candidateSet_succ_of_lt hj_lt]
      refine ⟨e, he, hret, ?_⟩
      have hmap : Sym2.map (Fin.cast (stageNumBlocks_succ_of_lt hj_lt)) e_next = e' := by
        induction e' using Sym2.ind with | _ a b => simp [e_next]
      rwa [hmap]
    · rw [← he'uv]
      induction e' using Sym2.ind with | _ a b => simp [e_next]

/-- **Deterministic edge preservation**: whenever `2 ≤ numBlocks kbar 0` and
`baseBlockExp kbar ≤ m`, every edge of `G` belongs to `decoderOutput m kbar p G ω` for every
affine design trace `ω`. -/
theorem edgeFinset_subset_decoderOutput {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (hg0 : 2 ≤ numBlocks kbar 0) (hm : baseBlockExp kbar ≤ m)
    (G : SimpleGraph (Fin (2 ^ m))) [DecidableRel G.Adj]
    (ω : DesignTrace m kbar p) :
    G.edgeFinset ⊆ decoderOutput m kbar p G ω := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hne : x ≠ y := G.ne_of_adj he
    set L := numLevels m kbar
    set hLn : numBlocks kbar L = 2 ^ m := numBlocks_numLevels hm
    obtain ⟨eL, heL, u, v, heLuv, hxuv, hyuv⟩ :=
      candidateSet_nonFinal_contains_edge hg0 hm G ω he L le_rfl
    rw [Finset.mem_union, blockFinset_numLevels hm u, blockFinset_numLevels hm v,
      Finset.mem_singleton, Finset.mem_singleton] at hxuv hyuv
    have suv_eq : s(u, v) = s(x.cast hLn.symm, y.cast hLn.symm) := by
      rcases hxuv with rfl | rfl <;> rcases hyuv with h1 | h2
      · exact absurd h1.symm hne
      · have hv : v = (v.cast hLn).cast hLn.symm := by ext; rfl
        rw [h2, ← hv]
        simp
      · have hu : u = (u.cast hLn).cast hLn.symm := by ext; rfl
        rw [h1, ← hu, Sym2.eq_swap]
        simp
      · exact absurd h2.symm hne
    let liftEdge : (t : ℕ) → L ≤ t → Sym2 (Fin (stageNumBlocks m kbar t)) :=
      fun t ht ↦ s(x.cast ((stageNumBlocks_of_le ht).trans hLn).symm,
        y.cast ((stageNumBlocks_of_le ht).trans hLn).symm)
    have hlift_congr : ∀ a b (ha : L ≤ a) (hb : L ≤ b), a = b →
        (liftEdge a ha ∈ candidateSet m kbar p G ω a ↔
          liftEdge b hb ∈ candidateSet m kbar p G ω b) := by
      rintro a b ha hb rfl
      rfl
    have hstep : ∀ t (ht : L ≤ t),
        liftEdge t ht ∈ candidateSet m kbar p G ω t →
        liftEdge (t + 1) (Nat.le_succ_of_le ht) ∈ candidateSet m kbar p G ω (t + 1) := by
      intro t ht ih
      by_cases htM : t < totalStages m kbar
      · rw [mem_candidateSet_succ_of_le ht htM]
        refine ⟨liftEdge t ht, ih, ?_, ?_⟩
        · refine stageRetainsPair_of_contains_edge G L (stageFinalFamily ω ht htM)
            (u := x.cast hLn.symm) (v := y.cast hLn.symm) ?_ ?_ ?_ he
          · simp [liftEdge]
          · rw [Finset.mem_union, blockFinset_numLevels hm, blockFinset_numLevels hm]
            simp
          · rw [Finset.mem_union, blockFinset_numLevels hm, blockFinset_numLevels hm]
            simp
        · simp [liftEdge]
      · rw [candidateSet]
        dsimp only
        rw [dite_eq_right htM, Finset.mem_map]
        refine ⟨liftEdge t ht, ih, ?_⟩
        simp [liftEdge]
    have hL_inv : ∀ τ : ℕ,
        liftEdge (L + τ) (Nat.le_add_right L τ) ∈ candidateSet m kbar p G ω (L + τ) := by
      intro τ
      induction τ with
      | zero =>
        have heL_cast : eL = liftEdge (L + 0) (Nat.le_add_right L 0) := by
          have h1 : eL = Sym2.map (Fin.cast (stageNumBlocks_of_le_numLevels le_rfl).symm)
              s(u, v) := by
            rw [← heLuv]
            induction eL using Sym2.ind with | _ a b => simp
          rw [h1, suv_eq]
          simp [liftEdge]
        rwa [← heL_cast]
      | succ τ ih =>
        exact (hlift_congr ((L + τ) + 1) (L + (τ + 1))
          (Nat.le_succ_of_le (Nat.le_add_right L τ)) (Nat.le_add_right L (τ + 1))
          (Nat.add_assoc L τ 1)).mp (hstep (L + τ) (Nat.le_add_right L τ) ih)
    rw [mem_decoderOutput_iff hm]
    exact (hlift_congr (L + finalRounds m) (totalStages m kbar)
      (Nat.le_add_right L (finalRounds m)) (numLevels_le_totalStages m kbar) rfl).mp
      (hL_inv (finalRounds m))

/-! ### Candidate Counts, Total Workload, and Word-RAM Operation Count -/

/-- Number of candidate pairs `Z_t = |PD_t|` entering global stage `t`. -/
noncomputable def stageCandidateCount (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) : ℕ :=
  #(candidateSet m kbar p G ω t)

/-- Definitional unfolding of `stageCandidateCount`. -/
theorem stageCandidateCount_def (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    stageCandidateCount m kbar p G ω t = #(candidateSet m kbar p G ω t) :=
  rfl

/-- Initial candidate count `Z_0 = (numBlocks kbar 0).choose 2`. -/
theorem stageCandidateCount_zero (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    stageCandidateCount m kbar p G ω 0 = (numBlocks kbar 0).choose 2 := by
  classical
  have hset : candidateSet m kbar p G ω 0 =
      (⊤ : SimpleGraph (Fin (numBlocks kbar 0))).edgeFinset.map
        ⟨Sym2.map (Fin.cast (stageNumBlocks_zero m kbar).symm),
          sym2_map_fin_cast_injective _⟩ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_candidateSet_zero, Finset.mem_map, Sym2.mk_isDiag_iff]
      constructor
      · intro huv
        refine ⟨s(u.cast (stageNumBlocks_zero m kbar), v.cast (stageNumBlocks_zero m kbar)),
          ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset]
          intro hcast
          exact huv (Fin.ext (by simpa using congrArg Fin.val hcast))
        · simp
      · rintro ⟨e₀, he₀, heq⟩
        have hnd := (⊤ : SimpleGraph (Fin (numBlocks kbar 0))).not_isDiag_of_mem_edgeFinset he₀
        have hnd' : ¬ (Sym2.map (Fin.cast (stageNumBlocks_zero m kbar).symm) e₀).IsDiag := by
          rw [sym2_map_fin_cast_isDiag]
          exact hnd
        dsimp only [Function.Embedding.coeFn_mk] at heq
        rw [heq, Sym2.mk_isDiag_iff] at hnd'
        exact hnd'
  rw [stageCandidateCount_def, hset, Finset.card_map,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- `stageCandidateCount` is monotone with respect to subgraph inclusion `G ≤ G'`. -/
theorem stageCandidateCount_mono_graph {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G G' : SimpleGraph (Fin (2 ^ m))} (hGG' : G ≤ G')
    (ω : DesignTrace m kbar p) (t : ℕ) :
    stageCandidateCount m kbar p G ω t ≤ stageCandidateCount m kbar p G' ω t :=
  Finset.card_le_card (candidateSet_mono_graph hGG' ω t)

/-- Total candidate workload `W = ∑_{t=0}^M Z_t` across all stages including the output. -/
noncomputable def totalWorkload (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) : ℕ :=
  ∑ t ∈ Finset.range (totalStages m kbar + 1), stageCandidateCount m kbar p G ω t

/-- Definitional unfolding of `totalWorkload`. -/
theorem totalWorkload_def (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    totalWorkload m kbar p G ω =
      ∑ t ∈ Finset.range (totalStages m kbar + 1), stageCandidateCount m kbar p G ω t :=
  rfl

/-- `totalWorkload` is monotone with respect to subgraph inclusion `G ≤ G'`. -/
theorem totalWorkload_mono_graph {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G G' : SimpleGraph (Fin (2 ^ m))} (hGG' : G ≤ G')
    (ω : DesignTrace m kbar p) :
    totalWorkload m kbar p G ω ≤ totalWorkload m kbar p G' ω :=
  Finset.sum_le_sum fun t _ ↦ stageCandidateCount_mono_graph hGG' ω t

/-- Explicit primitive word-RAM operation count of the binary splitting decoder: initial
insertions `Z_0`, per-stage overhead `1` and `20` operations per non-final candidate,
per-final-round copy `Z_t + 1` and `9` operations per final-round candidate, and output
`Z_M + 1`. -/
noncomputable def decoderOps (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) : ℕ :=
  let L := numLevels m kbar
  let R := finalRounds m
  let M := totalStages m kbar
  let Z := stageCandidateCount m kbar p G ω
  Z 0 +
    (∑ j ∈ Finset.range L, (1 + 20 * Z j)) +
    (∑ τ ∈ Finset.range R, (Z (L + τ) + 1 + 9 * Z (L + τ))) +
    (Z M + 1)

/-- Definitional unfolding of `decoderOps`. -/
theorem decoderOps_def (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    decoderOps m kbar p G ω =
      stageCandidateCount m kbar p G ω 0 +
        (∑ j ∈ Finset.range (numLevels m kbar),
          (1 + 20 * stageCandidateCount m kbar p G ω j)) +
        (∑ τ ∈ Finset.range (finalRounds m),
          (stageCandidateCount m kbar p G ω (numLevels m kbar + τ) + 1 +
            9 * stageCandidateCount m kbar p G ω (numLevels m kbar + τ))) +
        (stageCandidateCount m kbar p G ω (totalStages m kbar) + 1) :=
  rfl

/-- `decoderOps` is monotone with respect to subgraph inclusion `G ≤ G'`. -/
theorem decoderOps_mono_graph {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G G' : SimpleGraph (Fin (2 ^ m))} (hGG' : G ≤ G')
    (ω : DesignTrace m kbar p) :
    decoderOps m kbar p G ω ≤ decoderOps m kbar p G' ω := by
  rw [decoderOps_def, decoderOps_def]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact stageCandidateCount_mono_graph hGG' ω 0
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    gcongr
    exact stageCandidateCount_mono_graph hGG' ω j
  · refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hle := stageCandidateCount_mono_graph hGG' ω (numLevels m kbar + τ)
    omega
  · exact Nat.add_le_add_right (stageCandidateCount_mono_graph hGG' ω (totalStages m kbar)) 1

private lemma stageCandidateCount_weighted_le (m : ℕ) (kbar : ℝ) (p : ℕ)
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    stageCandidateCount m kbar p G ω 0 +
        stageCandidateCount m kbar p G ω (totalStages m kbar) +
        20 * ∑ t ∈ Finset.range (totalStages m kbar), stageCandidateCount m kbar p G ω t ≤
      21 * totalWorkload m kbar p G ω := by
  rw [totalWorkload_def]
  cases hM : totalStages m kbar with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_one]
    omega
  | succ M' =>
    have hrange_le :
        (∑ t ∈ Finset.range (M' + 1), stageCandidateCount m kbar p G ω t) ≤
          ∑ t ∈ Finset.range (M' + 1 + 1), stageCandidateCount m kbar p G ω t :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ (M' + 1)))
    have hsplit :
        (∑ t ∈ Finset.range (M' + 1 + 1), stageCandidateCount m kbar p G ω t) =
          (∑ t ∈ Finset.range (M' + 1), stageCandidateCount m kbar p G ω (t + 1)) +
            stageCandidateCount m kbar p G ω 0 :=
      Finset.sum_range_succ' _ _
    have hmem : M' ∈ Finset.range (M' + 1) := Finset.mem_range.mpr (Nat.lt_succ_self M')
    have hlast : stageCandidateCount m kbar p G ω (M' + 1) ≤
        ∑ t ∈ Finset.range (M' + 1), stageCandidateCount m kbar p G ω (t + 1) :=
      Finset.single_le_sum
        (f := fun t ↦ stageCandidateCount m kbar p G ω (t + 1))
        (fun _ _ ↦ Nat.zero_le _) hmem
    omega

/-- Linear upper bound on word-RAM decoding operations in terms of total workload:
`decoderOps m kbar p G ω ≤ 21 * totalWorkload m kbar p G ω + totalStages m kbar + 1`. -/
theorem decoderOps_le (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    decoderOps m kbar p G ω ≤
      21 * totalWorkload m kbar p G ω + totalStages m kbar + 1 := by
  set L := numLevels m kbar
  set R := finalRounds m
  set Z := stageCandidateCount m kbar p G ω
  have hnonfinal :
      (∑ j ∈ Finset.range L, (1 + 20 * Z j)) =
        L + 20 * ∑ j ∈ Finset.range L, Z j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ← Finset.mul_sum]
  have hfinal :
      (∑ τ ∈ Finset.range R, (Z (L + τ) + 1 + 9 * Z (L + τ))) ≤
        R + 20 * ∑ τ ∈ Finset.range R, Z (L + τ) := by
    calc
      (∑ τ ∈ Finset.range R, (Z (L + τ) + 1 + 9 * Z (L + τ)))
          ≤ ∑ τ ∈ Finset.range R, (1 + 20 * Z (L + τ)) :=
            Finset.sum_le_sum fun τ _ ↦ by omega
      _ = R + 20 * ∑ τ ∈ Finset.range R, Z (L + τ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one, ← Finset.mul_sum]
  have hstages_sum :
      (∑ j ∈ Finset.range L, Z j) + (∑ τ ∈ Finset.range R, Z (L + τ)) =
        ∑ t ∈ Finset.range (totalStages m kbar), Z t :=
    (Finset.sum_range_add Z L R).symm
  have hweighted :
      Z 0 + Z (totalStages m kbar) + 20 * ∑ t ∈ Finset.range (totalStages m kbar), Z t ≤
        21 * totalWorkload m kbar p G ω :=
    stageCandidateCount_weighted_le m kbar p G ω
  have hM_eq : L + R = totalStages m kbar := rfl
  rw [decoderOps_def]
  calc
    Z 0 + (∑ j ∈ Finset.range L, (1 + 20 * Z j)) +
        (∑ τ ∈ Finset.range R, (Z (L + τ) + 1 + 9 * Z (L + τ))) +
        (Z (totalStages m kbar) + 1)
        ≤ Z 0 + (L + 20 * ∑ j ∈ Finset.range L, Z j) +
            (R + 20 * ∑ τ ∈ Finset.range R, Z (L + τ)) +
            (Z (totalStages m kbar) + 1) := by
          exact Nat.add_le_add_right
            (Nat.add_le_add (Nat.add_le_add_left hnonfinal.le _) hfinal) _
    _ = (Z 0 + Z (totalStages m kbar) +
          20 * ((∑ j ∈ Finset.range L, Z j) + (∑ τ ∈ Finset.range R, Z (L + τ)))) +
          (L + R) + 1 := by
          ring
    _ ≤ 21 * totalWorkload m kbar p G ω + totalStages m kbar + 1 := by
          rw [hstages_sum, hM_eq]
          omega

/-! ### Non-Adaptive Query Batch and Outcome-Driven Decoder Factorization -/

/-- Index type of the `M * p ^ 2` non-adaptive queries across all `totalStages m kbar` stages
and grid points `(r, s) ∈ ZMod p × ZMod p`. -/
abbrev QueryIndex (m : ℕ) (kbar : ℝ) (p : ℕ) : Type :=
  Fin (totalStages m kbar) × ZMod p × ZMod p

/-- Cardinality of `QueryIndex m kbar p` equals `totalStages m kbar * p ^ 2`. -/
theorem card_queryIndex_eq (m : ℕ) (kbar : ℝ) (p : ℕ) [NeZero p] :
    Fintype.card (QueryIndex m kbar p) = totalStages m kbar * p ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, sq]

/-- At `p = designPrime kbar`, `QueryIndex m kbar (designPrime kbar)` has cardinality
`queryCount m kbar`. -/
theorem card_queryIndex (m : ℕ) (kbar : ℝ) :
    Fintype.card (QueryIndex m kbar (designPrime kbar)) = queryCount m kbar :=
  card_queryIndex_eq m kbar (designPrime kbar)

/-- Non-adaptive query batch `S^{(t)}_{r,s} ⊆ Fin (2 ^ m)` selected by Algorithm 1 solely from
the affine design trace `ω` without inspecting the hidden graph `G`. -/
noncomputable def queryBatch (m : ℕ) (kbar : ℝ) (p : ℕ)
    (ω : DesignTrace m kbar p) (idx : QueryIndex m kbar p) : Finset (Fin (2 ^ m)) :=
  if htL : idx.1.val < numLevels m kbar then
    affineGridVertices m kbar idx.1.val p (stageNonFinalFamily ω htL) idx.2.1 idx.2.2
  else
    affineGridVertices m kbar (numLevels m kbar) p
      (stageFinalFamily ω (le_of_not_gt htL) idx.1.isLt) idx.2.1 idx.2.2

/-- Definitional unfolding of `queryBatch`. -/
theorem queryBatch_def (m : ℕ) (kbar : ℝ) (p : ℕ)
    (ω : DesignTrace m kbar p) (idx : QueryIndex m kbar p) :
    queryBatch m kbar p ω idx =
      if htL : idx.1.val < numLevels m kbar then
        affineGridVertices m kbar idx.1.val p (stageNonFinalFamily ω htL) idx.2.1 idx.2.2
      else
        affineGridVertices m kbar (numLevels m kbar) p
          (stageFinalFamily ω (le_of_not_gt htL) idx.1.isLt) idx.2.1 idx.2.2 := by
  rfl

/-- Outcome-driven pair-retention predicate inspecting only a `ZMod p → ZMod p → ℕ` stage
outcome table rather than the hidden graph `G`. -/
def stageRetainsPairFromOutcomes {g p : ℕ} [Fact (Nat.Prime p)]
    (ω : AffineFamily g p) (yStage : ZMod p → ZMod p → ℕ) (e : Sym2 (Fin g)) : Prop :=
  collisionPointSym2 ω e = none ∨
    ∃ r s, collisionPointSym2 ω e = some (r, s) ∧ yStage r s = 1

/-- Outcome-driven candidate set `PD_t` reconstructed solely from `(ω, y)` without access to
the hidden graph `G`. -/
noncomputable def candidateSetFromOutcomes (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (ω : DesignTrace m kbar p) (y : QueryIndex m kbar p → ℕ) :
    (t : ℕ) → Finset (Sym2 (Fin (stageNumBlocks m kbar t)))
  | 0 => by
      classical
      exact (⊤ : SimpleGraph (Fin (numBlocks kbar 0))).edgeFinset.map
        ⟨Sym2.map (Fin.cast (stageNumBlocks_zero m kbar).symm),
          sym2_map_fin_cast_injective _⟩
  | t + 1 => by
      classical
      let prev := candidateSetFromOutcomes m kbar p ω y t
      if htM : t < totalStages m kbar then
        if htL : t < numLevels m kbar then
          let prev' : Finset (Sym2 (Fin (numBlocks kbar t))) :=
            prev.map ⟨Sym2.map (Fin.cast (stageNumBlocks_of_lt htL)),
              sym2_map_fin_cast_injective _⟩
          let next : Finset (Sym2 (Fin (numBlocks kbar (t + 1)))) :=
            (prev'.filter (stageRetainsPairFromOutcomes (stageNonFinalFamily ω htL)
              (fun r s ↦ y (⟨t, htM⟩, r, s)))).biUnion (childrenPairs kbar t)
          exact next.map ⟨Sym2.map (Fin.cast (stageNumBlocks_succ_of_lt htL).symm),
            sym2_map_fin_cast_injective _⟩
        else
          have htL' : numLevels m kbar ≤ t := le_of_not_gt htL
          let L := numLevels m kbar
          let prev' : Finset (Sym2 (Fin (numBlocks kbar L))) :=
            prev.map ⟨Sym2.map (Fin.cast (stageNumBlocks_of_le htL')),
              sym2_map_fin_cast_injective _⟩
          let next : Finset (Sym2 (Fin (numBlocks kbar L))) :=
            prev'.filter (stageRetainsPairFromOutcomes (stageFinalFamily ω htL' htM)
              (fun r s ↦ y (⟨t, htM⟩, r, s)))
          exact next.map
            ⟨Sym2.map (Fin.cast (stageNumBlocks_of_le (Nat.le_succ_of_le htL')).symm),
              sym2_map_fin_cast_injective _⟩
      else
        have htL' : numLevels m kbar ≤ t :=
          le_trans (numLevels_le_totalStages m kbar) (le_of_not_gt htM)
        exact prev.map ⟨Sym2.map (Fin.cast
          ((stageNumBlocks_of_le htL').trans
            (stageNumBlocks_of_le (Nat.le_succ_of_le htL')).symm)),
          sym2_map_fin_cast_injective _⟩

/-- Outcome-driven decoder output `Ehat := PD_M` reconstructed solely from `(ω, y)` without
access to the hidden graph `G`. -/
noncomputable def decoderOutputFromOutcomes (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (ω : DesignTrace m kbar p) (y : QueryIndex m kbar p → ℕ) :
    Finset (Sym2 (Fin (2 ^ m))) :=
  if hm : baseBlockExp kbar ≤ m then
    (candidateSetFromOutcomes m kbar p ω y (totalStages m kbar)).map
      ⟨Sym2.map (Fin.cast ((stageNumBlocks_totalStages m kbar).trans
        (numBlocks_numLevels hm))), sym2_map_fin_cast_injective _⟩
  else
    ∅

/-- Outcome-driven stage candidate count `Z_t = |PD_t|` reconstructed solely from `(ω, y)`. -/
noncomputable def stageCandidateCountFromOutcomes (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (ω : DesignTrace m kbar p) (y : QueryIndex m kbar p → ℕ) (t : ℕ) : ℕ :=
  #(candidateSetFromOutcomes m kbar p ω y t)

/-- Outcome-driven primitive word-RAM operation count reconstructed solely from `(ω, y)` without
access to the hidden graph `G`. -/
noncomputable def decoderOpsFromOutcomes (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (ω : DesignTrace m kbar p) (y : QueryIndex m kbar p → ℕ) : ℕ :=
  let L := numLevels m kbar
  let R := finalRounds m
  let M := totalStages m kbar
  let Z := stageCandidateCountFromOutcomes m kbar p ω y
  Z 0 +
    (∑ j ∈ Finset.range L, (1 + 20 * Z j)) +
    (∑ τ ∈ Finset.range R, (Z (L + τ) + 1 + 9 * Z (L + τ))) +
    (Z M + 1)

/-- Exact factorization of `candidateSet` through the `G`-independent query batch `queryBatch`
and `edgeQueryFinset` outcomes. -/
theorem candidateSet_eq_fromOutcomes (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    candidateSet m kbar p G ω t =
      candidateSetFromOutcomes m kbar p ω
        (fun idx ↦ edgeQueryFinset G (queryBatch m kbar p ω idx)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [candidateSet, candidateSetFromOutcomes]
    dsimp only
    by_cases htM : t < totalStages m kbar
    · rw [dite_eq_left htM, dite_eq_left htM]
      by_cases htL : t < numLevels m kbar
      · rw [dite_eq_left htL, dite_eq_left htL, ih]
        have hpred : stageRetainsPair G t (stageNonFinalFamily ω htL) =
            stageRetainsPairFromOutcomes (stageNonFinalFamily ω htL)
              (fun r s ↦ edgeQueryFinset G (queryBatch m kbar p ω (⟨t, htM⟩, r, s))) := by
          ext e
          simp only [stageRetainsPair, stageRetainsPairFromOutcomes, queryBatch,
            dite_eq_left htL]
        congr 2
        ext e
        simp only [Finset.mem_filter, hpred]
      · rw [dite_eq_right htL, dite_eq_right htL, ih]
        have hpred : stageRetainsPair G (numLevels m kbar)
              (stageFinalFamily ω (le_of_not_gt htL) htM) =
            stageRetainsPairFromOutcomes (stageFinalFamily ω (le_of_not_gt htL) htM)
              (fun r s ↦ edgeQueryFinset G (queryBatch m kbar p ω (⟨t, htM⟩, r, s))) := by
          ext e
          simp only [stageRetainsPair, stageRetainsPairFromOutcomes, queryBatch,
            dite_eq_right htL]
        congr 1
        ext e
        simp only [Finset.mem_filter, hpred]
    · rw [dite_eq_right htM, dite_eq_right htM, ih]

/-- **Non-adaptive outcome factorization of `decoderOutput`**: `decoderOutput` depends on `G`
exclusively through the `M * p ^ 2` pre-selected `edgeQueryFinset` outcomes of `queryBatch`. -/
theorem decoderOutput_eq_fromOutcomes (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    decoderOutput m kbar p G ω =
      decoderOutputFromOutcomes m kbar p ω
        (fun idx ↦ edgeQueryFinset G (queryBatch m kbar p ω idx)) := by
  unfold decoderOutput decoderOutputFromOutcomes
  by_cases hm : baseBlockExp kbar ≤ m
  · rw [dite_eq_left hm, dite_eq_left hm, candidateSet_eq_fromOutcomes]
  · rw [dite_eq_right hm, dite_eq_right hm]

/-- Exact factorization of `stageCandidateCount` through `queryBatch` outcomes. -/
theorem stageCandidateCount_eq_fromOutcomes (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) (t : ℕ) :
    stageCandidateCount m kbar p G ω t =
      stageCandidateCountFromOutcomes m kbar p ω
        (fun idx ↦ edgeQueryFinset G (queryBatch m kbar p ω idx)) t := by
  rw [stageCandidateCount_def, stageCandidateCountFromOutcomes, candidateSet_eq_fromOutcomes]

/-- **Non-adaptive outcome factorization of `decoderOps`**: `decoderOps` depends on `G`
exclusively through the `M * p ^ 2` pre-selected `edgeQueryFinset` outcomes of `queryBatch`. -/
theorem decoderOps_eq_fromOutcomes (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    decoderOps m kbar p G ω =
      decoderOpsFromOutcomes m kbar p ω
        (fun idx ↦ edgeQueryFinset G (queryBatch m kbar p ω idx)) := by
  rw [decoderOps_def, decoderOpsFromOutcomes]
  simp only [stageCandidateCount_eq_fromOutcomes]

/-! ### Concrete Non-Vacuity Witness on `m = 3` (`n = 8`) -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-vacuity witness on `exampleGraph` (`m = 3`, `kbar = 4`, `p = 5`) confirming joint
habitability of `queryCount_le`, `edgeFinset_subset_decoderOutput`, `decoderOps_le`,
`decoderOutput_eq_fromOutcomes`, and `decoderOps_eq_fromOutcomes`. -/
theorem exampleGraph_decoder_witness :
    generalFinalRounds (2 ^ 3) = 3 ∧
    ((queryCount 3 4 : ℝ) ≤ 2 * (3 : ℝ) * (2 * (C1Const : ℝ) * √4 + 2) ^ 2 ∧
      (queryCount 3 4 : ℝ) ≤ 32008008 * 4 * 3) ∧
    ∀ ω : DesignTrace 3 4 5,
      exampleGraph.edgeFinset ⊆ decoderOutput 3 4 5 exampleGraph ω ∧
      decoderOutput 3 4 5 exampleGraph ω =
        decoderOutputFromOutcomes 3 4 5 ω
          (fun idx ↦ edgeQueryFinset exampleGraph (queryBatch 3 4 5 ω idx)) ∧
      decoderOps 3 4 5 exampleGraph ω =
        decoderOpsFromOutcomes 3 4 5 ω
          (fun idx ↦ edgeQueryFinset exampleGraph (queryBatch 3 4 5 ω idx)) ∧
      decoderOps 3 4 5 exampleGraph ω ≤
        21 * totalWorkload 3 4 5 exampleGraph ω + totalStages 3 4 + 1 := by
  have hsqrt : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhr := hierarchy_range (by norm_num : (1 : ℝ) ≤ 4)
    (by rw [hsqrt]; norm_num : 2 * √(4 : ℝ) < 2 ^ 3)
  have hg0 : 2 ≤ numBlocks 4 0 := by exact_mod_cast hsqrt ▸ hhr.1
  have hm : baseBlockExp 4 ≤ 3 := le_of_lt hhr.2.2.1
  refine ⟨generalFinalRounds_pow_two 3, queryCount_le (by norm_num) hm, fun ω ↦
    ⟨edgeFinset_subset_decoderOutput hg0 hm exampleGraph ω,
     decoderOutput_eq_fromOutcomes 3 4 5 exampleGraph ω,
     decoderOps_eq_fromOutcomes 3 4 5 exampleGraph ω,
     decoderOps_le 3 4 5 exampleGraph ω⟩⟩

end Papers.arxiv_2609_33704

end

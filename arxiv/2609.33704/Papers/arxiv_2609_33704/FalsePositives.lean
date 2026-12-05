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

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeConcentration
public import Papers.arxiv_2609_33704.Decoder
public import Papers.arxiv_2609_33704.Hierarchy
public import Papers.arxiv_2609_33704.OneStage
public import Papers.arxiv_2609_33704.TypicalGraph

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# False-Positive Elimination and General-Vertex Padding Coupling (`arXiv:2609.33704v1`)

This module formalizes, under standard Lean axioms, the false-positive elimination bound in the
final singleton rounds of the binary splitting decoder and the general-`n` power-of-two vertex
padding reduction from Hoang Ta, *Non-Adaptive Learning of Sparse Erdős--Rényi Graphs via Affine
Splitting* (`arXiv:2609.33704v1`):

1. **Pointwise and uniform false-positive elimination on `Fin (2 ^ m)`**:
   - `prob_nonEdge_mem_decoderOutput_le`: every distinct non-edge `{x, y}` of a fixed typical
     graph `G` survives all `R = m` independent final rounds with probability at most
     `(1 / 24) ^ m`.
   - `prob_decoderOutput_sdiff_nonempty_le`: union bound over at most `(2 ^ m) ^ 2` non-edges
     showing that the probability of outputting any false positive is at most
     `((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24)`.
   - `prob_decoderOutput_ne_edgeFinset_le`: exact-recovery failure bound combining deterministic
     edge preservation (`G.edgeFinset ⊆ decoderOutput`) when `1 < kbar` and `2 * √kbar < 2 ^ m`
     with the false-positive union bound.
   - `tendsto_pow_two_sub_logb_24_zero`: convergence `((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24) → 0`
     as `m → ∞`.
2. **General-`n` zero-edge padding, query restriction, outcome factorization, and coupling**:
   - Padded expected edge parameter `paddedKbar` (`q * C(N, 2)` with `N = paddedSize n`), two-sided
     constant-factor sandwich `paddedKbar_bounds`, padded prime `generalDesignPrime`, design trace
     space `GeneralDesignTrace`, product law `generalDesignMeasure`, and query budget
     `generalQueryCount` with `generalQueryCount_le` and `card_generalQueryIndex`.
   - Query restriction `generalAffineGridVertices` and `generalQueryBatch` to `Fin n` with exact
     outcome equivalence `edgeQueryFinset_generalAffineGridVertices_eq` and
     `edgeQueryFinset_generalQueryBatch_eq` against querying `SimpleGraph.padGraph`.
   - Restricted decoder output `generalDecoderOutput`, operation count `generalDecoderOps`,
     outcome-driven `generalDecoderOutputFromOutcomes` and `generalDecoderOpsFromOutcomes` with
     exact non-adaptive factorizations `generalDecoderOutput_eq_fromOutcomes` and
     `generalDecoderOps_eq_fromOutcomes`, deterministic subgraph-pullback recovery transfer
     `generalDecoderOutput_eq_edgeFinset_of_comap`, operation bound `generalDecoderOps_le_of_comap`,
     and joint measure-preserving coupling `measurePreserving_comap_prod_generalDesignMeasure`.

## Main declarations

- `Papers.arxiv_2609_33704.prob_nonEdge_mem_decoderOutput_le`,
  `Papers.arxiv_2609_33704.prob_decoderOutput_sdiff_nonempty_le`,
  `Papers.arxiv_2609_33704.prob_decoderOutput_ne_edgeFinset_le`,
  `Papers.arxiv_2609_33704.tendsto_pow_two_sub_logb_24_zero`
- `Papers.arxiv_2609_33704.paddedKbar`, `Papers.arxiv_2609_33704.paddedKbar_def`,
  `Papers.arxiv_2609_33704.paddedKbar_pow_two`, `Papers.arxiv_2609_33704.paddedKbar_bounds`,
  `Papers.arxiv_2609_33704.paddedExp_le_two_mul_logb`
- `Papers.arxiv_2609_33704.generalDesignPrime`,
  `Papers.arxiv_2609_33704.generalDesignPrime_def`,
  `Papers.arxiv_2609_33704.instFactPrimeGeneralDesignPrime`,
  `Papers.arxiv_2609_33704.GeneralDesignTrace`,
  `Papers.arxiv_2609_33704.generalDesignMeasure`,
  `Papers.arxiv_2609_33704.generalDesignMeasure_def`,
  `Papers.arxiv_2609_33704.instIsProbabilityMeasureGeneralDesign`,
  `Papers.arxiv_2609_33704.generalQueryCount`,
  `Papers.arxiv_2609_33704.generalQueryCount_def`,
  `Papers.arxiv_2609_33704.generalQueryCount_le`
- `Papers.arxiv_2609_33704.generalAffineGridVertices`,
  `Papers.arxiv_2609_33704.edgeQueryFinset_generalAffineGridVertices_eq`,
  `Papers.arxiv_2609_33704.GeneralQueryIndex`,
  `Papers.arxiv_2609_33704.card_generalQueryIndex`,
  `Papers.arxiv_2609_33704.generalQueryBatch`,
  `Papers.arxiv_2609_33704.edgeQueryFinset_generalQueryBatch_eq`,
  `Papers.arxiv_2609_33704.generalDecoderOutput`,
  `Papers.arxiv_2609_33704.generalDecoderOutputFromOutcomes`,
  `Papers.arxiv_2609_33704.generalDecoderOutput_eq_fromOutcomes`,
  `Papers.arxiv_2609_33704.generalDecoderOps`,
  `Papers.arxiv_2609_33704.generalDecoderOpsFromOutcomes`,
  `Papers.arxiv_2609_33704.generalDecoderOps_eq_fromOutcomes`
- `Papers.arxiv_2609_33704.generalDecoderOutput_eq_edgeFinset_of_comap`,
  `Papers.arxiv_2609_33704.generalDecoderOps_le_of_comap`,
  `Papers.arxiv_2609_33704.measurePreserving_comap_prod_generalDesignMeasure`
- `Papers.arxiv_2609_33704.exampleGraph_falsePositives_witness`,
  `Papers.arxiv_2609_33704.example_generalPadding_witness`

## Source correspondence

Corresponds to `main.tex`:
- `\label{sec:problem}` (lines 311--312, power-of-two vertex padding, query/output restriction,
  and Erdős--Rényi extension coupling): `paddedKbar`, `paddedKbar_bounds`, `generalDesignPrime`,
  `GeneralDesignTrace`, `generalDesignMeasure`, `generalQueryCount`, `generalQueryCount_le`,
  `generalAffineGridVertices`, `edgeQueryFinset_generalAffineGridVertices_eq`,
  `generalDecoderOutput`, `generalDecoderOps`, `generalDecoderOutput_eq_edgeFinset_of_comap`,
  `generalDecoderOps_le_of_comap`, `measurePreserving_comap_prod_generalDesignMeasure`.
- `\label{sec:main}`, `\label{eq:false-positive-tail}` (lines 1313--1344):
  `prob_nonEdge_mem_decoderOutput_le`, `prob_decoderOutput_sdiff_nonempty_le`,
  `prob_decoderOutput_ne_edgeFinset_le`, `tendsto_pow_two_sub_logb_24_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology unitInterval

namespace Papers.arxiv_2609_33704

/-! ### Final-Round Survival and False-Positive Elimination on `Fin (2 ^ m)` -/

private lemma measureReal_preimage_cast_affineFamily {a b p : ℕ} [NeZero p] (h : a = b)
    (E : Set (AffineFamily b p)) :
    (affineFamilyMeasure a p).real
      ((fun (f : AffineFamily a p) (w : Fin b) ↦ f (w.cast h.symm)) ⁻¹' E) =
      (affineFamilyMeasure b p).real E := by
  subst h
  rfl

private lemma designTraceMeasure_real_inter_stage_eq {m : ℕ} {kbar : ℝ} {p : ℕ}
    [Fact (Nat.Prime p)] (t₀ : Fin (totalStages m kbar))
    (A : Set (DesignTrace m kbar p))
    (hA : ∀ ω a, Function.update ω t₀ a ∈ A ↔ ω ∈ A)
    (E : Set (AffineFamily (stageNumBlocks m kbar t₀.val) p)) :
    (designTraceMeasure m kbar p).real {ω | ω ∈ A ∧ ω t₀ ∈ E} =
      (designTraceMeasure m kbar p).real A *
        (affineFamilyMeasure (stageNumBlocks m kbar t₀.val) p).real E := by
  let μ : ∀ s : Fin (totalStages m kbar), Measure (AffineFamily (stageNumBlocks m kbar s.val) p) :=
    fun s ↦ affineFamilyMeasure (stageNumBlocks m kbar s.val) p
  let upd : DesignTrace m kbar p × AffineFamily (stageNumBlocks m kbar t₀.val) p →
      DesignTrace m kbar p :=
    fun q ↦ Function.update q.1 t₀ q.2
  have hmp : MeasurePreserving upd ((Measure.pi μ).prod (μ t₀)) (Measure.pi μ) :=
    TauCeti.measurePreserving_update_prod_pi μ t₀
  let S : Set (DesignTrace m kbar p) := {ω | ω ∈ A ∧ ω t₀ ∈ E}
  have hpre : upd ⁻¹' S = A ×ˢ E := by
    ext ⟨ω, a⟩
    simp only [S, upd, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, hA ω a,
      Function.update_self]
  rw [designTraceMeasure_def, Measure.real_def,
    ← hmp.measure_preimage (Set.toFinite S).measurableSet.nullMeasurableSet, hpre,
    Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]

private lemma not_isDefectiveSym2_numLevels_of_not_adj {m : ℕ} {kbar : ℝ}
    {G : SimpleGraph (Fin (2 ^ m))} (hm : baseBlockExp kbar ≤ m)
    {x y : Fin (2 ^ m)} (hnadj : ¬ G.Adj x y) :
    ¬ IsDefectiveSym2 m kbar (numLevels m kbar) G
      s(x.cast (numBlocks_numLevels hm).symm, y.cast (numBlocks_numLevels hm).symm) := by
  rw [isDefectiveSym2_mk, ← levelGraph_adj]
  intro hadj
  have hiso := (levelGraph_numLevels_iso G hm).map_rel_iff.mpr hadj
  have hx : levelGraph_numLevels_iso G hm (x.cast (numBlocks_numLevels hm).symm) = x := by ext; rfl
  have hy : levelGraph_numLevels_iso G hm (y.cast (numBlocks_numLevels hm).symm) = y := by ext; rfl
  rw [hx, hy] at hiso
  exact hnadj hiso

private noncomputable def finalRoundEvent (m : ℕ) (kbar : ℝ) (p : ℕ) [Fact (Nat.Prime p)]
    (G : SimpleGraph (Fin (2 ^ m)))
    (eL : Sym2 (Fin (numBlocks kbar (numLevels m kbar))))
    (t : ℕ) (ht : numLevels m kbar ≤ t) : Set (DesignTrace m kbar p) :=
  {ω | Sym2.map (Fin.cast (stageNumBlocks_of_le ht).symm) eL ∈ candidateSet m kbar p G ω t}

private lemma finalRoundEvent_congr {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))}
    {eL : Sym2 (Fin (numBlocks kbar (numLevels m kbar)))}
    {t₁ t₂ : ℕ} (ht₁ : numLevels m kbar ≤ t₁) (ht₂ : numLevels m kbar ≤ t₂) (heq : t₁ = t₂) :
    finalRoundEvent m kbar p G eL t₁ ht₁ = finalRoundEvent m kbar p G eL t₂ ht₂ := by
  subst heq; rfl

private lemma mem_finalRoundEvent_succ_iff {m : ℕ} {kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))}
    {eL : Sym2 (Fin (numBlocks kbar (numLevels m kbar)))}
    {t : ℕ} (htL : numLevels m kbar ≤ t) (htM : t < totalStages m kbar)
    (ω : DesignTrace m kbar p) :
    ω ∈ finalRoundEvent m kbar p G eL (t + 1) (Nat.le_succ_of_le htL) ↔
      ω ∈ finalRoundEvent m kbar p G eL t htL ∧
        stageFinalFamily ω htL htM ∈ retentionEvent m kbar (numLevels m kbar) p G eL := by
  simp only [finalRoundEvent, Set.mem_ofPred_eq]
  rw [mem_candidateSet_succ_of_le htL htM]
  have hcast_succ :
      Sym2.map (Fin.cast (stageNumBlocks_of_le (Nat.le_succ_of_le htL)))
        (Sym2.map (Fin.cast (stageNumBlocks_of_le (Nat.le_succ_of_le htL)).symm) eL) = eL := by
    induction eL using Sym2.ind with | _ a b => simp
  rw [hcast_succ]
  constructor
  · rintro ⟨e, he, hret, heq⟩
    have he_eq : e = Sym2.map (Fin.cast (stageNumBlocks_of_le htL).symm) eL := by
      rw [heq]; induction e using Sym2.ind with | _ a b => simp
    rw [← heq] at hret
    exact ⟨he_eq ▸ he, (stageRetainsPair_iff_mem_retentionEvent G _ eL).mp hret⟩
  · rintro ⟨he, hret⟩
    refine ⟨Sym2.map (Fin.cast (stageNumBlocks_of_le htL).symm) eL, he, ?_, ?_⟩
    · have hcast :
          Sym2.map (Fin.cast (stageNumBlocks_of_le htL))
            (Sym2.map (Fin.cast (stageNumBlocks_of_le htL).symm) eL) = eL := by
        induction eL using Sym2.ind with | _ a b => simp
      rw [hcast]
      exact (stageRetainsPair_iff_mem_retentionEvent G _ eL).mpr hret
    · induction eL using Sym2.ind with | _ a b => simp

private lemma designTraceMeasure_real_finalRoundEvent_succ_eq {m : ℕ} {kbar : ℝ} {p : ℕ}
    [Fact (Nat.Prime p)] (G : SimpleGraph (Fin (2 ^ m)))
    (eL : Sym2 (Fin (numBlocks kbar (numLevels m kbar))))
    {t : ℕ} (htL : numLevels m kbar ≤ t) (htM : t < totalStages m kbar) :
    (designTraceMeasure m kbar p).real
        (finalRoundEvent m kbar p G eL (t + 1) (Nat.le_succ_of_le htL)) =
      (designTraceMeasure m kbar p).real (finalRoundEvent m kbar p G eL t htL) *
        retentionProb m kbar (numLevels m kbar) p G eL := by
  let t₀ : Fin (totalStages m kbar) := ⟨t, htM⟩
  let castFam : AffineFamily (stageNumBlocks m kbar t) p →
      AffineFamily (numBlocks kbar (numLevels m kbar)) p :=
    fun a w ↦ a (w.cast (stageNumBlocks_of_le htL).symm)
  let E : Set (AffineFamily (stageNumBlocks m kbar t) p) :=
    castFam ⁻¹' retentionEvent m kbar (numLevels m kbar) p G eL
  have hset : finalRoundEvent m kbar p G eL (t + 1) (Nat.le_succ_of_le htL) =
      {ω | ω ∈ finalRoundEvent m kbar p G eL t htL ∧ ω t₀ ∈ E} := by
    ext ω
    rw [mem_finalRoundEvent_succ_iff htL htM ω]
    have hfam : stageFinalFamily ω htL htM = castFam (ω t₀) :=
      funext fun w ↦ stageFinalFamily_def ω htL htM w
    simp only [Set.mem_ofPred_eq, E, Set.mem_preimage, hfam]
  have hinv : ∀ ω a,
      Function.update ω t₀ a ∈ finalRoundEvent m kbar p G eL t htL ↔
        ω ∈ finalRoundEvent m kbar p G eL t htL := by
    intro ω a
    simp only [finalRoundEvent, Set.mem_ofPred_eq]
    have hcand : candidateSet m kbar p G (Function.update ω t₀ a) t =
        candidateSet m kbar p G ω t := by
      refine candidateSet_dependsOn_prefix m kbar p G t _ _ fun s hs ↦ ?_
      have hs_ne : s ≠ t₀ := fun h ↦ (ne_of_lt hs) (congrArg Fin.val h)
      exact Function.update_of_ne hs_ne a ω
    rw [hcand]
  rw [hset, designTraceMeasure_real_inter_stage_eq t₀ _ hinv E,
    measureReal_preimage_cast_affineFamily (stageNumBlocks_of_le htL), retentionProb_def]

/-- **Single non-edge false-positive bound**: for any fixed `ε`-typical graph `G` on `Fin (2 ^ m)`
with `ε ≤ 1`, `kbar = q * C(2 ^ m, 2)`, `1 ≤ kbar`, `baseBlockExp kbar ≤ m`, and
`p = designPrime kbar`, every distinct non-edge `{x, y}` of `G` belongs to
`decoderOutput m kbar p G ω` with probability at most `(1 / 24) ^ m`. -/
theorem prob_nonEdge_mem_decoderOutput_le {m : ℕ} {q ε kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hp : p = designPrime kbar)
    {x y : Fin (2 ^ m)} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (designTraceMeasure m kbar p).real {ω | s(x, y) ∈ decoderOutput m kbar p G ω} ≤
      (1 / 24 : ℝ) ^ m := by
  set L := numLevels m kbar
  set hLn : numBlocks kbar L = 2 ^ m := numBlocks_numLevels hm
  set u : Fin (numBlocks kbar L) := x.cast hLn.symm
  set v : Fin (numBlocks kbar L) := y.cast hLn.symm
  have hdiag : ¬ (s(u, v) : Sym2 (Fin (numBlocks kbar L))).IsDiag := by
    rw [Sym2.mk_isDiag_iff]
    exact fun huv ↦ hxy (Fin.ext (by simpa [u, v] using congrArg Fin.val huv))
  have hnd : ¬ IsDefectiveSym2 m kbar L G s(u, v) :=
    not_isDefectiveSym2_numLevels_of_not_adj hm hnadj
  have hret_le : retentionProb m kbar L p G s(u, v) ≤ 1 / 24 :=
    retentionProb_le_one_div_24 hG hε hkbar hk hm le_rfl hp hdiag hnd
  have htau : ∀ τ ≤ finalRounds m,
      (designTraceMeasure m kbar p).real
        (finalRoundEvent m kbar p G s(u, v) (L + τ) (Nat.le_add_right L τ)) ≤
      (1 / 24 : ℝ) ^ τ := by
    intro τ
    induction τ with
    | zero => intro _; rw [pow_zero]; exact measureReal_le_one
    | succ τ ih =>
      intro hτ
      have htM : L + τ < totalStages m kbar := by
        rw [totalStages_def]; exact Nat.add_lt_add_left hτ L
      rw [finalRoundEvent_congr _ (Nat.le_succ_of_le (Nat.le_add_right L τ))
        (Nat.add_assoc L τ 1).symm,
        designTraceMeasure_real_finalRoundEvent_succ_eq G s(u, v) (Nat.le_add_right L τ) htM,
        pow_succ]
      exact mul_le_mul (ih (le_of_lt hτ)) hret_le
        (retentionProb_nonneg m kbar L p G s(u, v)) (by positivity)
  have hm_ev := htau (finalRounds m) le_rfl
  rw [finalRounds_def] at hm_ev
  have htot_eq : L + m = totalStages m kbar := by rw [totalStages_def, finalRounds_def]
  have hout_eq :
      {ω : DesignTrace m kbar p | s(x, y) ∈ decoderOutput m kbar p G ω} =
        finalRoundEvent m kbar p G s(u, v) (L + m) (Nat.le_add_right L m) := by
    rw [finalRoundEvent_congr (Nat.le_add_right L m) (numLevels_le_totalStages m kbar) htot_eq]
    ext ω
    simp only [Set.mem_ofPred_eq, finalRoundEvent, mem_decoderOutput_iff hm]
    have hpair :
        Sym2.map (Fin.cast (stageNumBlocks_of_le (numLevels_le_totalStages m kbar)).symm) s(u, v) =
        s(x.cast ((stageNumBlocks_totalStages m kbar).trans hLn).symm,
          y.cast ((stageNumBlocks_totalStages m kbar).trans hLn).symm) := by simp [u, v]
    rw [hpair]
  rwa [hout_eq]

private lemma pow_two_mul_one_div_24_pow_eq_rpow (m : ℕ) :
    ((2 ^ m : ℝ)) ^ 2 * (1 / 24 : ℝ) ^ m = ((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24) := by
  have hb_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hlog24 : (2 : ℝ) ^ Real.logb 2 24 = 24 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hden : ((2 ^ m : ℝ)) ^ Real.logb 2 24 = (24 : ℝ) ^ m := by
    calc
      ((2 ^ m : ℝ)) ^ Real.logb 2 24
          = ((2 : ℝ) ^ (m : ℝ)) ^ Real.logb 2 24 := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 24) := by rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (Real.logb 2 24 * (m : ℝ)) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ Real.logb 2 24) ^ (m : ℝ) := by rw [Real.rpow_mul (by norm_num)]
      _ = (24 : ℝ) ^ (m : ℝ) := by rw [hlog24]
      _ = (24 : ℝ) ^ m := Real.rpow_natCast 24 m
  rw [Real.rpow_sub hb_pos, Real.rpow_two, hden, one_div, inv_pow, div_eq_mul_inv]

/-- **Uniform false-positive tail bound**: for any fixed `ε`-typical graph `G` on `Fin (2 ^ m)`
with `ε ≤ 1`, `kbar = q * C(2 ^ m, 2)`, `1 ≤ kbar`, `baseBlockExp kbar ≤ m`, and
`p = designPrime kbar`, the probability that `decoderOutput m kbar p G ω` contains at least one
non-edge of `G` is at most `((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24)`. -/
theorem prob_decoderOutput_sdiff_nonempty_le {m : ℕ} {q ε kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 ≤ kbar)
    (hm : baseBlockExp kbar ≤ m) (hp : p = designPrime kbar) :
    (designTraceMeasure m kbar p).real
        {ω | by classical exact (decoderOutput m kbar p G ω \ G.edgeFinset).Nonempty} ≤
      ((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24) := by
  classical
  let P := designTraceMeasure m kbar p
  let nonEdges : Finset (Sym2 (Fin (2 ^ m))) :=
    (⊤ : SimpleGraph (Fin (2 ^ m))).edgeFinset \ G.edgeFinset
  have hcover :
      {ω : DesignTrace m kbar p | (decoderOutput m kbar p G ω \ G.edgeFinset).Nonempty} ⊆
        ⋃ e ∈ nonEdges, {ω | e ∈ decoderOutput m kbar p G ω} := by
    intro ω ⟨e, he⟩
    rw [Finset.mem_sdiff] at he
    refine Set.mem_iUnion₂.mpr ⟨e, Finset.mem_sdiff.mpr ⟨?_, he.2⟩, he.1⟩
    have hnd := decoderOutput_not_isDiag m kbar p G ω e he.1
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff] at hnd
      rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
  have hterm : ∀ e ∈ nonEdges, P.real {ω | e ∈ decoderOutput m kbar p G ω} ≤ (1 / 24 : ℝ) ^ m := by
    intro e he
    rw [Finset.mem_sdiff] at he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact prob_nonEdge_mem_decoderOutput_le hG hε hkbar hk hm hp he.1 he.2
  have hcard_nat : #nonEdges ≤ (2 ^ m) ^ 2 :=
    calc #nonEdges ≤ #(⊤ : SimpleGraph (Fin (2 ^ m))).edgeFinset :=
          Finset.card_le_card Finset.sdiff_subset
      _ = (2 ^ m : ℕ).choose 2 := by
          rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      _ = 2 ^ m * (2 ^ m - 1) / 2 := Nat.choose_two_right (2 ^ m)
      _ ≤ 2 ^ m * (2 ^ m - 1) := Nat.div_le_self _ 2
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_left (2 ^ m) (Nat.sub_le (2 ^ m) 1)
      _ = (2 ^ m) ^ 2 := (sq (2 ^ m)).symm
  have hcard_real : (#nonEdges : ℝ) ≤ ((2 ^ m : ℝ)) ^ 2 := by exact_mod_cast hcard_nat
  calc P.real {ω | (decoderOutput m kbar p G ω \ G.edgeFinset).Nonempty}
      ≤ P.real (⋃ e ∈ nonEdges, {ω | e ∈ decoderOutput m kbar p G ω}) :=
        measureReal_mono hcover (measure_ne_top P _)
    _ ≤ ∑ e ∈ nonEdges, P.real {ω | e ∈ decoderOutput m kbar p G ω} :=
        measureReal_biUnion_finset_le nonEdges _
    _ ≤ ∑ _e ∈ nonEdges, (1 / 24 : ℝ) ^ m := Finset.sum_le_sum hterm
    _ = (#nonEdges : ℝ) * (1 / 24 : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ m : ℝ)) ^ 2 * (1 / 24 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hcard_real (by positivity)
    _ = ((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24) := pow_two_mul_one_div_24_pow_eq_rpow m

/-- **Exact-recovery failure bound on a fixed typical graph**: for any `ε`-typical graph `G` on
`Fin (2 ^ m)` with `ε ≤ 1`, `kbar = q * C(2 ^ m, 2)`, `1 < kbar`, `2 * √kbar < 2 ^ m`, and
`p = designPrime kbar`, every true edge is deterministically preserved and recovery fails with
probability at most `((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24)`. -/
theorem prob_decoderOutput_ne_edgeFinset_le {m : ℕ} {q ε kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {G : SimpleGraph (Fin (2 ^ m))} (hG : IsTypicalGraph m q ε G) (hε : ε ≤ 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ)) (hk : 1 < kbar)
    (hkm : 2 * √kbar < (2 ^ m : ℝ)) (hp : p = designPrime kbar) :
    (designTraceMeasure m kbar p).real
        {ω | by classical exact decoderOutput m kbar p G ω ≠ G.edgeFinset} ≤
      ((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24) := by
  have hk1 : 1 ≤ kbar := hk.le
  have hsqrt_gt : 1 < √kbar := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hk
  have hg0 : 2 ≤ numBlocks kbar 0 := by
    have hg0_lt : 1 < numBlocks kbar 0 :=
      Nat.one_lt_cast.mp (hsqrt_gt.trans_le (sqrt_le_numBlocks_zero kbar))
    omega
  have hhr := hierarchy_range hk1 hkm
  have hm : baseBlockExp kbar ≤ m := hhr.2.2.1.le
  have hset :
      {ω : DesignTrace m kbar p |
        by classical exact decoderOutput m kbar p G ω ≠ G.edgeFinset} =
      {ω : DesignTrace m kbar p |
        by classical exact (decoderOutput m kbar p G ω \ G.edgeFinset).Nonempty} := by
    classical
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hsub := edgeFinset_subset_decoderOutput hg0 hm G ω
    refine ⟨fun hne ↦ Finset.nonempty_iff_ne_empty.mpr fun hsdiff ↦
      hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff) hsub), ?_⟩
    rintro ⟨e, he⟩ h_eq
    rw [h_eq, Finset.sdiff_self] at he
    exact Finset.notMem_empty e he
  rw [hset]
  exact prob_decoderOutput_sdiff_nonempty_le hG hε hkbar hk1 hm hp

/-- As `m → ∞`, the false-positive tail bound `((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24)` tends to `0`
since `Real.logb 2 24 > 2`. -/
theorem tendsto_pow_two_sub_logb_24_zero :
    Filter.Tendsto (fun m : ℕ ↦ ((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24)) Filter.atTop (nhds 0) := by
  have hlog_gt : (2 : ℝ) < Real.logb 2 24 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hrpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hlog_gt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (α := ℝ) one_lt_two)
  simpa only [Function.comp_def, neg_sub] using hrpow

/-! ### General-`n` Power-of-Two Padding, Query Restriction, and Decoder Definitions -/

/-- Padded expected edge parameter `kbar_N = q * C(paddedSize n, 2)` on `N = 2 ^ ⌈log₂ n⌉`
vertices. -/
noncomputable def paddedKbar (n : ℕ) (q : ℝ) : ℝ :=
  q * ((paddedSize n).choose 2 : ℝ)

/-- Definitional unfolding of `paddedKbar`. -/
theorem paddedKbar_def (n : ℕ) (q : ℝ) :
    paddedKbar n q = q * ((paddedSize n).choose 2 : ℝ) := by rfl

/-- When `n = 2 ^ m` is already a power of two, `paddedKbar (2 ^ m) q` coincides with
`q * C(2 ^ m, 2)`. -/
@[simp]
theorem paddedKbar_pow_two (m : ℕ) (q : ℝ) :
    paddedKbar (2 ^ m) q = q * ((2 ^ m : ℕ).choose 2 : ℝ) := by
  rw [paddedKbar_def, paddedSize_eq_self_of_pow_two]

/-- Two-sided constant-factor comparison between `paddedKbar n q` and `q * C(n, 2)` for `0 ≤ q`:
`q * C(n, 2) ≤ paddedKbar n q ≤ 4 * (q * C(n, 2))`. -/
theorem paddedKbar_bounds {n : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    q * (n.choose 2 : ℝ) ≤ paddedKbar n q ∧
      paddedKbar n q ≤ 4 * (q * (n.choose 2 : ℝ)) := by
  rw [paddedKbar_def]
  have hlow_real : (n.choose 2 : ℝ) ≤ ((paddedSize n).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (le_paddedSize n)
  have hup_nat : (paddedSize n).choose 2 ≤ 4 * n.choose 2 := by
    rcases n with _ | _ | k
    · have hp0 : paddedSize 0 = 1 := rfl; rw [hp0]; decide
    · have hp1 : paddedSize 1 = 1 := rfl; rw [hp1]; decide
    · set m := k + 2
      set N := paddedSize m
      have hlt : N < 2 * m := paddedSize_lt_two_mul (by omega : 1 ≤ m)
      have htwo_N : 2 * N.choose 2 = N * (N - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
      have htwo_m : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      have hprod : N * (N - 1) ≤ 4 * (m * (m - 1)) := by
        calc N * (N - 1) ≤ (2 * m) * (2 * (m - 1)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 4 * (m * (m - 1)) := by ring
      omega
  have hup_real : ((paddedSize n).choose 2 : ℝ) ≤ 4 * (n.choose 2 : ℝ) := by exact_mod_cast hup_nat
  refine ⟨mul_le_mul_of_nonneg_left hlow_real hq, ?_⟩
  calc q * ((paddedSize n).choose 2 : ℝ)
      ≤ q * (4 * (n.choose 2 : ℝ)) := mul_le_mul_of_nonneg_left hup_real hq
    _ = 4 * (q * (n.choose 2 : ℝ)) := by ring

/-- For every `n ≥ 2`, the padded exponent satisfies `paddedExp n ≤ 2 * Real.logb 2 n`. -/
theorem paddedExp_le_two_mul_logb {n : ℕ} (hn : 2 ≤ n) :
    (paddedExp n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hlt : paddedSize n < 2 * n := paddedSize_lt_two_mul (by omega : 1 ≤ n)
  have hle_sq : 2 ^ paddedExp n ≤ n ^ 2 := by
    have hps : paddedSize n = 2 ^ paddedExp n := rfl
    have h2n : 2 * n ≤ n ^ 2 := by nlinarith
    omega
  have hreal : (2 : ℝ) ^ (paddedExp n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Real.rpow_natCast]; exact_mod_cast hle_sq
  have hlog : (paddedExp n : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
    (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr hreal
  rw [Real.logb_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Selected prime field size `designPrime (paddedKbar n q)` for general `n`-vertex designs. -/
noncomputable def generalDesignPrime (n : ℕ) (q : ℝ) : ℕ :=
  designPrime (paddedKbar n q)

/-- Definitional unfolding of `generalDesignPrime`. -/
theorem generalDesignPrime_def (n : ℕ) (q : ℝ) :
    generalDesignPrime n q = designPrime (paddedKbar n q) := by rfl

/-- Primality instance for `generalDesignPrime n q`. -/
scoped instance instFactPrimeGeneralDesignPrime (n : ℕ) (q : ℝ) :
    Fact (Nat.Prime (generalDesignPrime n q)) :=
  ⟨by rw [generalDesignPrime_def]; exact designPrime_prime (paddedKbar n q)⟩

/-- Design trace carrier for an `n`-vertex graph with edge probability `q`, running the power-of-two
affine design on `N = 2 ^ paddedExp n` vertices with parameter `paddedKbar n q`. -/
abbrev GeneralDesignTrace (n : ℕ) (q : ℝ) : Type :=
  DesignTrace (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)

/-- Product probability measure over independent stage affine families for general `n`. -/
noncomputable def generalDesignMeasure (n : ℕ) (q : ℝ) : Measure (GeneralDesignTrace n q) :=
  designTraceMeasure (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)

/-- Definitional unfolding of `generalDesignMeasure`. -/
theorem generalDesignMeasure_def (n : ℕ) (q : ℝ) :
    generalDesignMeasure n q =
      designTraceMeasure (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) := by rfl

/-- `generalDesignMeasure n q` is a probability measure. -/
instance instIsProbabilityMeasureGeneralDesign (n : ℕ) (q : ℝ) :
    IsProbabilityMeasure (generalDesignMeasure n q) := by
  rw [generalDesignMeasure_def]; infer_instance

/-- Total number of non-adaptive queries issued by the general-`n` affine testing procedure. -/
noncomputable def generalQueryCount (n : ℕ) (q : ℝ) : ℕ :=
  queryCount (paddedExp n) (paddedKbar n q)

/-- Definitional unfolding of `generalQueryCount`. -/
theorem generalQueryCount_def (n : ℕ) (q : ℝ) :
    generalQueryCount n q = queryCount (paddedExp n) (paddedKbar n q) := by rfl

/-- Explicit query-budget upper bounds for general `n ≥ 2` when `1 ≤ q * C(n, 2)` and
`baseBlockExp (paddedKbar n q) ≤ paddedExp n`:
`generalQueryCount n q ≤ 32008008 * paddedKbar n q * paddedExp n` and
`generalQueryCount n q ≤ 256064064 * (q * C(n, 2)) * Real.logb 2 n`. -/
theorem generalQueryCount_le {n : ℕ} {q : ℝ} (hn : 2 ≤ n)
    (hk : 1 ≤ q * (n.choose 2 : ℝ))
    (hm : baseBlockExp (paddedKbar n q) ≤ paddedExp n) :
    (generalQueryCount n q : ℝ) ≤ 32008008 * paddedKbar n q * (paddedExp n : ℝ) ∧
      (generalQueryCount n q : ℝ) ≤ 256064064 * (q * (n.choose 2 : ℝ)) * Real.logb 2 (n : ℝ) := by
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hq_nn : 0 ≤ q := by
    by_contra! hq_neg
    linarith [mul_neg_of_neg_of_pos hq_neg hch_pos]
  have hk_bounds := paddedKbar_bounds (n := n) hq_nn
  have hq_pad := (queryCount_le (hk.trans hk_bounds.1) hm).2
  rw [← generalQueryCount_def] at hq_pad
  refine ⟨hq_pad, ?_⟩
  have hexp_le : (paddedExp n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := paddedExp_le_two_mul_logb hn
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  calc (generalQueryCount n q : ℝ)
      ≤ 32008008 * paddedKbar n q * (paddedExp n : ℝ) := hq_pad
    _ ≤ 32008008 * (4 * (q * (n.choose 2 : ℝ))) * (2 * Real.logb 2 (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk_bounds.2 (by norm_num)) hexp_le
          (Nat.cast_nonneg _) (by positivity)
    _ = 256064064 * (q * (n.choose 2 : ℝ)) * Real.logb 2 (n : ℝ) := by ring

/-- Restriction of the padded affine grid query set `S_{r, s}` to the original vertex set
`Fin n`. -/
noncomputable def generalAffineGridVertices (n : ℕ) (q : ℝ) (j : ℕ)
    (ω : AffineFamily (numBlocks (paddedKbar n q) j) (generalDesignPrime n q))
    (r s : ZMod (generalDesignPrime n q)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x : Fin n ↦
    Fin.castLE (le_paddedSize n) x ∈
      affineGridVertices (paddedExp n) (paddedKbar n q) j (generalDesignPrime n q) ω r s

/-- Definitional unfolding of `generalAffineGridVertices`. -/
theorem generalAffineGridVertices_def (n : ℕ) (q : ℝ) (j : ℕ)
    (ω : AffineFamily (numBlocks (paddedKbar n q) j) (generalDesignPrime n q))
    (r s : ZMod (generalDesignPrime n q)) :
    generalAffineGridVertices n q j ω r s =
      by
        classical
        exact Finset.univ.filter fun x : Fin n ↦
          Fin.castLE (le_paddedSize n) x ∈
            affineGridVertices (paddedExp n) (paddedKbar n q) j (generalDesignPrime n q) ω r s := by
  rfl

/-- Membership characterization for `generalAffineGridVertices`. -/
@[simp]
theorem mem_generalAffineGridVertices_iff (n : ℕ) (q : ℝ) (j : ℕ)
    (ω : AffineFamily (numBlocks (paddedKbar n q) j) (generalDesignPrime n q))
    (r s : ZMod (generalDesignPrime n q)) (x : Fin n) :
    x ∈ generalAffineGridVertices n q j ω r s ↔
      Fin.castLE (le_paddedSize n) x ∈
        affineGridVertices (paddedExp n) (paddedKbar n q) j (generalDesignPrime n q) ω r s := by
  classical rw [generalAffineGridVertices_def, Finset.mem_filter]; simp

/-- Querying the restricted subset `generalAffineGridVertices` on `G` produces the exact same
`{0, 1}` outcome as querying the full padded grid subset on the zero-edge padded graph
`SimpleGraph.padGraph (2 ^ paddedExp n) G`. -/
theorem edgeQueryFinset_generalAffineGridVertices_eq (n : ℕ) (q : ℝ)
    (G : SimpleGraph (Fin n)) (j : ℕ)
    (ω : AffineFamily (numBlocks (paddedKbar n q) j) (generalDesignPrime n q))
    (r s : ZMod (generalDesignPrime n q)) :
    edgeQueryFinset G (generalAffineGridVertices n q j ω r s) =
      edgeQueryFinset (SimpleGraph.padGraph (2 ^ paddedExp n) G)
        (affineGridVertices (paddedExp n) (paddedKbar n q) j (generalDesignPrime n q) ω r s) := by
  let hle : n ≤ 2 ^ paddedExp n := le_paddedSize n
  let N : ℕ := 2 ^ paddedExp n
  have h1 :
      edgeQueryFinset G (generalAffineGridVertices n q j ω r s) = 1 ↔
        edgeQueryFinset (SimpleGraph.padGraph N G)
          (affineGridVertices (paddedExp n) (paddedKbar n q) j (generalDesignPrime n q) ω r s) =
          1 := by
    rw [edgeQueryFinset_eq_one_iff, edgeQueryFinset_eq_one_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rw [mem_generalAffineGridVertices_iff] at hx hy
      exact ⟨Fin.castLE hle x, hx, Fin.castLE hle y, hy,
        (SimpleGraph.padGraph_adj N G _ _).mpr ⟨x.isLt, y.isLt, hxy⟩⟩
    · rintro ⟨u, hu, v, hv, hadj⟩
      rcases (SimpleGraph.padGraph_adj N G u v).mp hadj with ⟨hu_lt, hv_lt, hxy⟩
      exact ⟨⟨u.val, hu_lt⟩, (mem_generalAffineGridVertices_iff n q j ω r s _).mpr hu,
        ⟨v.val, hv_lt⟩, (mem_generalAffineGridVertices_iff n q j ω r s _).mpr hv, hxy⟩
  have hle_lhs := edgeQueryFinset_le_one G (generalAffineGridVertices n q j ω r s)
  have hle_rhs := edgeQueryFinset_le_one (SimpleGraph.padGraph N G)
    (affineGridVertices (paddedExp n) (paddedKbar n q) j (generalDesignPrime n q) ω r s)
  dsimp only [N] at h1 hle_rhs
  omega

/-- Index type of the `generalQueryCount n q` non-adaptive queries for an `n`-vertex graph with
edge probability `q`. -/
abbrev GeneralQueryIndex (n : ℕ) (q : ℝ) : Type :=
  QueryIndex (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)

/-- Cardinality of `GeneralQueryIndex n q` equals `generalQueryCount n q`. -/
theorem card_generalQueryIndex (n : ℕ) (q : ℝ) :
    Fintype.card (GeneralQueryIndex n q) = generalQueryCount n q := by
  change Fintype.card (QueryIndex (paddedExp n) (paddedKbar n q) (designPrime (paddedKbar n q))) =
    queryCount (paddedExp n) (paddedKbar n q)
  exact card_queryIndex (paddedExp n) (paddedKbar n q)

/-- Non-adaptive query batch `S^{(t)}_{r,s} ⊆ Fin n` selected by Algorithm 1 for general `n`
solely from the affine design trace `ω` without inspecting the hidden graph `G`. -/
noncomputable def generalQueryBatch (n : ℕ) (q : ℝ)
    (ω : GeneralDesignTrace n q) (idx : GeneralQueryIndex n q) : Finset (Fin n) :=
  if htL : idx.1.val < numLevels (paddedExp n) (paddedKbar n q) then
    generalAffineGridVertices n q idx.1.val (stageNonFinalFamily ω htL) idx.2.1 idx.2.2
  else
    generalAffineGridVertices n q (numLevels (paddedExp n) (paddedKbar n q))
      (stageFinalFamily ω (le_of_not_gt htL) idx.1.isLt) idx.2.1 idx.2.2

/-- Every non-adaptive query in `generalQueryBatch n q ω` on `G : SimpleGraph (Fin n)` returns the
exact same `{0, 1}` outcome as the corresponding padded query in `queryBatch` on
`SimpleGraph.padGraph (2 ^ paddedExp n) G`. -/
theorem edgeQueryFinset_generalQueryBatch_eq (n : ℕ) (q : ℝ)
    (G : SimpleGraph (Fin n)) (ω : GeneralDesignTrace n q) (idx : GeneralQueryIndex n q) :
    edgeQueryFinset G (generalQueryBatch n q ω idx) =
      edgeQueryFinset (SimpleGraph.padGraph (2 ^ paddedExp n) G)
        (queryBatch (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) ω idx) := by
  unfold generalQueryBatch
  rw [queryBatch_def]
  by_cases htL : idx.1.val < numLevels (paddedExp n) (paddedKbar n q)
  · rw [dite_eq_left htL, dite_eq_left htL]
    exact edgeQueryFinset_generalAffineGridVertices_eq n q G idx.1.val
      (stageNonFinalFamily ω htL) idx.2.1 idx.2.2
  · rw [dite_eq_right htL, dite_eq_right htL]
    exact edgeQueryFinset_generalAffineGridVertices_eq n q G
      (numLevels (paddedExp n) (paddedKbar n q))
      (stageFinalFamily ω (le_of_not_gt htL) idx.1.isLt) idx.2.1 idx.2.2

/-- Output edge set of the general-`n` decoder on `G : SimpleGraph (Fin n)`, obtained by running
the power-of-two decoder on `SimpleGraph.padGraph (2 ^ paddedExp n) G` and restricting output pairs
to `Fin n`. -/
noncomputable def generalDecoderOutput (n : ℕ) (q : ℝ) (G : SimpleGraph (Fin n))
    (ω : GeneralDesignTrace n q) : Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.filter fun e : Sym2 (Fin n) ↦
    e.map (Fin.castLE (le_paddedSize n)) ∈
      decoderOutput (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)
        (SimpleGraph.padGraph (2 ^ paddedExp n) G) ω

/-- Definitional unfolding of `generalDecoderOutput`. -/
theorem generalDecoderOutput_def (n : ℕ) (q : ℝ) (G : SimpleGraph (Fin n))
    (ω : GeneralDesignTrace n q) :
    generalDecoderOutput n q G ω =
      by
        classical
        exact Finset.univ.filter fun e : Sym2 (Fin n) ↦
          e.map (Fin.castLE (le_paddedSize n)) ∈
            decoderOutput (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)
              (SimpleGraph.padGraph (2 ^ paddedExp n) G) ω := by
  rfl

/-- Membership characterization for `generalDecoderOutput`. -/
@[simp]
theorem mem_generalDecoderOutput_iff (n : ℕ) (q : ℝ) (G : SimpleGraph (Fin n))
    (ω : GeneralDesignTrace n q) (e : Sym2 (Fin n)) :
    e ∈ generalDecoderOutput n q G ω ↔
      e.map (Fin.castLE (le_paddedSize n)) ∈
        decoderOutput (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)
          (SimpleGraph.padGraph (2 ^ paddedExp n) G) ω := by
  classical rw [generalDecoderOutput_def, Finset.mem_filter]; simp

/-- Outcome-driven general-`n` decoder reconstructing the output edge set on `Fin n` solely from
`(ω, y)` without access to the hidden graph `G`. -/
noncomputable def generalDecoderOutputFromOutcomes (n : ℕ) (q : ℝ)
    (ω : GeneralDesignTrace n q) (y : GeneralQueryIndex n q → ℕ) : Finset (Sym2 (Fin n)) := by
  classical
  exact Finset.univ.filter fun e : Sym2 (Fin n) ↦
    e.map (Fin.castLE (le_paddedSize n)) ∈
      decoderOutputFromOutcomes (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) ω y

/-- **Non-adaptive outcome factorization of `generalDecoderOutput`**: `generalDecoderOutput`
accesses `G : SimpleGraph (Fin n)` exclusively through the `generalQueryCount n q` pre-selected
`edgeQueryFinset` outcomes of `generalQueryBatch n q ω`. -/
theorem generalDecoderOutput_eq_fromOutcomes (n : ℕ) (q : ℝ)
    (G : SimpleGraph (Fin n)) (ω : GeneralDesignTrace n q) :
    generalDecoderOutput n q G ω =
      generalDecoderOutputFromOutcomes n q ω
        (fun idx ↦ edgeQueryFinset G (generalQueryBatch n q ω idx)) := by
  have hout :
      (fun idx ↦ edgeQueryFinset G (generalQueryBatch n q ω idx)) =
        fun idx ↦ edgeQueryFinset (SimpleGraph.padGraph (2 ^ paddedExp n) G)
          (queryBatch (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) ω idx) :=
    funext (edgeQueryFinset_generalQueryBatch_eq n q G ω)
  classical
  ext e
  rw [mem_generalDecoderOutput_iff, generalDecoderOutputFromOutcomes, Finset.mem_filter, hout,
    ← decoderOutput_eq_fromOutcomes]
  simp

/-- Word-RAM operation count for the general-`n` decoder: operations of the padded power-of-two
decoder plus a final linear pass (`Z_M + 1` operations) filtering output pairs to `Fin n`. -/
noncomputable def generalDecoderOps (n : ℕ) (q : ℝ) (G : SimpleGraph (Fin n))
    (ω : GeneralDesignTrace n q) : ℕ :=
  decoderOps (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)
      (SimpleGraph.padGraph (2 ^ paddedExp n) G) ω +
    stageCandidateCount (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)
      (SimpleGraph.padGraph (2 ^ paddedExp n) G) ω
      (totalStages (paddedExp n) (paddedKbar n q)) + 1

/-- Definitional unfolding of `generalDecoderOps`. -/
theorem generalDecoderOps_def (n : ℕ) (q : ℝ) (G : SimpleGraph (Fin n))
    (ω : GeneralDesignTrace n q) :
    generalDecoderOps n q G ω =
      decoderOps (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)
          (SimpleGraph.padGraph (2 ^ paddedExp n) G) ω +
        stageCandidateCount (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)
          (SimpleGraph.padGraph (2 ^ paddedExp n) G) ω
          (totalStages (paddedExp n) (paddedKbar n q)) + 1 := by rfl

/-- Outcome-driven word-RAM operation count for the general-`n` decoder reconstructed solely from
`(ω, y)` without access to the hidden graph `G`. -/
noncomputable def generalDecoderOpsFromOutcomes (n : ℕ) (q : ℝ)
    (ω : GeneralDesignTrace n q) (y : GeneralQueryIndex n q → ℕ) : ℕ :=
  decoderOpsFromOutcomes (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) ω y +
    stageCandidateCountFromOutcomes (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) ω y
      (totalStages (paddedExp n) (paddedKbar n q)) + 1

/-- **Non-adaptive outcome factorization of `generalDecoderOps`**: `generalDecoderOps` depends on
`G : SimpleGraph (Fin n)` exclusively through the `generalQueryCount n q` pre-selected
`edgeQueryFinset` outcomes of `generalQueryBatch n q ω`. -/
theorem generalDecoderOps_eq_fromOutcomes (n : ℕ) (q : ℝ)
    (G : SimpleGraph (Fin n)) (ω : GeneralDesignTrace n q) :
    generalDecoderOps n q G ω =
      generalDecoderOpsFromOutcomes n q ω
        (fun idx ↦ edgeQueryFinset G (generalQueryBatch n q ω idx)) := by
  have hout :
      (fun idx ↦ edgeQueryFinset G (generalQueryBatch n q ω idx)) =
        fun idx ↦ edgeQueryFinset (SimpleGraph.padGraph (2 ^ paddedExp n) G)
          (queryBatch (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) ω idx) :=
    funext (edgeQueryFinset_generalQueryBatch_eq n q G ω)
  rw [generalDecoderOps_def, generalDecoderOpsFromOutcomes, hout,
    ← decoderOps_eq_fromOutcomes, ← stageCandidateCount_eq_fromOutcomes]

/-! ### Deterministic Subgraph Transfer and Erdős--Rényi Padding Coupling -/

private lemma decoderOutput_eq_empty_of_numBlocks_zero_lt_two {m : ℕ} {kbar : ℝ} {p : ℕ}
    [Fact (Nat.Prime p)] (hg0 : numBlocks kbar 0 < 2) (hm : baseBlockExp kbar ≤ m)
    (G : SimpleGraph (Fin (2 ^ m))) (ω : DesignTrace m kbar p) :
    decoderOutput m kbar p G ω = ∅ := by
  have hcand_empty : ∀ t ≤ totalStages m kbar, candidateSet m kbar p G ω t = ∅ := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      apply (mem_candidateSet_zero.mp he)
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff]
        have ha : a.val < numBlocks kbar 0 := by simpa [stageNumBlocks_zero] using a.isLt
        have hb : b.val < numBlocks kbar 0 := by simpa [stageNumBlocks_zero] using b.isLt
        exact Fin.ext (by omega)
    | succ t ih =>
      intro ht1
      have hempty := ih (le_of_lt ht1)
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e' he'
      by_cases htL : t < numLevels m kbar
      · rcases (mem_candidateSet_succ_of_lt htL).mp he' with ⟨e, he, _, _⟩
        exact Finset.notMem_empty e (hempty ▸ he)
      · rcases (mem_candidateSet_succ_of_le (le_of_not_gt htL) ht1).mp he' with ⟨e, he, _, _⟩
        exact Finset.notMem_empty e (hempty ▸ he)
  rw [decoderOutput_eq_of_le hm, hcand_empty (totalStages m kbar) le_rfl, Finset.map_empty]

/-- **Deterministic exact-recovery transfer under vertex-restriction coupling**: if the power-of-two
decoder recovers `G'.edgeFinset` on `G' : SimpleGraph (Fin (2 ^ paddedExp n))` under trace `ω`,
then `generalDecoderOutput` recovers the induced subgraph `G'.comap (Fin.castLE (le_paddedSize n))`
under the same trace `ω`. -/
theorem generalDecoderOutput_eq_edgeFinset_of_comap {n : ℕ} {q : ℝ}
    (hk : 1 ≤ paddedKbar n q)
    (hkm : 2 * √(paddedKbar n q) < (2 ^ paddedExp n : ℝ))
    (G' : SimpleGraph (Fin (2 ^ paddedExp n)))
    (ω : GeneralDesignTrace n q)
    (hrec : by
      classical
      exact decoderOutput (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) G' ω =
        G'.edgeFinset) :
    by
      classical
      exact generalDecoderOutput n q (G'.comap (Fin.castLE (le_paddedSize n))) ω =
        (G'.comap (Fin.castLE (le_paddedSize n))).edgeFinset := by
  classical
  let hle : n ≤ 2 ^ paddedExp n := le_paddedSize n
  let N : ℕ := 2 ^ paddedExp n
  set G : SimpleGraph (Fin n) := G'.comap (Fin.castLE hle)
  change generalDecoderOutput n q G ω = G.edgeFinset
  have hpad_le : SimpleGraph.padGraph N G ≤ G' :=
    SimpleGraph.padGraph_le_of_comap_castLE (hnN := hle) le_rfl
  have hhr := hierarchy_range hk hkm
  have hm : baseBlockExp (paddedKbar n q) ≤ paddedExp n := hhr.2.2.1.le
  apply Finset.Subset.antisymm
  · intro e he
    rw [mem_generalDecoderOutput_iff] at he
    have he' : e.map (Fin.castLE hle) ∈
        decoderOutput (paddedExp n) (paddedKbar n q) (generalDesignPrime n q)
          (SimpleGraph.padGraph N G) ω := he
    have hmemG' : e.map (Fin.castLE hle) ∈ G'.edgeFinset :=
      hrec ▸ decoderOutput_mono_graph hpad_le ω he'
    induction e using Sym2.ind with
    | _ x y =>
      rwa [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        ← SimpleGraph.comap_adj, ← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset] at hmemG'
  · intro e he
    by_cases hg0 : 2 ≤ numBlocks (paddedKbar n q) 0
    · rw [mem_generalDecoderOutput_iff]
      have hpad_mem : e.map (Fin.castLE hle) ∈ (SimpleGraph.padGraph N G).edgeFinset := by
        rw [SimpleGraph.edgeFinset_padGraph hle]
        exact Finset.mem_map_of_mem (Fin.castLEEmb hle).sym2Map he
      exact edgeFinset_subset_decoderOutput hg0 hm (SimpleGraph.padGraph N G) ω hpad_mem
    · rw [decoderOutput_eq_empty_of_numBlocks_zero_lt_two (Nat.lt_of_not_ge hg0) hm G' ω] at hrec
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hmemG' : s(Fin.castLE hle x, Fin.castLE hle y) ∈ G'.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr he
        exact absurd (hrec ▸ hmemG') (Finset.notMem_empty _)

/-- **Deterministic operation-count transfer under vertex-restriction coupling**: the word-RAM
operation count of `generalDecoderOps` on `G'.comap (Fin.castLE (le_paddedSize n))` is bounded
linearly by the padded total workload `totalWorkload ... G' ω` and stage count `totalStages`. -/
theorem generalDecoderOps_le_of_comap (n : ℕ) (q : ℝ)
    (G' : SimpleGraph (Fin (2 ^ paddedExp n)))
    (ω : GeneralDesignTrace n q) :
    generalDecoderOps n q (G'.comap (Fin.castLE (le_paddedSize n))) ω ≤
      22 * totalWorkload (paddedExp n) (paddedKbar n q) (generalDesignPrime n q) G' ω +
        totalStages (paddedExp n) (paddedKbar n q) + 2 := by
  let hle : n ≤ 2 ^ paddedExp n := le_paddedSize n
  let m := paddedExp n
  let kbar := paddedKbar n q
  let p := generalDesignPrime n q
  let M := totalStages m kbar
  let G₀ : SimpleGraph (Fin (2 ^ paddedExp n)) :=
    SimpleGraph.padGraph (2 ^ paddedExp n) (G'.comap (Fin.castLE hle))
  have hpad_le : G₀ ≤ G' := SimpleGraph.padGraph_le_of_comap_castLE (hnN := hle) le_rfl
  have hops_mono : decoderOps m kbar p G₀ ω ≤ decoderOps m kbar p G' ω :=
    decoderOps_mono_graph hpad_le ω
  have hops_le : decoderOps m kbar p G' ω ≤ 21 * totalWorkload m kbar p G' ω + M + 1 :=
    decoderOps_le m kbar p G' ω
  have hcand_mono : stageCandidateCount m kbar p G₀ ω M ≤ stageCandidateCount m kbar p G' ω M :=
    stageCandidateCount_mono_graph hpad_le ω M
  have hcand_le : stageCandidateCount m kbar p G' ω M ≤ totalWorkload m kbar p G' ω := by
    rw [totalWorkload_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self M))
  rw [generalDecoderOps_def]
  change decoderOps m kbar p G₀ ω + stageCandidateCount m kbar p G₀ ω M + 1 ≤
    22 * totalWorkload m kbar p G' ω + M + 2
  omega

/-- **Erdős--Rényi restriction coupling**: pulling back the padded Erdős--Rényi random graph on
`Fin (2 ^ paddedExp n)` along `Fin.castLE (le_paddedSize n)` while keeping the independent affine
design trace unchanged is measure-preserving onto `G(Fin n, q) × generalDesignMeasure n q`. -/
theorem measurePreserving_comap_prod_generalDesignMeasure (n : ℕ) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    MeasurePreserving
      (fun x : SimpleGraph (Fin (2 ^ paddedExp n)) × GeneralDesignTrace n q ↦
        (x.1.comap (Fin.castLE (le_paddedSize n)), x.2))
      ((G(Fin (2 ^ paddedExp n), ⟨q, hq⟩)).prod (generalDesignMeasure n q))
      ((G(Fin n, ⟨q, hq⟩)).prod (generalDesignMeasure n q)) :=
  (SimpleGraph.measurePreserving_comap_embedding_binomialRandom
    (Fin.castLEEmb (le_paddedSize n)) ⟨q, hq⟩).prod
    (MeasurePreserving.id (generalDesignMeasure n q))

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on `exampleGraph` (`m = 3`, `2 ^ 3 = 8` vertices, `q = 1 / 7`,
`ε = 1 / 2`, `kbar = 4`) verifying `prob_nonEdge_mem_decoderOutput_le` on the genuine non-edge
`s(0, 2)` as well as `prob_decoderOutput_sdiff_nonempty_le` and
`prob_decoderOutput_ne_edgeFinset_le`. -/
theorem exampleGraph_falsePositives_witness :
    let p := designPrime 4
    ¬ exampleGraph.Adj 0 2 ∧
    (designTraceMeasure 3 4 p).real
        {ω | s((0 : Fin (2 ^ 3)), 2) ∈ decoderOutput 3 4 p exampleGraph ω} ≤
      (1 / 24 : ℝ) ^ 3 ∧
    (designTraceMeasure 3 4 p).real
        {ω | (decoderOutput 3 4 p exampleGraph ω \ exampleGraph.edgeFinset).Nonempty} ≤
      ((2 ^ 3 : ℝ)) ^ (2 - Real.logb 2 24) ∧
    (designTraceMeasure 3 4 p).real
        {ω | decoderOutput 3 4 p exampleGraph ω ≠ exampleGraph.edgeFinset} ≤
      ((2 ^ 3 : ℝ)) ^ (2 - Real.logb 2 24) := by
  intro p
  have hkbar : (4 : ℝ) = (1 / 7 : ℝ) * ((2 ^ 3 : ℕ).choose 2 : ℝ) := by
    have hc : (2 ^ 3 : ℕ).choose 2 = 28 := by decide
    rw [hc]; norm_num
  have hkm : 2 * √(4 : ℝ) < (2 ^ 3 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hm : baseBlockExp 4 ≤ 3 := exampleGraph_hierarchy_range.2.2.1.le
  have hxy : (0 : Fin (2 ^ 3)) ≠ 2 := by decide
  have hnadj : ¬ exampleGraph.Adj 0 2 := by decide
  have hedge_eq :
      (@SimpleGraph.edgeFinset (Fin (2 ^ 3)) exampleGraph
        (@SimpleGraph.fintypeEdgeSet (Fin (2 ^ 3)) exampleGraph Sym2.instFintype
          (Classical.decRel exampleGraph.Adj))) =
      exampleGraph.edgeFinset := by ext e; simp only [SimpleGraph.mem_edgeFinset]
  refine ⟨hnadj,
    prob_nonEdge_mem_decoderOutput_le exampleGraph_isTypicalGraph (by norm_num) hkbar
      (by norm_num) hm rfl hxy hnadj, ?_, ?_⟩
  · simpa only [hedge_eq] using
      prob_decoderOutput_sdiff_nonempty_le (p := p) exampleGraph_isTypicalGraph (by norm_num)
        hkbar (by norm_num) hm rfl
  · simpa only [hedge_eq] using
      prob_decoderOutput_ne_edgeFinset_le (p := p) exampleGraph_isTypicalGraph (by norm_num)
        hkbar (by norm_num) hkm rfl

/-- Joint non-vacuity witness for the general-`n` padding, non-adaptive query-batch factorization,
and coupling API on the non-power-of-two vertex count `n = 5` (`paddedExp 5 = 3`,
`paddedSize 5 = 8`, `q = 1 / 7`, `paddedKbar 5 (1 / 7) = 4`). -/
theorem example_generalPadding_witness :
    let q : ℝ := 1 / 7
    have hq : q ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    paddedExp 5 = 3 ∧
    paddedSize 5 = 8 ∧
    paddedKbar 5 q = 4 ∧
    (q * ((5 : ℕ).choose 2 : ℝ) ≤ paddedKbar 5 q ∧
      paddedKbar 5 q ≤ 4 * (q * ((5 : ℕ).choose 2 : ℝ))) ∧
    Fintype.card (GeneralQueryIndex 5 q) = generalQueryCount 5 q ∧
    (generalQueryCount 5 q : ℝ) ≤ 256064064 * (q * ((5 : ℕ).choose 2 : ℝ)) * Real.logb 2 5 ∧
    (∀ (G : SimpleGraph (Fin 5)) (ω : GeneralDesignTrace 5 q),
      generalDecoderOutput 5 q G ω =
        generalDecoderOutputFromOutcomes 5 q ω
          (fun idx ↦ edgeQueryFinset G (generalQueryBatch 5 q ω idx)) ∧
      generalDecoderOps 5 q G ω =
        generalDecoderOpsFromOutcomes 5 q ω
          (fun idx ↦ edgeQueryFinset G (generalQueryBatch 5 q ω idx))) ∧
    (∀ (G' : SimpleGraph (Fin (2 ^ paddedExp 5))) (ω : GeneralDesignTrace 5 q),
      (by
        classical
        exact decoderOutput (paddedExp 5) (paddedKbar 5 q) (generalDesignPrime 5 q) G' ω =
          G'.edgeFinset) →
      by
        classical
        exact generalDecoderOutput 5 q (G'.comap (Fin.castLE (le_paddedSize 5))) ω =
          (G'.comap (Fin.castLE (le_paddedSize 5))).edgeFinset) ∧
    (∀ (G' : SimpleGraph (Fin (2 ^ paddedExp 5))) (ω : GeneralDesignTrace 5 q),
      generalDecoderOps 5 q (G'.comap (Fin.castLE (le_paddedSize 5))) ω ≤
        22 * totalWorkload (paddedExp 5) (paddedKbar 5 q) (generalDesignPrime 5 q) G' ω +
          totalStages (paddedExp 5) (paddedKbar 5 q) + 2) ∧
    MeasurePreserving
      (fun x : SimpleGraph (Fin (2 ^ paddedExp 5)) × GeneralDesignTrace 5 q ↦
        (x.1.comap (Fin.castLE (le_paddedSize 5)), x.2))
      ((G(Fin (2 ^ paddedExp 5), ⟨q, hq⟩)).prod (generalDesignMeasure 5 q))
      ((G(Fin 5, ⟨q, hq⟩)).prod (generalDesignMeasure 5 q)) := by
  intro q hq
  have hpexp : paddedExp 5 = 3 := by decide
  have hpsize : paddedSize 5 = 8 := by decide
  have hkbar5 : paddedKbar 5 q = 4 := by
    rw [paddedKbar_def, hpsize]
    have hc : (8 : ℕ).choose 2 = 28 := by decide
    rw [hc]; norm_num [q]
  have hk5 : 1 ≤ q * ((5 : ℕ).choose 2 : ℝ) := by
    have hc : (5 : ℕ).choose 2 = 10 := by decide
    rw [hc]; norm_num [q]
  have hm5 : baseBlockExp (paddedKbar 5 q) ≤ paddedExp 5 := by
    rw [hkbar5, hpexp]; exact exampleGraph_hierarchy_range.2.2.1.le
  have hk_pad : 1 ≤ paddedKbar 5 q := by rw [hkbar5]; norm_num
  have hkm_pad : 2 * √(paddedKbar 5 q) < (2 ^ paddedExp 5 : ℝ) := by
    rw [hkbar5, hpexp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨hpexp, hpsize, hkbar5, paddedKbar_bounds (by norm_num : (0 : ℝ) ≤ q),
    card_generalQueryIndex 5 q,
    (generalQueryCount_le (by decide : 2 ≤ 5) hk5 hm5).2,
    fun G ω ↦ ⟨generalDecoderOutput_eq_fromOutcomes 5 q G ω,
      generalDecoderOps_eq_fromOutcomes 5 q G ω⟩,
    fun G' ω hrec ↦ generalDecoderOutput_eq_edgeFinset_of_comap hk_pad hkm_pad G' ω hrec,
    generalDecoderOps_le_of_comap 5 q,
    measurePreserving_comap_prod_generalDesignMeasure 5 hq⟩

end Papers.arxiv_2609_33704

end

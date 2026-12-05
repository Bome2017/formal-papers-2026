module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles", arXiv:2607.22211,
   https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.FullMemory
public import Papers.arxiv_2607_22211.WindowMemory

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Full-Memory to Window-Memory Hierarchy Bridge

Bridges the full-memory framework (`FullMemory.lean`)
to the finite-window hierarchy (`WindowMemory.lean`), resolving both the missing link between
`F` and `Gfam` and the `t = 0`
infimum reversal when a growing-history learner sets `F t h = Gfam (t + 1) h`.

## Main declarations

- `fullSingleEscapeProb_le_windowSingleEscapeProb_one_of_zero_eq` and
  `exists_counterexample_literal_fullMemory_vs_windowHierarchy`: shows that under
  `\label{def:full-qk}` ($\inf_{t \ge 0}$), setting `F t h = Gfam (t + 1) h` under
  `HasFullUniformPositivity`, `HasWindowUniformPositivity`, and `IsMonotoneLearner` forces
  $q_k^\infty(F) \le q_k^1$ and strictly reverses $\sum_k 1 / p_k^\infty \le \sum_k 1 / p_k^2$
  on `Fin 3`.
- `IsFullWindowLimitDominant`, `memory_hierarchy_fullMemory_bridge`: complete 6-stage chain
  from `FullMemory.full_htb` through `fullBatchEscapeProb`, `limitBatchEscapeProb`,
  `windowBatchEscapeProb`, down to `uniformBaselineEscapeProb`.
- `tailFullSingleEscapeProb`, `tailFullBatchEscapeProb`, `asympFullSingleEscapeProb`,
  `asympFullBatchEscapeProb`, `tailFull_hierarchy_of_growingWindow`: proves without extra limit
  assumptions that restricting the full-memory infimum to `t ≥ m - 1` makes `F t h = Gfam (t + 1) h`
  satisfy $\sum_k 1 / p_k^{\mathrm{tail}}(m) \le \sum_k 1 / p_k^m$ and the `liminf` hierarchy
  for every $m \ge 1$ under `IsMonotoneLearner`.
-/

public section

open scoped BigOperators
open Filter MeasureTheory

namespace Papers.arxiv_2607_22211

section CounterexampleLiteralFullMemory

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

/-- If a full-memory kernel agrees at `t = 0` with `Gfam 1`, then its global `inf_{t ≥ 0}` escape
probability `fullSingleEscapeProb` is at most `windowSingleEscapeProb 1`. -/
theorem fullSingleEscapeProb_le_windowSingleEscapeProb_one_of_zero_eq (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (hzero : ∀ h : Fin 1 → Population X N, F 0 h = Gfam 1 h) (k : Fin (numLevels φ)) :
    fullSingleEscapeProb φ ε F k ≤ windowSingleEscapeProb le_rfl φ ε (Gfam 1) k := by
  by_cases hne : ∃ P : Population X N, level φ ε P = k
  · obtain ⟨P₀, hP₀⟩ := hne
    rw [windowSingleEscapeProb_def le_rfl]
    refine le_csInf ⟨pmfSetProb (genKernelToPMF (Gfam 1 (fun _ ↦ P₀))
        (lastPool le_rfl (fun _ ↦ P₀))) (escapeSet φ k),
      fun _ ↦ P₀, by simpa [lastPool_apply] using hP₀, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    have hh : level φ ε (S (Fin.last 0)) = k := by simpa [lastPool_apply] using hS
    have hle := fullSingleEscapeProb_le_pmfSetProb φ ε F k 0 (h := S) hh
    rw [hzero S] at hle
    rwa [lastPool_apply]
  · have hEmpty₁ : {r : ℝ | ∃ (t : ℕ) (h : Fin (t + 1) → Population X N),
        level φ ε (h (Fin.last t)) = k ∧
          r = pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun t h hh _ ↦ hne ⟨h (Fin.last t), hh⟩
    have hEmpty₂ : {r : ℝ | ∃ S : Fin 1 → Population X N, level φ ε (lastPool le_rfl S) = k ∧
        r = pmfSetProb (genKernelToPMF (Gfam 1 S) (lastPool le_rfl S)) (escapeSet φ k)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun S hS _ ↦ hne ⟨lastPool le_rfl S, hS⟩
    rw [fullSingleEscapeProb_def, windowSingleEscapeProb_def, hEmpty₁, hEmpty₂]

private noncomputable def bridgeThreePMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) : PMF (Fin 3) :=
  PMF.ofFintype
    (fun x : Fin 3 ↦
      if x = 0 then ENNReal.ofReal (1 / 4)
      else if x = 1 then ENNReal.ofReal (3 / 4 - q)
      else ENNReal.ofReal q)
    (by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
      rw [← ENNReal.ofReal_add (by norm_num) (by linarith),
        ← ENNReal.ofReal_add (by linarith) hq0]
      rw [show (1 / 4 : ℝ) + (3 / 4 - q) + q = 1 by ring, ENNReal.ofReal_one])

omit [Nonempty X] [NeZero N] in
private noncomputable def bridgeConstKernel (p : PMF X) :
    GenKernelSpace X N :=
  fun _ ↦ ⟨p.toProbDist, p.isProbDist_toProbDist⟩

omit [Nonempty X] [NeZero N] in
private lemma genKernelToPMF_bridgeConstKernel (p : PMF X)
    (P : Population X N) : genKernelToPMF (bridgeConstKernel p) P = p := by
  rw [genKernelToPMF_def, bridgeConstKernel, PMF.toPMF_toProbDist]

private lemma optimalFitness_bridge : optimalFitness (![0, 1, 2] : Fin 3 → ℝ) = 2 := by
  apply le_antisymm
  · rw [optimalFitness_le_iff]; intro x; fin_cases x <;> norm_num
  · exact (show (2 : ℝ) = (![0, 1, 2] : Fin 3 → ℝ) 2 by norm_num).trans_le
      (le_optimalFitness (![0, 1, 2] : Fin 3 → ℝ) 2)

private lemma fitnessImage_bridge : fitnessImage (![0, 1, 2] : Fin 3 → ℝ) = {0, 1, 2} := by
  ext v; rw [mem_fitnessImage_iff]
  constructor
  · rintro ⟨x, rfl⟩; fin_cases x <;> simp
  · intro hv
    rcases (by simpa using hv : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

private lemma numLevels_bridge : numLevels (![0, 1, 2] : Fin 3 → ℝ) = 3 := by
  rw [numLevels_def, fitnessImage_bridge]; norm_num

private lemma levelVal_bridge (j : Fin (numLevels (![0, 1, 2] : Fin 3 → ℝ))) :
    levelVal (![0, 1, 2] : Fin 3 → ℝ) j = (j.1 : ℝ) := by
  let φ : Fin 3 → ℝ := ![0, 1, 2]
  have h01 : levelVal φ ⟨0, by rw [numLevels_bridge]; decide⟩ <
      levelVal φ ⟨1, by rw [numLevels_bridge]; decide⟩ := strictMono_levelVal φ (by decide)
  have h12 : levelVal φ ⟨1, by rw [numLevels_bridge]; decide⟩ <
      levelVal φ ⟨2, by rw [numLevels_bridge]; decide⟩ := strictMono_levelVal φ (by decide)
  have hmem : ∀ i : Fin (numLevels φ),
      levelVal φ i = 0 ∨ levelVal φ i = 1 ∨ levelVal φ i = 2 := fun i ↦ by
    obtain ⟨x, hx⟩ := levelVal_mem_range φ i; rw [← hx]; fin_cases x <;> simp [φ]
  have hv0 : levelVal φ ⟨0, by rw [numLevels_bridge]; decide⟩ = 0 := by
    rcases hmem ⟨0, _⟩ with h | h | h <;> rcases hmem ⟨1, _⟩ with h' | h' | h' <;>
      rcases hmem ⟨2, _⟩ with h'' | h'' | h'' <;> linarith
  have hv1 : levelVal φ ⟨1, by rw [numLevels_bridge]; decide⟩ = 1 := by
    rcases hmem ⟨1, _⟩ with h' | h' | h' <;> rcases hmem ⟨2, _⟩ with h'' | h'' | h'' <;> linarith
  have hv2 : levelVal φ ⟨2, by rw [numLevels_bridge]; decide⟩ = 2 := by
    rcases hmem ⟨2, _⟩ with h'' | h'' | h'' <;> linarith
  have hj_lt : j.1 < 3 := j.2.trans_eq numLevels_bridge
  interval_cases hj : j.1
  · exact (congrArg (levelVal φ) (Fin.ext hj)).trans (by simpa using hv0)
  · exact (congrArg (levelVal φ) (Fin.ext hj)).trans (by simpa using hv1)
  · exact (congrArg (levelVal φ) (Fin.ext hj)).trans (by simpa using hv2)

private lemma pmfSetProb_bridgeThreePMF_escape {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (k : Fin (numLevels (![0, 1, 2] : Fin 3 → ℝ))) :
    pmfSetProb (bridgeThreePMF q hq0 hq1) (escapeSet (![0, 1, 2] : Fin 3 → ℝ) k) =
      if k.1 = 0 then 3 / 4 else if k.1 = 1 then q else 0 := by
  let φ : Fin 3 → ℝ := ![0, 1, 2]
  have hk_lt : k.1 < 3 := k.2.trans_eq numLevels_bridge
  interval_cases hk : k.1
  · have heq : escapeSet φ k = {1, 2} := by
      ext x; rw [mem_escapeSet_iff, levelVal_bridge, hk]
      fin_cases x <;> norm_num [φ]
    rw [heq, pmfSetProb_eq_sum, Fin.sum_univ_three]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Set.indicator_of_notMem, true_or, Set.indicator_of_mem, or_true, zero_add]
    change (ENNReal.ofReal (3 / 4 - q)).toReal + (ENNReal.ofReal q).toReal = 3 / 4
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hq0]; ring
  · have heq : escapeSet φ k = {2} := by
      ext x; rw [mem_escapeSet_iff, levelVal_bridge, hk]
      fin_cases x <;> norm_num [φ]
    rw [heq, pmfSetProb_def, PMF.toOuterMeasure_apply_singleton]
    simp only [bridgeThreePMF, PMF.ofFintype_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact ENNReal.toReal_ofReal hq0
  · have heq : escapeSet φ k = ∅ := by
      ext x; rw [mem_escapeSet_iff, levelVal_bridge, hk]
      fin_cases x <;> norm_num [φ]
    rw [heq, pmfSetProb_def]; simp

private lemma hasUniformFloor_bridgeThreePMF {q : ℝ} (hq_lo : 1 / 8 ≤ q) (hq_hi : q ≤ 1 / 2) :
    HasUniformFloor (1 / 8 : ℝ) (bridgeThreePMF q (by linarith) hq_hi) := by
  refine hasUniformFloor_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
  fin_cases x
  · change 1 / 8 ≤ (ENNReal.ofReal (1 / 4)).toReal
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  · change 1 / 8 ≤ (ENNReal.ofReal (3 / 4 - q)).toReal
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  · change 1 / 8 ≤ (ENNReal.ofReal q).toReal
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith

/-- Counterexample showing that if a growing-history full-memory learner `F t h := Gfam (t + 1) h`
is plugged into `\label{def:full-qk}` ($\inf_{t \ge 0}$), then under all hypotheses of
`\label{thm:hierarchy}` (`HasFullUniformPositivity`, `HasWindowUniformPositivity`, and
`IsMonotoneLearner`) the leftmost inequality $\sum_k 1 / p_k^\infty \le \sum_k 1 / p_k^2$ can fail
strictly because the `t = 0` term pulls $q_k^\infty(F) \le q_k^1 < q_k^2$. -/
theorem exists_counterexample_literal_fullMemory_vs_windowHierarchy :
    let φ : Fin 3 → ℝ := ![0, 1, 2]
    let P₀ : Population (Fin 3) 1 := ⟨{1}, Finset.card_singleton 1⟩
    ∃ (Gfam : (m : ℕ) → (Fin m → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1)
      (F : (t : ℕ) → (Fin (t + 1) → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1),
      (∀ t h, F t h = Gfam (t + 1) h) ∧
      HasFullUniformPositivity (1 / 8 : ℝ) F ∧
      (∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm (1 / 8 : ℝ) (Gfam m)) ∧
      IsMonotoneLearner φ Gfam ∧
      (∑ k ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
          1 / windowBatchEscapeProb (by decide : 1 ≤ 2) φ 0 (Gfam 2) 1 k <
        ∑ k ∈ Finset.Ico (level φ 0 P₀) (targetLevel φ 0),
          1 / fullBatchEscapeProb φ 0 F 1 k) := by
  dsimp only
  let φ : Fin 3 → ℝ := ![0, 1, 2]
  let P₀ : Population (Fin 3) 1 := ⟨{1}, Finset.card_singleton 1⟩
  let p_lo := bridgeThreePMF (1 / 4) (by norm_num) (by norm_num)
  let p_hi := bridgeThreePMF (1 / 2) (by norm_num) (by norm_num)
  let Gfam : (m : ℕ) → (Fin m → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1 :=
    fun m _ ↦ if m ≤ 1 then bridgeConstKernel p_lo else bridgeConstKernel p_hi
  let F : (t : ℕ) → (Fin (t + 1) → Population (Fin 3) 1) → GenKernelSpace (Fin 3) 1 :=
    fun t h ↦ Gfam (t + 1) h
  have hposG : ∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm (1 / 8 : ℝ) (Gfam m) := by
    intro m hm
    rw [hasWindowUniformPositivity_iff hm]
    intro S
    dsimp [Gfam]
    split_ifs <;> rw [genKernelToPMF_bridgeConstKernel] <;>
      exact hasUniformFloor_bridgeThreePMF (by norm_num) (by norm_num)
  have hposF : HasFullUniformPositivity (1 / 8 : ℝ) F := by
    rw [hasFullUniformPositivity_iff]
    intro t h
    have hg := (hasWindowUniformPositivity_iff (Nat.succ_pos t)).mp
      (hposG (t + 1) (Nat.succ_pos t)) h
    simpa [F, lastPool_apply, Fin.last] using hg
  have hmono : IsMonotoneLearner φ Gfam := by
    rw [isMonotoneLearner_iff]
    intro m hm S k
    dsimp [Gfam]
    split_ifs with h1 h2
    · rw [genKernelToPMF_bridgeConstKernel, genKernelToPMF_bridgeConstKernel]
    · rw [genKernelToPMF_bridgeConstKernel, genKernelToPMF_bridgeConstKernel,
        pmfSetProb_bridgeThreePMF_escape, pmfSetProb_bridgeThreePMF_escape]
      split_ifs <;> norm_num
    · omega
    · rw [genKernelToPMF_bridgeConstKernel, genKernelToPMF_bridgeConstKernel]
  have htarget : (targetLevel φ 0).1 = 2 := by
    have hopt := (targetLevel_le_iff φ le_rfl (j := targetLevel φ 0)).mp le_rfl
    rw [optimalFitness_bridge, levelVal_bridge] at hopt
    have hge : 2 ≤ (targetLevel φ 0).1 := by
      by_contra hlt
      have hle1 : ((targetLevel φ 0).1 : ℝ) ≤ 1 := by
        exact_mod_cast (show (targetLevel φ 0).1 ≤ 1 by omega)
      linarith
    have hlt : (targetLevel φ 0).1 < 3 := (targetLevel φ 0).2.trans_eq numLevels_bridge
    omega
  have hlevP0 : (level φ 0 P₀).1 = 1 := by
    have hfit : eliteFitness φ P₀ = 1 := by
      rw [eliteFitness_def, Finset.sup'_singleton]; norm_num [φ]
    have hrk : (eliteRank φ P₀).1 = 1 := by
      have hv := levelVal_eliteRank φ P₀
      rw [hfit, levelVal_bridge] at hv; exact_mod_cast hv
    have hle : eliteRank φ P₀ ≤ targetLevel φ 0 := Fin.le_def.mpr (by rw [hrk, htarget]; omega)
    change (level φ 0 P₀).1 = 1
    rw [level_def, min_eq_right hle, hrk]
  let k₁ : Fin (numLevels φ) := ⟨1, by rw [numLevels_bridge]; decide⟩
  have hIco : Finset.Ico (level φ 0 P₀) (targetLevel φ 0) = {k₁} := by
    ext k; rw [Finset.mem_Ico, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, Fin.lt_def,
      hlevP0, htarget]
    dsimp [k₁]; omega
  have hq2 : windowSingleEscapeProb (by decide : 1 ≤ 2) φ 0 (Gfam 2) k₁ = 1 / 2 := by
    rw [windowSingleEscapeProb_def]
    have hset : {r : ℝ | ∃ S : Fin 2 → Population (Fin 3) 1,
        level φ 0 (lastPool (by decide : 1 ≤ 2) S) = k₁ ∧
          r = pmfSetProb (genKernelToPMF (Gfam 2 S) (lastPool (by decide : 1 ≤ 2) S))
            (escapeSet φ k₁)} = {1 / 2} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, -, rfl⟩
        dsimp [Gfam]
        rw [genKernelToPMF_bridgeConstKernel, pmfSetProb_bridgeThreePMF_escape]
        simp [k₁]
      · rintro rfl
        refine ⟨fun _ ↦ P₀, by simpa [lastPool_apply] using Fin.ext hlevP0, ?_⟩
        dsimp [Gfam]
        rw [genKernelToPMF_bridgeConstKernel, pmfSetProb_bridgeThreePMF_escape]
        simp [k₁]
    rw [hset, csInf_singleton]
  have hq1 : windowSingleEscapeProb le_rfl φ 0 (Gfam 1) k₁ = 1 / 4 := by
    rw [windowSingleEscapeProb_def]
    have hset : {r : ℝ | ∃ S : Fin 1 → Population (Fin 3) 1,
        level φ 0 (lastPool le_rfl S) = k₁ ∧
          r = pmfSetProb (genKernelToPMF (Gfam 1 S) (lastPool le_rfl S))
            (escapeSet φ k₁)} = {1 / 4} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, -, rfl⟩
        dsimp [Gfam]
        rw [genKernelToPMF_bridgeConstKernel, pmfSetProb_bridgeThreePMF_escape]
        simp [k₁]
      · rintro rfl
        refine ⟨fun _ ↦ P₀, by simpa [lastPool_apply] using Fin.ext hlevP0, ?_⟩
        dsimp [Gfam]
        rw [genKernelToPMF_bridgeConstKernel, pmfSetProb_bridgeThreePMF_escape]
        simp [k₁]
    rw [hset, csInf_singleton]
  have hqF : fullSingleEscapeProb φ 0 F k₁ ≤ 1 / 4 :=
    (fullSingleEscapeProb_le_windowSingleEscapeProb_one_of_zero_eq φ 0 Gfam F
      (fun _ ↦ rfl) k₁).trans_eq hq1
  have hqF_pos : 0 < fullSingleEscapeProb φ 0 F k₁ :=
    fullSingleEscapeProb_pos φ le_rfl F hposF (Fin.lt_def.mpr (by simp [k₁, htarget]))
      ⟨P₀, Fin.ext hlevP0⟩
  refine ⟨Gfam, F, fun _ _ ↦ rfl, hposF, hposG, hmono, ?_⟩
  rw [hIco, Finset.sum_singleton, Finset.sum_singleton,
    windowBatchEscapeProb_def, fullBatchEscapeProb_def, batchEscapeProb_one, batchEscapeProb_one,
    hq2]
  have h4 : (4 : ℝ) ≤ 1 / fullSingleEscapeProb φ 0 F k₁ := by
    rw [le_div_iff₀ hqF_pos]; linarith
  linarith

end CounterexampleLiteralFullMemory

section LimitDominantFullMemoryBridge

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

/-- Compatibility condition linking a full-memory kernel `F` to a finite-window family `Gfam`
(`IsFullWindowLimitDominant`): on every history whose current pool lies at level `k`, the
full-memory escape probability dominates the limiting finite-window escape probability
`limitSingleEscapeProb φ ε Gfam k`. -/
def IsFullWindowLimitDominant (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) : Prop :=
  ∀ (t : ℕ) (h : Fin (t + 1) → Population X N) (k : Fin (numLevels φ)),
    level φ ε (h (Fin.last t)) = k →
    limitSingleEscapeProb φ ε Gfam k ≤
      pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k)

lemma isFullWindowLimitDominant_def (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) :
    IsFullWindowLimitDominant φ ε Gfam F =
      ∀ (t : ℕ) (h : Fin (t + 1) → Population X N) (k : Fin (numLevels φ)),
        level φ ε (h (Fin.last t)) = k →
        limitSingleEscapeProb φ ε Gfam k ≤
          pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k) := (rfl)

theorem limitSingleEscapeProb_le_fullSingleEscapeProb {φ : X → ℝ} {ε : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N}
    (hdom : IsFullWindowLimitDominant φ ε Gfam F) {k : Fin (numLevels φ)}
    (hk : ∃ P : Population X N, level φ ε P = k) :
    limitSingleEscapeProb φ ε Gfam k ≤ fullSingleEscapeProb φ ε F k := by
  obtain ⟨P₀, hP₀⟩ := hk
  rw [fullSingleEscapeProb_def]
  refine le_csInf ⟨pmfSetProb (genKernelToPMF (F 0 (fun _ ↦ P₀)) P₀) (escapeSet φ k),
    0, fun _ ↦ P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨t, h, hh, rfl⟩
  exact hdom t h k hh

/-- Complete memory hierarchy connecting `FullMemory.full_htb` and
`fullBatchEscapeProb` to `limitBatchEscapeProb`, `windowBatchEscapeProb`, and
`uniformBaselineEscapeProb` when `F` is limit-dominant over `Gfam`. -/
theorem memory_hierarchy_fullMemory_bridge [DecidableEq X] {φ : X → ℝ} {ε α : ℝ} (hε : 0 ≤ ε)
    {M : ℕ} (hM : 1 ≤ M) (P₀ : Population X N)
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N}
    (sel : Population X N → (Fin M → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hposF : HasFullUniformPositivity α F)
    (hposG : ∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm α (Gfam m))
    (hmono : IsMonotoneLearner φ Gfam) (hdom : IsFullWindowLimitDominant φ ε Gfam F)
    {m : ℕ} (hm : 1 ≤ m) :
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    (∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(fullMemoryPathLaw (Measure.dirac P₀) F M sel) ≤
      ∑ k ∈ s, 1 / fullBatchEscapeProb φ ε F M k) ∧
    (∑ k ∈ s, 1 / fullBatchEscapeProb φ ε F M k ≤
      ∑ k ∈ s, 1 / limitBatchEscapeProb φ ε Gfam M k) ∧
    (∑ k ∈ s, 1 / limitBatchEscapeProb φ ε Gfam M k ≤
      ∑ k ∈ s, 1 / windowBatchEscapeProb (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) M k) ∧
    (∑ k ∈ s, 1 / windowBatchEscapeProb (Nat.le_succ_of_le hm) φ ε (Gfam (m + 1)) M k ≤
      ∑ k ∈ s, 1 / windowBatchEscapeProb hm φ ε (Gfam m) M k) ∧
    (∑ k ∈ s, 1 / windowBatchEscapeProb hm φ ε (Gfam m) M k ≤
      ∑ k ∈ s, 1 / windowBatchEscapeProb le_rfl φ ε (Gfam 1) M k) ∧
    (∑ k ∈ s, 1 / windowBatchEscapeProb le_rfl φ ε (Gfam 1) M k ≤
      ∑ k ∈ s, 1 / batchEscapeProb (uniformBaselineEscapeProb α φ k) M) := by
  have hhtb := full_htb φ hε hM P₀ F sel hsel hposF
  have hwh := memory_hierarchy_layeredBound hε hM P₀ hposG hmono hm
  refine ⟨hhtb, ?_, hwh.1, hwh.2.1, hwh.2.2.1, ?_⟩
  · refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
    have hinh := exists_population_at_level_of_le φ ε hk.1 hk.2.le
    have hlim_pos : 0 < limitSingleEscapeProb φ ε Gfam k :=
      (windowSingleEscapeProb_pos le_rfl φ hε (Gfam 1) (hposG 1 le_rfl) hk.2 hinh).trans_le
        (windowSingleEscapeProb_le_limitSingleEscapeProb φ ε Gfam le_rfl k)
    have hp_pos := batchEscapeProb_pos hlim_pos (limitSingleEscapeProb_le_one φ ε Gfam k) hM
    rw [limitBatchEscapeProb_def, fullBatchEscapeProb_def]
    exact one_div_le_one_div_of_le hp_pos
      (batchEscapeProb_mono (limitSingleEscapeProb_le_fullSingleEscapeProb hdom hinh)
        (fullSingleEscapeProb_le_one φ ε F k) M)
  · simpa only [uniformBaselineEscapeProb_apply] using hwh.2.2.2

end LimitDominantFullMemoryBridge

section TailGrowingWindowFullMemory

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

private lemma windowSingleEscapeProb_le_of_le {φ : X → ℝ} {ε : ℝ}
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    (hmono : IsMonotoneLearner φ Gfam) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (k : Fin (numLevels φ)) (h : Fin n → Population X N)
    (hh : level φ ε (lastPool (hm.trans hmn) h) = k) :
    windowSingleEscapeProb hm φ ε (Gfam m) k ≤
      pmfSetProb (genKernelToPMF (Gfam n h) (lastPool (hm.trans hmn) h)) (escapeSet φ k) := by
  induction hmn with
  | refl => exact windowSingleEscapeProb_le_pmfSetProb hm φ ε (Gfam m) k hh
  | @step d hd ih =>
    have hh' : level φ ε (lastPool (hm.trans hd) (dropOldest h)) = k := by
      rwa [lastPool_dropOldest (hm.trans hd) h]
    exact (ih (dropOldest h) hh').trans (isMonotoneLearner_iff.mp hmono d (hm.trans hd) h k)

/-- Tail-restricted full-memory escape probability
$q_k^{\ge m_0}(F) = \inf_{t \ge m_0 - 1} \inf_{\ell(h_t) = k} F(h)(A_k^+ \mid h_t)$,
excluding startup prefixes shorter than $m_0$. -/
noncomputable def tailFullSingleEscapeProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (m₀ : ℕ) (k : Fin (numLevels φ)) : ℝ :=
  sInf {r : ℝ | ∃ (t : ℕ), m₀ - 1 ≤ t ∧ ∃ (h : Fin (t + 1) → Population X N),
    level φ ε (h (Fin.last t)) = k ∧
    r = pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k)}

/-- Tail-restricted batch full-memory escape probability $1 - (1 - q_k^{\ge m_0})^M$. -/
noncomputable def tailFullBatchEscapeProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M m₀ : ℕ)
    (k : Fin (numLevels φ)) : ℝ :=
  batchEscapeProb (tailFullSingleEscapeProb φ ε F m₀ k) M

/-- Asymptotic full-memory escape probability
$\sup_{m_0 \ge 1} q_k^{\ge m_0}(F) = \liminf_{t \to \infty}$. -/
noncomputable def asympFullSingleEscapeProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) : ℝ :=
  ⨆ m₀ : {d : ℕ // 1 ≤ d}, tailFullSingleEscapeProb φ ε F m₀.1 k

/-- Asymptotic batch full-memory escape probability $1 - (1 - q_k^{\mathrm{liminf}})^M$. -/
noncomputable def asympFullBatchEscapeProb (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N) (M : ℕ)
    (k : Fin (numLevels φ)) : ℝ :=
  batchEscapeProb (asympFullSingleEscapeProb φ ε F k) M

lemma tailFullSingleEscapeProb_le_one (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (m₀ : ℕ) (k : Fin (numLevels φ)) : tailFullSingleEscapeProb φ ε F m₀ k ≤ 1 := by
  by_cases hne : ∃ P : Population X N, level φ ε P = k
  · obtain ⟨P, hP⟩ := hne
    have hmem : pmfSetProb (genKernelToPMF (F (m₀ - 1) (fun _ ↦ P)) P) (escapeSet φ k) ∈
        {r : ℝ | ∃ t, m₀ - 1 ≤ t ∧ ∃ h : Fin (t + 1) → Population X N,
          level φ ε (h (Fin.last t)) = k ∧
          r = pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k)} :=
      ⟨m₀ - 1, le_rfl, fun _ ↦ P, hP, rfl⟩
    refine (csInf_le ⟨0, ?_⟩ hmem).trans (pmfSetProb_le_one _ _)
    rintro _ ⟨_, _, _, _, rfl⟩; exact pmfSetProb_nonneg _ _
  · have hEmpty : {r : ℝ | ∃ t, m₀ - 1 ≤ t ∧ ∃ h : Fin (t + 1) → Population X N,
        level φ ε (h (Fin.last t)) = k ∧
        r = pmfSetProb (genKernelToPMF (F t h) (h (Fin.last t))) (escapeSet φ k)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun t _ h hh _ ↦ hne ⟨h (Fin.last t), hh⟩
    rw [tailFullSingleEscapeProb, hEmpty, Real.sInf_empty]; norm_num

lemma asympFullSingleEscapeProb_le_one (φ : X → ℝ) (ε : ℝ)
    (F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N)
    (k : Fin (numLevels φ)) : asympFullSingleEscapeProb φ ε F k ≤ 1 := by
  have hne : Nonempty {d : ℕ // 1 ≤ d} := ⟨⟨1, le_rfl⟩⟩
  exact ciSup_le fun d ↦ tailFullSingleEscapeProb_le_one φ ε F d.1 k

/-- For the growing-history full-memory kernel `F t h = Gfam (t + 1) h`, monotone learning
(`IsMonotoneLearner`) directly implies $q_k^m \le q_k^{\ge m}(F) \le q_k^{\mathrm{liminf}}(F)$
and the asymptotic memory hierarchy $\sum_k 1 / p_k^{\mathrm{liminf}} \le \sum_k 1 / p_k^{\ge m}
\le \sum_k 1 / p_k^m \le \dots \le \sum_k 1 / p_k^0$ for every $m \ge 1$. -/
theorem tailFull_hierarchy_of_growingWindow {φ : X → ℝ} {ε α : ℝ} (hε : 0 ≤ ε) {M : ℕ}
    (hM : 1 ≤ M) (P₀ : Population X N)
    {Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N}
    {F : (t : ℕ) → (Fin (t + 1) → Population X N) → GenKernelSpace X N}
    (hgrow : ∀ (t : ℕ) (h : Fin (t + 1) → Population X N), F t h = Gfam (t + 1) h)
    (hposG : ∀ (m : ℕ) (hm : 1 ≤ m), HasWindowUniformPositivity hm α (Gfam m))
    (hmono : IsMonotoneLearner φ Gfam) {m : ℕ} (hm : 1 ≤ m) :
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    (∀ k ∈ s, windowSingleEscapeProb hm φ ε (Gfam m) k ≤ tailFullSingleEscapeProb φ ε F m k ∧
      tailFullSingleEscapeProb φ ε F m k ≤ asympFullSingleEscapeProb φ ε F k) ∧
    (∑ k ∈ s, 1 / asympFullBatchEscapeProb φ ε F M k ≤
      ∑ k ∈ s, 1 / tailFullBatchEscapeProb φ ε F M m k) ∧
    (∑ k ∈ s, 1 / tailFullBatchEscapeProb φ ε F M m k ≤
      ∑ k ∈ s, 1 / windowBatchEscapeProb hm φ ε (Gfam m) M k) ∧
    (∑ k ∈ s, 1 / windowBatchEscapeProb hm φ ε (Gfam m) M k ≤
      ∑ k ∈ s, 1 / batchEscapeProb (uniformBaselineEscapeProb α φ k) M) := by
  have hsingle : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      windowSingleEscapeProb hm φ ε (Gfam m) k ≤ tailFullSingleEscapeProb φ ε F m k ∧
        tailFullSingleEscapeProb φ ε F m k ≤ asympFullSingleEscapeProb φ ε F k := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    obtain ⟨P, hP⟩ := exists_population_at_level_of_le φ ε hk.1 hk.2.le
    have htail_le : windowSingleEscapeProb hm φ ε (Gfam m) k ≤
        tailFullSingleEscapeProb φ ε F m k := by
      rw [tailFullSingleEscapeProb]
      refine le_csInf ⟨pmfSetProb (genKernelToPMF (F (m - 1) (fun _ ↦ P)) P) (escapeSet φ k),
        m - 1, le_rfl, fun _ ↦ P, hP, rfl⟩ ?_
      rintro _ ⟨t, htm, h, hh, rfl⟩
      have hmn : m ≤ t + 1 := by omega
      have hlast_eq : lastPool (hm.trans hmn) h = h (Fin.last t) := by
        rw [lastPool_apply]; rfl
      have hh' : level φ ε (lastPool (hm.trans hmn) h) = k := by rwa [hlast_eq]
      have hle := windowSingleEscapeProb_le_of_le hmono hm hmn k h hh'
      rw [hlast_eq] at hle
      rw [hgrow t h]
      exact hle
    have hbdd : BddAbove (Set.range fun m₀ : {d : ℕ // 1 ≤ d} ↦
        tailFullSingleEscapeProb φ ε F m₀.1 k) :=
      ⟨1, by rintro _ ⟨m₀, rfl⟩; exact tailFullSingleEscapeProb_le_one φ ε F m₀.1 k⟩
    exact ⟨htail_le, le_ciSup hbdd ⟨m, hm⟩⟩
  have hwh := memory_hierarchy_layeredBound hε hM P₀ hposG hmono hm
  refine ⟨hsingle, ?_, ?_, ?_⟩
  · refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
    have hinh := exists_population_at_level_of_le φ ε hk.1 hk.2.le
    have hpos_m := windowSingleEscapeProb_pos hm φ hε (Gfam m) (hposG m hm) hk.2 hinh
    have hle := hsingle k (Finset.mem_Ico.mpr hk)
    rw [tailFullBatchEscapeProb, asympFullBatchEscapeProb]
    exact one_div_le_one_div_of_le
      (batchEscapeProb_pos (hpos_m.trans_le hle.1) (tailFullSingleEscapeProb_le_one φ ε F m k) hM)
      (batchEscapeProb_mono hle.2 (asympFullSingleEscapeProb_le_one φ ε F k) M)
  · refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
    have hinh := exists_population_at_level_of_le φ ε hk.1 hk.2.le
    have hpos_m := windowSingleEscapeProb_pos hm φ hε (Gfam m) (hposG m hm) hk.2 hinh
    have hle := (hsingle k (Finset.mem_Ico.mpr hk)).1
    rw [windowBatchEscapeProb_def, tailFullBatchEscapeProb]
    exact one_div_le_one_div_of_le
      (batchEscapeProb_pos hpos_m (windowSingleEscapeProb_le_one hm φ ε (Gfam m) k) hM)
      (batchEscapeProb_mono hle (tailFullSingleEscapeProb_le_one φ ε F m k) M)
  · simpa only [uniformBaselineEscapeProb_apply] using hwh.2.2.1.trans hwh.2.2.2

end TailGrowingWindowFullMemory

end Papers.arxiv_2607_22211

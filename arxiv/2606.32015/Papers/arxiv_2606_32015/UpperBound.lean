module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Dylan King, Clayton Mizgerd,
   "The online monotone array completion problem", arXiv:2606.32015 (v1),
   https://arxiv.org/abs/2606.32015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_32015.BlockStrategy
public import Papers.arxiv_2606_32015.CouponCollector

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Basic

/-!
# Online Monotone Array Completion: Upper-Bound MGF and Asymptotics

Moment-generating function analysis, tail bounds, fixed-block-size asymptotics, and the explicit
deterministic $(1 / 2 + o(1)) n \log n$ upper-bound strategy for the without-replacement online
monotone array completion game under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_32015.unif01_real_accept_ge_blockSize`,
  `Papers.arxiv_2606_32015.blockAcceptRate`
- `Papers.arxiv_2606_32015.blockCompletionTime`, `Papers.arxiv_2606_32015.blockAcceptTime`,
  `Papers.arxiv_2606_32015.blockInterWait`,
  `Papers.arxiv_2606_32015.completionTime_blockStrategy_eq_iSup`,
  `Papers.arxiv_2606_32015.toNat_blockCompletionTime_eq_sum_blockInterWait`
- `Papers.arxiv_2606_32015.mgf_blockCompletionTime_le`,
  `Papers.arxiv_2606_32015.blockSpecTheta`,
  `Papers.arxiv_2606_32015.mgf_blockCompletionTime_spec_le`,
  `Papers.arxiv_2606_32015.expectedTime_blockStrategy_le`,
  `Papers.arxiv_2606_32015.tail_completionTime_blockStrategy_le`
- `Papers.arxiv_2606_32015.expectedTime_blockStrategy_fixed_b`
- `Papers.arxiv_2606_32015.upperParam`, `Papers.arxiv_2606_32015.upperStrategy`,
  `Papers.arxiv_2606_32015.upperStrategy_isLegalMove`,
  `Papers.arxiv_2606_32015.upper_bound_asymptotic`,
  `Papers.arxiv_2606_32015.hp_upper_bound`, `Papers.arxiv_2606_32015.hp_upper_bound_prod`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.32015v1`, Section 3,
lines 1108–1351): , ,
`\eqref{eq:block-mgf-discrete}`, `\eqref{eq:block-mgf-specialized}`,
`\eqref{eq:block-tail-specialized}`, and .

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2606_32015

/-! ### Acceptance Rate and Block-Size Acceptance Bound -/

/-- Block-size-dependent lower bound on the per-step acceptance probability in block $B_j$. -/
theorem unif01_real_accept_ge_blockSize {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a)
    {j : Fin (upperBlockCount n b)} (hk : 1 ≤ blockRemCap n b j a) :
    2 * (upperBlockSize n b j : ℝ) / (((upperBlockSize n b j : ℝ) + 1) * n) ≤
      unif01.real (upperBlockInterval n b j ∩ blockAcceptSet n b j a) := by
  rw [unif01_real_accept_eq hb hbn ha hk]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (one_le_pow₀ hb) hbn)
  have hk_pos : (0 : ℝ) < (blockRemCap n b j a : ℝ) + 1 := by positivity
  calc 2 * (upperBlockSize n b j : ℝ) / (((upperBlockSize n b j : ℝ) + 1) * n)
      = 2 * (((blockRemCap n b j a : ℝ) + 1) / ((upperBlockSize n b j : ℝ) + 1) *
          ((upperBlockSize n b j : ℝ) / n)) / ((blockRemCap n b j a : ℝ) + 1) := by field_simp
    _ ≤ 2 * (blockFeasRight n b j a - blockFeasLeft n b j a) / ((blockRemCap n b j a : ℝ) + 1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (feasible_length_ge ha hk) (by positivity)) hk_pos.le

/-- Uniform per-step acceptance rate lower bound $\lambda = \frac{2 b}{(b + 1) n}$ for $S_b$. -/
noncomputable def blockAcceptRate (n b : ℕ) : ℝ := 2 * (b : ℝ) / (((b : ℝ) + 1) * (n : ℝ))

lemma blockAcceptRate_def (n b : ℕ) :
    blockAcceptRate n b = 2 * (b : ℝ) / (((b : ℝ) + 1) * (n : ℝ)) := by rfl

lemma blockAcceptRate_pos {n b : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) : 0 < blockAcceptRate n b := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [blockAcceptRate_def]; positivity

lemma blockAcceptRate_le_one {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) :
    blockAcceptRate n b ≤ 1 := by
  have hn1 : 1 ≤ n := le_trans (one_le_pow₀ hb) hbn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [blockAcceptRate_def, div_le_one (by positivity)]
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have hb1 : b = 1 := by nlinarith
    subst hb1; norm_num
  · have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [Nat.cast_nonneg (α := ℝ) b]

lemma blockAcceptRate_lt_one {n b : ℕ} (hb : 1 ≤ b) (hn : 2 ≤ n) : blockAcceptRate n b < 1 := by
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [blockAcceptRate_def, div_lt_one (by positivity)]; nlinarith

/-! ### Per-Block Completion Time and Waiting-Time Decomposition -/

private lemma blockRemCap_stateSeq_anti (n b : ℕ) (j : Fin (upperBlockCount n b)) (seq : ℕ → ℝ)
    {s t : ℕ} (hst : s ≤ t) :
    blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy t () seq) ≤
      blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy s () seq) := by
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [stateSeq_succ (blockStrategy n b).toStrategy m () seq]
    exact (blockRemCap_applyMove_le n b j _ _ _).trans ih

private lemma measurable_blockRemCap_comp {α : Type*} [MeasurableSpace α] {n b : ℕ}
    (j : Fin (upperBlockCount n b)) {a : α → PartialArray n} (ha : Measurable a) :
    Measurable (fun z ↦ blockRemCap n b j (a z)) := by
  have ha' := PartialArray.measurable_iff_toBoolReal.mp ha
  rw [show (fun z ↦ blockRemCap n b j (a z)) = fun z ↦ ∑ i : Fin n,
      if upperBlockOffset n b j ≤ i.val ∧ i.val < upperBlockOffset n b j + upperBlockSize n b j ∧
        ((a z).entries i).isSome = false then 1 else 0 by
    funext z; rw [blockRemCap_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Option.isNone_iff_eq_none]]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ measurable_const
    measurable_const
  rw [show {z | upperBlockOffset n b j ≤ i.val ∧
      i.val < upperBlockOffset n b j + upperBlockSize n b j ∧ ((a z).entries i).isSome = false} =
      {z | upperBlockOffset n b j ≤ i.val ∧
        i.val < upperBlockOffset n b j + upperBlockSize n b j} ∩
        ((fun z ↦ ((a z).entries i).isSome) ⁻¹' {false}) by ext z; simp [and_assoc]]
  exact (MeasurableSet.const _).inter ((ha' i).1 (measurableSet_singleton false))

/-- Completion time $\tau_j \in \mathbb{N}^\infty$ of block $B_j$ under strategy $S_b$. -/
noncomputable def blockCompletionTime (n b : ℕ) (j : Fin (upperBlockCount n b))
    (seq : ℕ → ℝ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy t () seq) = 0),
    (t : ℕ∞)

lemma blockCompletionTime_def (n b : ℕ) (j : Fin (upperBlockCount n b)) (seq : ℕ → ℝ) :
    blockCompletionTime n b j seq =
      ⨅ (t : ℕ) (_ : blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy t () seq) = 0),
        (t : ℕ∞) := by rfl

lemma blockCompletionTime_le_iff (n b : ℕ) (j : Fin (upperBlockCount n b)) (seq : ℕ → ℝ) (t : ℕ) :
    blockCompletionTime n b j seq ≤ (t : ℕ∞) ↔
      blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy t () seq) = 0 := by
  rw [blockCompletionTime_def]
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun ht ↦ iInf₂_le t ht⟩
  have hge : ((t + 1 : ℕ) : ℕ∞) ≤ blockCompletionTime n b j seq := by
    rw [blockCompletionTime_def]; refine le_iInf fun s ↦ le_iInf fun hs ↦ Nat.cast_le.mpr <| by
      by_contra hlt
      exact hne (Nat.eq_zero_of_le_zero
        ((blockRemCap_stateSeq_anti n b j seq (by omega)).trans_eq hs))
  exact absurd (ENat.natCast_le_natCast.mp (hge.trans h)) (by omega)

/-- Truncated per-block completion time $\min(\tau_j, T)$ counting active steps before $T$. -/
noncomputable def truncBlockTime (n b : ℕ) (j : Fin (upperBlockCount n b)) (T : ℕ)
    (seq : ℕ → ℝ) : ℕ :=
  ∑ u ∈ Finset.range T,
    if 1 ≤ blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy u () seq) then 1 else 0

lemma truncBlockTime_def (n b : ℕ) (j : Fin (upperBlockCount n b)) (T : ℕ) (seq : ℕ → ℝ) :
    truncBlockTime n b j T seq = ∑ u ∈ Finset.range T,
      if 1 ≤ blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy u () seq) then 1
      else 0 := by rfl

lemma natCast_truncBlockTime_eq_min (n b : ℕ) (j : Fin (upperBlockCount n b)) (T : ℕ)
    (seq : ℕ → ℝ) :
    ((truncBlockTime n b j T seq : ℕ) : ℕ∞) = min (blockCompletionTime n b j seq) (T : ℕ∞) := by
  induction T with
  | zero => simp [truncBlockTime_def]
  | succ T ih =>
    rw [truncBlockTime_def, Finset.sum_range_succ, ← truncBlockTime_def]
    by_cases hk : 1 ≤ blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy T () seq)
    · rw [ite_eq_left hk]
      have hnot : ¬ blockCompletionTime n b j seq ≤ (T : ℕ∞) := by
        rw [blockCompletionTime_le_iff]; omega
      have hge : ((T + 1 : ℕ) : ℕ∞) ≤ blockCompletionTime n b j seq := by
        cases hτ : blockCompletionTime n b j seq with
        | top => exact le_top
        | coe m => rw [hτ] at hnot; rw [ENat.natCast_le_natCast] at hnot ⊢; omega
      have hT_eq : min (blockCompletionTime n b j seq) (T : ℕ∞) = (T : ℕ∞) :=
        min_eq_right ((Nat.cast_le.mpr (Nat.le_succ T)).trans hge)
      rw [ENat.natCast_inj.mp (ih.trans hT_eq), min_eq_right hge]
    · rw [ite_eq_right hk, add_zero, ih]
      have hle : blockCompletionTime n b j seq ≤ (T : ℕ∞) := by
        rw [blockCompletionTime_le_iff]; omega
      rw [min_eq_left hle, min_eq_left (hle.trans (Nat.cast_le.mpr (Nat.le_succ T)))]

private noncomputable def truncHistTime (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    ∀ T : ℕ, (Fin T → ℝ) → ℕ
  | 0, _ => 0
  | T + 1, hist => truncHistTime n b j T (Fin.init hist) +
      if 1 ≤ blockRemCap n b j (blockStateOfHist n b T (Fin.init hist)) then 1 else 0

private lemma truncHistTime_prefixHist (n b : ℕ) (j : Fin (upperBlockCount n b)) (T : ℕ)
    (seq : ℕ → ℝ) : truncHistTime n b j T (prefixHist T seq) = truncBlockTime n b j T seq := by
  induction T with
  | zero => simp [truncHistTime, truncBlockTime_def]
  | succ T ih =>
    have hinit : Fin.init (prefixHist (T + 1) seq) = prefixHist T seq := rfl
    rw [truncHistTime, hinit, ih, ← blockStrategy_stateSeq, truncBlockTime_def n b j (T + 1) seq,
      Finset.sum_range_succ, ← truncBlockTime_def]

private lemma measurable_truncHistTime (n b : ℕ) (j : Fin (upperBlockCount n b)) (T : ℕ) :
    Measurable (truncHistTime n b j T) := by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    have hinit : Measurable (Fin.init : (Fin (T + 1) → ℝ) → (Fin T → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hcap := measurable_blockRemCap_comp j ((measurable_blockStateOfHist n b T).comp hinit)
    exact (ih.comp hinit).add
      (Measurable.ite (measurableSet_le measurable_const hcap) measurable_const measurable_const)

lemma measurable_blockCompletionTime (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    Measurable (fun seq : ℕ → ℝ ↦ (blockCompletionTime n b j seq : ℝ≥0∞)) := by
  have heq : (fun seq : ℕ → ℝ ↦ (blockCompletionTime n b j seq : ℝ≥0∞)) =
      fun seq ↦ ⨆ T : ℕ, (truncHistTime n b j T (prefixHist T seq) : ℝ≥0∞) := by
    funext seq; simp_rw [truncHistTime_prefixHist]
    cases hτ : blockCompletionTime n b j seq with
    | top =>
      have hT : ∀ T : ℕ, truncBlockTime n b j T seq = T := fun T ↦
        ENat.natCast_inj.mp ((natCast_truncBlockTime_eq_min n b j T seq).trans (by simp [hτ]))
      simp_rw [hT]; exact ENNReal.iSup_natCast.symm
    | coe k =>
      rw [ENat.toENNReal_coe]; refine le_antisymm ?_ (iSup_le fun T ↦ Nat.cast_le.mpr ?_)
      · have hk : truncBlockTime n b j k seq = k :=
          ENat.natCast_inj.mp ((natCast_truncBlockTime_eq_min n b j k seq).trans (by simp [hτ]))
        exact hk ▸ le_iSup (fun T : ℕ ↦ (truncBlockTime n b j T seq : ℝ≥0∞)) k
      · have hm := natCast_truncBlockTime_eq_min n b j T seq
        rw [hτ] at hm; exact ENat.natCast_le_natCast.mp (hm.trans_le (min_le_left _ _))
  rw [heq]
  exact Measurable.iSup fun T ↦ measurable_from_top.comp
    ((measurable_truncHistTime n b j T).comp (measurable_prefixHist T))

/-- The overall completion time $\tau_b$ of $S_b$ is $\sup_j \tau_j$. -/
theorem completionTime_blockStrategy_eq_iSup {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (seq : ℕ → ℝ) :
    completionTime (blockStrategy n b).toStrategy ((), seq) =
      ⨆ j : Fin (upperBlockCount n b), blockCompletionTime n b j seq := by
  have hiff : ∀ t : ℕ, completionTime (blockStrategy n b).toStrategy ((), seq) ≤ (t : ℕ∞) ↔
      (⨆ j : Fin (upperBlockCount n b), blockCompletionTime n b j seq) ≤ (t : ℕ∞) := fun t ↦ by
    rw [completionTime_le_iff, isComplete_iff_forall_blockRemCap_eq_zero hb hbn, iSup_le_iff]
    exact forall_congr' fun j ↦ (blockCompletionTime_le_iff n b j seq t).symm
  refine le_antisymm ?_ ?_
  · cases h : ⨆ j : Fin (upperBlockCount n b), blockCompletionTime n b j seq with
    | top => exact le_top
    | coe t => exact (hiff t).mpr (by simp [h])
  · cases h : completionTime (blockStrategy n b).toStrategy ((), seq) with
    | top => exact le_top
    | coe t => exact (hiff t).mp (by simp [h])

/-- Hitting time $\tau_{j, r} \in \mathbb{N}^\infty$ of the $r$-th acceptance in block $B_j$. -/
noncomputable def blockAcceptTime (n b : ℕ) (j : Fin (upperBlockCount n b)) (r : ℕ)
    (seq : ℕ → ℝ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy t () seq) ≤
    upperBlockSize n b j - r), (t : ℕ∞)

lemma blockAcceptTime_def (n b : ℕ) (j : Fin (upperBlockCount n b)) (r : ℕ) (seq : ℕ → ℝ) :
    blockAcceptTime n b j r seq =
      ⨅ (t : ℕ) (_ : blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy t () seq) ≤
        upperBlockSize n b j - r), (t : ℕ∞) := by rfl

lemma blockAcceptTime_le_iff (n b : ℕ) (j : Fin (upperBlockCount n b)) (r : ℕ) (seq : ℕ → ℝ)
    (t : ℕ) :
    blockAcceptTime n b j r seq ≤ (t : ℕ∞) ↔
      blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy t () seq) ≤
        upperBlockSize n b j - r := by
  rw [blockAcceptTime_def]
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun ht ↦ iInf₂_le t ht⟩
  have hge : ((t + 1 : ℕ) : ℕ∞) ≤ blockAcceptTime n b j r seq := by
    rw [blockAcceptTime_def]; refine le_iInf fun s ↦ le_iInf fun hs ↦ Nat.cast_le.mpr <| by
      by_contra hlt; exact hnot ((blockRemCap_stateSeq_anti n b j seq (by omega)).trans hs)
  exact absurd (ENat.natCast_le_natCast.mp (hge.trans h)) (by omega)

/-- Inter-acceptance waiting time $W_r^{(j)}$ in block $B_j$. -/
noncomputable def blockInterWait (n b : ℕ) (j : Fin (upperBlockCount n b)) (r : ℕ)
    (seq : ℕ → ℝ) : ℕ :=
  (blockAcceptTime n b j r seq).toNat - (blockAcceptTime n b j (r - 1) seq).toNat

lemma blockInterWait_def (n b : ℕ) (j : Fin (upperBlockCount n b)) (r : ℕ) (seq : ℕ → ℝ) :
    blockInterWait n b j r seq =
      (blockAcceptTime n b j r seq).toNat - (blockAcceptTime n b j (r - 1) seq).toNat := by rfl

@[simp]
lemma blockAcceptTime_zero (n b : ℕ) (j : Fin (upperBlockCount n b)) (seq : ℕ → ℝ) :
    blockAcceptTime n b j 0 seq = 0 := by
  refine le_antisymm ?_ bot_le; change blockAcceptTime n b j 0 seq ≤ ((0 : ℕ) : ℕ∞)
  rw [blockAcceptTime_le_iff, stateSeq_zero (blockStrategy n b).toStrategy () seq,
    blockRemCap_empty, Nat.sub_zero]

@[simp]
lemma blockAcceptTime_upperBlockSize (n b : ℕ) (j : Fin (upperBlockCount n b)) (seq : ℕ → ℝ) :
    blockAcceptTime n b j (upperBlockSize n b j) seq = blockCompletionTime n b j seq := by
  simp only [blockAcceptTime_def, blockCompletionTime_def, Nat.sub_self, Nat.le_zero]

private lemma blockAcceptTime_mono (n b : ℕ) (j : Fin (upperBlockCount n b)) (seq : ℕ → ℝ)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : blockAcceptTime n b j r₁ seq ≤ blockAcceptTime n b j r₂ seq :=
  le_iInf fun t ↦ le_iInf fun ht ↦ (blockAcceptTime_le_iff n b j r₁ seq t).mpr
    (ht.trans (Nat.sub_le_sub_left hr _))

/-- Waiting-time decomposition $\tau_j = \sum_{r = 1}^{s_j} W_r^{(j)}$ when $\tau_j < \infty$. -/
theorem toNat_blockCompletionTime_eq_sum_blockInterWait {n b : ℕ}
    (j : Fin (upperBlockCount n b)) {seq : ℕ → ℝ} (hfin : blockCompletionTime n b j seq < ⊤) :
    (blockCompletionTime n b j seq).toNat =
      ∑ r ∈ Finset.Icc 1 (upperBlockSize n b j), blockInterWait n b j r seq := by
  have htel : ∀ k ≤ upperBlockSize n b j, ∑ r ∈ Finset.Icc 1 k, blockInterWait n b j r seq =
      (blockAcceptTime n b j k seq).toNat := fun k hk ↦ by
    induction k with
    | zero => simp [blockAcceptTime_zero]
    | succ k ih =>
      have hlt_top : blockAcceptTime n b j (k + 1) seq < ⊤ := (blockAcceptTime_mono n b j seq hk
        ).trans_lt ((blockAcceptTime_upperBlockSize n b j seq).trans_lt hfin)
      have hle_toNat := ENat.toNat_le_toNat
        (blockAcceptTime_mono n b j seq (show k ≤ k + 1 by omega)) hlt_top.ne
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), blockInterWait_def, Nat.add_sub_cancel,
        Nat.add_sub_of_le hle_toNat]
  rw [htel (upperBlockSize n b j) le_rfl, blockAcceptTime_upperBlockSize]

/-! ### Supermartingale Potential and Discrete MGF Bound -/

lemma lt_neg_log_one_sub_blockAcceptRate_iff {n b : ℕ} (hb : 1 ≤ b) (hn : 2 ≤ n) {θ : ℝ} :
    θ < -Real.log (1 - blockAcceptRate n b) ↔ (1 - blockAcceptRate n b) * Real.exp θ < 1 := by
  have h1 : 0 < 1 - blockAcceptRate n b := sub_pos.mpr (blockAcceptRate_lt_one hb hn)
  rw [← Real.exp_lt_exp, Real.exp_neg, Real.exp_log h1, inv_eq_one_div, lt_div_iff₀ h1, mul_comm]

private lemma isBlockState_blockStateOfHist {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) (T : ℕ)
    (hist : Fin T → ℝ) : IsBlockState n b (blockStateOfHist n b T hist) := by
  let seq₀ : ℕ → ℝ := fun u ↦ if hu : u < T then hist ⟨u, hu⟩ else 0
  have hpref : prefixHist T seq₀ = hist := by ext i; simp [seq₀, i.isLt]
  rw [← hpref, ← blockStrategy_stateSeq]; exact isBlockState_stateSeq hb hbn seq₀ T

private noncomputable def mgfBase (n b : ℕ) (θ : ℝ) : ℝ :=
  blockAcceptRate n b * Real.exp θ / (1 - (1 - blockAcceptRate n b) * Real.exp θ)

private lemma one_lt_mgfBase {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (hdom : (1 - blockAcceptRate n b) * Real.exp θ < 1) :
    1 < mgfBase n b θ ∧
      Real.exp θ * (blockAcceptRate n b * (mgfBase n b θ)⁻¹ + (1 - blockAcceptRate n b)) = 1 := by
  have hlam : 0 < blockAcceptRate n b := blockAcceptRate_pos hb (le_trans (one_le_pow₀ hb) hbn)
  have hden : 0 < 1 - (1 - blockAcceptRate n b) * Real.exp θ := sub_pos.mpr hdom
  have hexp : 1 < Real.exp θ := Real.one_lt_exp_iff.mpr hθ
  refine ⟨by rw [mgfBase, one_lt_div hden]; linarith, ?_⟩
  rw [mgfBase, inv_div]; field_simp [hlam.ne', (Real.exp_pos θ).ne', hden.ne']; ring

private noncomputable def mgfPot (n b : ℕ) (j : Fin (upperBlockCount n b)) (θ : ℝ) (T : ℕ)
    (seq : ℕ → ℝ) : ℝ :=
  Real.exp (θ * (truncBlockTime n b j T seq : ℝ)) *
    (mgfBase n b θ) ^ (blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy T () seq))

private lemma lintegral_mgfPot_succ_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) {θ : ℝ} (hθ : 0 < θ)
    (hdom : (1 - blockAcceptRate n b) * Real.exp θ < 1) (T : ℕ) :
    ∫⁻ seq, ENNReal.ofReal (mgfPot n b j θ (T + 1) seq) ∂sampleLaw ≤
      ∫⁻ seq, ENNReal.ofReal (mgfPot n b j θ T seq) ∂sampleLaw := by
  obtain ⟨hq1, hq_id⟩ := one_lt_mgfBase hb hbn hθ hdom
  have hq0 : 0 < mgfBase n b θ := zero_lt_one.trans hq1
  let q := mgfBase n b θ; let aFn := blockStateOfHist n b T
  let A : (Fin T → ℝ) → ℝ≥0∞ := fun hist ↦
    ENNReal.ofReal (Real.exp (θ * (truncHistTime n b j T hist : ℝ)))
  let B : (Fin T → ℝ) × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((if 1 ≤ blockRemCap n b j (aFn p.1) then Real.exp θ else 1) *
      q ^ (blockRemCap n b j ((aFn p.1).applyMove p.2 (blockStep n b (aFn p.1) p.2))))
  have hA_meas : Measurable A := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_from_top.comp (measurable_truncHistTime n b j T))))
  let snocPair : (Fin T → ℝ) × ℝ → (Fin (T + 1) → ℝ) :=
    fun p i ↦ if hi : i.val < T then p.1 ⟨i.val, hi⟩ else p.2
  have hsnoc_meas : Measurable snocPair := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i.val < T <;> simp only [snocPair, hi, ↓reduceDIte]
    · exact (measurable_pi_apply (⟨i.val, hi⟩ : Fin T)).comp measurable_fst
    · exact measurable_snd
  have hstep : ∀ hist : Fin (T + 1) → ℝ, blockStateOfHist n b (T + 1) hist =
      (blockStateOfHist n b T (Fin.init hist)).applyMove (hist (Fin.last T))
        (blockStep n b (blockStateOfHist n b T (Fin.init hist)) (hist (Fin.last T))) := fun _ ↦ rfl
  have hnext_eq : (fun p : (Fin T → ℝ) × ℝ ↦
      (aFn p.1).applyMove p.2 (blockStep n b (aFn p.1) p.2)) =
      fun p ↦ blockStateOfHist n b (T + 1) (snocPair p) := funext fun p ↦ by
    have hinit : Fin.init (snocPair p) = p.1 := by ext i; simp [Fin.init, snocPair, i.isLt]
    have hlast : snocPair p (Fin.last T) = p.2 := by simp [snocPair]
    dsimp only [aFn]; rw [hstep, hinit, hlast]
  have hB_meas : Measurable B := by
    have hcap1 := measurable_blockRemCap_comp j
      ((measurable_blockStateOfHist n b T).comp (measurable_fst (β := ℝ)))
    have hnext_meas : Measurable (fun p : (Fin T → ℝ) × ℝ ↦
        blockRemCap n b j ((aFn p.1).applyMove p.2 (blockStep n b (aFn p.1) p.2))) := by
      convert measurable_blockRemCap_comp j
        ((measurable_blockStateOfHist n b (T + 1)).comp hsnoc_meas) using 1
      exact funext fun p ↦ congrArg (blockRemCap n b j) (congrFun hnext_eq p)
    exact ENNReal.measurable_ofReal.comp ((Measurable.ite (measurableSet_le measurable_const hcap1)
      measurable_const measurable_const).mul
      ((measurable_from_top (α := ℕ) (f := fun m ↦ q ^ m)).comp hnext_meas))
  have hdecomp : ∀ seq : ℕ → ℝ, ENNReal.ofReal (mgfPot n b j θ (T + 1) seq) =
      A (prefixHist T seq) * B (prefixHist T seq, seq T) := fun seq ↦ by
    dsimp only [mgfPot, A, B, aFn, q]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]; congr 1
    rw [stateSeq_succ (blockStrategy n b).toStrategy T () seq, truncBlockTime_def,
      Finset.sum_range_succ, ← truncBlockTime_def, ← truncHistTime_prefixHist,
      blockStrategy_stateSeq]
    change Real.exp (θ * ((truncHistTime n b j T (prefixHist T seq) +
        if 1 ≤ blockRemCap n b j (blockStateOfHist n b T (prefixHist T seq)) then 1 else 0 : ℕ) :
          ℝ)) * q ^ blockRemCap n b j ((blockStateOfHist n b T (prefixHist T seq)).applyMove (seq T)
            (blockStep n b (blockStateOfHist n b T (prefixHist T seq)) (seq T))) = _
    split_ifs <;> [ (push_cast; rw [mul_add, mul_one, Real.exp_add, mul_assoc]);
      (push_cast; rw [add_zero, one_mul]) ]
  have hmap_prod : sampleLaw.map (fun seq : ℕ → ℝ ↦ (prefixHist T seq, seq T)) =
      (sampleLaw.map (prefixHist T)).prod unif01 := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_prefixHist T).aemeasurable
      (measurable_pi_apply T).aemeasurable).mp (indepFun_eval_prefixHist T).symm,
      map_eval_sampleLaw T]
  have hslice : ∀ hist : Fin T → ℝ,
      ∫⁻ x : ℝ, B (hist, x) ∂unif01 ≤ ENNReal.ofReal (q ^ (blockRemCap n b j (aFn hist))) := by
    intro hist; set a₀ := aFn hist; set k := blockRemCap n b j a₀
    have ha₀ := isBlockState_blockStateOfHist hb hbn T hist
    by_cases hk : 1 ≤ k
    · let E := upperBlockInterval n b j ∩ blockAcceptSet n b j a₀
      have hE := measurableSet_upperBlockInterval_inter_blockAcceptSet n b j a₀
      have hp_B : ∀ x : ℝ, B (hist, x) ≤
          E.indicator (fun _ ↦ ENNReal.ofReal (Real.exp θ * q ^ (k - 1))) x +
            Eᶜ.indicator (fun _ ↦ ENNReal.ofReal (Real.exp θ * q ^ k)) x := fun x ↦ by
        dsimp only [B]; rw [ite_eq_left hk]
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx, indicator_of_notMem (not_notMem.mpr hx), add_zero,
            blockRemCap_applyMove_blockStep_of_mem hb hbn ha₀ j hx]
        · rw [indicator_of_notMem hx, indicator_of_mem hx, zero_add]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hq1.le (blockRemCap_applyMove_blockStep_le n b j a₀ x))
            (Real.exp_nonneg θ))
      have hint_le : ∫⁻ x : ℝ, B (hist, x) ∂unif01 ≤
          ENNReal.ofReal (Real.exp θ * q ^ (k - 1)) * unif01 E +
            ENNReal.ofReal (Real.exp θ * q ^ k) * unif01 Eᶜ :=
        (lintegral_mono hp_B).trans_eq <| by
          rw [lintegral_add_left (measurable_const.indicator hE), lintegral_indicator hE,
            lintegral_indicator hE.compl, lintegral_const, lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
            univ_inter, univ_inter]
      have hE_eq : unif01 E = ENNReal.ofReal (unif01.real E) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top unif01 E)]
      have hEc_eq : unif01 Eᶜ = ENNReal.ofReal (1 - unif01.real E) := by
        rw [← probReal_univ (μ := unif01), ← measureReal_compl hE, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top unif01 Eᶜ)]
      have hp_ge : blockAcceptRate n b ≤ unif01.real E := by
        rw [blockAcceptRate_def]; exact unif01_real_accept_ge hb hbn ha₀ hk
      rw [hE_eq, hEc_eq, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (sub_nonneg.mpr measureReal_le_one))] at hint_le
      refine hint_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hqinv : q ^ (k - 1) = q⁻¹ * q ^ k := by
        rw [show q ^ k = q * q ^ (k - 1) by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'],
          inv_mul_cancel_left₀ hq0.ne']
      have h1q : 0 ≤ 1 - q⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1.le)
      calc Real.exp θ * q ^ (k - 1) * unif01.real E + Real.exp θ * q ^ k * (1 - unif01.real E)
          = q ^ k * (Real.exp θ * (1 - unif01.real E * (1 - q⁻¹))) := by rw [hqinv]; ring
        _ ≤ q ^ k * (Real.exp θ * (1 - blockAcceptRate n b * (1 - q⁻¹))) := by gcongr
        _ = q ^ k * (Real.exp θ * (blockAcceptRate n b * q⁻¹ + (1 - blockAcceptRate n b))) := by
            ring
        _ = q ^ k := by rw [hq_id, mul_one]
    · have hk0 : k = 0 := by omega
      have hB0 : ∀ x : ℝ, B (hist, x) = ENNReal.ofReal (q ^ 0) := fun x ↦ by
        dsimp only [B]; rw [ite_eq_right hk,
          Nat.eq_zero_of_le_zero ((blockRemCap_applyMove_blockStep_le n b j a₀ x).trans_eq hk0),
          one_mul]
      simp_rw [hB0, hk0]; simp
  have hmeas_prod : Measurable (fun p : (Fin T → ℝ) × ℝ ↦ A p.1 * B p) :=
    (hA_meas.comp measurable_fst).mul hB_meas
  have hmeas_pair : Measurable (fun seq : ℕ → ℝ ↦ (prefixHist T seq, seq T)) :=
    (measurable_prefixHist T).prodMk (measurable_pi_apply T)
  have : IsProbabilityMeasure (sampleLaw.map (prefixHist T)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_prefixHist T).aemeasurable).mpr inferInstance
  calc ∫⁻ seq, ENNReal.ofReal (mgfPot n b j θ (T + 1) seq) ∂sampleLaw
      = ∫⁻ p, A p.1 * B p ∂((sampleLaw.map (prefixHist T)).prod unif01) := by
        rw [lintegral_congr hdecomp, ← hmap_prod, lintegral_map hmeas_prod hmeas_pair]
    _ = ∫⁻ hist, A hist * ∫⁻ x, B (hist, x) ∂unif01 ∂(sampleLaw.map (prefixHist T)) := by
        rw [lintegral_prod _ hmeas_prod.aemeasurable]
        exact lintegral_congr fun hist ↦ lintegral_const_mul (A hist)
          (hB_meas.comp measurable_prodMk_left)
    _ ≤ ∫⁻ hist, A hist * ENNReal.ofReal (q ^ (blockRemCap n b j (aFn hist)))
          ∂(sampleLaw.map (prefixHist T)) := lintegral_mono fun hist ↦ by gcongr; exact hslice hist
    _ = ∫⁻ seq, ENNReal.ofReal (mgfPot n b j θ T seq) ∂sampleLaw := by
        have hm : Measurable (fun hist : Fin T → ℝ ↦
            A hist * ENNReal.ofReal (q ^ (blockRemCap n b j (aFn hist)))) :=
          hA_meas.mul (ENNReal.measurable_ofReal.comp
            ((measurable_from_top (α := ℕ) (f := fun m ↦ q ^ m)).comp
              (measurable_blockRemCap_comp j (measurable_blockStateOfHist n b T))))
        rw [lintegral_map hm (measurable_prefixHist T)]; refine lintegral_congr fun seq ↦ ?_
        dsimp only [A, mgfPot, aFn, q]
        rw [truncHistTime_prefixHist, ← blockStrategy_stateSeq,
          ENNReal.ofReal_mul (Real.exp_nonneg _)]

private lemma measurable_ofReal_exp_truncBlockTime (n b : ℕ) (j : Fin (upperBlockCount n b))
    (θ : ℝ) (T : ℕ) :
    Measurable (fun seq : ℕ → ℝ ↦
      ENNReal.ofReal (Real.exp (θ * (truncBlockTime n b j T seq : ℝ)))) := by
  rw [show (fun seq ↦ ENNReal.ofReal (Real.exp (θ * (truncBlockTime n b j T seq : ℝ)))) =
      fun seq ↦ ENNReal.ofReal (Real.exp (θ * (truncHistTime n b j T (prefixHist T seq) : ℝ))) by
    funext seq; simp [truncHistTime_prefixHist]]
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
    (measurable_from_top.comp ((measurable_truncHistTime n b j T).comp (measurable_prefixHist T)))))

private lemma lintegral_iSup_exp_truncBlockTime_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) {θ : ℝ} (hθ : 0 < θ)
    (hdom : (1 - blockAcceptRate n b) * Real.exp θ < 1) :
    ∫⁻ seq, (⨆ T : ℕ, ENNReal.ofReal (Real.exp (θ * (truncBlockTime n b j T seq : ℝ))))
        ∂sampleLaw ≤ ENNReal.ofReal ((mgfBase n b θ) ^ (upperBlockSize n b j)) := by
  have hq1 := (one_lt_mgfBase hb hbn hθ hdom).1
  have hpot_T : ∀ T : ℕ, ∫⁻ seq, ENNReal.ofReal (mgfPot n b j θ T seq) ∂sampleLaw ≤
      ENNReal.ofReal ((mgfBase n b θ) ^ (upperBlockSize n b j)) := fun T ↦ by
    induction T with
    | zero =>
      have h0 : ∀ seq, mgfPot n b j θ 0 seq = (mgfBase n b θ) ^ (upperBlockSize n b j) := fun seq ↦
        by rw [mgfPot, truncBlockTime_def, stateSeq_zero (blockStrategy n b).toStrategy () seq,
          blockRemCap_empty]; simp
      simp [h0]
    | succ T ih => exact (lintegral_mgfPot_succ_le hb hbn j hθ hdom T).trans ih
  have hu_mono : Monotone (fun T seq ↦
      ENNReal.ofReal (Real.exp (θ * (truncBlockTime n b j T seq : ℝ)))) := fun _ _ hT _ ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT)
        fun _ _ _ ↦ by positivity)) hθ.le))
  rw [lintegral_iSup (measurable_ofReal_exp_truncBlockTime n b j θ) hu_mono]
  refine iSup_le fun T ↦ (lintegral_mono fun seq ↦ ENNReal.ofReal_le_ofReal ?_).trans (hpot_T T)
  simpa [mgfPot] using mul_le_mul_of_nonneg_left
    (one_le_pow₀ hq1.le (n := blockRemCap n b j (stateSeq (blockStrategy n b).toStrategy T () seq)))
    (Real.exp_nonneg (θ * (truncBlockTime n b j T seq : ℝ)))

private lemma ofReal_exp_blockCompletionTime_le_iSup (n b : ℕ) (j : Fin (upperBlockCount n b))
    (θ : ℝ) (seq : ℕ → ℝ) :
    ENNReal.ofReal (Real.exp (θ * (blockCompletionTime n b j seq : ℝ≥0∞).toReal)) ≤
      ⨆ T : ℕ, ENNReal.ofReal (Real.exp (θ * (truncBlockTime n b j T seq : ℝ))) := by
  cases hτ : blockCompletionTime n b j seq with
  | top =>
    have h0 : ENNReal.ofReal (Real.exp (θ * ((⊤ : ℕ∞) : ℝ≥0∞).toReal)) =
        ENNReal.ofReal (Real.exp (θ * (truncBlockTime n b j 0 seq : ℝ))) := by
      simp [truncBlockTime_def]
    exact h0.trans_le (le_iSup (fun T : ℕ ↦
      ENNReal.ofReal (Real.exp (θ * (truncBlockTime n b j T seq : ℝ)))) 0)
  | coe k =>
    have hk : truncBlockTime n b j k seq = k :=
      ENat.natCast_inj.mp ((natCast_truncBlockTime_eq_min n b j k seq).trans (by simp [hτ]))
    rw [ENat.toENNReal_coe, ENNReal.toReal_natCast, ← hk]
    exact le_iSup (fun T : ℕ ↦ ENNReal.ofReal (Real.exp (θ * (truncBlockTime n b j T seq : ℝ)))) k

/-- Almost-sure finiteness of the per-block completion time $\tau_j < \infty$. -/
theorem ae_blockCompletionTime_lt_top {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) :
    ∀ᵐ seq ∂sampleLaw, blockCompletionTime n b j seq < ⊤ := by
  have hlam0 := blockAcceptRate_pos hb (le_trans (one_le_pow₀ hb) hbn)
  have hlam1 := blockAcceptRate_le_one hb hbn
  let θ₀ : ℝ := -Real.log (1 - (1 / 2) * blockAcceptRate n b)
  have h12 : 0 < 1 - (1 / 2) * blockAcceptRate n b := by linarith
  have hθ₀ : 0 < θ₀ := neg_pos.mpr (Real.log_neg h12 (by linarith))
  have hdom₀ : (1 - blockAcceptRate n b) * Real.exp θ₀ < 1 := by
    dsimp only [θ₀]; rw [Real.exp_neg, Real.exp_log h12, ← div_eq_mul_inv, div_lt_one h12]; linarith
  have hlint := (lintegral_iSup_exp_truncBlockTime_le hb hbn j hθ₀ hdom₀).trans_lt
    ENNReal.ofReal_lt_top
  let F : (ℕ → ℝ) → ℝ≥0∞ := fun seq ↦
    ⨆ T : ℕ, ENNReal.ofReal (Real.exp (θ₀ * (truncBlockTime n b j T seq : ℝ)))
  filter_upwards [ae_lt_top (Measurable.iSup (measurable_ofReal_exp_truncBlockTime n b j θ₀))
    hlint.ne] with seq hseq
  by_contra htop; rw [not_lt_top_iff] at htop
  let M : ℝ := (F seq).toReal; let T : ℕ := Nat.ceil ((M + 1) / θ₀)
  have hT_eq : truncBlockTime n b j T seq = T :=
    ENat.natCast_inj.mp ((natCast_truncBlockTime_eq_min n b j T seq).trans (by simp [htop]))
  have hle_F : ENNReal.ofReal (M + 1) ≤ F seq := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (le_iSup (fun u : ℕ ↦ ENNReal.ofReal (Real.exp (θ₀ * (truncBlockTime n b j u seq : ℝ)))) T)
    rw [hT_eq]; have h := (div_le_iff₀ hθ₀).mp (Nat.le_ceil ((M + 1) / θ₀))
    linarith [Real.add_one_le_exp (θ₀ * (T : ℝ))]
  have hF_eq : F seq = ENNReal.ofReal M := (ENNReal.ofReal_toReal hseq.ne).symm
  rw [hF_eq] at hle_F
  linarith [(ENNReal.ofReal_le_ofReal_iff (show 0 ≤ M from ENNReal.toReal_nonneg)).mp hle_F]

/-- Exponential integrability of $\tau_j$ for $0 < \theta$ with $(1 - \lambda) e^\theta < 1$. -/
theorem integrable_exp_mul_blockCompletionTime {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) {θ : ℝ} (hθ : 0 < θ)
    (hdom : (1 - blockAcceptRate n b) * Real.exp θ < 1) :
    Integrable (fun seq ↦ Real.exp (θ * (blockCompletionTime n b j seq : ℝ≥0∞).toReal))
      sampleLaw := by
  refine ⟨(Real.measurable_exp.comp (measurable_const.mul
    (ENNReal.measurable_toReal.comp (measurable_blockCompletionTime n b j)))).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
  exact (lintegral_mono (ofReal_exp_blockCompletionTime_le_iSup n b j θ)).trans_lt
    ((lintegral_iSup_exp_truncBlockTime_le hb hbn j hθ hdom).trans_lt ENNReal.ofReal_lt_top)

/-- Sharp per-block discrete MGF upper bound with exponent $s_j = |B_j|$. -/
theorem mgf_blockCompletionTime_le_upperBlockSize {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) {θ : ℝ} (hθ : 0 < θ)
    (hdom : (1 - blockAcceptRate n b) * Real.exp θ < 1) :
    ∫ seq, Real.exp (θ * (blockCompletionTime n b j seq : ℝ≥0∞).toReal) ∂sampleLaw ≤
      (blockAcceptRate n b * Real.exp θ /
        (1 - (1 - blockAcceptRate n b) * Real.exp θ)) ^ (upperBlockSize n b j) := by
  have hint := integrable_exp_mul_blockCompletionTime hb hbn j hθ hdom
  have hq0 : 0 ≤ mgfBase n b θ := zero_le_one.trans (one_lt_mgfBase hb hbn hθ hdom).1.le
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((lintegral_mono (ofReal_exp_blockCompletionTime_le_iSup n b j θ)).trans
      (lintegral_iSup_exp_truncBlockTime_le hb hbn j hθ hdom))).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg hq0 _))

/-- Uniform per-block discrete MGF upper bound with exponent $b + 1$. -/
theorem mgf_blockCompletionTime_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) {θ : ℝ} (hθ : 0 < θ)
    (hdom : (1 - blockAcceptRate n b) * Real.exp θ < 1) :
    ∫ seq, Real.exp (θ * (blockCompletionTime n b j seq : ℝ≥0∞).toReal) ∂sampleLaw ≤
      (blockAcceptRate n b * Real.exp θ /
        (1 - (1 - blockAcceptRate n b) * Real.exp θ)) ^ (b + 1) :=
  (mgf_blockCompletionTime_le_upperBlockSize hb hbn j hθ hdom).trans
    (pow_le_pow_right₀ (one_lt_mgfBase hb hbn hθ hdom).1.le (upperBlockSize_le n b j))

/-! ### Specialized Exponential Tilt, Expectation Bound, and Tail Bound -/

/-- Specialized exponential tilt parameter $\theta = -\log(1 - (1 - \eta) \lambda)$. -/
noncomputable def blockSpecTheta (n b : ℕ) (η : ℝ) : ℝ :=
  -Real.log (1 - (1 - η) * blockAcceptRate n b)

lemma blockSpecTheta_def (n b : ℕ) (η : ℝ) :
    blockSpecTheta n b η = -Real.log (1 - (1 - η) * blockAcceptRate n b) := by rfl

private lemma one_sub_mul_blockAcceptRate_mem_Ioo {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    1 - (1 - η) * blockAcceptRate n b ∈ Ioo (0 : ℝ) 1 := by
  have hlam0 := blockAcceptRate_pos hb (le_trans (one_le_pow₀ hb) hbn)
  have hlam1 := blockAcceptRate_le_one hb hbn
  exact ⟨by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hη.2.le) hlam1, hη.1],
    by linarith [mul_pos (sub_pos.mpr hη.2) hlam0]⟩

lemma blockSpecTheta_pos {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) : 0 < blockSpecTheta n b η := by
  obtain ⟨h0, h1⟩ := one_sub_mul_blockAcceptRate_mem_Ioo hb hbn hη
  rw [blockSpecTheta_def]; exact neg_pos.mpr (Real.log_neg h0 h1)

lemma one_sub_mul_blockAcceptRate_le_blockSpecTheta {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    (1 - η) * blockAcceptRate n b ≤ blockSpecTheta n b η := by
  obtain ⟨h0, _⟩ := one_sub_mul_blockAcceptRate_mem_Ioo hb hbn hη
  rw [blockSpecTheta_def]; linarith [Real.log_le_sub_one_of_pos h0]

private lemma blockSpecTheta_dom_and_base {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) :
    (1 - blockAcceptRate n b) * Real.exp (blockSpecTheta n b η) < 1 ∧
      mgfBase n b (blockSpecTheta n b η) = η⁻¹ := by
  obtain ⟨h0, _⟩ := one_sub_mul_blockAcceptRate_mem_Ioo hb hbn hη
  have hlam0 := blockAcceptRate_pos hb (le_trans (one_le_pow₀ hb) hbn)
  have hexp : Real.exp (blockSpecTheta n b η) = 1 / (1 - (1 - η) * blockAcceptRate n b) := by
    rw [blockSpecTheta_def, Real.exp_neg, Real.exp_log h0, inv_eq_one_div]
  refine ⟨by rw [hexp, mul_one_div, div_lt_one h0]; nlinarith [hη.1], ?_⟩
  set d := 1 - (1 - η) * blockAcceptRate n b
  have hden : 1 - (1 - blockAcceptRate n b) * (1 / d) = η * blockAcceptRate n b / d := by
    rw [mul_one_div, one_sub_div h0.ne']; congr 1; dsimp [d]; ring
  rw [mgfBase, hexp, hden, mul_one_div, div_div_div_cancel_right₀ h0.ne',
    div_eq_iff (mul_ne_zero hη.1.ne' hlam0.ne'), ← mul_assoc, inv_mul_cancel₀ hη.1.ne', one_mul]

/-- Specialized per-block MGF bound in inverse-power form:
$\mathbb{E}[e^{\theta \tau_j}] \le (\eta^{-1})^{b + 1}$. -/
theorem mgf_blockCompletionTime_spec_le_inv_pow {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (j : Fin (upperBlockCount n b)) :
    ∫ seq, Real.exp (blockSpecTheta n b η * (blockCompletionTime n b j seq : ℝ≥0∞).toReal)
        ∂sampleLaw ≤ (η⁻¹) ^ (b + 1) := by
  obtain ⟨hdom, hbase⟩ := blockSpecTheta_dom_and_base hb hbn hη
  exact (mgf_blockCompletionTime_le hb hbn j (blockSpecTheta_pos hb hbn hη) hdom).trans_eq
    (by rw [← mgfBase, hbase])

/-- Specialized per-block MGF bound: $\mathbb{E}[e^{\theta \tau_j}] \le \eta^{-(b + 1)}$. -/
theorem mgf_blockCompletionTime_spec_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (j : Fin (upperBlockCount n b)) :
    ∫ seq, Real.exp (blockSpecTheta n b η * (blockCompletionTime n b j seq : ℝ≥0∞).toReal)
        ∂sampleLaw ≤ η ^ (-((b : ℝ) + 1)) := by
  refine (mgf_blockCompletionTime_spec_le_inv_pow hb hbn hη j).trans_eq ?_
  rw [Real.rpow_neg hη.1.le, show ((b : ℝ) + 1) = ((b + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast, inv_pow]

/-- Almost-sure finiteness of the completion time $\tau_b < \infty$ of $S_b$. -/
theorem ae_completionTime_blockStrategy_lt_top {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) :
    ∀ᵐ seq ∂sampleLaw, completionTime (blockStrategy n b).toStrategy ((), seq) < ⊤ := by
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_blockCompletionTime_lt_top hb hbn j] with seq hseq
  rw [completionTime_blockStrategy_eq_iSup hb hbn seq, ← Finset.sup_univ_eq_iSup,
    Finset.sup_lt_iff bot_lt_top]
  exact fun j _ ↦ hseq j

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ ∧
      (∫ x, (∑ i ∈ S, f i x) ∂μ) = ∑ i ∈ S, ∫ x, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add hint_s, (integral_add hfa hint_s).trans (by rw [heq_s])⟩

private lemma integrable_exp_mul_completionTime_blockStrategy {n b : ℕ} (hb : 1 ≤ b)
    (hbn : b ^ 2 ≤ n) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun seq ↦ Real.exp (blockSpecTheta n b η *
        (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞).toReal)) sampleLaw ∧
    (fun seq ↦ Real.exp (blockSpecTheta n b η *
        (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞).toReal)) ≤ᵐ[sampleLaw]
      fun seq ↦ ∑ j : Fin (upperBlockCount n b),
        Real.exp (blockSpecTheta n b η * (blockCompletionTime n b j seq : ℝ≥0∞).toReal) := by
  obtain ⟨hdom, _⟩ := blockSpecTheta_dom_and_base hb hbn hη
  have : Nonempty (Fin (upperBlockCount n b)) :=
    Fin.pos_iff_nonempty.mp (upperBlockCount_pos hb hbn)
  have hae_le : (fun seq ↦ Real.exp (blockSpecTheta n b η *
      (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞).toReal)) ≤ᵐ[sampleLaw]
      fun seq ↦ ∑ j : Fin (upperBlockCount n b),
        Real.exp (blockSpecTheta n b η * (blockCompletionTime n b j seq : ℝ≥0∞).toReal) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_blockCompletionTime_lt_top hb hbn j] with seq _
    obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite
      (f := fun j : Fin (upperBlockCount n b) ↦ blockCompletionTime n b j seq)
    rw [completionTime_blockStrategy_eq_iSup hb hbn seq, ← hj₀]
    exact Finset.single_le_sum (f := fun j : Fin (upperBlockCount n b) ↦
      Real.exp (blockSpecTheta n b η * (blockCompletionTime n b j seq : ℝ≥0∞).toReal))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ j₀)
  have hsum_int := (integrable_and_integral_finset_sum Finset.univ fun j _ ↦
    integrable_exp_mul_blockCompletionTime hb hbn j (blockSpecTheta_pos hb hbn hη) hdom).1
  refine ⟨hsum_int.mono' (Real.measurable_exp.comp (measurable_const.mul
    (ENNReal.measurable_toReal.comp ((measurable_completionTime (blockStrategy n b).toStrategy).comp
      measurable_prodMk_left)))).aestronglyMeasurable ?_, hae_le⟩
  filter_upwards [hae_le] with seq hle; rwa [Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Specialized MGF bound for $\tau_b$:
$\mathbb{E}[e^{\theta \tau_b}] \le m (\eta^{-1})^{b + 1}$. -/
theorem mgf_completionTime_blockStrategy_spec_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∫ seq, Real.exp (blockSpecTheta n b η *
        (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞).toReal) ∂sampleLaw ≤
      (upperBlockCount n b : ℝ) * (η⁻¹) ^ (b + 1) := by
  obtain ⟨hint, hae_le⟩ := integrable_exp_mul_completionTime_blockStrategy hb hbn hη
  obtain ⟨hdom, _⟩ := blockSpecTheta_dom_and_base hb hbn hη
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum Finset.univ fun j _ ↦
    integrable_exp_mul_blockCompletionTime hb hbn j (blockSpecTheta_pos hb hbn hη) hdom
  calc ∫ seq, Real.exp (blockSpecTheta n b η *
          (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞).toReal) ∂sampleLaw
      ≤ ∑ j : Fin (upperBlockCount n b),
          ∫ seq, Real.exp (blockSpecTheta n b η * (blockCompletionTime n b j seq : ℝ≥0∞).toReal)
            ∂sampleLaw := (integral_mono_ae hint hsum_int hae_le).trans_eq hsum_eq
    _ ≤ ∑ _j : Fin (upperBlockCount n b), (η⁻¹) ^ (b + 1) :=
        Finset.sum_le_sum fun j _ ↦ mgf_blockCompletionTime_spec_le_inv_pow hb hbn hη j
    _ = (upperBlockCount n b : ℝ) * (η⁻¹) ^ (b + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Finite expected completion time $\mathbb{E}[\tau_b] < \infty$ of $S_b$. -/
theorem expectedTime_blockStrategy_lt_top {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) :
    expectedTime (blockStrategy n b).toStrategy < ⊤ := by
  have hη : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hθ := blockSpecTheta_pos hb hbn hη
  have hint := (integrable_exp_mul_completionTime_blockStrategy hb hbn hη).1.div_const
    (blockSpecTheta n b (1 / 2))
  rw [expectedTime_toStrategy]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_)
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ by positivity)).mp
      hint.hasFiniteIntegral)
  filter_upwards [ae_completionTime_blockStrategy_lt_top hb hbn] with seq hlt
  let x := (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞).toReal
  have hx_le : x ≤ Real.exp (blockSpecTheta n b (1 / 2) * x) / blockSpecTheta n b (1 / 2) :=
    (le_div_iff₀ hθ).mpr (by linarith [Real.add_one_le_exp (blockSpecTheta n b (1 / 2) * x)])
  exact (ENNReal.ofReal_toReal (ENat.toENNReal_lt_top.mpr hlt).ne).symm.trans_le
    (ENNReal.ofReal_le_ofReal hx_le)

private lemma log_blockSpecBound {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) {η : ℝ} (hη : 0 < η) :
    0 < (upperBlockCount n b : ℝ) * (η⁻¹) ^ (b + 1) ∧
      Real.log ((upperBlockCount n b : ℝ) * (η⁻¹) ^ (b + 1)) =
        Real.log (upperBlockCount n b : ℝ) + ((b : ℝ) + 1) * Real.log (1 / η) := by
  have hm_pos : 0 < (upperBlockCount n b : ℝ) := Nat.cast_pos.mpr (upperBlockCount_pos hb hbn)
  have hη_inv : 0 < η⁻¹ := inv_pos.mpr hη
  refine ⟨by positivity, ?_⟩
  rw [Real.log_mul hm_pos.ne' (pow_ne_zero _ hη_inv.ne'), Real.log_pow, one_div]; push_cast; rfl

/-- Real-valued parameterized upper bound on the expected completion time of $S_b$. -/
theorem toReal_expectedTime_blockStrategy_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    (expectedTime (blockStrategy n b).toStrategy).toReal ≤
      (((b : ℝ) + 1) * (n : ℝ)) / (2 * (b : ℝ) * (1 - η)) *
        (Real.log (upperBlockCount n b : ℝ) + ((b : ℝ) + 1) * Real.log (1 / η)) := by
  let X : (ℕ → ℝ) → ℝ := fun seq ↦
    (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞).toReal
  have hm_X : Measurable X := ENNReal.measurable_toReal.comp
    ((measurable_completionTime (blockStrategy n b).toStrategy).comp measurable_prodMk_left)
  have hint_X : Integrable X sampleLaw := ⟨hm_X.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)).mpr
      (lt_of_le_of_lt (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le)
        ((expectedTime_toStrategy _).symm.trans_lt (expectedTime_blockStrategy_lt_top hb hbn)))⟩
  have htoReal_eq :
      (expectedTime (blockStrategy n b).toStrategy).toReal = ∫ seq, X seq ∂sampleLaw := by
    rw [expectedTime_toStrategy, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hm_X.aestronglyMeasurable]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_completionTime_blockStrategy_lt_top hb hbn] with seq hlt
    exact (ENNReal.ofReal_toReal (ENat.toENNReal_lt_top.mpr hlt).ne).symm
  let θ := blockSpecTheta n b η; let M : ℝ := (upperBlockCount n b : ℝ) * (η⁻¹) ^ (b + 1)
  obtain ⟨hM_pos, hlogM_eq⟩ := log_blockSpecBound hb hbn hη.1
  have hθ_pos := blockSpecTheta_pos hb hbn hη
  have hint_exp := (integrable_exp_mul_completionTime_blockStrategy hb hbn hη).1
  have hp_ineq : ∀ seq, θ * X seq - Real.log M + 1 ≤ Real.exp (θ * X seq) / M := fun _ ↦
    (Real.add_one_le_exp _).trans_eq (by rw [Real.exp_sub, Real.exp_log hM_pos])
  have hint_bound := (integral_mono (((hint_X.const_mul θ).sub (integrable_const _)).add
    (integrable_const _)) (hint_exp.div_const M) hp_ineq).trans ((integral_div M _).trans_le
      ((div_le_one hM_pos).mpr (mgf_completionTime_blockStrategy_spec_le hb hbn hη)))
  have h1 := integral_add ((hint_X.const_mul θ).sub (integrable_const (Real.log M)))
    (integrable_const (1 : ℝ))
  have h2 := integral_sub (hint_X.const_mul θ) (integrable_const (Real.log M))
  simp only [Pi.add_apply, Pi.sub_apply] at hint_bound h1 h2
  rw [h1, h2, integral_const_mul] at hint_bound
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_bound
  have hEX_le : ∫ seq, X seq ∂sampleLaw ≤ Real.log M / θ := (le_div_iff₀ hθ_pos).mpr (by linarith)
  have hlogM_nn : 0 ≤ Real.log M := by
    rw [hlogM_eq]
    exact add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (upperBlockCount_pos hb hbn)))
      (mul_nonneg (by positivity) (Real.log_nonneg (one_le_one_div hη.1 hη.2.le)))
  rw [htoReal_eq]
  refine hEX_le.trans ((div_le_div_of_nonneg_left hlogM_nn (mul_pos (sub_pos.mpr hη.2)
    (blockAcceptRate_pos hb (le_trans (one_le_pow₀ hb) hbn)))
    (one_sub_mul_blockAcceptRate_le_blockSpecTheta hb hbn hη)).trans_eq ?_)
  rw [hlogM_eq, blockAcceptRate_def]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le (one_le_pow₀ hb) hbn).ne'
  field_simp [hb_ne, hn_ne, (sub_pos.mpr hη.2).ne']

/-- Parameterized `ℝ≥0∞` upper bound on the expected completion time of $S_b$. -/
theorem expectedTime_blockStrategy_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    expectedTime (blockStrategy n b).toStrategy ≤
      ENNReal.ofReal ((((b : ℝ) + 1) * (n : ℝ)) / (2 * (b : ℝ) * (1 - η)) *
        (Real.log (upperBlockCount n b : ℝ) + ((b : ℝ) + 1) * Real.log (1 / η))) := by
  rw [← ENNReal.ofReal_toReal (expectedTime_blockStrategy_lt_top hb hbn).ne]
  exact ENNReal.ofReal_le_ofReal (toReal_expectedTime_blockStrategy_le hb hbn hη)

/-- Specialized upper-tail inequality for $\tau_b$ for every $t \ge 0$. -/
theorem tail_completionTime_blockStrategy_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    sampleLaw.real {seq | ENNReal.ofReal t <
        (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞)} ≤
      Real.exp (Real.log (upperBlockCount n b : ℝ) + ((b : ℝ) + 1) * Real.log (1 / η) -
        blockSpecTheta n b η * t) := by
  set θ := blockSpecTheta n b η
  set M : ℝ := (upperBlockCount n b : ℝ) * (η⁻¹) ^ (b + 1)
  let X : (ℕ → ℝ) → ℝ := fun seq ↦
    (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞).toReal
  obtain ⟨hM_pos, hlogM_eq⟩ := log_blockSpecBound hb hbn hη.1
  let E := {seq : ℕ → ℝ | ENNReal.ofReal t <
    (completionTime (blockStrategy n b).toStrategy ((), seq) : ℝ≥0∞)}
  let S := {seq : ℕ → ℝ | Real.exp (θ * t) ≤ Real.exp (θ * X seq)}
  let N := {seq : ℕ → ℝ | completionTime (blockStrategy n b).toStrategy ((), seq) = ⊤}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (Real.measurable_exp.comp (measurable_const.mul (ENNReal.measurable_toReal.comp
      ((measurable_completionTime (blockStrategy n b).toStrategy).comp measurable_prodMk_left))))
  have hN_null : sampleLaw N = 0 := by
    have hae := ae_completionTime_blockStrategy_lt_top hb hbn
    rw [ae_iff] at hae; convert hae using 2; ext seq; simp [N]
  have hsub : E ⊆ S ∪ N := fun seq hseq ↦ by
    by_cases htop : completionTime (blockStrategy n b).toStrategy ((), seq) = ⊤
    · exact Or.inr htop
    · refine Or.inl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
        (blockSpecTheta_pos hb hbn hη).le))
      exact ((ENNReal.ofReal_lt_iff_lt_toReal ht
        (ENat.toENNReal_lt_top.mpr (lt_top_iff_ne_top.mpr htop)).ne).mp hseq).le
  have hprob_ES : sampleLaw.real E ≤ sampleLaw.real S :=
    ENNReal.toReal_mono (measure_ne_top sampleLaw S)
      ((measure_mono hsub).trans ((measure_union_le S N).trans_eq (by rw [hN_null, add_zero])))
  have hmarkov : sampleLaw.real S * Real.exp (θ * t) ≤ M := by
    calc sampleLaw.real S * Real.exp (θ * t)
        = ∫ seq, S.indicator (fun _ ↦ Real.exp (θ * t)) seq ∂sampleLaw := by
          rw [integral_indicator_const _ hS_meas, smul_eq_mul]
      _ ≤ ∫ seq, Real.exp (θ * X seq) ∂sampleLaw :=
          integral_mono ((integrable_const _).indicator hS_meas)
            (integrable_exp_mul_completionTime_blockStrategy hb hbn hη).1 fun seq ↦ by
              by_cases hs : seq ∈ S <;>
                [ (rw [Set.indicator_of_mem hs]; exact hs);
                  (rw [Set.indicator_of_notMem hs]; exact Real.exp_nonneg _) ]
      _ ≤ M := mgf_completionTime_blockStrategy_spec_le hb hbn hη
  refine hprob_ES.trans (((le_div_iff₀ (Real.exp_pos _)).mpr hmarkov).trans_eq ?_)
  dsimp only [M, θ]; rw [← Real.exp_log hM_pos, ← Real.exp_sub, hlogM_eq]

/-! ### Fixed-Block-Size Asymptotics -/

/-- Fixed-$b$ asymptotic upper bound on the expected completion time of $S_b$. -/
theorem expectedTime_blockStrategy_fixed_b {b : ℕ} (hb : 1 ≤ b) :
    ∃ err : ℕ → ℝ,
      (err =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
      ∀ᶠ n : ℕ in atTop,
        expectedTime (blockStrategy n b).toStrategy ≤
          ENNReal.ofReal
            ((((b : ℝ) + 1) / (2 * (b : ℝ))) * (n : ℝ) * Real.log (n : ℝ) + err n) := by
  let err : ℕ → ℝ := fun n ↦ (2 * (b : ℝ) + 4) * ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  refine ⟨err, (Asymptotics.isBigO_refl _ _).const_mul_left (2 * (b : ℝ) + 4), ?_⟩
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (b ^ 2), hlog_top.eventually (eventually_ge_atTop (3 : ℝ))]
    with n hbn hL3
  set L := Real.log (n : ℝ)
  have hL_pos : 0 < L := by linarith
  have hη : (1 / L) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hL_pos).mpr (by linarith)⟩
  refine (expectedTime_blockStrategy_le hb hbn hη).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (one_le_pow₀ hb) hbn)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have hcb_le1 : ((b : ℝ) + 1) / (2 * (b : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hlog_m : Real.log (upperBlockCount n b : ℝ) ≤ L :=
    Real.log_le_log (Nat.cast_pos.mpr (upperBlockCount_pos hb hbn))
      (by exact_mod_cast Nat.div_le_self n b)
  have hlog_L1 : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ L)
  have hinv_le : 1 / (1 - 1 / L) ≤ 1 + 3 / (2 * L) := by
    rw [div_le_iff₀ (sub_pos.mpr hη.2), show (1 + 3 / (2 * L)) * (1 - 1 / L) =
        1 + (L - 3) / (2 * L ^ 2) by field_simp [hL_pos.ne']; ring]
    linarith [div_nonneg (by linarith : 0 ≤ L - 3) (by positivity : 0 ≤ 2 * L ^ 2)]
  rw [show (((b : ℝ) + 1) * (n : ℝ)) / (2 * (b : ℝ) * (1 - 1 / L)) *
        (Real.log (upperBlockCount n b : ℝ) + ((b : ℝ) + 1) * Real.log (1 / (1 / L))) =
      (((b : ℝ) + 1) / (2 * (b : ℝ))) * (n : ℝ) *
        ((1 / (1 - 1 / L)) * (Real.log (upperBlockCount n b : ℝ) + ((b : ℝ) + 1) * Real.log L)) by
    rw [one_div_one_div]; field_simp [hb_pos.ne', (sub_pos.mpr hη.2).ne']]
  have hinner : (1 / (1 - 1 / L)) *
      (Real.log (upperBlockCount n b : ℝ) + ((b : ℝ) + 1) * Real.log L) ≤
      L + (2 * (b : ℝ) + 4) * Real.log L := by
    calc (1 / (1 - 1 / L)) * (Real.log (upperBlockCount n b : ℝ) + ((b : ℝ) + 1) * Real.log L)
        ≤ (1 + 3 / (2 * L)) * (L + ((b : ℝ) + 1) * Real.log L) := by gcongr
      _ = L + ((b : ℝ) + 1) * Real.log L + 3 / 2 + (3 * ((b : ℝ) + 1) / (2 * L)) * Real.log L := by
          field_simp [hL_pos.ne']; ring
      _ ≤ L + (2 * (b : ℝ) + 4) * Real.log L := by
          have h3b : 3 * ((b : ℝ) + 1) / (2 * L) ≤ ((b : ℝ) + 1) / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h3b (by linarith : 0 ≤ Real.log L)]
  refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans ?_
  dsimp only [err, L]
  have : 0 ≤ (2 * (b : ℝ) + 4) * ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    mul_nonneg (by positivity) (mul_nonneg hn_pos.le (by linarith))
  nlinarith

/-! ### Explicit Deterministic Upper-Bound Strategy and Asymptotics -/

/-- Block-size parameter $b_n = \max(1, \lceil \sqrt{\log n} \rceil)$ for $S^{(n)}$. -/
noncomputable def upperParam (n : ℕ) : ℕ := max 1 (Nat.ceil (Real.sqrt (Real.log (n : ℝ))))

lemma upperParam_def (n : ℕ) :
    upperParam n = max 1 (Nat.ceil (Real.sqrt (Real.log (n : ℝ)))) := by rfl

/-- Explicit deterministic without-replacement strategy $S^{(n)}$. -/
noncomputable def upperStrategy (n : ℕ) : DetStrategy n :=
  if (upperParam n) ^ 2 ≤ n then blockStrategy n (upperParam n) else couponCollectorStrategy n

lemma upperStrategy_def (n : ℕ) :
    upperStrategy n = if (upperParam n) ^ 2 ≤ n then blockStrategy n (upperParam n)
      else couponCollectorStrategy n := by rfl

private lemma eventually_upperParam_bounds :
    ∀ᶠ n : ℕ in atTop, 4 ≤ Real.log (n : ℝ) ∧
      upperParam n = Nat.ceil (Real.sqrt (Real.log (n : ℝ))) ∧ (upperParam n) ^ 2 ≤ n ∧
      Real.sqrt (Real.log (n : ℝ)) ≤ (upperParam n : ℝ) ∧
      (upperParam n : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_top.eventually (eventually_ge_atTop (15 : ℝ))] with n hL15
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hL15))
  have h4log_le_n : 4 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    let u : ℝ := Real.log (n : ℝ) / 5
    have hu3 : 3 ≤ u := by dsimp only [u]; linarith
    have hu5 : u ^ 5 ≤ (n : ℝ) := by
      calc u ^ 5 ≤ (Real.exp u) ^ 5 := pow_le_pow_left₀ (by linarith)
            ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)) 5
        _ = Real.exp (5 * u) := by rw [← Real.exp_nat_mul]; ring_nf
        _ = (n : ℝ) := by
            rw [show 5 * u = Real.log (n : ℝ) by dsimp only [u]; ring, Real.exp_log hn_pos]
    calc 4 * Real.log (n : ℝ) = 20 * u := by dsimp only [u]; ring
      _ ≤ u ^ 4 * u := mul_le_mul_of_nonneg_right
          ((by norm_num : (20 : ℝ) ≤ 3 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hu3 4))
          (by linarith)
      _ ≤ (n : ℝ) := by ring_nf at hu5 ⊢; exact hu5
  have hsqrt_ge2 : 2 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hparam_eq : upperParam n = Nat.ceil (Real.sqrt (Real.log (n : ℝ))) := by
    rw [upperParam_def, max_eq_right]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ 2).trans (hsqrt_ge2.trans (Nat.le_ceil _))
  have hhi : (upperParam n : ℝ) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [hparam_eq]; linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log (n : ℝ)))]
  have hsq : (upperParam n) ^ 2 ≤ n := by
    exact_mod_cast calc (upperParam n : ℝ) ^ 2 ≤ (2 * Real.sqrt (Real.log (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
      _ = 4 * Real.log (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      _ ≤ (n : ℝ) := h4log_le_n
  exact ⟨by linarith, hparam_eq, hsq, by rw [hparam_eq]; exact Nat.le_ceil _, hhi⟩

/-- Eventual block-strategy characterization of $S^{(n)}$. -/
theorem eventually_upperStrategy_eq :
    ∀ᶠ n : ℕ in atTop, upperParam n = Nat.ceil (Real.sqrt (Real.log (n : ℝ))) ∧
      (upperParam n) ^ 2 ≤ n ∧
      upperStrategy n = blockStrategy n (Nat.ceil (Real.sqrt (Real.log (n : ℝ)))) := by
  filter_upwards [eventually_upperParam_bounds] with n ⟨_, heq, hsq, _, _⟩
  exact ⟨heq, hsq, by rw [upperStrategy_def, ite_eq_left hsq, heq]⟩

/-- Every move chosen by $S^{(n)}$ is a legal without-replacement move. -/
theorem upperStrategy_isLegalMove (n t : ℕ) (seq : ℕ → ℝ) :
    (stateSeq (upperStrategy n).toStrategy t () seq).IsLegalMove (seq t)
      ((upperStrategy n).decide t (prefixHist t seq) (seq t)) := by
  by_cases h : (upperParam n) ^ 2 ≤ n
  · have hs : upperStrategy n = blockStrategy n (upperParam n) := by
      rw [upperStrategy_def, ite_eq_left h]
    rw [hs]; exact blockStrategy_isLegalMove (by rw [upperParam_def]; exact le_max_left 1 _) h seq t
  · have hs : upperStrategy n = couponCollectorStrategy n := by
      rw [upperStrategy_def, ite_eq_right h]
    rw [hs]; exact isLegalMove_couponCollectorStrategy n t seq

/-- Every occupied entry along the trajectory of $S^{(n)}$ remains nondecreasing left-to-right. -/
theorem upperStrategy_monotone (n t : ℕ) (seq : ℕ → ℝ) :
    ∀ ⦃i k : Fin n⦄, i < k → ∀ x y,
      (stateSeq (upperStrategy n).toStrategy t () seq).entries i = some x →
      (stateSeq (upperStrategy n).toStrategy t () seq).entries k = some y →
      x ≤ y := (stateSeq (upperStrategy n).toStrategy t () seq).monotone

/-- Finite expected completion time $\mathbb{E}[\tau_{S^{(n)}}] < \infty$ for all $n$. -/
theorem expectedTime_upperStrategy_lt_top (n : ℕ) :
    expectedTime (upperStrategy n).toStrategy < ⊤ := by
  by_cases h : (upperParam n) ^ 2 ≤ n
  · rw [upperStrategy_def, ite_eq_left h]
    exact expectedTime_blockStrategy_lt_top (by rw [upperParam_def]; exact le_max_left 1 _) h
  · rw [upperStrategy_def, ite_eq_right h, expectedTime_couponCollectorStrategy]
    exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top ENNReal.ofReal_lt_top

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop ((max 0 B) ^ 2)).mono fun _ hx ↦
    (le_max_right 0 B).trans ((Real.sqrt_sq (le_max_left 0 B)).symm.trans_le (Real.sqrt_le_sqrt hx))

private lemma tendsto_upperParam_asymptotic_terms :
    Tendsto (fun n : ℕ ↦ 1 / (upperParam n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp hlog
  have hquad : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (Real.log (n : ℝ)))) atTop atTop :=
    tendsto_sqrt_atTop.comp hsqrt
  have h1 : Tendsto (fun n : ℕ ↦ 1 / (upperParam n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_upperParam_bounds] with n ⟨hL4, _, _, hlo, _⟩
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hlo
  refine ⟨h1, (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (12 : ℝ))).div_atTop hquad) ?_ ?_⟩
  · filter_upwards [eventually_upperParam_bounds] with n ⟨hL4, _, _, _, _⟩
    have : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  · filter_upwards [eventually_upperParam_bounds] with n ⟨hL4, _, _, _, hhi⟩
    let w := Real.sqrt (Real.sqrt (Real.log (n : ℝ)))
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
    have hw2 : w ^ 2 = Real.sqrt (Real.log (n : ℝ)) := Real.sq_sqrt (by positivity)
    have hw4 : w ^ 4 = Real.log (n : ℝ) := by
      calc w ^ 4 = (w ^ 2) ^ 2 := by ring
        _ = Real.log (n : ℝ) := by rw [hw2, Real.sq_sqrt (by linarith)]
    have hlogL_le : Real.log (Real.log (n : ℝ)) ≤ 4 * w := by
      rw [← hw4, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hw_pos]
    have hb1_le : (upperParam n : ℝ) + 1 ≤ 3 * w ^ 2 := by rw [hw2]; linarith
    calc ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
        ≤ (3 * w ^ 2) * (4 * w) / Real.log (n : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul hb1_le hlogL_le (Real.log_nonneg (by linarith)) (by positivity)) (by linarith)
      _ = (3 * w ^ 2) * (4 * w) / w ^ 4 := by rw [hw4]
      _ = 12 / w := by dsimp only [w]; field_simp [hw_pos.ne']; ring

/-- Asymptotic $(1 / 2 + o(1)) n \log n$ upper bound on $\mathbb{E}[\tau_{S^{(n)}}]$. -/
theorem upper_bound_asymptotic :
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      expectedTime (upperStrategy n).toStrategy ≤
        ENNReal.ofReal ((1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ))) ∧
    (∃ err : ℕ → ℝ,
      (err =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ n : ℕ, expectedTime (upperStrategy n).toStrategy ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + err n)) := by
  obtain ⟨ht_b, ht_L, ht_rem⟩ := tendsto_upperParam_asymptotic_terms
  let R : ℕ → ℝ := fun n ↦ ((1 + 1 / (upperParam n : ℝ)) / (1 - 1 / Real.log (n : ℝ))) *
    (1 + ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
  have hR_lim : Tendsto R atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 + 1 / (upperParam n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht_b
    have hden : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_L
    have hfac2 : Tendsto (fun n : ℕ ↦
        1 + ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht_rem
    simpa [R] using (hnum.div hden one_ne_zero).mul hfac2
  let err : ℕ → ℝ := fun n ↦
    max 0 ((expectedTime (upperStrategy n).toStrategy).toReal -
      (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ))
  have herr_all : ∀ n : ℕ, expectedTime (upperStrategy n).toStrategy ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + err n) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (expectedTime_upperStrategy_lt_top n).ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := le_max_right (0 : ℝ) ((expectedTime (upperStrategy n).toStrategy).toReal -
      (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ))
    dsimp only [err]; linarith
  have herr_o : err =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hsub : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (R n - 1)) atTop (𝓝 0) := by
        simpa using (hR_lim.sub_const 1).const_mul (1 / 2 : ℝ)
      have hmax_lim : Tendsto (fun n : ℕ ↦ max (0 : ℝ) ((1 / 2 : ℝ) * (R n - 1))) atTop (𝓝 0) :=
        by simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
        exact div_nonneg (le_max_left 0 _) (by positivity)
      · filter_upwards [eventually_upperParam_bounds] with n ⟨hL4, _, hsq, _, _⟩
        have hb1 : 1 ≤ upperParam n := by rw [upperParam_def]; exact le_max_left 1 _
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (one_le_pow₀ hb1) hsq)
        have hb_pos : (0 : ℝ) < upperParam n := Nat.cast_pos.mpr (by omega)
        have hL_pos : 0 < Real.log (n : ℝ) := by linarith
        have hη : (1 / Real.log (n : ℝ)) ∈ Ioo (0 : ℝ) 1 :=
          ⟨by positivity, (div_lt_one hL_pos).mpr (by linarith)⟩
        have hstrat : upperStrategy n = blockStrategy n (upperParam n) := by
          rw [upperStrategy_def, ite_eq_left hsq]
        have hto := toReal_expectedTime_blockStrategy_le hb1 hsq hη; rw [← hstrat] at hto
        have hlog_m : Real.log (upperBlockCount n (upperParam n) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (upperBlockCount_pos hb1 hsq))
            (by exact_mod_cast Nat.div_le_self n (upperParam n))
        have hfac_nn : 0 ≤ (((upperParam n : ℝ) + 1) * (n : ℝ)) /
            (2 * (upperParam n : ℝ) * (1 - 1 / Real.log (n : ℝ))) :=
          div_nonneg (by positivity) (mul_nonneg (by positivity) (sub_pos.mpr hη.2).le)
        have hto_R : (expectedTime (upperStrategy n).toStrategy).toReal ≤
            ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * R n := hto.trans <| by
          calc (((upperParam n : ℝ) + 1) * (n : ℝ)) /
                (2 * (upperParam n : ℝ) * (1 - 1 / Real.log (n : ℝ))) *
                (Real.log (upperBlockCount n (upperParam n) : ℝ) +
                  ((upperParam n : ℝ) + 1) * Real.log (1 / (1 / Real.log (n : ℝ))))
              ≤ (((upperParam n : ℝ) + 1) * (n : ℝ)) /
                  (2 * (upperParam n : ℝ) * (1 - 1 / Real.log (n : ℝ))) *
                  (Real.log (n : ℝ) + ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ))) := by
                rw [one_div_one_div]
                exact mul_le_mul_of_nonneg_left (add_le_add_left hlog_m _) hfac_nn
            _ = ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * R n := by
                dsimp only [R]; field_simp [hb_pos.ne', (sub_pos.mpr hη.2).ne', hL_pos.ne']
        rw [div_le_iff₀ (mul_pos hn_pos hL_pos)]
        refine max_le (mul_nonneg (le_max_left 0 _) (by positivity)) ?_
        calc (expectedTime (upperStrategy n).toStrategy).toReal -
              (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
            ≤ ((1 / 2 : ℝ) * (R n - 1)) * ((n : ℝ) * Real.log (n : ℝ)) := by linarith
          _ ≤ max 0 ((1 / 2 : ℝ) * (R n - 1)) * ((n : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right 0 _) (by positivity)
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2 hzero
      exact absurd hzero
        (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn2))).ne'
  refine ⟨fun ε hε ↦ ?_, ⟨err, herr_o, herr_all⟩⟩
  filter_upwards [herr_o.bound hε, eventually_ge_atTop (2 : ℕ)] with n hn_err hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  rw [Real.norm_of_nonneg (le_max_left 0 _),
    Real.norm_of_nonneg (mul_pos hn_pos hlog_pos).le] at hn_err
  exact (herr_all n).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- High-probability upper bound on `sampleLaw`: for every $\varepsilon > 0$ and sufficiently
large $n$, $\mathbb{P}(\tau_{S^{(n)}} > (1 / 2 + \varepsilon) n \log n) \le n^{-\varepsilon}$. -/
theorem hp_upper_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      sampleLaw.real {seq : ℕ → ℝ |
          ENNReal.ofReal ((1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ)) <
            (completionTime (upperStrategy n).toStrategy ((), seq) : ℝ≥0∞)} ≤
        (n : ℝ) ^ (-ε) := by
  obtain ⟨ht_b, ht_L, ht_rem⟩ := tendsto_upperParam_asymptotic_terms
  let E : ℕ → ℝ := fun n ↦
    1 + ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
      (1 + 2 * ε) * (1 - 1 / Real.log (n : ℝ)) * (1 + 1 / (upperParam n : ℝ))⁻¹
  have hE_lim : Tendsto E atTop (𝓝 (-2 * ε)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        1 + ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht_rem
    have h2 : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_L
    have hd : Tendsto (fun n : ℕ ↦ 1 + 1 / (upperParam n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht_b
    have h3 : Tendsto (fun n : ℕ ↦ (1 + 1 / (upperParam n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using hd.inv₀ one_ne_zero
    rw [show -2 * ε = (1 : ℝ) - (1 + 2 * ε) * 1 * 1 by ring]
    exact h1.sub (((tendsto_const_nhds (x := 1 + 2 * ε)).mul h2).mul h3)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((hE_lim.eventually (Iic_mem_nhds (by linarith : -2 * ε < -ε))).and
      eventually_upperParam_bounds)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hEn, hL4, _, hsq, _, _⟩ := hn₀ n hn
  have hb1 : 1 ≤ upperParam n := by rw [upperParam_def]; exact le_max_left 1 _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (one_le_pow₀ hb1) hsq)
  have hb_pos : (0 : ℝ) < upperParam n := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hη : (1 / Real.log (n : ℝ)) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hL_pos).mpr (by linarith)⟩
  let t_n : ℝ := (1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ)
  have htn_nn : 0 ≤ t_n := by dsimp only [t_n]; positivity
  have hstrat : upperStrategy n = blockStrategy n (upperParam n) := by
    rw [upperStrategy_def, ite_eq_left hsq]
  rw [hstrat]
  refine (tail_completionTime_blockStrategy_le hb1 hsq hη htn_nn).trans ?_
  have hlog_m : Real.log (upperBlockCount n (upperParam n) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (upperBlockCount_pos hb1 hsq))
      (by exact_mod_cast Nat.div_le_self n (upperParam n))
  have hprod_ge := mul_le_mul_of_nonneg_right
    (one_sub_mul_blockAcceptRate_le_blockSpecTheta hb1 hsq hη) htn_nn
  have hEq : Real.log (n : ℝ) + ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) -
      (1 - 1 / Real.log (n : ℝ)) * blockAcceptRate n (upperParam n) * t_n =
      Real.log (n : ℝ) * E n := by
    dsimp only [E, t_n]; rw [blockAcceptRate_def]; field_simp [hb_pos.ne', hn_pos.ne', hL_pos.ne']
  rw [Real.rpow_def_of_pos hn_pos, one_div_one_div]; refine Real.exp_le_exp.mpr ?_
  calc Real.log (upperBlockCount n (upperParam n) : ℝ) +
          ((upperParam n : ℝ) + 1) * Real.log (Real.log (n : ℝ)) -
        blockSpecTheta n (upperParam n) (1 / Real.log (n : ℝ)) * t_n
      ≤ Real.log (n : ℝ) * E n := by linarith
    _ ≤ Real.log (n : ℝ) * (-ε) := mul_le_mul_of_nonneg_left hEn hL_pos.le

private lemma dirac_prod_sampleLaw_real (s : Set (Unit × (ℕ → ℝ))) (hs : MeasurableSet s) :
    ((Measure.dirac ()).prod sampleLaw).real s = sampleLaw.real {seq : ℕ → ℝ | ((), seq) ∈ s} := by
  rw [measureReal_def, prod_dirac_unit_eq_map_prodMk sampleLaw,
    Measure.map_apply measurable_prodMk_left hs, ← measureReal_def]; rfl

/-- Product-space high-probability upper bound matching `S.ν.prod sampleLaw`. -/
theorem hp_upper_bound_prod {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let S := (upperStrategy n).toStrategy
      (S.ν.prod sampleLaw).real {z : S.Υ × (ℕ → ℝ) |
          ENNReal.ofReal ((1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ)) <
            (completionTime S z : ℝ≥0∞)} ≤ (n : ℝ) ^ (-ε) := by
  obtain ⟨n₀, hn₀⟩ := hp_upper_bound hε
  exact ⟨n₀, fun n hn ↦ (dirac_prod_sampleLaw_real _
    ((measurable_completionTime (upperStrategy n).toStrategy) measurableSet_Ioi)).trans_le
    (hn₀ n hn)⟩

end Papers.arxiv_2606_32015

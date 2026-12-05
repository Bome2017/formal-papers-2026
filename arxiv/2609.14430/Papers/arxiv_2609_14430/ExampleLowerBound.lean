module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Osekowski, "On the weighted weak-type
   constant for the dyadic square function", arXiv:2609.14430, https://arxiv.org/abs/2609.14430.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14430.ExampleConstruction
public import Papers.arxiv_2609_14430.LevyConcentration

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Basic

/-!
# Large-Deviation Square-Function Lower Bound (Lemma 2.4)

This module proves Lemma 2.4 of Adam Osękowski (`arXiv:2609.14430`, `weak_square_example.tex`,
lines 352–374): for all sufficiently large $N$,
$$w\bigl(\{x \in [0, 1) \mid S^2(f)(x) \ge N \cdot 2^{N - 2}\}\bigr)
  \ge \frac{1}{36} e^{-4} \cdot 2^N.$$

## Main declarations

* `Papers.arxiv_2609_14430.sum_xiOfBlockBits_le_sq_sum_exampleFunc`: pointwise lower bound
  $\sum_{r < 2^N} \xi_r \le S^2(f)$ on the $2^N$-fold continuation event.
* `Papers.arxiv_2609_14430.eventually_exampleWeight_squareFun_ge`: **Lemma 2.4** (with the
  sharp constant $\frac{1}{36} e^{-4}$ accounting for all $2^N + 1$ stages).
* `Papers.arxiv_2609_14430.erratum_step4_continuation_prob_ne`: exact $(2^N + 1)$-stage
  continuation probability identity and inequality against the $2^N$-th power on line 361.

## Source correspondence

* `weak_square_example.tex`, Section 2.2, Lemma 2.4 (lines 352–374) & Lemma 2.5 application
  (lines 386–396): `sum_xiOfBlockBits_le_sq_sum_exampleFunc`,
  `eventually_exampleWeight_squareFun_ge`.

## Formalization Notes

* `weak_square_example.tex`, Section 2.2, Proof of Lemma 2.4 (line 361): $\mathbb{P}(J_{2^N})$
  is written as $((1 - 4^{-N})/3)^{2^N}$ rather than $((1 - 4^{-N})/3)^{2^N + 1}$ for the
  $2^N + 1$ independent stages (Step 1 plus $2^N$ iterations in Steps 2–4); see
  `erratum_step4_continuation_prob_ne` and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib.MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_14430

/-! ### Prefix Alignment of `multiStep` and Block-Wise Square-Function Lower Bound -/

/-- Prefix of `natToBitVec M j` of length `L ≤ M` agrees with `natToBitVec L (j / 2 ^ (M - L))`.
-/
lemma take_natToBitVec_eq {M L j : ℕ} (hLM : L ≤ M) :
    (List.ofFn (natToBitVec M j)).take L = List.ofFn (natToBitVec L (j / 2 ^ (M - L))) := by
  refine List.ext_getElem (by simp [hLM]) fun i hi1 hi2 ↦ ?_
  simp only [List.length_take, List.length_ofFn, min_eq_left hLM] at hi1
  simp only [List.getElem_take, List.getElem_ofFn, natToBitVec_def, Nat.testBit_div_two_pow]
  congr 1
  omega

/-- Inside block `r` (`r < 2^N + 1`), if blocks `0, ..., r` all continue, the third coordinate
`f` of `multiStep N (2 * N * r + t) k` agrees with the single-block martingale value
`(blockEval N (blockRun N ((List.ofFn v_r).take t))).2.2`. -/
lemma multiStep_func_within_block {N : ℕ} (hN : 2 ≤ N) {w : Fin (exampleHorizon N) → Bool}
    {r t : ℕ} (hr : r < 2 ^ N + 1) (ht : t ≤ 2 * N)
    (hprev : ∀ q : ℕ, ∀ hq : q ≤ r, blockContinues N (exampleBlockOf w q (by omega))) :
    (multiEval N (multiRun N ((List.ofFn w).take (2 * N * r + t)))).2.2 =
      (blockEval N (blockRun N ((List.ofFn (exampleBlockOf w r hr)).take t))).2.2 := by
  have hpre_run : multiRun N ((List.ofFn w).take (2 * N * r)) = .running r 0 (.phase1 0) := by
    rcases multiRun_take_blocks hN (show r ≤ 2 ^ N + 1 by omega) w with
      ⟨k, hk, _, hstop, _⟩ | ⟨_, hrun⟩
    · exact False.elim (hstop (hprev k (by omega)))
    · rw [hrun]
      simp only [hr, ↓reduceIte]
  have hchunk_t : ((List.ofFn w).drop (2 * N * r)).take t =
      (List.ofFn (exampleBlockOf w r hr)).take t := by
    refine List.ext_getElem (by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        have h1 : 2 * N * r + t ≤ exampleHorizon N := by
          rw [exampleHorizon_def]; nlinarith
        omega) fun i hi1 hi2 ↦ ?_
    simp only [List.length_take, List.length_ofFn] at hi2
    have hit : i < t := (lt_min_iff.mp hi2).1
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, exampleBlockOf_def]
  have htake_split : (List.ofFn w).take (2 * N * r + t) =
      (List.ofFn w).take (2 * N * r) ++ (List.ofFn (exampleBlockOf w r hr)).take t := by
    rw [List.take_add, hchunk_t]
  rcases Nat.lt_or_eq_of_le ht with ht_lt | rfl
  · have hstep_run : multiRun N ((List.ofFn w).take (2 * N * r + t)) =
        .running r t (blockRun N ((List.ofFn (exampleBlockOf w r hr)).take t)) := by
      rw [htake_split, multiRun_def, List.foldl_append]
      change ((List.ofFn (exampleBlockOf w r hr)).take t).foldl (multiNext N)
        (multiRun N ((List.ofFn w).take (2 * N * r))) = _
      rw [hpre_run, foldl_multiNext_block_take ht_lt]
    rw [hstep_run]
    simp [multiEval_running, multiScaleTriple_def]
  · have htake_full : (List.ofFn (exampleBlockOf w r hr)).take (2 * N) =
        List.ofFn (exampleBlockOf w r hr) :=
      List.take_of_length_le (by simp)
    have hcurr : blockContinues N (exampleBlockOf w r hr) := hprev r le_rfl
    have hstep_full : multiRun N ((List.ofFn w).take (2 * N * r + 2 * N)) =
        if r < 2 ^ N then .running (r + 1) 0 (.phase1 0) else .preFinal := by
      rw [htake_split, htake_full, multiRun_def, List.foldl_append]
      change (List.ofFn (exampleBlockOf w r hr)).foldl (multiNext N)
        (multiRun N ((List.ofFn w).take (2 * N * r))) = _
      rw [hpre_run, foldl_multiNext_block hN r]
      dsimp only
      rw [blockContinues_def] at hcurr
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcurr h]
    obtain ⟨n, hn, hv⟩ := (blockEval_prod_ne_one_iff hN (exampleBlockOf w r hr)).mp hcurr
    simp only [Finset.mem_Icc] at hn
    obtain ⟨_, _, _, htarget⟩ := blockRun_take_of_isContinueStage hN hn.1 hn.2 hv
    rw [hstep_full, htake_full, htarget]
    split_ifs <;>
      simp [multiEval_running, multiEval_preFinal, multiScaleTriple_def,
        blockEval_phase1, blockEval_absorbed, blockTarget_def, seqY_zero]

/-- Pointwise square-function lower bound on the `2^N`-stage continuation event: if
`w : Fin (exampleHorizon N) → Bool` continues on every block `r < 2^N + 1`, then
$$\sum_{r < 2^N} \xi(\text{block}_r(w)) \le S^2(f)(x)$$
for every $x \in [0, 1)$ with
`natToBitVec (exampleHorizon N) (unitDyadicIdx (exampleHorizon N) x) = w`. -/
theorem sum_xiOfBlockBits_le_sq_sum_exampleFunc {N : ℕ} (hN : 2 ≤ N)
    {w : Fin (exampleHorizon N) → Bool}
    (hall : ∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr))
    {x : ℝ} (hx : x ∈ unitIntervalIco)
    (hwx : natToBitVec (exampleHorizon N) (unitDyadicIdx (exampleHorizon N) x) = w) :
    ∑ r : Fin (2 ^ N),
        (xiOfBlockBits N (exampleBlockOf w r.1 (Nat.lt_succ_of_lt r.2)) : ℝ) ≤
      (uncenteredDyadicSquareFunction1D (exampleFunc N) x) ^ 2 := by
  let M := exampleHorizon N
  let fStep : ℕ → ℕ → ℝ := fun n j ↦ (multiStep N n j).2.2
  have hf_eq : exampleFunc N = dyadicStepEval fStep M := rfl
  have hf_mg : IsDyadicStepMartingale fStep :=
    (isDyadicStepMartingale_prod_iff.mp
      (isDyadicStepMartingale_prod_iff.mp (isDyadicStepMartingale_multiStep hN)).2).2
  rw [hf_eq, uncenteredDyadicSquareFunction1D_dyadicStepEval hf_mg M x,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have hval_at : ∀ m ≤ M,
      dyadicStepEval fStep m x = (multiEval N (multiRun N ((List.ofFn w).take m))).2.2 := by
    intro m hm
    rw [dyadicStepEval_of_mem _ _ hx]
    dsimp only [fStep]
    rw [multiStep_def, dyadicPathBits_eq_list_ofFn]
    have hidx_div : unitDyadicIdx m x = unitDyadicIdx M x / 2 ^ (M - m) := by
      have heq : M = m + (M - m) := by omega
      have hstep : ∀ d k : ℕ, unitDyadicIdx (k + d) x / 2 ^ d = unitDyadicIdx k x := by
        intro d
        induction d with
        | zero => intro k; simp
        | succ d ihd =>
          intro k
          rw [← add_assoc, unitDyadicIdx_succ hx, pow_succ', ← Nat.div_div_eq_div_mul]
          have h2 : (2 * unitDyadicIdx (k + d) x + (if unitDyadicBit (k + d) x then 1 else 0)) / 2 =
              unitDyadicIdx (k + d) x := by
            cases unitDyadicBit (k + d) x <;> simp; omega
          rw [h2, ihd k]
      calc unitDyadicIdx m x
          = unitDyadicIdx (m + (M - m)) x / 2 ^ (M - m) := (hstep (M - m) m).symm
        _ = unitDyadicIdx M x / 2 ^ (M - m) := by rw [← heq]
    rw [hidx_div, ← take_natToBitVec_eq hm, hwx]
  have hblock_le : ∀ r : Fin (2 ^ N),
      (xiOfBlockBits N (exampleBlockOf w r.1 (Nat.lt_succ_of_lt r.2)) : ℝ) ≤
        ∑ t ∈ Finset.range (2 * N),
          (dyadicStepEval fStep (2 * N * r.1 + t + 1) x -
            dyadicStepEval fStep (2 * N * r.1 + t) x) ^ 2 := by
    intro r
    have hr_succ : r.1 < 2 ^ N + 1 := Nat.lt_succ_of_lt r.2
    calc (xiOfBlockBits N (exampleBlockOf w r.1 hr_succ) : ℝ)
        ≤ ∑ t ∈ Finset.range (2 * N),
            ((blockEval N
                (blockRun N ((List.ofFn (exampleBlockOf w r.1 hr_succ)).take (t + 1)))).2.2 -
             (blockEval N
                (blockRun N ((List.ofFn (exampleBlockOf w r.1 hr_succ)).take t))).2.2) ^ 2 :=
          xiOfBlockBits_le_block_sq_sum hN (exampleBlockOf w r.1 hr_succ)
      _ = ∑ t ∈ Finset.range (2 * N),
            (dyadicStepEval fStep (2 * N * r.1 + t + 1) x -
              dyadicStepEval fStep (2 * N * r.1 + t) x) ^ 2 := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht_lt := Finset.mem_range.mp ht
          have hm1 : 2 * N * r.1 + t + 1 ≤ M := by
            dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2]
          have hm0 : 2 * N * r.1 + t ≤ M := by omega
          rw [hval_at _ hm1, hval_at _ hm0,
            show 2 * N * r.1 + t + 1 = 2 * N * r.1 + (t + 1) by ring,
            multiStep_func_within_block hN hr_succ (by omega)
              (fun q hq ↦ hall q (lt_of_le_of_lt hq hr_succ)),
            multiStep_func_within_block hN hr_succ (by omega)
              (fun q hq ↦ hall q (lt_of_le_of_lt hq hr_succ))]
  have hblocks_sum :
      (∑ r : Fin (2 ^ N),
        ∑ t ∈ Finset.range (2 * N),
          (dyadicStepEval fStep (2 * N * r.1 + t + 1) x -
            dyadicStepEval fStep (2 * N * r.1 + t) x) ^ 2) ≤
      ∑ m ∈ Finset.range M,
        (dyadicStepEval fStep (m + 1) x - dyadicStepEval fStep m x) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (f := fun r ↦
      ∑ t ∈ Finset.range (2 * N),
        (dyadicStepEval fStep (2 * N * r + t + 1) x -
          dyadicStepEval fStep (2 * N * r + t) x) ^ 2)]
    have hfold : ∀ K : ℕ,
        (∑ r ∈ Finset.range K,
          ∑ t ∈ Finset.range (2 * N),
            (dyadicStepEval fStep (2 * N * r + t + 1) x -
              dyadicStepEval fStep (2 * N * r + t) x) ^ 2) =
        ∑ m ∈ Finset.range (K * (2 * N)),
          (dyadicStepEval fStep (m + 1) x - dyadicStepEval fStep m x) ^ 2 := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih,
          show (K + 1) * (2 * N) = K * (2 * N) + 2 * N by ring, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [mul_comm K (2 * N)]
    rw [hfold (2 ^ N)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by dsimp only [M]; rw [exampleHorizon_def]; nlinarith))
      (fun _ _ _ ↦ sq_nonneg _)
  calc ∑ r : Fin (2 ^ N),
        (xiOfBlockBits N (exampleBlockOf w r.1 (Nat.lt_succ_of_lt r.2)) : ℝ)
      ≤ ∑ r : Fin (2 ^ N),
          ∑ t ∈ Finset.range (2 * N),
            (dyadicStepEval fStep (2 * N * r.1 + t + 1) x -
              dyadicStepEval fStep (2 * N * r.1 + t) x) ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ hblock_le r
    _ ≤ ∑ m ∈ Finset.range M,
          (dyadicStepEval fStep (m + 1) x - dyadicStepEval fStep m x) ^ 2 := hblocks_sum
    _ ≤ (dyadicStepEval fStep 0 x) ^ 2 +
          ∑ m ∈ Finset.range M,
            (dyadicStepEval fStep (m + 1) x - dyadicStepEval fStep m x) ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)

/-! ### Finite Conditional Product Space and Lemma 2.4 -/

/-- Exact weight integral on any `M`-bit cylinder set `S ⊆ (Fin M → Bool)` (`M = exampleHorizon N`).
-/
theorem weightMeasure_cylinder_eq {N : ℕ}
    (S : Finset (Fin (exampleHorizon N) → Bool)) :
    weightMeasure volume (exampleWeight N)
        {x ∈ unitIntervalIco |
          natToBitVec (exampleHorizon N) (unitDyadicIdx (exampleHorizon N) x) ∈ S} =
      (1 / (2 : ℝ) ^ (exampleHorizon N)) *
        ∑ w ∈ S, (multiEval N (multiRun N (List.ofFn w))).1 := by
  let M := exampleHorizon N
  let E := {x ∈ unitIntervalIco | natToBitVec M (unitDyadicIdx M x) ∈ S}
  have hpart : E = ⋃ j ∈ S.image (fun w ↦ ((finTwoPowEquivBitVec M).symm w).1),
      dyadicInterval1D (M : ℤ) (j : ℤ) := by
    ext x
    simp only [E, Set.mem_ofPred_eq, Finset.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hx, hwS⟩
      refine ⟨unitDyadicIdx M x, ⟨natToBitVec M (unitDyadicIdx M x), hwS, ?_⟩,
        mem_dyadicInterval1D_unitDyadicIdx hx⟩
      have h1 : (finTwoPowEquivBitVec M).symm (natToBitVec M (unitDyadicIdx M x)) =
          ⟨unitDyadicIdx M x, unitDyadicIdx_lt_two_pow hx⟩ :=
        (finTwoPowEquivBitVec M).symm_apply_apply ⟨unitDyadicIdx M x, unitDyadicIdx_lt_two_pow hx⟩
      exact congrArg Fin.val h1
    · rintro ⟨j, ⟨w, hwS, rfl⟩, hxj⟩
      have hj_lt := ((finTwoPowEquivBitVec M).symm w).2
      have hxI := subset_unitIntervalIco_of_mem_dyadicGen1D
        (mem_dyadicGen1D_iff.mpr ⟨_, hj_lt, rfl⟩) hxj
      refine ⟨hxI, ?_⟩
      rw [unitDyadicIdx_eq_of_mem hj_lt hxj]
      have h1 : natToBitVec M ((finTwoPowEquivBitVec M).symm w).1 = w :=
        (finTwoPowEquivBitVec M).apply_symm_apply w
      rwa [h1]
  have hdisj : (↑(S.image (fun w ↦ ((finTwoPowEquivBitVec M).symm w).1)) : Set ℕ).PairwiseDisjoint
      (fun j ↦ dyadicInterval1D (M : ℤ) (j : ℤ)) := fun _ _ _ _ hne ↦
    disjoint_dyadicInterval1D_of_ne (Int.ofNat_inj.not.mpr hne)
  have hmeas : ∀ j ∈ S.image (fun w ↦ ((finTwoPowEquivBitVec M).symm w).1),
      MeasurableSet (dyadicInterval1D (M : ℤ) (j : ℤ)) := fun _ _ ↦
    measurableSet_dyadicInterval1D _ _
  rw [weightMeasure_apply]
  change ∫ x in E, exampleWeight N x ∂volume = _
  rw [exampleWeight_def, hpart, integral_biUnion_finset _ hmeas hdisj
    (fun j _ ↦ (integrableOn_dyadicStepEval _ M).mono_set
      (by
        rw [unitIntervalIco_def]
        exact dyadicInterval1D_subset_Ico (Int.natCast_nonneg j)
          (by exact_mod_cast (Finset.mem_image.mp ‹_›).choose_spec.2 ▸
            ((finTwoPowEquivBitVec M).symm _).2)))]
  rw [Finset.sum_image (fun w₁ _ w₂ _ h ↦
      (finTwoPowEquivBitVec M).symm.injective (Fin.ext h))]
  have hterm :
      (∑ w ∈ S, ∫ x in dyadicInterval1D (M : ℤ) (((finTwoPowEquivBitVec M).symm w).1 : ℤ),
        dyadicStepEval (fun n j ↦ (multiStep N n j).1) M x ∂volume) =
      ∑ w ∈ S, (1 / (2 : ℝ) ^ M) * (multiEval N (multiRun N (List.ofFn w))).1 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hj_lt := ((finTwoPowEquivBitVec M).symm w).2
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _)
        (fun _ hx ↦ dyadicStepEval_of_mem_dyadicInterval1D _ hj_lt hx),
      setIntegral_const, smul_eq_mul, volume_real_dyadicInterval1D, zpow_neg, zpow_natCast, one_div]
    congr 1
    rw [multiStep_def, dyadicPathBits_eq_list_ofFn]
    have hvec : natToBitVec M ((finTwoPowEquivBitVec M).symm w).1 = w :=
      (finTwoPowEquivBitVec M).apply_symm_apply w
    rw [hvec]
  rw [hterm, ← Finset.mul_sum]

/-- Asymptotic factor `(1 - 4^{-N}) ^ (2^N + 1) ≥ 1 / 2` for sufficiently large `N` (Bernoulli). -/
lemma eventually_one_sub_inv_four_pow_ge_half :
    ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ≤ (1 - (4 : ℝ)⁻¹ ^ N) ^ (2 ^ N + 1) := by
  have hlim :
      Tendsto (fun N : ℕ ↦ (1 : ℝ) - ((2 ^ N + 1 : ℕ) : ℝ) * (4 : ℝ)⁻¹ ^ N) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun N : ℕ ↦ (4 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hrewrite : (fun N : ℕ ↦ (1 : ℝ) - ((2 ^ N + 1 : ℕ) : ℝ) * (4 : ℝ)⁻¹ ^ N) =
        fun N : ℕ ↦ 1 - ((2 : ℝ)⁻¹ ^ N + (4 : ℝ)⁻¹ ^ N) := by
      ext N
      push_cast
      have h4 : (4 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N := by
        rw [← mul_pow]; norm_num
      have h24 : (2 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N) = (2 : ℝ)⁻¹ ^ N := by
        have hmul : (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
        calc (2 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ N)
            = ((2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ N := by ring
          _ = (2 : ℝ)⁻¹ ^ N := by rw [hmul, one_mul]
      rw [h4]
      linarith
    rw [hrewrite]
    simpa using tendsto_const_nhds.sub (h1.add h2)
  filter_upwards [hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN
  have hle1 : (4 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbern :
      1 + ((2 ^ N + 1 : ℕ) : ℝ) * (-((4 : ℝ)⁻¹ ^ N)) ≤
        (1 + (-((4 : ℝ)⁻¹ ^ N))) ^ (2 ^ N + 1) :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((4 : ℝ)⁻¹ ^ N)) (2 ^ N + 1)
  have h1 : 1 + ((2 ^ N + 1 : ℕ) : ℝ) * (-((4 : ℝ)⁻¹ ^ N)) =
      1 - ((2 ^ N + 1 : ℕ) : ℝ) * (4 : ℝ)⁻¹ ^ N := by ring
  have h2 : (1 + (-((4 : ℝ)⁻¹ ^ N))) ^ (2 ^ N + 1) =
      (1 - (4 : ℝ)⁻¹ ^ N) ^ (2 ^ N + 1) := by ring
  linarith

/-- Asymptotic factor `((1 + α_N) / (3 α_N)) ^ (2^N) ≥ exp(-4) / 2` for sufficiently large `N`. -/
lemma eventually_scale_div_three_pow_ge :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-4) / 2 ≤ ((1 + alphaParam N) / (3 * alphaParam N)) ^ (2 ^ N) := by
  have hexp : Tendsto (fun N : ℕ ↦ (1 + (-4 : ℝ) / ((2 ^ N : ℕ) : ℝ)) ^ (2 ^ N))
      atTop (𝓝 (Real.exp (-4))) :=
    (Real.tendsto_one_add_div_pow_exp (-4)).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhalf_lt : Real.exp (-4) / 2 < Real.exp (-4) := by
    have := Real.exp_pos (-4)
    linarith
  filter_upwards [eventually_ge_atTop 4, hexp.eventually (lt_mem_nhds hhalf_lt)] with N hN hlt
  have hN2 : 2 ≤ N := by omega
  have ha_lo : 1 / 2 < alphaParam N := half_lt_alphaParam hN2
  have ha_hi : alphaParam N < 1 / 2 + 3 * ((2 : ℝ) ^ N)⁻¹ := by
    simpa [inv_pow] using alphaParam_lt_half_add hN2
  have ha_pos : 0 < alphaParam N := alphaParam_pos N
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ N := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hbase_nn : 0 ≤ 1 + (-4 : ℝ) / ((2 ^ N : ℕ) : ℝ) := by
    push_cast
    rw [div_eq_mul_inv, neg_mul]
    have hinv_le : ((2 : ℝ) ^ N)⁻¹ ≤ 1 / 16 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 16) h16
      linarith
    linarith
  have hbase_le : 1 + (-4 : ℝ) / ((2 ^ N : ℕ) : ℝ) ≤ (1 + alphaParam N) / (3 * alphaParam N) := by
    push_cast
    rw [le_div_iff₀ (by positivity), div_eq_mul_inv, neg_mul]
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hinv_nn : 0 ≤ ((2 : ℝ) ^ N)⁻¹ := by positivity
    have hmul_inv : (2 : ℝ) ^ N * ((2 : ℝ) ^ N)⁻¹ = 1 := mul_inv_cancel₀ h2N_pos.ne'
    nlinarith
  calc Real.exp (-4) / 2
      ≤ (1 + (-4 : ℝ) / ((2 ^ N : ℕ) : ℝ)) ^ (2 ^ N) := hlt.le
    _ ≤ ((1 + alphaParam N) / (3 * alphaParam N)) ^ (2 ^ N) :=
        pow_le_pow_left₀ hbase_nn hbase_le (2 ^ N)

private noncomputable def continueBlockFinset (N : ℕ) : Finset (Fin (2 * N) → Bool) := by
  classical
  exact Finset.univ.filter fun v ↦ blockContinues N v

private abbrev ContBlock (N : ℕ) := {v : Fin (2 * N) → Bool // blockContinues N v}

private noncomputable def blockXiVal (N : ℕ) (v : ContBlock N) : ℝ :=
  (xiOfBlockBits N v.1 : ℝ)

private noncomputable def goodBlockSeqFinset (N : ℕ) :
    Finset (Fin (2 ^ N) → ContBlock N) := by
  classical
  exact Finset.univ.filter fun ω ↦
    (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤ ∑ r : Fin (2 ^ N), blockXiVal N (ω r)

private noncomputable def goodHorizonFinset (N : ℕ) : Finset (Fin (exampleHorizon N) → Bool) := by
  classical
  exact Finset.univ.filter fun w ↦
    (∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr)) ∧
    (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤
      ∑ r : Fin (2 ^ N),
        (xiOfBlockBits N (exampleBlockOf w r.1 (Nat.lt_succ_of_lt r.2)) : ℝ)

private noncomputable def singleBlockLaw (N : ℕ) : Measure (ContBlock N) :=
  (((continueBlockFinset N).card : ℝ≥0∞)⁻¹) • Measure.count

private lemma sum_good_cylinder_weight_eq {N : ℕ} (hN : 2 ≤ N) :
    (∑ w ∈ goodHorizonFinset N, (multiEval N (multiRun N (List.ofFn w))).1) =
      2 * ((exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)) *
        (((goodBlockSeqFinset N).card : ℝ) * ((continueBlockFinset N).card : ℝ)) := by
  classical
  let M := exampleHorizon N
  let eqvTop : (Fin M → Bool) ≃ ((Fin (2 ^ N + 1) → Fin (2 * N) → Bool) × Bool) :=
    { toFun := fun w ↦
        (fun r i ↦ w ⟨2 * N * r.1 + i.1, by
            dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩,
         exampleFinalBit w)
      invFun := fun ⟨pre, fb⟩ idx ↦
        if hlt : idx.1 < 2 * N * (2 ^ N + 1) then
          pre ⟨idx.1 / (2 * N), Nat.div_lt_of_lt_mul hlt⟩
              ⟨idx.1 % (2 * N), Nat.mod_lt _ (by omega)⟩
        else fb
      left_inv := fun w ↦ by
        ext idx
        simp only [exampleFinalBit_def]
        split_ifs with hlt
        · congr 1; ext; simp only [Nat.div_add_mod]
        · have hidx : idx.1 < 2 * N * (2 ^ N + 1) + 1 := idx.2
          have heq : idx.1 = 2 * N * (2 ^ N + 1) := by omega
          congr 1; exact Fin.ext heq.symm
      right_inv := fun ⟨pre, fb⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext r i
          have h1 : 2 * N * r.1 + i.1 < 2 * N * (2 ^ N + 1) := by nlinarith [r.2, i.2]
          simp only [h1, ↓reduceDIte]
          have hq : (2 * N * r.1 + i.1) / (2 * N) = r.1 := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]
          have hr : (2 * N * r.1 + i.1) % (2 * N) = i.1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
          congr 1
          · exact Fin.ext hq
          · exact Fin.ext hr
        · simp only [exampleFinalBit_def]
          have h1 : ¬ (2 * N * (2 ^ N + 1) < 2 * N * (2 ^ N + 1)) := lt_irrefl _
          simp only [h1, ↓reduceDIte] }
  let Pblocks := Finset.univ.filter fun pre : Fin (2 ^ N + 1) → Fin (2 * N) → Bool ↦
    (∀ r : Fin (2 ^ N + 1), pre r ∈ continueBlockFinset N) ∧
    (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤
      ∑ r : Fin (2 ^ N), (xiOfBlockBits N (pre ⟨r.1, by linarith [r.2]⟩) : ℝ)
  let W0 : ℝ := (exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)
  have hsum_Sgood :
      (∑ w ∈ goodHorizonFinset N, (multiEval N (multiRun N (List.ofFn w))).1) =
        2 * W0 * (Pblocks.card : ℝ) := by
    rw [← Finset.univ_inter (goodHorizonFinset N), ← Finset.sum_ite_mem]
    have hrew := Fintype.sum_equiv eqvTop
      (fun w : Fin M → Bool ↦
        if w ∈ goodHorizonFinset N then (multiEval N (multiRun N (List.ofFn w))).1 else 0)
      (fun t : (Fin (2 ^ N + 1) → Fin (2 * N) → Bool) × Bool ↦
        (if t.1 ∈ Pblocks then (1 : ℝ) else 0) *
        (if t.2 then (finalRight N).1 else (finalLeft N).1))
      (fun w ↦ by
        simp only [eqvTop, Equiv.coe_fn_mk, goodHorizonFinset, Pblocks, continueBlockFinset,
          Finset.mem_filter, Finset.mem_univ, true_and]
        have heq_cond :
            ((∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr)) ∧
              (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤
                ∑ r : Fin (2 ^ N),
                  (xiOfBlockBits N (exampleBlockOf w r.1 (Nat.lt_succ_of_lt r.2)) : ℝ)) ↔
            ((∀ r : Fin (2 ^ N + 1), blockContinues N
                (fun i ↦ w ⟨2 * N * r.1 + i.1, by
                  dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩)) ∧
              (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤
                ∑ r : Fin (2 ^ N), (xiOfBlockBits N
                  (fun i ↦ w ⟨2 * N * r.1 + i.1, by
                    dsimp only [M]; rw [exampleHorizon_def]; nlinarith [r.2, i.2]⟩) : ℝ)) :=
          ⟨fun ⟨h1, h2⟩ ↦ ⟨fun r ↦ h1 r.1 r.2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun r hr ↦ h1 ⟨r, hr⟩, h2⟩⟩
        by_cases hc : (∀ r : ℕ, ∀ hr : r < 2 ^ N + 1, blockContinues N (exampleBlockOf w r hr)) ∧
            (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤
              ∑ r : Fin (2 ^ N),
                (xiOfBlockBits N (exampleBlockOf w r.1 (Nat.lt_succ_of_lt r.2)) : ℝ)
        · have hc' := heq_cond.mp hc
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
            ite_eq_left_iff.mpr fun h ↦ absurd hc' h, one_mul]
          rcases multiRun_ofFn_horizon hN w with ⟨k, hk, _, hstop, _⟩ | ⟨_, hrun⟩
          · exact False.elim (hstop (hc.1 k (by omega)))
          · rcases Bool.eq_false_or_eq_true (exampleFinalBit w) with hfb | hfb <;>
              simp [hrun, hfb, multiEval_finalAbs]
        · have hc' : ¬ _ := fun h ↦ hc (heq_cond.mpr h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
            ite_eq_right_iff.mpr fun h ↦ absurd h hc', zero_mul])
    rw [hrew, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← mul_add, ← Finset.sum_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfl_fr : (finalRight N).1 + (finalLeft N).1 = 2 * W0 := by
      rw [finalRight_def, finalLeft_def]
      dsimp only [W0]; ring
    rw [hfl_fr]
    ring
  have hPblocks_card :
      (Pblocks.card : ℝ) =
        ((goodBlockSeqFinset N).card : ℝ) * ((continueBlockFinset N).card : ℝ) := by
    let eqvP : {pre : Fin (2 ^ N + 1) → Fin (2 * N) → Bool // pre ∈ Pblocks} ≃
        ({ω : Fin (2 ^ N) → ContBlock N // ω ∈ goodBlockSeqFinset N} × ContBlock N) :=
      { toFun := fun ⟨pre, hpre⟩ ↦
          (⟨fun r ↦ ⟨pre ⟨r.1, by linarith [r.2]⟩,
              (Finset.mem_filter.mp ((Finset.mem_filter.mp hpre).2.1 ⟨r.1, by linarith [r.2]⟩)).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpre).2.2⟩⟩,
           ⟨pre ⟨2 ^ N, by linarith⟩,
            (Finset.mem_filter.mp ((Finset.mem_filter.mp hpre).2.1 ⟨2 ^ N, by linarith⟩)).2⟩)
        invFun := fun ⟨⟨ω, hω⟩, last⟩ ↦
          ⟨fun r ↦ if hr : r.1 < 2 ^ N then (ω ⟨r.1, hr⟩).1 else last.1,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             fun r ↦ by
               dsimp only [continueBlockFinset]
               rw [Finset.mem_filter]
               refine ⟨Finset.mem_univ _, ?_⟩
               split_ifs with hr
               · exact (ω ⟨r.1, hr⟩).2
               · exact last.2,
             by
               have hsum : (∑ r : Fin (2 ^ N),
                   (xiOfBlockBits N (if hr : r.1 < 2 ^ N then (ω ⟨r.1, hr⟩).1 else last.1) : ℝ)) =
                   ∑ r : Fin (2 ^ N), blockXiVal N (ω r) :=
                 Finset.sum_congr rfl fun r _ ↦ by simp [blockXiVal, r.2]
               rw [hsum]
               exact (Finset.mem_filter.mp hω).2⟩⟩
        left_inv := fun ⟨pre, _⟩ ↦ by
          ext r
          dsimp only
          split_ifs with hr
          · rfl
          · have heq : r.1 = 2 ^ N := by have := r.2; omega
            congr 1; exact Fin.ext heq.symm
        right_inv := fun ⟨⟨ω, _⟩, last⟩ ↦ by
          refine Prod.ext ?_ ?_
          · ext r
            simp [r.2]
          · ext
            simp }
    have hc := Fintype.card_congr eqvP
    simp only [Fintype.card_coe, Fintype.card_prod] at hc
    have hΩ_card : Fintype.card (ContBlock N) = (continueBlockFinset N).card := by
      dsimp only [ContBlock, continueBlockFinset]
      rw [Fintype.card_subtype]
    rw [hΩ_card] at hc
    exact_mod_cast hc
  rw [hsum_Sgood, hPblocks_card]

private lemma continueBlockFinset_prob_and_pos {N : ℕ} (hN : 2 ≤ N) :
    ((continueBlockFinset N).card : ℝ) / (2 : ℝ) ^ (2 * N) = (1 - (4 : ℝ)⁻¹ ^ N) / 3 ∧
      0 < (continueBlockFinset N).card := by
  have hC_prob :
      ((continueBlockFinset N).card : ℝ) / (2 : ℝ) ^ (2 * N) = (1 - (4 : ℝ)⁻¹ ^ N) / 3 := by
    simp only [continueBlockFinset, blockContinues_def]
    exact singleBlock_continue_prob hN
  refine ⟨hC_prob, ?_⟩
  have h4 : (4 : ℝ)⁻¹ ^ N < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpos : (0 : ℝ) < ((continueBlockFinset N).card : ℝ) / (2 : ℝ) ^ (2 * N) := by linarith
  exact Nat.cast_pos.mp (pos_of_mul_pos_left hpos (by positivity))

private lemma isProbabilityMeasure_singleBlockLaw {N : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (singleBlockLaw N) := by
  classical
  obtain ⟨_, hC_pos⟩ := continueBlockFinset_prob_and_pos hN
  have hΩ_card : Fintype.card (ContBlock N) = (continueBlockFinset N).card := by
    dsimp only [ContBlock, continueBlockFinset]; rw [Fintype.card_subtype]
  have hΩ_ne : ((continueBlockFinset N).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  refine ⟨?_⟩
  simp only [singleBlockLaw, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, hΩ_card]
  exact ENNReal.inv_mul_cancel hΩ_ne (ENNReal.natCast_ne_top _)

private lemma hasOsekowskiXiLaw_blockXiVal {N : ℕ} (hN : 2 ≤ N) :
    HasOsekowskiXiLaw N (singleBlockLaw N) (blockXiVal N) := by
  classical
  have := isProbabilityMeasure_singleBlockLaw hN
  obtain ⟨hC_prob, hC_pos⟩ := continueBlockFinset_prob_and_pos hN
  rw [hasOsekowskiXiLaw_iff_map_eq (by omega : 1 ≤ N)]
  refine ⟨(measurable_of_countable (blockXiVal N)).aemeasurable, Measure.ext (α := ℝ) fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable (blockXiVal N)) hs,
    osekowskiXiMeasure_def, singleBlockLaw, smul_apply, smul_eq_mul]
  have hcard_n : ∀ n ∈ Finset.Icc 1 N,
      (Finset.univ.filter fun x : ContBlock N ↦ blockXiVal N x = (4 : ℝ) ^ (n - 1)).card =
        2 ^ (2 * N - 2 * n) := by
    intro n hn
    have hn_le := Finset.mem_Icc.mp hn
    have hbij :
        (Finset.univ.filter fun x : ContBlock N ↦ blockXiVal N x = (4 : ℝ) ^ (n - 1)) ≃
          (Finset.univ.filter fun v : Fin (2 * N) → Bool ↦ isContinueStage N v n) :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have hx := (Finset.mem_filter.mp x.2).2
          dsimp only [blockXiVal] at hx
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot
          have hval : xiOfBlockBits N x.1.1 = 0 ∨
              ∃ m ∈ Finset.Icc 1 N, m ≠ n ∧ xiOfBlockBits N x.1.1 = 4 ^ (m - 1) := by
            by_cases hex : ∃ m ∈ Finset.Icc 1 N, isContinueStage N x.1.1 m
            · obtain ⟨m, hm, hvm⟩ := hex
              right
              refine ⟨m, hm, fun hmn ↦ hnot (hmn ▸ hvm), ?_⟩
              rw [xiOfBlockBits_def, Finset.sum_eq_single m
                (fun k hk hkm ↦ by
                  have hk_not : ¬ isContinueStage N x.1.1 k := fun hvk ↦
                    hkm (isContinueStage_inj hk hm hvk hvm)
                  simp [hk_not])
                (fun h ↦ False.elim (h hm))]
              simp [hvm]
            · left
              push Not at hex
              exact xiOfBlockBits_eq_zero hex
          rcases hval with h0 | ⟨m, hm, hmn, hmval⟩
          · rw [h0] at hx
            exact absurd hx.symm (by positivity)
          · have heq_nat : (4 : ℕ) ^ (m - 1) = 4 ^ (n - 1) := by
              rw [hmval] at hx; exact_mod_cast hx
            have heq_pow := Nat.pow_right_injective (by norm_num : 1 < 4) heq_nat
            have hm_le := Finset.mem_Icc.mp hm
            omega⟩
        invFun := fun v ↦ ⟨⟨v.1, (blockEval_prod_ne_one_iff hN v.1).mpr
            ⟨n, hn, (Finset.mem_filter.mp v.2).2⟩⟩,
          by
            have hv2 := (Finset.mem_filter.mp v.2).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only [blockXiVal]
            have hxi : xiOfBlockBits N v.1 = 4 ^ (n - 1) := by
              rw [xiOfBlockBits_def, Finset.sum_eq_single n
                (fun k hk hkn ↦ by
                  have hk_not : ¬ isContinueStage N v.1 k := fun hvk ↦
                    hkn (isContinueStage_inj hk hn hvk hv2)
                  simp [hk_not])
                (fun h ↦ False.elim (h hn))]
              simp [hv2]
            rw [hxi]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_coe,
      card_isContinueStage hn_le.1 hn_le.2]
  have hterm_eq : ∀ n ∈ Finset.Icc 1 N,
      (((continueBlockFinset N).card : ℝ≥0∞)⁻¹) *
        Measure.count {x : ContBlock N | blockXiVal N x = (4 : ℝ) ^ (n - 1)} =
      ENNReal.ofReal (osekowskiXiProb N n) := by
    intro n hn
    rw [Measure.count_apply_finite _ (Set.toFinite _)]
    trans (((continueBlockFinset N).card : ℝ≥0∞)⁻¹) * ((2 ^ (2 * N - 2 * n) : ℕ) : ℝ≥0∞)
    · congr 2
      convert hcard_n n hn using 2
      ext x; simp
    · rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hC_pos), Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      have hC_eq :
          ((continueBlockFinset N).card : ℝ) =
            ((1 - (4 : ℝ)⁻¹ ^ N) / 3) * (2 : ℝ) ^ (2 * N) := by
        have hp := hC_prob
        rw [div_eq_iff (by positivity)] at hp
        exact hp
      rw [hC_eq, osekowskiXiProb_def]
      simp only [Finset.mem_Icc] at hn
      have hsplit : (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (2 * N - 2 * n) * (4 : ℝ) ^ n := by
        have heq : 2 * N = (2 * N - 2 * n) + 2 * n := by omega
        nth_rw 1 [heq]
        rw [pow_add, pow_mul]
        norm_num
      rw [hsplit]
      have h2_ne : (2 : ℝ) ^ (2 * N - 2 * n) ≠ 0 := by positivity
      have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
      have h1m_ne : 1 - (4 : ℝ)⁻¹ ^ N ≠ 0 := by
        have : (4 : ℝ)⁻¹ ^ N < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith
      rw [inv_pow]
      field_simp [h2_ne, h4_ne, h1m_ne]
      rw [← mul_pow, mul_one_div_cancel (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_div]
  have hpre_eq : blockXiVal N ⁻¹' s =
      ⋃ n ∈ (Finset.Icc 1 N).filter (fun n ↦ (4 : ℝ) ^ (n - 1) ∈ s),
        {x : ContBlock N | blockXiVal N x = (4 : ℝ) ^ (n - 1)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hxs
      obtain ⟨n, hn, hvn⟩ := (blockEval_prod_ne_one_iff hN x.1).mp x.2
      have hxi : blockXiVal N x = (4 : ℝ) ^ (n - 1) := by
        simp only [blockXiVal, xiOfBlockBits_def]
        rw [Finset.sum_eq_single n
          (fun k hk hkn ↦ by
            have hk_not : ¬ isContinueStage N x.1 k := fun hvk ↦
              hkn (isContinueStage_inj hk hn hvk hvn)
            simp [hk_not])
          (fun h ↦ False.elim (h hn))]
        simp [hvn]
      exact ⟨n, ⟨hn, hxi ▸ hxs⟩, hxi⟩
    · rintro ⟨n, ⟨_, hns⟩, hxi⟩
      rwa [hxi]
  have hdisj :
      ((↑((Finset.Icc 1 N).filter (fun n ↦ (4 : ℝ) ^ (n - 1) ∈ s)) : Set ℕ)).PairwiseDisjoint
        (fun n ↦ {x : ContBlock N | blockXiVal N x = (4 : ℝ) ^ (n - 1)}) := by
    intro m hm n hn hmn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hm hn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    simp only [Set.mem_ofPred_eq] at hxm hxn
    have heq : ((4 : ℝ) ^ (m - 1)) = (4 : ℝ) ^ (n - 1) := hxm.symm.trans hxn
    have heq_nat : (4 : ℕ) ^ (m - 1) = 4 ^ (n - 1) := by exact_mod_cast heq
    have := Nat.pow_right_injective (by norm_num : 1 < 4) heq_nat
    omega
  have hsum_meas_eval : ∀ (I : Finset ℕ) (f : ℕ → Measure ℝ),
      (∑ n ∈ I, f n) s = ∑ n ∈ I, f n s := fun I f ↦
    Finset.induction_on I (by simp) (fun a I ha ih ↦ by simp [Finset.sum_insert ha, ih])
  rw [hpre_eq, measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.mul_sum, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ N) h,
    hsum_meas_eval]
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun n ↦ (4 : ℝ) ^ (n - 1) ∈ s) (Finset.Icc 1 N))
    (fun n hn hnot ↦ by
      have hns : ¬ (4 : ℝ) ^ (n - 1) ∈ s := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      simp [Measure.dirac_apply' _ hs, hns])]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_mem : n ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hn).1
  have hn_s : (4 : ℝ) ^ (n - 1) ∈ s := (Finset.mem_filter.mp hn).2
  rw [hterm_eq n hn_mem, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
    Set.indicator_of_mem hn_s, Pi.one_apply, mul_one]

private lemma prob_osekowskiXi_block_sum_ge {N : ℕ} (hN : 2 ≤ N)
    (hconc : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : Fin (2 ^ N) → Ω → ℝ),
      ProbabilityTheory.iIndepFun ξ P →
      (∀ k, HasOsekowskiXiLaw N P (ξ k)) →
      1 / 3 ≤ P.real {ω | (N : ℝ) * (2 : ℝ) ^ ((N : ℤ) - 2) ≤ ∑ k : Fin (2 ^ N), ξ k ω}) :
    (1 / 3 : ℝ) ≤
      ((goodBlockSeqFinset N).card : ℝ) / ((continueBlockFinset N).card : ℝ) ^ (2 ^ N) := by
  classical
  have := isProbabilityMeasure_singleBlockLaw hN
  have hlaw_single : HasOsekowskiXiLaw N (singleBlockLaw N) (blockXiVal N) :=
    hasOsekowskiXiLaw_blockXiVal hN
  let P : Measure (Fin (2 ^ N) → ContBlock N) := Measure.pi (fun _ ↦ singleBlockLaw N)
  let ξ : Fin (2 ^ N) → (Fin (2 ^ N) → ContBlock N) → ℝ := fun r ω ↦ blockXiVal N (ω r)
  have hindep : ProbabilityTheory.iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ blockXiVal N)
      (fun _ ↦ (measurable_of_countable (blockXiVal N)).aemeasurable)
  have hlaw : ∀ r : Fin (2 ^ N), HasOsekowskiXiLaw N P (ξ r) := by
    intro r
    rw [hasOsekowskiXiLaw_iff_map_eq (by omega : 1 ≤ N)]
    refine ⟨(measurable_of_countable (ξ r)).aemeasurable, ?_⟩
    have hmp := measurePreserving_eval (fun _ : Fin (2 ^ N) ↦ singleBlockLaw N) r
    have hmap : P.map (ξ r) = (singleBlockLaw N).map (blockXiVal N) := by
      change P.map (blockXiVal N ∘ Function.eval r) = _
      rw [← Measure.map_map (measurable_of_countable (blockXiVal N)) (measurable_pi_apply r),
        hmp.map_eq]
    exact hmap.trans
      ((hasOsekowskiXiLaw_iff_map_eq (by omega : 1 ≤ N) (singleBlockLaw N)).mp hlaw_single).2
  have hc := hconc P ξ hindep hlaw
  have hzpow : (2 : ℝ) ^ ((N : ℤ) - 2) = (2 : ℝ) ^ (N - 2) := by
    rw [← zpow_natCast]; congr 1; omega
  rw [hzpow] at hc
  have hpi_sing : ∀ ω : Fin (2 ^ N) → ContBlock N,
      P {ω} = (((continueBlockFinset N).card : ℝ≥0∞)⁻¹) ^ (2 ^ N) := by
    intro ω
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [singleBlockLaw, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hPreal : P.real {ω | (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤ ∑ k : Fin (2 ^ N), ξ k ω} =
      ((goodBlockSeqFinset N).card : ℝ) / ((continueBlockFinset N).card : ℝ) ^ (2 ^ N) := by
    have hset :
        {ω : Fin (2 ^ N) → ContBlock N |
          (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤ ∑ k : Fin (2 ^ N), ξ k ω} =
        ⋃ ω ∈ goodBlockSeqFinset N, ({ω} : Set (Fin (2 ^ N) → ContBlock N)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
        exists_eq_right', goodBlockSeqFinset, Finset.mem_filter, Finset.mem_univ, true_and, ξ]
    rw [hset, Measure.real,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp_rw [hpi_sing]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow, div_eq_mul_inv]
  exact hc.trans_eq hPreal

/-- **Lemma 2.4** (`weak_square_example.tex`, lines 352–374):
For all sufficiently large $N$,
$$w\bigl(\{x \in [0, 1) \mid S^2(f)(x) \ge N \cdot 2^{N - 2}\}\bigr)
  \ge \frac{1}{36} e^{-4} \cdot 2^N.$$ -/
theorem eventually_exampleWeight_squareFun_ge :
    ∀ᶠ N : ℕ in atTop,
      (1 / 36 : ℝ) * Real.exp (-4) * (2 : ℝ) ^ N ≤
        weightMeasure volume (exampleWeight N)
          {x ∈ unitIntervalIco |
            (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤
              (uncenteredDyadicSquareFunction1D (exampleFunc N) x) ^ 2} := by
  classical
  filter_upwards [eventually_ge_atTop 3, eventually_measureReal_sum_osekowskiXi_ge,
    eventually_one_sub_inv_four_pow_ge_half, eventually_scale_div_three_pow_ge] with
    N hN3 hconc hbern hexp
  have hN : 2 ≤ N := by omega
  let M := exampleHorizon N
  let Egood := {x ∈ unitIntervalIco | natToBitVec M (unitDyadicIdx M x) ∈ goodHorizonFinset N}
  let Etarget := {x ∈ unitIntervalIco |
    (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤ (uncenteredDyadicSquareFunction1D (exampleFunc N) x) ^ 2}
  have hsub : Egood ⊆ Etarget := by
    intro x hx
    obtain ⟨hxI, hwS⟩ := hx
    dsimp only [goodHorizonFinset] at hwS
    have hwS' := (Finset.mem_filter.mp hwS).2
    refine ⟨hxI, hwS'.2.trans ?_⟩
    exact sum_xiOfBlockBits_le_sq_sum_exampleFunc hN hwS'.1 hxI rfl
  have hmeas_Etarget : MeasurableSet Etarget :=
    measurableSet_unitIntervalIco.inter
      (measurableSet_le measurable_const
        ((measurable_uncenteredDyadicSquareFunction1D _).pow_const 2))
  have hmono_w : weightMeasure volume (exampleWeight N) Egood ≤
      weightMeasure volume (exampleWeight N) Etarget := by
    rw [weightMeasure_apply, weightMeasure_apply]
    refine setIntegral_mono_set
      ((integrableOn_dyadicStepEval _ _).mono_set (sep_subset _ _)) ?_ hsub.eventuallySubset
    change ∀ᵐ x ∂volume.restrict Etarget, 0 ≤ exampleWeight N x
    rw [ae_restrict_iff' hmeas_Etarget]
    exact Filter.Eventually.of_forall fun x hx ↦ (exampleWeight_pos_of_mem hN hx.1).le
  rw [weightMeasure_cylinder_eq (goodHorizonFinset N),
    sum_good_cylinder_weight_eq hN] at hmono_w
  let W0 : ℝ := (exampleScale N) ^ (2 ^ N) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹)
  obtain ⟨hC_prob, hC_pos⟩ := continueBlockFinset_prob_and_pos hN
  have hP_ge :
      (1 / 3 : ℝ) ≤
        ((goodBlockSeqFinset N).card : ℝ) / ((continueBlockFinset N).card : ℝ) ^ (2 ^ N) :=
    prob_osekowskiXi_block_sum_ge hN hconc
  have hM_split : (2 : ℝ) ^ M = ((2 : ℝ) ^ (2 * N)) ^ (2 ^ N + 1) * 2 := by
    dsimp only [M]
    rw [exampleHorizon_def, pow_add, pow_mul, pow_one]
  have h2_2N_ne : (2 : ℝ) ^ (2 * N) ≠ 0 := by positivity
  have hC_ne : ((continueBlockFinset N).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have hrearr :
      (1 / (2 : ℝ) ^ M) *
          (2 * W0 * (((goodBlockSeqFinset N).card : ℝ) * ((continueBlockFinset N).card : ℝ))) =
        W0 * ((((continueBlockFinset N).card : ℝ) / (2 : ℝ) ^ (2 * N)) ^ (2 ^ N + 1)) *
          (((goodBlockSeqFinset N).card : ℝ) / ((continueBlockFinset N).card : ℝ) ^ (2 ^ N)) := by
    rw [hM_split, pow_succ', div_pow]
    field_simp [h2_2N_ne, hC_ne]
    ring
  rw [hrearr, hC_prob] at hmono_w
  have ha_pos : 0 < alphaParam N := alphaParam_pos N
  have hW0_gt : (2 : ℝ) ^ N * ((1 + alphaParam N) / alphaParam N) ^ (2 ^ N) < W0 := by
    dsimp only [W0]
    rw [exampleScale_def]
    have ha_inv : 0 < (alphaParam N)⁻¹ := inv_pos.mpr ha_pos
    have hpow_pos : 0 < ((1 + alphaParam N) / alphaParam N) ^ (2 ^ N) :=
      pow_pos (exampleScale_pos N) _
    nlinarith
  have hprob_pow_eq :
      (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1)) *
          (((1 + alphaParam N) / alphaParam N) ^ (2 ^ N)) =
        (1 / 3 : ℝ) * ((1 - (4 : ℝ)⁻¹ ^ N) ^ (2 ^ N + 1)) *
          (((1 + alphaParam N) / (3 * alphaParam N)) ^ (2 ^ N)) := by
    rw [pow_succ', pow_succ']
    have hpow_merge :
        (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N)) *
            (((1 + alphaParam N) / alphaParam N) ^ (2 ^ N)) =
          ((1 - (4 : ℝ)⁻¹ ^ N) ^ (2 ^ N)) *
            (((1 + alphaParam N) / (3 * alphaParam N)) ^ (2 ^ N)) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    calc (((1 - (4 : ℝ)⁻¹ ^ N) / 3) * ((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N)) *
            (((1 + alphaParam N) / alphaParam N) ^ (2 ^ N))
        = ((1 - (4 : ℝ)⁻¹ ^ N) / 3) *
            ((((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N)) *
              (((1 + alphaParam N) / alphaParam N) ^ (2 ^ N))) := by ring
      _ = ((1 - (4 : ℝ)⁻¹ ^ N) / 3) *
            (((1 - (4 : ℝ)⁻¹ ^ N) ^ (2 ^ N)) *
              (((1 + alphaParam N) / (3 * alphaParam N)) ^ (2 ^ N))) := by rw [hpow_merge]
      _ = (1 / 3 : ℝ) * ((1 - (4 : ℝ)⁻¹ ^ N) * ((1 - (4 : ℝ)⁻¹ ^ N) ^ (2 ^ N))) *
            (((1 + alphaParam N) / (3 * alphaParam N)) ^ (2 ^ N)) := by ring
  have h1m_nn : 0 ≤ 1 - (4 : ℝ)⁻¹ ^ N := by
    have : (4 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hC_ratio_nn : 0 ≤ ((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1) := by positivity
  have hP_nn :
      0 ≤ ((goodBlockSeqFinset N).card : ℝ) / ((continueBlockFinset N).card : ℝ) ^ (2 ^ N) := by
    positivity
  have hW0_nn : 0 ≤ W0 := le_of_lt (lt_trans (by positivity) hW0_gt)
  have ha_nn : 0 ≤ alphaParam N := ha_pos.le
  calc (1 / 36 : ℝ) * Real.exp (-4) * (2 : ℝ) ^ N
      = (2 : ℝ) ^ N * ((1 / 3 : ℝ) * (1 / 2 : ℝ) * (Real.exp (-4) / 2)) * (1 / 3 : ℝ) := by ring
    _ ≤ W0 * (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1)) *
          (((goodBlockSeqFinset N).card : ℝ) / ((continueBlockFinset N).card : ℝ) ^ (2 ^ N)) := by
        have hstep1 : (2 : ℝ) ^ N * (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1)) *
              (((1 + alphaParam N) / alphaParam N) ^ (2 ^ N)) ≤
            W0 * (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1)) := by
          calc (2 : ℝ) ^ N * (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1)) *
                (((1 + alphaParam N) / alphaParam N) ^ (2 ^ N))
              = ((2 : ℝ) ^ N * ((1 + alphaParam N) / alphaParam N) ^ (2 ^ N)) *
                  (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1)) := by ring
            _ ≤ W0 * (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1)) := by gcongr
        have hstep2 : (1 / 3 : ℝ) * (1 / 2 : ℝ) * (Real.exp (-4) / 2) ≤
            (1 / 3 : ℝ) * ((1 - (4 : ℝ)⁻¹ ^ N) ^ (2 ^ N + 1)) *
              (((1 + alphaParam N) / (3 * alphaParam N)) ^ (2 ^ N)) := by
          have hexp_nn : 0 ≤ Real.exp (-4) / 2 := div_nonneg (Real.exp_pos _).le (by norm_num)
          gcongr
        calc (2 : ℝ) ^ N * ((1 / 3 : ℝ) * (1 / 2 : ℝ) * (Real.exp (-4) / 2)) * (1 / 3 : ℝ)
            ≤ (2 : ℝ) ^ N * ((1 / 3 : ℝ) * ((1 - (4 : ℝ)⁻¹ ^ N) ^ (2 ^ N + 1)) *
                (((1 + alphaParam N) / (3 * alphaParam N)) ^ (2 ^ N))) *
                (((goodBlockSeqFinset N).card : ℝ) /
                  ((continueBlockFinset N).card : ℝ) ^ (2 ^ N)) := by gcongr
          _ = ((2 : ℝ) ^ N * (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1)) *
                (((1 + alphaParam N) / alphaParam N) ^ (2 ^ N))) *
                (((goodBlockSeqFinset N).card : ℝ) /
                  ((continueBlockFinset N).card : ℝ) ^ (2 ^ N)) := by
              rw [← hprob_pow_eq]; ring
          _ ≤ (W0 * (((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1))) *
                (((goodBlockSeqFinset N).card : ℝ) /
                  ((continueBlockFinset N).card : ℝ) ^ (2 ^ N)) := by gcongr
    _ ≤ weightMeasure volume (exampleWeight N) Etarget := hmono_w

/-- Exact $(2^N + 1)$-stage continuation probability identity for the constructed process in
`weak_square_example.tex` (`arXiv:2609.14430`, Section 2.2, line 361): because Step 1 runs one
initial block before the $2^N$ extension iterations in Steps 2–4, the continuation probability
across all $2^N + 1$ independent blocks is $((1 - 4^{-N})/3)^{2^N + 1}$, which differs from
$((1 - 4^{-N})/3)^{2^N}$ for every $N \ge 2$. -/
theorem erratum_step4_continuation_prob_ne {N : ℕ} (hN : 2 ≤ N) :
    (((Finset.univ.filter fun v : Fin (2 * N) → Bool ↦
        let out := blockEval N (blockRun N (List.ofFn v))
        out.1 * out.2.1 ≠ 1).card : ℝ) /
        (2 : ℝ) ^ (2 * N)) ^ (2 ^ N + 1) =
      ((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1) ∧
    ((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1) ≠
      ((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N) := by
  refine ⟨congrArg (fun x : ℝ ↦ x ^ (2 ^ N + 1)) (singleBlock_continue_prob hN), ?_⟩
  have h4_pos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ N := by positivity
  have h4_lt : (4 : ℝ)⁻¹ ^ N < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hp_pos : 0 < (1 - (4 : ℝ)⁻¹ ^ N) / 3 := by linarith
  have hp_lt_one : (1 - (4 : ℝ)⁻¹ ^ N) / 3 < 1 := by linarith
  have hlt : ((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N + 1) < ((1 - (4 : ℝ)⁻¹ ^ N) / 3) ^ (2 ^ N) :=
    pow_lt_pow_right_of_lt_one₀ hp_pos hp_lt_one (Nat.lt_succ_self _)
  exact hlt.ne

end Papers.arxiv_2609_14430

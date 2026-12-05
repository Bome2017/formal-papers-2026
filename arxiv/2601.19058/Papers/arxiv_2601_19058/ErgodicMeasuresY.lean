module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19058.GenericAndErrorSet

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Classification of Ergodic Measures on the Subshift $(Y, \sigma)$

This module formalizes Theorem `\label{uniq}` from Section 4 (`\label{mu}`) of Arantha Ranu,
*Failure of the Gibbs inequality for continuous potentials* (`arXiv:2601.19058`):

- `odometerMeasure_target_sdiff_approx_le`: tail measure bound $\nu(A \setminus A_k) \le 2^{-k}$.
- **Theorem 4.3 (`\label{uniq}`)**: `ergodic_measures_on_subshiftY` — the subshift $(Y, \sigma)$
  has exactly two ergodic invariant probability measures, $\mu = \Phi_* \nu$ and $\delta_o$.

## Main declarations

- `Papers.arxiv_2601_19058.odometerMeasure_target_sdiff_approx_le`,
- `Papers.arxiv_2601_19058.ergodic_measures_on_subshiftY`.

## Source correspondence

Corresponds to Theorem `\label{uniq}` of `main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology

namespace Papers.arxiv_2601_19058

/-- Tail measure bound $\nu(A \setminus A_k) \le 2^{-k}$ for $k \ge 5$ (used in both Theorem 4.3
and Lemma 5.3). -/
theorem odometerMeasure_target_sdiff_approx_le {k : ℕ} (hk : 5 ≤ k) :
    odometerMeasure.real (odometerTarget \ odometerApprox k) ≤ 1 / (2 : ℝ) ^ k := by
  have hmeas_shell : ∀ m : ℕ, MeasurableSet (odometerShell m) := fun m ↦ by
    rw [odometerShell_def]
    split_ifs
    · exact MeasurableSet.empty
    · exact (isClopen_odometerBlock 5).isClosed.measurableSet
    · exact (isClopen_odometerBlock m).isClosed.measurableSet.diff
        (isClopen_odometerApprox (m - 1)).isClosed.measurableSet
  have hdecomp : odometerTarget \ odometerApprox k = ⋃ m : ℕ, odometerShell (k + 1 + m) := by
    rw [odometerTarget_eq_iUnion_odometerShell, odometerApprox_eq_biUnion_odometerShell]
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_Icc, exists_prop, not_exists, not_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨r, hr5, hxr⟩, hnot⟩
      have hr_gt : k < r := by
        by_contra hle; exact hnot r ⟨hr5, by omega⟩ hxr
      exact ⟨r - (k + 1), by rwa [show k + 1 + (r - (k + 1)) = r by omega]⟩
    · rintro ⟨m, hxm⟩
      refine ⟨⟨k + 1 + m, by omega, hxm⟩, fun r hr hxr ↦ ?_⟩
      exact Set.disjoint_left.mp (pairwiseDisjoint_odometerShell (by omega : k + 1 + m ≠ r)) hxm hxr
  have hmeas_eq : odometerMeasure (odometerTarget \ odometerApprox k) =
      ∑' m : ℕ, odometerMeasure (odometerShell (k + 1 + m)) := by
    rw [hdecomp, measure_iUnion (f := fun m ↦ odometerShell (k + 1 + m))
      (fun m₁ m₂ hne ↦ pairwiseDisjoint_odometerShell (by omega))
      (fun m ↦ hmeas_shell (k + 1 + m))]
  have hterm_le : ∀ m : ℕ, odometerMeasure (odometerShell (k + 1 + m)) ≤
      ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
    intro m
    rw [odometerMeasure_odometerShell_of_six_le (by omega)]
    have hbit : (shellBit (k + 1 + m) : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast shellBit_le_one (k + 1 + m)
    calc (shellBit (k + 1 + m) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (k + 1 + m))⁻¹
        ≤ 1 * ((2 : ℝ≥0∞) ^ (k + 1 + m))⁻¹ := mul_le_mul_of_nonneg_right hbit zero_le
      _ = ((2 : ℝ≥0∞) ^ (k + (m + 1)))⁻¹ := by
            rw [one_mul, show k + 1 + m = k + (m + 1) by omega]
      _ = ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
            rw [pow_add, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ENNReal.inv_pow, ENNReal.inv_pow]
  have hgeom_one : ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two]
      exact ENNReal.add_sub_cancel_left (by norm_num)
    rw [hsub, inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hsum_le : odometerMeasure (odometerTarget \ odometerApprox k) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    rw [hmeas_eq]
    calc ∑' m : ℕ, odometerMeasure (odometerShell (k + 1 + m))
        ≤ ∑' m : ℕ, ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := tsum_le_tsum hterm_le
      _ = ((2 : ℝ≥0∞) ^ k)⁻¹ * ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := ENNReal.tsum_mul_left
      _ = ((2 : ℝ≥0∞) ^ k)⁻¹ * 1 := by rw [hgeom_one]
      _ = ((2 : ℝ≥0∞) ^ k)⁻¹ := mul_one _
  rw [Measure.real, one_div]
  have htoReal := ENNReal.toReal_mono (by norm_num) hsum_le
  simpa using htoReal

/-- **Theorem 4.3 (`\label{uniq}`)**: The subshift $(Y, \sigma)$ has exactly two ergodic
invariant probability measures, $\mu = \Phi_* \nu$ and $\delta_o$. -/
theorem ergodic_measures_on_subshiftY {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (herg : Ergodic fullShiftMap η)
    (hηY : η subshiftY.carrier = 1) :
    η = pushforwardMeasure ∨ η = Measure.dirac allBeta := by
  classical
  by_cases hdirac : η = Measure.dirac allBeta
  · exact Or.inr hdirac
  left
  obtain ⟨y, hyY, hgen⟩ := exists_isForwardBackwardGeneric_of_ergodic herg hηY
  obtain ⟨x, rfl⟩ :=
    mem_range_codingMap_of_generic_ne_dirac herg.toMeasurePreserving hdirac hyY hgen
  have hword_eq : ∀ w : List Bool, η (wordCyl w) = pushforwardMeasure (wordCyl w) := by
    intro w
    have hreal_eq : η.real (wordCyl w) = pushforwardMeasure.real (wordCyl w) := by
      let l := w.length
      let targetBit : Bool → Set OdometerSpace :=
        fun b ↦ if b then odometerTarget else odometerTargetᶜ
      let approxBit : ℕ → Bool → Set OdometerSpace :=
        fun k b ↦ if b then odometerApprox k else (odometerApprox k)ᶜ
      let B : Set OdometerSpace :=
        ⋂ j ∈ Finset.range l, (odometerMap^[j]) ⁻¹' targetBit (w[j]!)
      let Bk : ℕ → Set OdometerSpace :=
        fun k ↦ ⋂ j ∈ Finset.range l, (odometerMap^[j]) ⁻¹' approxBit k (w[j]!)
      have hB_pre : codingMap ⁻¹' wordCyl w = B := by
        ext z
        simp only [B, Set.mem_preimage, mem_wordCyl_iff, Set.mem_iInter, Finset.mem_range,
          codingMap_apply_nat]
        refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
        · have hj_eq : w[j]! = w[j] := getElem!_pos w j hj
          rw [hj_eq]; dsimp only [targetBit]
          cases hwj : w[j] with
          | true => simp [codingBit_eq_true_iff.mp (h j hj |>.trans hwj)]
          | false => simp [codingBit_eq_false_iff.mp (h j hj |>.trans hwj)]
        · have h1 := h j hj
          rw [getElem!_pos w j hj] at h1
          dsimp only [targetBit] at h1
          cases hwj : w[j] with
          | true => simp only [hwj, ↓reduceIte] at h1; exact codingBit_eq_true_iff.mpr h1
          | false => simp only [hwj, Bool.false_eq_true, ↓reduceIte] at h1
                     exact codingBit_eq_false_iff.mpr h1
      have hBk_clopen : ∀ k : ℕ, IsClopen (Bk k) := fun k ↦ by
        refine (Finset.finite_toSet (Finset.range l)).isClopen_biInter fun j _ ↦ ?_
        have hbit_clopen : IsClopen (approxBit k (w[j]!)) := by
          dsimp only [approxBit]
          split_ifs
          · exact isClopen_odometerApprox k
          · exact (isClopen_odometerApprox k).compl
        exact hbit_clopen.preimage (odometerMap.continuous.iterate j)
      have hsymm_sdiff : ∀ k : ℕ, symmDiff B (Bk k) ⊆
          ⋃ j ∈ Finset.range l, (odometerMap^[j]) ⁻¹' (odometerTarget \ odometerApprox k) := by
        intro k z hz
        have hbit_symm : ∀ b : Bool,
            symmDiff (targetBit b) (approxBit k b) ⊆ odometerTarget \ odometerApprox k := by
          intro b u hu
          cases b with
          | true =>
            simp only [targetBit, approxBit, ↓reduceIte, Set.mem_symmDiff] at hu
            rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
            · exact ⟨hu1, hu2⟩
            · exact False.elim (hu2 (odometerApprox_subset_odometerTarget k hu1))
          | false =>
            simp only [targetBit, approxBit, Bool.false_eq_true, ↓reduceIte, Set.mem_symmDiff,
              Set.mem_compl_iff, not_not] at hu
            rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
            · exact False.elim (hu1 (odometerApprox_subset_odometerTarget k hu2))
            · exact ⟨hu2, hu1⟩
        simp only [B, Bk, Set.mem_symmDiff, Set.mem_iInter, Finset.mem_range, not_forall,
          Set.mem_iUnion, Set.mem_preimage] at hz ⊢
        rcases hz with ⟨h1, j, hj, h2⟩ | ⟨h1, j, hj, h2⟩
        · exact ⟨j, hj, hbit_symm (w[j]!) (Or.inl ⟨h1 j hj, h2⟩)⟩
        · exact ⟨j, hj, hbit_symm (w[j]!) (Or.inr ⟨h1 j hj, h2⟩)⟩
      have hsymm_err : ∀ k ≥ 5, symmDiff B (Bk k) ⊆
          ⋃ j ∈ Finset.range l, (odometerMap^[j]) ⁻¹' odometerError k := fun k hk z hz ↦ by
        obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.mp (hsymm_sdiff k hz)
        exact Set.mem_iUnion₂.mpr
          ⟨j, hj, odometerTarget_sdiff_odometerApprox_subset_odometerError hk hmem⟩
      have hB_meas : MeasurableSet B :=
        hB_pre ▸ measurable_codingMap (measurableSet_wordCyl w)
      have hBk_meas : ∀ k : ℕ, MeasurableSet (Bk k) := fun k ↦ (hBk_clopen k).isClosed.measurableSet
      have hstep1 : ∀ k ≥ 5,
          |η.real (wordCyl w) - odometerMeasure.real (Bk k)| ≤
            (l : ℝ) * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
        intro k hk
        let hk_bound : ℝ := ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hlim_B : Tendsto (fun N ↦ birkhoffAverage ℝ odometerMap
            (B.indicator (1 : OdometerSpace → ℝ)) N x) atTop (𝓝 (η.real (wordCyl w))) := by
          have heq_fn : (fun N ↦ birkhoffAverage ℝ odometerMap
              (B.indicator (1 : OdometerSpace → ℝ)) N x) =
              (fun N ↦ birkhoffAverage ℝ fullShiftMap
                ((wordCyl w).indicator (1 : FullShiftSpace → ℝ)) N (codingMap x)) := by
            ext N
            simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hiter : ∀ m : ℕ,
                (fullShiftMap^[m]) (codingMap x) = codingMap ((odometerMap^[m]) x) := by
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm,
                  fullShiftMap_codingMap]
            rw [hiter i, ← hB_pre]
            rfl
          rw [heq_fn]
          have hint_w : ∫ z, (wordCyl w).indicator (1 : FullShiftSpace → ℝ) z ∂η =
              η.real (wordCyl w) := by
            rw [integral_indicator (measurableSet_wordCyl w)]
            change ∫ _z in wordCyl w, (1 : ℝ) ∂η = η.real (wordCyl w)
            rw [setIntegral_const, smul_eq_mul, mul_one]
          rw [← hint_w]
          exact hgen.1 _ ((isClopen_wordCyl w).continuous_indicator continuous_const)
        have hlim_Bk : Tendsto (fun N ↦ birkhoffAverage ℝ odometerMap
            ((Bk k).indicator (1 : OdometerSpace → ℝ)) N x) atTop
            (𝓝 (odometerMeasure.real (Bk k))) := by
          let fk : C(OdometerSpace, ℝ) :=
            ⟨(Bk k).indicator 1, (hBk_clopen k).continuous_indicator continuous_const⟩
          have hunif := (isUniquelyErgodic_odometerMap.tendstoUniformly_birkhoffAverage_integral
            odometerMap.continuous fk).tendsto_at x
          have huniq_eq : isUniquelyErgodic_odometerMap.uniqueErgodicMeasure = odometerMeasure :=
            (isUniquelyErgodic_odometerMap.eq_uniqueErgodicMeasure
              measurePreserving_odometerMap instIsProbabilityMeasureOdometerMeasure).symm
          have hint_Bk : ∫ z, fk z ∂odometerMeasure = odometerMeasure.real (Bk k) := by
            change ∫ z, (Bk k).indicator (1 : OdometerSpace → ℝ) z ∂odometerMeasure =
              odometerMeasure.real (Bk k)
            rw [integral_indicator (hBk_meas k)]
            change ∫ _z in Bk k, (1 : ℝ) ∂odometerMeasure = odometerMeasure.real (Bk k)
            rw [setIntegral_const, smul_eq_mul, mul_one]
          rwa [huniq_eq, hint_Bk] at hunif
        have hliminf_err :=
          liminf_birkhoffAverage_errorSet_le herg.toMeasurePreserving hdirac hyY hgen hk
        have hfreq_err : ∃ᶠ N in atTop,
            birkhoffAverage ℝ odometerMap
              (Set.indicator (odometerError k) (1 : OdometerSpace → ℝ)) N x <
            hk_bound + ε / (4 * (l + 1 : ℕ)) := by
          have herr_bdd : atTop.IsBoundedUnder (· ≤ ·)
              (fun N : ℕ ↦ birkhoffAverage ℝ odometerMap
                (Set.indicator (odometerError k) (1 : OdometerSpace → ℝ)) N x) :=
            Filter.isBoundedUnder_of ⟨1, fun N ↦ by
              rcases eq_or_ne N 0 with rfl | hN0
              · simp [birkhoffAverage_zero]
              · simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← div_eq_inv_mul]
                rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))]
                calc ∑ i ∈ Finset.range N, (odometerError k).indicator (1 : OdometerSpace → ℝ)
                        ((odometerMap^[i]) x)
                    ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) :=
                        Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
                  _ = (N : ℝ) := by simp⟩
          have herr_cobdd := herr_bdd.isCoboundedUnder_ge
          refine Filter.frequently_lt_of_liminf_lt (b := hk_bound + ε / (4 * (l + 1 : ℕ)))
            herr_cobdd ?_
          have hpos : (0 : ℝ) < ε / (4 * (l + 1 : ℕ)) := by positivity
          linarith
        have hev_B : ∀ᶠ N in atTop,
            dist (birkhoffAverage ℝ odometerMap (B.indicator (1 : OdometerSpace → ℝ)) N x)
              (η.real (wordCyl w)) < ε / 4 :=
          Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim_B (ε / 4) (by positivity))
        have hev_Bk : ∀ᶠ N in atTop,
            dist (birkhoffAverage ℝ odometerMap ((Bk k).indicator (1 : OdometerSpace → ℝ)) N x)
              (odometerMeasure.real (Bk k)) < ε / 4 :=
          Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim_Bk (ε / 4) (by positivity))
        have hev_shift : ∀ᶠ N in atTop, ∀ j ∈ Finset.range l,
            |birkhoffAverage ℝ odometerMap
                (((odometerMap^[j]) ⁻¹' odometerError k).indicator (1 : OdometerSpace → ℝ)) N x -
              birkhoffAverage ℝ odometerMap
                ((odometerError k).indicator (1 : OdometerSpace → ℝ)) N x| <
            ε / (4 * (l + 1 : ℕ)) := by
          rw [Filter.eventually_all_finset]
          intro j _
          have hs : ∀ᶠ N in atTop,
              dist (birkhoffAverage ℝ odometerMap
                  ((odometerError k).indicator (1 : OdometerSpace → ℝ)) N ((odometerMap^[j]) x) -
                birkhoffAverage ℝ odometerMap
                  ((odometerError k).indicator (1 : OdometerSpace → ℝ)) N x) 0 <
              ε / (4 * (l + 1 : ℕ)) :=
            Filter.eventually_atTop.mpr <| Metric.tendsto_atTop.mp
              (birkhoffAverage_shift_sub_tendsto_zero odometerMap (odometerError k) j x)
              (ε / (4 * (l + 1 : ℕ))) (by positivity)
          filter_upwards [hs] with N hN
          have heq_j : birkhoffAverage ℝ odometerMap
              (((odometerMap^[j]) ⁻¹' odometerError k).indicator (1 : OdometerSpace → ℝ)) N x =
              birkhoffAverage ℝ odometerMap
                ((odometerError k).indicator (1 : OdometerSpace → ℝ)) N ((odometerMap^[j]) x) := by
            simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcomm : (odometerMap^[j]) ((odometerMap^[i]) x) =
                (odometerMap^[i]) ((odometerMap^[j]) x) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
            change (((odometerMap^[j]) ⁻¹' odometerError k).indicator (1 : OdometerSpace → ℝ))
                ((odometerMap^[i]) x) =
              ((odometerError k).indicator (1 : OdometerSpace → ℝ))
                ((odometerMap^[i]) ((odometerMap^[j]) x))
            rw [← hcomm]
            rfl
          rw [heq_j]
          simpa [Real.dist_eq, sub_zero] using hN
        obtain ⟨N, hN_err, hN_B, hN_Bk, hN_sh⟩ :=
          (hfreq_err.and_eventually (hev_B.and (hev_Bk.and hev_shift))).exists
        have hdiff_N : |birkhoffAverage ℝ odometerMap (B.indicator (1 : OdometerSpace → ℝ)) N x -
            birkhoffAverage ℝ odometerMap ((Bk k).indicator (1 : OdometerSpace → ℝ)) N x| ≤
            ∑ j ∈ Finset.range l, birkhoffAverage ℝ odometerMap
              (((odometerMap^[j]) ⁻¹' odometerError k).indicator (1 : OdometerSpace → ℝ)) N x := by
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub,
            ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
          calc |∑ i ∈ Finset.range N, (B.indicator (1 : OdometerSpace → ℝ) ((odometerMap^[i]) x) -
                  (Bk k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[i]) x))|
              ≤ ∑ i ∈ Finset.range N, |B.indicator (1 : OdometerSpace → ℝ) ((odometerMap^[i]) x) -
                  (Bk k).indicator (1 : OdometerSpace → ℝ) ((odometerMap^[i]) x)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range l,
                  (((odometerMap^[j]) ⁻¹' odometerError k).indicator (1 : OdometerSpace → ℝ))
                    ((odometerMap^[i]) x) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  let z := (odometerMap^[i]) x
                  by_cases hz_symm : z ∈ symmDiff B (Bk k)
                  · obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp (hsymm_err k hk hz_symm)
                    have hle1 : |B.indicator (1 : OdometerSpace → ℝ) z -
                        (Bk k).indicator (1 : OdometerSpace → ℝ) z| ≤ 1 := by
                      by_cases hzB : z ∈ B <;> by_cases hzBk : z ∈ Bk k <;>
                        simp [hzB, hzBk]
                    calc |B.indicator (1 : OdometerSpace → ℝ) z -
                            (Bk k).indicator (1 : OdometerSpace → ℝ) z|
                        ≤ 1 := hle1
                      _ = (((odometerMap^[j]) ⁻¹' odometerError k).indicator
                            (1 : OdometerSpace → ℝ)) z := by
                            simp [Set.indicator_of_mem hzj]
                      _ ≤ ∑ m ∈ Finset.range l,
                            (((odometerMap^[m]) ⁻¹' odometerError k).indicator
                              (1 : OdometerSpace → ℝ)) z :=
                            Finset.single_le_sum
                              (f := fun m ↦ (((odometerMap^[m]) ⁻¹' odometerError k).indicator
                                (1 : OdometerSpace → ℝ)) z)
                              (fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hj
                  · have hnot_symm : z ∈ B ↔ z ∈ Bk k := by
                      simp only [Set.mem_symmDiff] at hz_symm
                      tauto
                    have heq_ind : B.indicator (1 : OdometerSpace → ℝ) z =
                        (Bk k).indicator (1 : OdometerSpace → ℝ) z := by
                      by_cases hzB : z ∈ B
                      · simp [hzB, hnot_symm.mp hzB]
                      · have hzBk : z ∉ Bk k := fun h ↦ hzB (hnot_symm.mpr h)
                        simp [hzB, hzBk]
                    rw [heq_ind, sub_self, abs_zero]
                    exact Finset.sum_nonneg fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
            _ = ∑ j ∈ Finset.range l, ∑ i ∈ Finset.range N,
                  (((odometerMap^[j]) ⁻¹' odometerError k).indicator (1 : OdometerSpace → ℝ))
                    ((odometerMap^[i]) x) := Finset.sum_comm
        have hsum_j_le : ∑ j ∈ Finset.range l, birkhoffAverage ℝ odometerMap
              (((odometerMap^[j]) ⁻¹' odometerError k).indicator (1 : OdometerSpace → ℝ)) N x ≤
            (l : ℝ) * hk_bound + ε / 2 := by
          calc ∑ j ∈ Finset.range l, birkhoffAverage ℝ odometerMap
                (((odometerMap^[j]) ⁻¹' odometerError k).indicator (1 : OdometerSpace → ℝ)) N x
              ≤ ∑ _j ∈ Finset.range l, (hk_bound + 2 * (ε / (4 * (l + 1 : ℕ)))) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have h1 := (abs_lt.mp (hN_sh j hj)).2
                  linarith
            _ = (l : ℝ) * hk_bound + (l : ℝ) * (2 * (ε / (4 * (l + 1 : ℕ)))) := by
                  simp [mul_add]
            _ ≤ (l : ℝ) * hk_bound + ε / 2 := by
                  have hl_le : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
                  have hpos_den : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
                  have hfrac : (l : ℝ) * (2 * (ε / (4 * ((l + 1 : ℕ) : ℝ)))) ≤ ε / 2 := by
                    calc (l : ℝ) * (2 * (ε / (4 * ((l + 1 : ℕ) : ℝ))))
                        = ((l : ℝ) / ((l + 1 : ℕ) : ℝ)) * (ε / 2) := by ring
                      _ ≤ 1 * (ε / 2) := by
                            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                            rw [div_le_one hpos_den]
                            exact hl_le
                      _ = ε / 2 := one_mul _
                  linarith
        dsimp only [hk_bound] at hsum_j_le
        rw [Real.dist_eq] at hN_B hN_Bk
        rw [abs_sub_comm] at hN_B
        have htri1 := abs_sub_le (η.real (wordCyl w))
          (birkhoffAverage ℝ odometerMap (B.indicator (1 : OdometerSpace → ℝ)) N x)
          (odometerMeasure.real (Bk k))
        have htri2 := abs_sub_le
          (birkhoffAverage ℝ odometerMap (B.indicator (1 : OdometerSpace → ℝ)) N x)
          (birkhoffAverage ℝ odometerMap ((Bk k).indicator (1 : OdometerSpace → ℝ)) N x)
          (odometerMeasure.real (Bk k))
        linarith [hN_B.le, hN_Bk.le, hdiff_N, hsum_j_le]
      have hstep2 : ∀ k ≥ 5,
          |odometerMeasure.real B - odometerMeasure.real (Bk k)| ≤ (l : ℝ) / (2 : ℝ) ^ k := by
        intro k hk
        have hmeas_sdiff : MeasurableSet (odometerTarget \ odometerApprox k) :=
          isOpen_odometerTarget.measurableSet.diff
            (isClopen_odometerApprox k).isClosed.measurableSet
        have hpre_meas : ∀ j : ℕ, MeasurableSet
            ((odometerMap^[j]) ⁻¹' (odometerTarget \ odometerApprox k)) := fun j ↦
          hmeas_sdiff.preimage (odometerMap.continuous.iterate j).measurable
        have hpre_val : ∀ j : ℕ, odometerMeasure
            ((odometerMap^[j]) ⁻¹' (odometerTarget \ odometerApprox k)) =
            odometerMeasure (odometerTarget \ odometerApprox k) := by
          intro j
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [Function.iterate_succ, Set.preimage_comp,
              measurePreserving_odometerMap.measure_preimage (hpre_meas j).nullMeasurableSet, ihj]
        have hsymm_meas : odometerMeasure (symmDiff B (Bk k)) ≤
            (l : ℝ≥0∞) * odometerMeasure (odometerTarget \ odometerApprox k) := by
          calc odometerMeasure (symmDiff B (Bk k))
              ≤ odometerMeasure (⋃ j ∈ Finset.range l,
                  (odometerMap^[j]) ⁻¹' (odometerTarget \ odometerApprox k)) :=
                  measure_mono (hsymm_sdiff k)
            _ ≤ ∑ j ∈ Finset.range l, odometerMeasure
                  ((odometerMap^[j]) ⁻¹' (odometerTarget \ odometerApprox k)) :=
                  measure_biUnion_finset_le _ _
            _ = ∑ _j ∈ Finset.range l, odometerMeasure (odometerTarget \ odometerApprox k) :=
                  Finset.sum_congr rfl fun j _ ↦ hpre_val j
            _ = (l : ℝ≥0∞) * odometerMeasure (odometerTarget \ odometerApprox k) := by
                  simp [nsmul_eq_mul]
        have hreal_symm : odometerMeasure.real (symmDiff B (Bk k)) ≤
            (l : ℝ) * (1 / (2 : ℝ) ^ k) := by
          have h1 := ENNReal.toReal_mono
            (ENNReal.mul_ne_top (ENNReal.natCast_ne_top l) (measure_ne_top odometerMeasure _))
            hsymm_meas
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (odometerMeasure_target_sdiff_approx_le hk) (Nat.cast_nonneg l))
        have hdiff_le_symm : |odometerMeasure.real B - odometerMeasure.real (Bk k)| ≤
            odometerMeasure.real (symmDiff B (Bk k)) := by
          have hB1 : B ⊆ Bk k ∪ symmDiff B (Bk k) := fun z hz ↦ by
            by_cases hzk : z ∈ Bk k
            · exact Or.inl hzk
            · exact Or.inr (Or.inl ⟨hz, hzk⟩)
          have hB2 : Bk k ⊆ B ∪ symmDiff B (Bk k) := fun z hzk ↦ by
            by_cases hz : z ∈ B
            · exact Or.inl hz
            · exact Or.inr (Or.inr ⟨hzk, hz⟩)
          have hm1 : odometerMeasure.real B ≤
              odometerMeasure.real (Bk k) + odometerMeasure.real (symmDiff B (Bk k)) := by
            have := measureReal_mono hB1 (measure_ne_top odometerMeasure _)
            exact this.trans (measureReal_union_le _ _)
          have hm2 : odometerMeasure.real (Bk k) ≤
              odometerMeasure.real B + odometerMeasure.real (symmDiff B (Bk k)) := by
            have := measureReal_mono hB2 (measure_ne_top odometerMeasure _)
            exact this.trans (measureReal_union_le _ _)
          rw [abs_le]
          constructor <;> linarith
        calc |odometerMeasure.real B - odometerMeasure.real (Bk k)|
            ≤ odometerMeasure.real (symmDiff B (Bk k)) := hdiff_le_symm
          _ ≤ (l : ℝ) * (1 / (2 : ℝ) ^ k) := hreal_symm
          _ = (l : ℝ) / (2 : ℝ) ^ k := mul_one_div _ _
      have hpush_real : pushforwardMeasure.real (wordCyl w) = odometerMeasure.real B := by
        rw [Measure.real, Measure.real, pushforwardMeasure_def,
          Measure.map_apply measurable_codingMap (measurableSet_wordCyl w), hB_pre]
      rw [hpush_real]
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have hlim_rhs : Tendsto (fun k : ℕ ↦
          (l : ℝ) * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k) + (l : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
          have hshift : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k) =
              fun k : ℕ ↦ 4 * (((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 2)) := by
            ext k; rw [pow_add]; norm_num; ring
          rw [hshift]
          have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
            simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
          simpa using tendsto_const_nhds.mul (hbase.comp (tendsto_add_atTop_nat 2))
        have h2 : Tendsto (fun k : ℕ ↦ (l : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
        simpa using (tendsto_const_nhds.mul h1).add h2
      obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hlim_rhs ε hε
      let k := max k₀ 5
      have hk_rhs := hk₀ k (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk_rhs
      have h1 := hstep1 k (le_max_right _ _)
      have h2 := hstep2 k (le_max_right _ _)
      rw [Real.dist_eq]
      linarith [abs_sub_le (η.real (wordCyl w)) (odometerMeasure.real (Bk k))
          (odometerMeasure.real B),
        show |odometerMeasure.real (Bk k) - odometerMeasure.real B| =
          |odometerMeasure.real B - odometerMeasure.real (Bk k)| by rw [abs_sub_comm]]
    rw [Measure.real, Measure.real] at hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top η _)
      (measure_ne_top pushforwardMeasure _)).mp hreal_eq
  refine MeasureTheory.ext_of_generate_finite
    (Set.range fun p : Σ m : ℕ, Fin (2 * m + 1) → Bool ↦ symmCylSet p.1 p.2)
    generateFrom_range_symmCylSet isPiSystem_range_symmCylSet ?_ ?_
  · rintro _ ⟨⟨m, f⟩, rfl⟩
    dsimp only
    rw [symmCylSet_eq_preimage,
      measure_fullShiftMap_zpow_preimage herg.toMeasurePreserving (-(m : ℤ))
        (measurableSet_wordCyl _),
      measure_fullShiftMap_zpow_preimage measurePreserving_fullShiftMap_pushforwardMeasure
        (-(m : ℤ)) (measurableSet_wordCyl _),
      hword_eq _]
  · simp

end Papers.arxiv_2601_19058

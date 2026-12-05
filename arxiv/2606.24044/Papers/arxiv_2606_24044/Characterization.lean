module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovick Bouthat, Pierre-Olivier Parisé,
   "Weighted Hardy Inequalities for Nested Averages", arXiv:2606.24044 (v1),
   https://arxiv.org/abs/2606.24044. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24044.Equivalence

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Complete Muckenhoupt–Bradley Characterization of Nested-Average Hardy Inequalities

Characterization under standard Lean axioms of weighted nested-average Hardy inequalities across
`1 ≤ p ≤ q ≤ ∞`, optimal-constant bounds (`β ≤ C_opt ≤ p^{1/q} (p')^{1/p'} β ≤ 2 β`), unit-weight
`b_n ≡ 1` specialization, factor-of-`2` sharpness (`= 2 ↔ p = q = 2`), and a genuine measure-space
counterexample and sharp repair for the omitted semifiniteness/finiteness hypothesis when `p > 1`.

## Main declarations

- `Papers.«arxiv-2606.24044».erratum1Measure`,
  `Papers.«arxiv-2606.24044».cor_charac_erratum_counterexample`: non-semifinite counterexample for
  `p = q = 2` where `w_0 = ∞` and `β = ∞` while the nested-average Hardy inequality holds for all
  functions (both Bochner and nonnegative Lebesgue integrals) with finite constant `C = 2`.
- `Papers.«arxiv-2606.24044».eHardyMeasureLHS_le_of_weightBradleyConst`: unconditional upper bound
  with constant `p^{1/q} (p')^{1/p'} β` whenever `β < ∞`.
- `Papers.«arxiv-2606.24044».cor_charac_of_weightSeq_ne_top`,
  `Papers.«arxiv-2606.24044».cor_charac_of_isSemifinite`: repaired Muckenhoupt–Bradley
  characterizations under blockwise weight finiteness or measure semifiniteness.
- `Papers.«arxiv-2606.24044».cor_charac_b_one`: simplified `β` formula, `L^p(μ)` characterization,
  and upper bound in the unit-weight regime `b_n ≡ 1`.
- `Papers.«arxiv-2606.24044».measureOptConst_bounds`,
  `Papers.«arxiv-2606.24044».cor_charac_factor_bounds`: optimal-constant sandwich bounds,
  attainment, and sharp factor-of-`2` comparison `1 ≤ K_{p,q} ≤ K_{p,p} ≤ 2`.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 2 (Corollary 2, Remark 3, and the factor-of-`2` optimality bounds).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Non-Semifinite Counterexample for Corollary 2 -/

/-- Non-semifinite measure `μ = ∞ • δ_0 + ∑_{k ≥ 1} δ_k` on `ℕ` exhibiting the failure of necessity
when `p = q = 2` and `w_0 = ∞`. -/
noncomputable def erratum1Measure : Measure ℕ :=
  (⊤ : ℝ≥0∞) • Measure.dirac 0 + Measure.sum fun k : ℕ ↦ Measure.dirac (k + 1)

/-- Definitional expansion of `erratum1Measure`. -/
theorem erratum1Measure_def :
    erratum1Measure =
      (⊤ : ℝ≥0∞) • Measure.dirac 0 + Measure.sum fun k : ℕ ↦ Measure.dirac (k + 1) := by
  rfl

private lemma erratum1Measure_singleton_zero : erratum1Measure {0} = ⊤ := by
  rw [erratum1Measure_def]
  simp

private lemma erratum1Measure_singleton_succ (k : ℕ) : erratum1Measure {k + 1} = 1 := by
  rw [erratum1Measure_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_notMem (by simp : (0 : ℕ) ∉ ({k + 1} : Set ℕ)), mul_zero, zero_add,
    Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single k fun j hj ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        indicator_of_notMem (mem_singleton_iff.not.mpr (Nat.succ_injective.ne hj))]]
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma setLIntegral_singleton_nat (ν : Measure ℕ) (n : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x in {n}, g x ∂ν = g n * ν {n} :=
  (setLIntegral_congr_fun (measurableSet_singleton n)
    fun x hx ↦ by rw [mem_singleton_iff.mp hx]).trans (setLIntegral_const {n} (g n))

/-- On `ℕ` equipped with the non-semifinite measure `μ = ∞ • δ_0 + ∑_{k ≥ 1} δ_k`, singleton
partition `X_n = {n}`, exponents `p = q = 2`, weights `b_n = 1` and `M_n = 2^{n + 1}`, and constant
multiplier `m ≡ 1`, the initial block weight satisfies `w_0 = ∞` and `β = ∞`, yet the nested-average
Hardy inequality holds for all `f : ℕ → ℂ` with constant `2`, with genuine Bochner integrability on
every finite-RHS input and the same bound for extended nonnegative Lebesgue integrals. -/
theorem cor_charac_erratum_counterexample :
    let μ := erratum1Measure
    let X_set : ℕ → Set ℕ := fun n ↦ {n}
    let b : ℕ → ℝ≥0∞ := fun _ ↦ 1
    let M : ℕ → ℝ≥0∞ := fun n ↦ 2 ^ (n + 1)
    let m : ℕ → ℂ := fun _ ↦ 1
    weightSeq μ X_set m 2 0 = ∞ ∧
    ¬ weightBradleyConst μ X_set b M 2 2 m < ∞ ∧
    (∀ f : ℕ → ℂ, eHardyMeasureLHS μ X_set b M 2 m f ≤ 2 * eHardyMeasureRHS μ X_set b 2 f) ∧
    (∀ f : ℕ → ℂ, eHardyMeasureRHS μ X_set b 2 f < ∞ →
      ∀ n, IntegrableOn (fun x ↦ m x * f x) (nestedUnion X_set n) μ) ∧
    (∀ f : ℕ → ℂ,
      seqELpNorm (fun n ↦ (M n)⁻¹ * ∫⁻ x in nestedUnion X_set n, ‖m x * f x‖ₑ ∂μ) 2 ≤
        2 * eHardyMeasureRHS μ X_set b 2 f) := by
  intro μ X_set b M m
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hconj : ENNReal.conjExponent 2 = 2 := by
    simp only [ENNReal.conjExponent]
    rw [show (2 : ℝ≥0∞) - 1 = 1 by norm_cast, inv_one]
    norm_num
  have hw0 : weightSeq μ X_set m 2 0 = ∞ := by
    rw [weightSeq_def, hconj, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) h2ne
      Measurable.of_discrete.aestronglyMeasurable]
    simp only [X_set, m, eNorm_one, ENNReal.one_rpow, ENNReal.toReal_ofNat, one_div]
    dsimp only [μ]
    rw [setLIntegral_const, erratum1Measure_singleton_zero, one_mul,
      ENNReal.top_rpow_of_pos (by norm_num)]
  have hBtop : weightBradleyConst μ X_set b M 2 2 m = ∞ := by
    refine top_unique ?_
    rw [weightBradleyConst_def]
    refine le_trans ?_ (mul_le_discreteBradleyConst 2 2
      (fun n ↦ weightScale b 2 n * (M n)⁻¹)
      (fun n ↦ weightScale b 2 n * (weightSeq μ X_set m 2 n)⁻¹) 0)
    have h1 : (2 : ℝ≥0∞)⁻¹ ≤ seqELpNorm ((Ici 0).indicator
        (fun n ↦ weightScale b 2 n * (M n)⁻¹)) 2 := by
      have hs := single_le_seqELpNorm ((Ici 0).indicator
        (fun n ↦ weightScale b 2 n * (M n)⁻¹)) (by norm_num : (1 : ℝ≥0∞) ≤ 2) 0
      simpa [b, M, weightScale_def, h2ne] using hs
    have hv0 : (weightScale b 2 0 * (weightSeq μ X_set m 2 0)⁻¹)⁻¹ = ∞ := by
      simp [b, weightScale_def, h2ne, hw0]
    have h2' : ∞ ≤ seqELpNorm ((Iic 0).indicator
        (fun k ↦ (weightScale b 2 k * (weightSeq μ X_set m 2 k)⁻¹)⁻¹))
        (ENNReal.conjExponent 2) := by
      have hs := single_le_seqELpNorm ((Iic 0).indicator
        (fun k ↦ (weightScale b 2 k * (weightSeq μ X_set m 2 k)⁻¹)⁻¹))
        (ENNReal.HolderConjugate.conjExponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).symm.one_le 0
      simpa [hv0] using hs
    calc ∞ = (2 : ℝ≥0∞)⁻¹ * ∞ := (ENNReal.mul_top (by norm_num)).symm
      _ ≤ _ := mul_le_mul' h1 h2'
  have hR_top_of_ne_zero (f : ℕ → ℂ) (hf0 : f 0 ≠ 0) : eHardyMeasureRHS μ X_set b 2 f = ∞ := by
    refine top_unique ?_
    rw [eHardyMeasureRHS_def, weightedSeqELpNorm_eq_seqELpNorm _ _ (by norm_num)]
    refine le_trans ?_ (single_le_seqELpNorm _ (by norm_num : (1 : ℝ≥0∞) ≤ 2) 0)
    simp only [X_set, b, weightScale_def, h2ne, ↓reduceIte, ENNReal.one_rpow, one_mul]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) h2ne
      Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    dsimp only [μ]
    have hpow_ne0 : ‖f 0‖ₑ ^ (2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (eNorm_ne_zero.mpr hf0)) ENNReal.coe_ne_top).ne'
    rw [setLIntegral_singleton_nat, erratum1Measure_singleton_zero, ENNReal.mul_top hpow_ne0,
      ENNReal.top_rpow_of_pos (by norm_num)]
  have hlintegral_bound (f : ℕ → ℂ) :
      seqELpNorm (fun n ↦ (M n)⁻¹ * ∫⁻ x in nestedUnion X_set n, ‖m x * f x‖ₑ ∂μ) 2 ≤
        2 * eHardyMeasureRHS μ X_set b 2 f := by
    by_cases hf0 : f 0 = 0
    · let u : ℕ → ℝ≥0∞ := fun n ↦ (M n)⁻¹
      let v : ℕ → ℝ≥0∞ := fun _ ↦ 1
      let a : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then 0 else ‖f k‖ₑ
      have hB_le : discreteBradleyConst 2 2 u v ≤ 1 := by
        rw [discreteBradleyConst_le_iff]
        intro N
        have h2 : seqELpNorm ((Iic N).indicator (fun k ↦ (v k)⁻¹)) (ENNReal.conjExponent 2) ≤
            ((N + 1 : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
          rw [hconj, seqELpNorm_indicator_eq_tsum _ _ h2ne, ENNReal.toReal_ofNat]
          simp only [v, inv_one]
          rw [tsum_eq_sum (s := Finset.Iic N) fun k hk ↦
            indicator_of_notMem (by simpa using hk) _]
          have hsum_ind : ∑ k ∈ Finset.Iic N, (Iic N).indicator (fun _ ↦ (1 : ℝ≥0∞) ^ (2 : ℝ)) k =
              ((N + 1 : ℕ) : ℝ≥0∞) := by
            rw [Finset.sum_congr rfl fun k hk ↦ by
              rw [indicator_of_mem (mem_Iic.mpr (Finset.mem_Iic.mp hk)), ENNReal.one_rpow]]
            simp [Nat.card_Iic]
          rw [hsum_ind]
        have h1_tight : seqELpNorm ((Ici N).indicator u) 2 ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ (N + 1) := by
          rw [seqELpNorm_indicator_eq_tsum _ _ h2ne, ENNReal.toReal_ofNat, one_div,
            ENNReal.rpow_inv_le_iff (by norm_num)]
          have hgeom : ∑' n : ℕ, (Ici N).indicator (fun k ↦ u k ^ (2 : ℝ)) n ≤
              ∑' k : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ (N + 1 + k) := by
            rw [← (add_left_injective N).tsum_eq (fun n hn ↦ ⟨n - N, by
              have hN : N ≤ n := by_contra fun h ↦
                hn (indicator_of_notMem (by simpa using h) _)
              exact Nat.sub_add_cancel hN⟩)]
            refine tsum_le_tsum fun k ↦ ?_
            rw [indicator_of_mem (mem_Ici.mpr (Nat.le_add_left N k))]
            simp only [u, M]
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              ENNReal.inv_pow, ← pow_mul, mul_comm (k + N + 1) 2, pow_mul,
              ← ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num,
              show k + N + 1 = N + 1 + k by omega]
          have hsum_tail : ∑' k : ℕ, ((4 : ℝ≥0∞)⁻¹) ^ (N + 1 + k) =
              ENNReal.ofReal (4 / 3) * ((4 : ℝ≥0∞)⁻¹) ^ (N + 1) := by
            simp_rw [pow_add, ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_geometric]
            have h4inv : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
            have hsub : ((1 : ℝ≥0∞) - 4⁻¹)⁻¹ = ENNReal.ofReal (4 / 3) := by
              rw [← ENNReal.ofReal_one, h4inv, ← ENNReal.ofReal_sub _ (by norm_num),
                ← ENNReal.ofReal_inv_of_pos (by norm_num)]
              norm_num
            rw [hsub, mul_comm]
          calc ∑' n : ℕ, (Ici N).indicator (fun k ↦ u k ^ (2 : ℝ)) n
              ≤ ENNReal.ofReal (4 / 3) * ((4 : ℝ≥0∞)⁻¹) ^ (N + 1) := hgeom.trans_eq hsum_tail
            _ ≤ ENNReal.ofReal 4 * ((4 : ℝ≥0∞)⁻¹) ^ (N + 1) := by
                have h43 : ENNReal.ofReal (4 / 3) ≤ ENNReal.ofReal 4 :=
                  ENNReal.ofReal_le_ofReal (by norm_num)
                gcongr
            _ = (2 * ((2 : ℝ≥0∞)⁻¹) ^ (N + 1)) ^ (2 : ℝ) := by
                have h24 : (2 : ℝ≥0∞)⁻¹ ^ 2 = 4⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
                rw [show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num,
                  show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                  mul_pow, ← pow_mul, mul_comm (N + 1) 2, pow_mul, h24]
                norm_num
        have hN_le : ((N + 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ N := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_self (n := N) (by norm_num : 1 < 2))
        have hNp : ((N + 1 : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) ≤ (2 : ℝ≥0∞) ^ N := by
          refine (ENNReal.rpow_le_rpow hN_le (by norm_num)).trans ?_
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) N])
        calc seqELpNorm ((Ici N).indicator u) 2 *
              seqELpNorm ((Iic N).indicator (fun k ↦ (v k)⁻¹)) (ENNReal.conjExponent 2)
            ≤ (2 * ((2 : ℝ≥0∞)⁻¹) ^ (N + 1)) * (2 : ℝ≥0∞) ^ N :=
              (mul_le_mul' h1_tight h2).trans (by gcongr)
          _ = 2 * (((2 : ℝ≥0∞)⁻¹) ^ N * (2 : ℝ≥0∞) ^ N) * (2 : ℝ≥0∞)⁻¹ := by
              rw [pow_succ']; ring
          _ = 1 := by
              rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) h2ne, one_pow, mul_one,
                ENNReal.mul_inv_cancel (by norm_num) h2ne]
      have hRHS_eq : seqELpNorm (fun k ↦ v k * a k) 2 = eHardyMeasureRHS μ X_set b 2 f := by
        rw [eHardyMeasureRHS_def, weightedSeqELpNorm_eq_seqELpNorm _ _ (by norm_num)]
        congr 1; ext k
        simp only [v, one_mul, b, weightScale_def, h2ne, ↓reduceIte, ENNReal.one_rpow, X_set]
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) h2ne
          Measurable.of_discrete.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        dsimp only [μ]
        rcases k with _ | k
        · rw [setLIntegral_singleton_nat, hf0]; simp [a]
        · simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [setLIntegral_singleton_nat, erratum1Measure_singleton_succ, mul_one,
            ← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one]
      have hLHS_eq : seqELpNorm (fun n ↦ (M n)⁻¹ *
            ∫⁻ x in nestedUnion X_set n, ‖m x * f x‖ₑ ∂μ) 2 =
          seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a k) 2 := by
        congr 1; ext n; congr 1
        rw [setLIntegral_nestedUnion μ (fun _ ↦ measurableSet_singleton _)
          (fun i j hij ↦ by dsimp only [X_set]; simp [hij]) n]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [X_set, μ]
        rcases k with _ | k
        · rw [setLIntegral_singleton_nat]; simp [m, a, hf0]
        · rw [setLIntegral_singleton_nat, erratum1Measure_singleton_succ]; simp [m, a]
      rw [hLHS_eq]
      rcases eq_or_ne (eHardyMeasureRHS μ X_set b 2 f) ⊤ with htop | hfin
      · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
      · have hRlt : seqELpNorm (fun k ↦ v k * a k) 2 < ∞ := by
          simpa [hRHS_eq] using lt_top_iff_ne_top.mpr hfin
        have hd := seqELpNorm_discreteHardy_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) le_rfl
          u v a (hB_le.trans_lt (by norm_num)) hRlt
        have hfac2 : discreteHardyFactor 2 2 = 2 :=
          (discreteHardyFactor_eq_two_iff (by norm_num) le_rfl).mpr ⟨rfl, rfl⟩
        rw [hfac2, hRHS_eq] at hd
        refine hd.trans ?_
        have h2B : 2 * discreteBradleyConst 2 2 u v ≤ 2 := by
          simpa using mul_le_mul_right hB_le 2
        gcongr
    · rw [hR_top_of_ne_zero f hf0, ENNReal.mul_top (by norm_num)]
      exact le_top
  refine ⟨hw0, by simp [hBtop], fun f ↦ ?_, fun f hR n ↦ ?_, hlintegral_bound⟩
  · refine le_trans ?_ (hlintegral_bound f)
    rw [eHardyMeasureLHS_def, weightedSeqELpNorm_eq_seqELpNorm _ _ (by norm_num)]
    refine seqELpNorm_mono (fun n ↦ ?_) 2
    simp only [b, weightScale_def, h2ne, ↓reduceIte, ENNReal.one_rpow, one_mul]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  · have hf0 : f 0 = 0 := by_contra fun hne ↦ hR.ne (hR_top_of_ne_zero f hne)
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    change ∫⁻ x in nestedUnion X_set n, ‖m x * f x‖ₑ ∂μ < ∞
    rw [setLIntegral_nestedUnion μ (fun _ ↦ measurableSet_singleton _)
      (fun i j hij ↦ by dsimp only [X_set]; simp [hij]) n]
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    dsimp only [X_set, μ]
    rcases k with _ | k
    · rw [setLIntegral_singleton_nat]; simp [m, hf0]
    · rw [setLIntegral_singleton_nat, erratum1Measure_singleton_succ]; simp [m]

/-! ### Repaired Characterization (Corollary 2) and Optimal-Constant Bounds -/

private lemma weightScale_pos {b : ℕ → ℝ≥0∞} (hb : ∀ n, 0 < b n ∧ b n < ∞)
    (r : ℝ≥0∞) (hr : 1 ≤ r) (n : ℕ) : 0 < weightScale b r n := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp [weightScale_def, (hb n).1.ne']
  · simp only [weightScale_def, hrt, ↓reduceIte]
    exact ENNReal.rpow_pos (hb n).1 (hb n).2.ne

private lemma weightScale_ne_top {b : ℕ → ℝ≥0∞} (hb : ∀ n, 0 < b n ∧ b n < ∞)
    (r : ℝ≥0∞) (hr : 1 ≤ r) (n : ℕ) : weightScale b r n ≠ ∞ := by
  rcases eq_or_ne r ∞ with rfl | hrt
  · simp [weightScale_def, (hb n).1.ne']
  · have hr0 : 0 < r.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hrt hr)
    simp only [weightScale_def, hrt, ↓reduceIte]
    exact (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hr0).le (hb n).2.ne).ne

private lemma weightBradleyConst_le_of_measure_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hsemif : p = 1 → IsSemifinite μ)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ)
    (hw_ne_top : ∀ n, weightSeq μ X_set m p n ≠ ∞) {C : ℝ≥0∞}
    (hC : ∀ f : X → ℂ, Measurable f →
      eHardyMeasureLHS μ X_set b M q m f ≤ C * eHardyMeasureRHS μ X_set b p f) :
    weightBradleyConst μ X_set b M p q m ≤ C := by
  have hq : 1 ≤ q := hp.trans hpq
  let w : ℕ → ℝ≥0∞ := weightSeq μ X_set m p
  let u : ℕ → ℝ≥0∞ := fun n ↦ weightScale b q n * (M n)⁻¹
  let v : ℕ → ℝ≥0∞ := fun n ↦ weightScale b p n * (w n)⁻¹
  rw [weightBradleyConst_def]
  refine discreteBradleyConst_le_of_norm_bound hp hpq fun a ha_lt ↦ ?_
  have ha0_of_w0 (k : ℕ) (hwk0 : w k = 0) : a k = 0 := by
    by_contra hak
    have hvk : v k = ∞ := by
      simp only [v, hwk0, ENNReal.inv_zero]
      exact ENNReal.mul_top (weightScale_pos hb p hp k).ne'
    have hle := single_le_seqELpNorm (fun j ↦ v j * ‖a j‖ₑ) hp k
    rw [hvk, ENNReal.top_mul (eNorm_ne_zero.mpr hak)] at hle
    exact ha_lt.ne (top_unique hle)
  let c : ℕ → ℂ := fun k ↦ if w k = 0 then 0 else ((a k / (w k).toReal : ℝ) : ℂ)
  have hwc (k : ℕ) : ((w k).toReal : ℂ) * c k = (a k : ℂ) := by
    by_cases hwk0 : w k = 0
    · simp [c, hwk0, ha0_of_w0 k hwk0]
    · have hwk_pos : 0 < (w k).toReal := ENNReal.toReal_pos hwk0 (hw_ne_top k)
      simp only [c, hwk0, ↓reduceIte, ← Complex.ofReal_mul, mul_div_cancel₀ _ hwk_pos.ne']
  have hvc (k : ℕ) : weightScale b p k * ‖c k‖ₑ = v k * ‖a k‖ₑ := by
    by_cases hwk0 : w k = 0
    · simp [c, hwk0, ha0_of_w0 k hwk0]
    · have hwk_pos : 0 < (w k).toReal := ENNReal.toReal_pos hwk0 (hw_ne_top k)
      have hck : ‖c k‖ₑ = (w k)⁻¹ * ‖a k‖ₑ := by
        simp only [c, hwk0, ↓reduceIte]
        rw [← eNorm_norm (((a k / (w k).toReal : ℝ) : ℂ)), Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos hwk_pos, Real.eNorm_eq_ofReal (div_nonneg (abs_nonneg _) hwk_pos.le),
          ENNReal.ofReal_div_of_pos hwk_pos, ENNReal.ofReal_toReal (hw_ne_top k),
          ← Real.eNorm_eq_ofReal (abs_nonneg _), ← Real.norm_eq_abs, eNorm_norm, div_eq_mul_inv,
          mul_comm]
      simp only [v, hck, mul_assoc]
  have hd := (prop_equiv_of_weightSeq_lt_top μ hp hpq hsemif hXm hXd b M hb hM hm_meas
    (fun n ↦ lt_top_iff_ne_top.mpr (hw_ne_top n)) C).mp hC c
  rw [eHardyDiscreteLHS_def, weightedSeqELpNorm_eq_seqELpNorm b _ hq,
    weightedSeqELpNorm_eq_seqELpNorm b _ hp] at hd
  have hLHS_eq : seqELpNorm (fun n ↦ weightScale b q n *
        ((M n)⁻¹ * ‖∑ k ∈ Finset.Iic n, ((weightSeq μ X_set m p k).toReal : ℂ) * c k‖ₑ)) q =
      seqELpNorm (fun n ↦ u n * ‖∑ k ∈ Finset.Iic n, a k‖ₑ) q := by
    congr 1; ext n
    dsimp only [w] at hwc
    simp only [u, hwc, ← Complex.ofReal_sum, mul_assoc]
    rw [← eNorm_norm ((∑ k ∈ Finset.Iic n, a k : ℝ) : ℂ), Complex.norm_real, eNorm_norm]
  have hRHS_eq : seqELpNorm (fun k ↦ weightScale b p k * ‖c k‖ₑ) p =
      seqELpNorm (fun k ↦ v k * ‖a k‖ₑ) p := by congr 1; ext k; exact hvc k
  rwa [hLHS_eq, hRHS_eq] at hd

/-- Sharp upper bound for the measure-space nested-average Hardy inequality: whenever
`β = weightBradleyConst μ X_set b M p q m < ∞` (which automatically forces `w_n < ∞` for all `n`),
the inequality holds for all `μ`-a.e. strongly measurable functions with explicit constant
`p^{1/q} (p')^{1/p'} β`. -/
theorem eHardyMeasureLHS_le_of_weightBradleyConst {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ)
    (hB : weightBradleyConst μ X_set b M p q m < ∞)
    {f : X → ℂ} (hf_meas : AEStronglyMeasurable f μ) :
    eHardyMeasureLHS μ X_set b M q m f ≤
      discreteHardyFactor p q * weightBradleyConst μ X_set b M p q m *
        eHardyMeasureRHS μ X_set b p f := by
  have hq : 1 ≤ q := hp.trans hpq
  let w : ℕ → ℝ≥0∞ := weightSeq μ X_set m p
  let u : ℕ → ℝ≥0∞ := fun n ↦ weightScale b q n * (M n)⁻¹
  let v : ℕ → ℝ≥0∞ := fun n ↦ weightScale b p n * (w n)⁻¹
  have hw_ne_top (k : ℕ) : w k ≠ ∞ := by
    intro hwkt
    have h1 : u k ≤ seqELpNorm ((Ici k).indicator u) q := by
      simpa using single_le_seqELpNorm ((Ici k).indicator u) hq k
    have hu_pos : 0 < u k :=
      ENNReal.mul_pos (weightScale_pos hb q hq k).ne' (ENNReal.inv_ne_zero.mpr (hM k).2.ne)
    have hv_inv : (v k)⁻¹ = ∞ := by simp [v, hwkt]
    have h2 : ∞ ≤ seqELpNorm ((Iic k).indicator (fun j ↦ (v j)⁻¹)) (ENNReal.conjExponent p) := by
      have hs := single_le_seqELpNorm ((Iic k).indicator (fun j ↦ (v j)⁻¹))
        (ENNReal.HolderConjugate.conjExponent hp).symm.one_le k
      simpa [hv_inv] using hs
    have hle := (mul_le_mul' h1 h2).trans (mul_le_discreteBradleyConst p q u v k)
    rw [ENNReal.mul_top hu_pos.ne', ← weightBradleyConst_def] at hle
    exact hB.ne (top_unique hle)
  refine eHardyMeasureLHS_le_of_discrete μ hXm hXd b M hp hpq hm_meas hf_meas fun a ↦ ?_
  rw [weightedSeqELpNorm_eq_seqELpNorm b _ hq, weightedSeqELpNorm_eq_seqELpNorm b a hp]
  let a' : ℕ → ℝ≥0∞ := fun k ↦ if w k = 0 then 0 else w k * a k
  have hwa (k : ℕ) : weightSeq μ X_set m p k * a k = a' k := by
    change w k * a k = a' k; by_cases hwk0 : w k = 0 <;> simp [a', hwk0]
  have hva (k : ℕ) : v k * a' k ≤ weightScale b p k * a k := by
    by_cases hwk0 : w k = 0
    · simp [a', hwk0]
    · simp only [a', v, hwk0, ↓reduceIte]
      rw [mul_assoc, ← mul_assoc (w k)⁻¹ (w k) (a k),
        ENNReal.inv_mul_cancel hwk0 (hw_ne_top k), one_mul]
  have hLHS_eq : seqELpNorm (fun n ↦ weightScale b q n *
        ((M n)⁻¹ * ∑ k ∈ Finset.Iic n, weightSeq μ X_set m p k * a k)) q =
      seqELpNorm (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a' k) q := by
    congr 1; ext n; simp only [u, hwa, mul_assoc]
  rw [hLHS_eq]
  rcases eq_or_ne (seqELpNorm (fun k ↦ weightScale b p k * a k) p) ⊤ with htop | hfin
  · rcases eq_or_ne (discreteHardyFactor p q * weightBradleyConst μ X_set b M p q m) 0 with
        hc0 | hcpos
    · have hB0 : discreteBradleyConst p q u v = 0 := by
        rw [← weightBradleyConst_def]
        rcases mul_eq_zero.mp hc0 with hf0 | hB0
        · exact absurd hf0 (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one
            (one_le_discreteHardyFactor hp hpq)))
        · exact hB0
      have hw0 (k : ℕ) : w k = 0 := by
        have hmul := (mul_le_discreteBradleyConst p q u v k).trans_eq hB0
        rw [nonpos_iff_eq_zero, mul_eq_zero] at hmul
        rcases hmul with hu0 | hv0
        · have h1 : u k ≤ seqELpNorm ((Ici k).indicator u) q := by
            simpa using single_le_seqELpNorm ((Ici k).indicator u) hq k
          have hu_pos : 0 < u k :=
            ENNReal.mul_pos (weightScale_pos hb q hq k).ne' (ENNReal.inv_ne_zero.mpr (hM k).2.ne)
          exact absurd (h1.trans hu0.le) hu_pos.not_ge
        · by_contra hwk0
          have hv_pos : 0 < (v k)⁻¹ := by
            dsimp only [v]
            rw [ENNReal.mul_inv (Or.inl (weightScale_pos hb p hp k).ne')
              (Or.inl (weightScale_ne_top hb p hp k)), inv_inv]
            exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (weightScale_ne_top hb p hp k)) hwk0
          have hle := single_le_seqELpNorm ((Iic k).indicator (fun j ↦ (v j)⁻¹))
            (ENNReal.HolderConjugate.conjExponent hp).symm.one_le k
          rw [indicator_of_mem (mem_Iic.mpr le_rfl), hv0] at hle
          exact hv_pos.not_ge hle
      have hfn0 : (fun n ↦ u n * ∑ k ∈ Finset.Iic n, a' k) = 0 := by ext n; simp [a', hw0]
      simp [hfn0, seqELpNorm_zero hq]
    · rw [htop, ENNReal.mul_top hcpos]; exact le_top
  · have ha'lt : seqELpNorm (fun k ↦ v k * a' k) p < ∞ :=
      (seqELpNorm_mono hva p).trans_lt (lt_top_iff_ne_top.mpr hfin)
    rw [weightBradleyConst_def] at hB ⊢
    refine (seqELpNorm_discreteHardy_le hp hpq u v a' hB ha'lt).trans ?_
    have hmon := seqELpNorm_mono hva p
    gcongr

/-- Repaired Muckenhoupt–Bradley characterization under blockwise weight finiteness: for
`1 ≤ p ≤ q ≤ ∞`, `(X, μ)` a measure space (semifinite if `p = 1`), `(X_n)` pairwise disjoint
measurable sets, positive finite weights `(b_n), (M_n)`, and measurable `m : X → ℂ` satisfying
`weightSeq μ X_set m p n ≠ ∞` for all `n`, the nested-average Hardy inequality holds with some
finite constant if and only if `weightBradleyConst μ X_set b M p q m < ∞`. -/
theorem cor_charac_of_weightSeq_ne_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hsemif : p = 1 → IsSemifinite μ)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ)
    (hw_ne_top : ∀ n, weightSeq μ X_set m p n ≠ ∞) :
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : X → ℂ, Measurable f →
      eHardyMeasureLHS μ X_set b M q m f ≤ C * eHardyMeasureRHS μ X_set b p f) ↔
      weightBradleyConst μ X_set b M p q m < ∞ := by
  constructor
  · rintro ⟨C, hCtop, hC⟩
    exact (weightBradleyConst_le_of_measure_bound μ hp hpq hsemif hXm hXd b M hb hM
      hm_meas hw_ne_top hC).trans_lt hCtop
  · intro hB
    refine ⟨discreteHardyFactor p q * weightBradleyConst μ X_set b M p q m,
      ENNReal.mul_lt_top (lt_of_le_of_lt (discreteHardyFactor_le_two hp hpq) (by norm_num)) hB,
      fun f hf_meas ↦ eHardyMeasureLHS_le_of_weightBradleyConst μ hp hpq hXm hXd b M hb hM
        hm_meas hB hf_meas.aestronglyMeasurable⟩

/-- Repaired Muckenhoupt–Bradley characterization on semifinite measure spaces across all
`1 ≤ p ≤ q ≤ ∞`: when `[IsSemifinite μ]` holds, any finite nested-average Hardy bound automatically
forces `weightSeq μ X_set m p n < ∞` for every `n`, yielding the unconditional equivalence for
every measurable multiplier `m`. -/
theorem cor_charac_of_isSemifinite {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsSemifinite μ]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ) :
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : X → ℂ, Measurable f →
      eHardyMeasureLHS μ X_set b M q m f ≤ C * eHardyMeasureRHS μ X_set b p f) ↔
      weightBradleyConst μ X_set b M p q m < ∞ := by
  have hq : 1 ≤ q := hp.trans hpq
  constructor
  · rintro ⟨C, hCtop, hC⟩
    have hw_ne_top (k : ℕ) : weightSeq μ X_set m p k ≠ ∞ := by
      intro hwkt
      have hcoeff_pos : 0 < weightScale b q k * (M k)⁻¹ :=
        ENNReal.mul_pos (weightScale_pos hb q hq k).ne' (ENNReal.inv_ne_zero.mpr (hM k).2.ne)
      have hcoeff_ne_top : weightScale b q k * (M k)⁻¹ ≠ ∞ :=
        ENNReal.mul_ne_top (weightScale_ne_top hb q hq k) (ENNReal.inv_ne_top.mpr (hM k).1.ne')
      have hRtop : C * weightScale b p k < ∞ :=
        ENNReal.mul_lt_top hCtop (lt_top_iff_ne_top.mpr (weightScale_ne_top hb p hp k))
      have hdiv_top : C * weightScale b p k / (weightScale b q k * (M k)⁻¹) < ∞ :=
        ENNReal.div_lt_top hRtop.ne hcoeff_pos.ne'
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hdiv_top.ne
      rw [weightSeq_def] at hwkt
      obtain ⟨φ, hφ_meas, hφ_supp, hφ_norm, hφ_int, hφ_eq⟩ :=
        exists_dual_witness_gt_on_measurableSet (X := X) (𝕜 := ℂ) (hXm k) hp hm_meas.restrict
          hwkt (N : ℝ≥0)
      have hbd := hC φ hφ_meas
      have hRHS_le : eHardyMeasureRHS μ X_set b p φ ≤ weightScale b p k := by
        rw [eHardyMeasureRHS_def, weightedSeqELpNorm_eq_seqELpNorm _ _ hp]
        have hfn : (fun n ↦ weightScale b p n * eLpNorm φ p (μ.restrict (X_set n))) =
            Pi.single k (weightScale b p k * eLpNorm φ p (μ.restrict (X_set k))) := by
          ext n
          by_cases hn : n = k
          · subst hn; simp
          · simp only [Pi.single_eq_of_ne hn, mul_eq_zero]
            refine Or.inr (eLpNorm_eq_zero_of_ae_zero ?_)
            rw [EventuallyEq, ae_restrict_iff' (hXm n)]
            exact ae_of_all _ fun x hx ↦ hφ_supp x ((hXd (Ne.symm hn)).notMem_of_mem_right hx)
        rw [hfn]
        have hsing : seqELpNorm (Pi.single k (weightScale b p k *
            eLpNorm φ p (μ.restrict (X_set k)))) p =
            weightScale b p k * eLpNorm φ p (μ.restrict (X_set k)) := by
          rcases eq_or_ne p ∞ with rfl | hpt
          · rw [seqELpNorm_top]
            refine le_antisymm (iSup_le fun n ↦ by by_cases hn : n = k <;> simp [hn]) ?_
            simpa using le_iSup (Pi.single k (weightScale b ∞ k *
              eLpNorm φ ∞ (μ.restrict (X_set k)))) k
          · have hp0 : 0 < p.toReal :=
              one_pos.trans_le (by simpa using ENNReal.toReal_mono hpt hp)
            rw [seqELpNorm_of_ne_top _ hpt]
            have hpow : (fun n : ℕ ↦ (Pi.single k (weightScale b p k *
                  eLpNorm φ p (μ.restrict (X_set k))) n) ^ p.toReal) =
                Pi.single k ((weightScale b p k *
                  eLpNorm φ p (μ.restrict (X_set k))) ^ p.toReal) := by
              ext n
              by_cases hn : n = k
              · subst hn; simp
              · simp [hn, ENNReal.zero_rpow_of_pos hp0]
            rw [hpow, tsum_pi_single, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
              ENNReal.rpow_one]
        rw [hsing]
        exact mul_le_of_le_one_right' hφ_norm
      have hLHS_ge : (weightScale b q k * (M k)⁻¹) * (N : ℝ≥0∞) ≤
          eHardyMeasureLHS μ X_set b M q m φ := by
        rw [eHardyMeasureLHS_def, weightedSeqELpNorm_eq_seqELpNorm _ _ hq]
        refine le_trans ?_ (single_le_seqELpNorm _ hq k)
        rw [mul_assoc]
        gcongr
        have hint_eq : ∫ x in nestedUnion X_set k, m x * φ x ∂μ = ((N : ℝ) : ℂ) := by
          rw [nestedUnion_def, integral_biUnion_finset (Finset.Iic k) (fun j _ ↦ hXm j)
            (fun _ _ _ _ hij ↦ hXd hij)]
          · rw [Finset.sum_eq_single_of_mem k (Finset.mem_Iic.mpr le_rfl)]
            · simpa [RCLike.ofReal_eq_complex_ofReal] using hφ_eq
            · intro j _ hj
              refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
              simp [hφ_supp x ((hXd (Ne.symm hj)).notMem_of_mem_right hx)]
          · intro j _
            by_cases hj : j = k
            · subst hj; exact hφ_int
            · refine (integrableOn_zero (μ := μ) (s := X_set j)).congr_fun (fun x hx ↦ ?_) (hXm j)
              simp [hφ_supp x ((hXd (Ne.symm hj)).notMem_of_mem_right hx)]
        rw [hint_eq, ← eNorm_norm (((N : ℝ) : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg N), Real.eNorm_eq_ofReal (Nat.cast_nonneg N),
          ENNReal.ofReal_natCast]
      have hle : (weightScale b q k * (M k)⁻¹) * (N : ℝ≥0∞) ≤ C * weightScale b p k :=
        hLHS_ge.trans (hbd.trans (by gcongr))
      rw [mul_comm (weightScale b q k * (M k)⁻¹) (N : ℝ≥0∞),
        ← ENNReal.le_div_iff_mul_le (Or.inl hcoeff_pos.ne') (Or.inl hcoeff_ne_top)] at hle
      exact hN.not_ge hle
    exact (cor_charac_of_weightSeq_ne_top μ hp hpq (fun _ ↦ inferInstance) hXm hXd b M hb hM
      hm_meas hw_ne_top).mp ⟨C, hCtop, hC⟩
  · intro hB
    refine ⟨discreteHardyFactor p q * weightBradleyConst μ X_set b M p q m,
      ENNReal.mul_lt_top (lt_of_le_of_lt (discreteHardyFactor_le_two hp hpq) (by norm_num)) hB,
      fun f hf_meas ↦ eHardyMeasureLHS_le_of_weightBradleyConst μ hp hpq hXm hXd b M hb hM
        hm_meas hB hf_meas.aestronglyMeasurable⟩

/-- Unit-weight (`b_n ≡ 1`) characterization and explicit bound: `weightBradleyConst` simplifies to
`sup_N ‖1_{≥ N} M⁻¹‖_{ℓ^q} ‖1_{≤ N} w‖_{ℓ^{p'}}`, the right-hand side reduces to `‖f‖_{L^p(μ)}`,
and on a semifinite measure space boundedness against `‖f‖_{L^p(μ)}` holds if and only if
`weightBradleyConst μ X_set 1 M p q m < ∞`, with explicit constant `p^{1/q} (p')^{1/p'} β`. -/
theorem cor_charac_b_one {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsSemifinite μ]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j)) (hXu : ⋃ k, X_set k = univ)
    (M : ℕ → ℝ≥0∞) (hM : ∀ n, 0 < M n ∧ M n < ∞) {m : X → ℂ}
    (hm_meas : AEStronglyMeasurable m μ) :
    weightBradleyConst μ X_set 1 M p q m =
      (⨆ N : ℕ, seqELpNorm ((Ici N).indicator (fun n ↦ (M n)⁻¹)) q *
        seqELpNorm ((Iic N).indicator (weightSeq μ X_set m p)) (ENNReal.conjExponent p)) ∧
    ((∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : X → ℂ, Measurable f →
      eHardyMeasureLHS μ X_set 1 M q m f ≤ C * eLpNorm f p μ) ↔
      weightBradleyConst μ X_set 1 M p q m < ∞) ∧
    (weightBradleyConst μ X_set 1 M p q m < ∞ → ∀ f : X → ℂ, AEStronglyMeasurable f μ →
      eHardyMeasureLHS μ X_set 1 M q m f ≤
        discreteHardyFactor p q * weightBradleyConst μ X_set 1 M p q m * eLpNorm f p μ) := by
  have hb1 : ∀ n : ℕ, 0 < (1 : ℕ → ℝ≥0∞) n ∧ (1 : ℕ → ℝ≥0∞) n < ∞ :=
    fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩
  have hscale1 (r : ℝ≥0∞) (n : ℕ) : weightScale 1 r n = 1 := by
    rw [weightScale_def]
    simp [ENNReal.one_rpow]
  refine ⟨?_, ?_, fun hB f hf_meas ↦ ?_⟩
  · rw [weightBradleyConst_def, discreteBradleyConst_def]
    refine iSup_congr fun N ↦ ?_
    congr 2
    · ext n; simp [hscale1]
    · ext k; simp [hscale1]
  · rw [← cor_charac_of_isSemifinite μ hp hpq hXm hXd 1 M hb1 hM hm_meas]
    refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall_congr' fun f ↦
      imp_congr_right fun hf ↦ ?_
    rw [eHardyMeasureRHS_one_eq_eLpNorm μ hXm hXd hXu hp hf.aestronglyMeasurable]
  · rw [← eHardyMeasureRHS_one_eq_eLpNorm μ hXm hXd hXu hp hf_meas]
    exact eHardyMeasureLHS_le_of_weightBradleyConst μ hp hpq hXm hXd 1 M hb1 hM hm_meas hB hf_meas

/-- Optimal-constant sandwich bounds and attainment for the measure-space nested-average Hardy
inequality: `β ≤ C_opt ≤ K_{p,q} β ≤ 2 β`, with attainment across all `μ`-a.e. strongly measurable
functions whenever `C_opt < ∞`. -/
theorem measureOptConst_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hsemif : p = 1 → IsSemifinite μ)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (b M : ℕ → ℝ≥0∞) (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm_meas : AEStronglyMeasurable m μ)
    (hw_ne_top : ∀ n, weightSeq μ X_set m p n ≠ ∞) :
    weightBradleyConst μ X_set b M p q m ≤ measureOptConst μ X_set b M p q m ∧
    measureOptConst μ X_set b M p q m ≤
      discreteHardyFactor p q * weightBradleyConst μ X_set b M p q m ∧
    discreteHardyFactor p q * weightBradleyConst μ X_set b M p q m ≤
      2 * weightBradleyConst μ X_set b M p q m ∧
    (measureOptConst μ X_set b M p q m < ∞ → ∀ f : X → ℂ, AEStronglyMeasurable f μ →
      eHardyMeasureLHS μ X_set b M q m f ≤
        measureOptConst μ X_set b M p q m * eHardyMeasureRHS μ X_set b p f) := by
  have hlow : weightBradleyConst μ X_set b M p q m ≤ measureOptConst μ X_set b M p q m := by
    rw [measureOptConst_def]
    exact le_sInf fun C hC ↦
      weightBradleyConst_le_of_measure_bound μ hp hpq hsemif hXm hXd b M hb hM hm_meas hw_ne_top hC
  have hup : measureOptConst μ X_set b M p q m ≤
      discreteHardyFactor p q * weightBradleyConst μ X_set b M p q m := by
    rcases eq_or_ne (weightBradleyConst μ X_set b M p q m) ∞ with hBt | hBfin
    · rw [hBt, ENNReal.mul_top (pos_iff_ne_zero.mp
        (lt_of_lt_of_le zero_lt_one (one_le_discreteHardyFactor hp hpq)))]
      exact le_top
    · rw [measureOptConst_def]
      exact sInf_le fun f hf ↦ eHardyMeasureLHS_le_of_weightBradleyConst μ hp hpq hXm hXd b M hb hM
        hm_meas (lt_top_iff_ne_top.mpr hBfin) hf.aestronglyMeasurable
  have hfac2 : discreteHardyFactor p q * weightBradleyConst μ X_set b M p q m ≤
      2 * weightBradleyConst μ X_set b M p q m := by
    have h2 := discreteHardyFactor_le_two hp hpq
    gcongr
  refine ⟨hlow, hup, hfac2, fun hCopt ↦ ?_⟩
  rw [← eHardyMeasure_forall_measurable_iff_aeStronglyMeasurable]
  intro f hf
  set R := eHardyMeasureRHS μ X_set b p f
  rcases eq_or_ne R 0 with hR0 | hRpos
  · rw [measureOptConst_def, sInf_lt_iff] at hCopt
    obtain ⟨C, hCmem, _⟩ := hCopt
    exact (hCmem f hf).trans (by simp [R, hR0])
  · rcases eq_or_ne R ∞ with hRtop | hRfin
    · rcases eq_or_ne (measureOptConst μ X_set b M p q m) 0 with hC0 | hCpos
      · have hB0 : weightBradleyConst μ X_set b M p q m = 0 :=
          le_antisymm (hlow.trans_eq hC0) bot_le
        have hbd := eHardyMeasureLHS_le_of_weightBradleyConst μ hp hpq hXm hXd b M hb hM hm_meas
          (by simp [hB0]) hf.aestronglyMeasurable
        simpa [hB0, hC0] using hbd
      · rw [hRtop, ENNReal.mul_top hCpos]
        exact le_top
    · rw [measureOptConst_def, ← ENNReal.div_le_iff_le_mul (Or.inl hRpos) (Or.inl hRfin)]
      exact le_sInf fun C hC ↦
        (ENNReal.div_le_iff_le_mul (Or.inl hRpos) (Or.inl hRfin)).mpr (hC f hf)

/-- Factor-of-`2` optimality bounds: for `1 ≤ p ≤ q ≤ ∞`,
`1 ≤ p^{1/q} (p')^{1/p'} ≤ p^{1/p} (p')^{1/p'} ≤ 2`, with equality `= 2` if and only if
`p = 2` and `q = 2`. -/
theorem cor_charac_factor_bounds {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    1 ≤ discreteHardyFactor p q ∧
    discreteHardyFactor p q ≤ discreteHardyFactor p p ∧
    discreteHardyFactor p p ≤ 2 ∧
    (discreteHardyFactor p q = 2 ↔ p = 2 ∧ q = 2) := by
  refine ⟨one_le_discreteHardyFactor hp hpq, ?_, discreteHardyFactor_le_two hp le_rfl,
    discreteHardyFactor_eq_two_iff hp hpq⟩
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp [discreteHardyFactor_def, ENNReal.conjExponent]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = ∞ := top_le_iff.mp hpq
    exact le_rfl
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  rw [discreteHardyFactor_def, discreteHardyFactor_def]
  refine mul_le_mul' ?_ le_rfl
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, ENNReal.ofReal_rpow_of_pos hp0]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hpr.le (one_div_pos.mpr hp0).le)
  · have hqr : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqt hpq
    rw [ENNReal.ofReal_rpow_of_pos hp0, ENNReal.ofReal_rpow_of_pos hp0]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hpr.le (one_div_le_one_div_of_le hp0 hqr))

end Papers.arxiv_2606_24044

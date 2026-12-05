module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "How far from the edge
   need a population be to survive? A probability model", arXiv:2602.08712,
   https://arxiv.org/abs/2602.08712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08712.BranchingSurvival

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Supercritical Eigenfunction Survival and Dichotomies on `ℤ` and `I_N`

This module establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the second-moment supercritical survival theorem and the complete survival dichotomies on the
whole line `ℤ` and on finite intervals `I_N = {-N, ..., N}` in `arXiv:2602.08712`.

Using the weighted generation functional `weightedGenSumENN` from `BranchingSurvival`, we prove:
1. Second-moment recursion (`lintegral_weightedGenSumENN_sq_step`) and unified supercritical
   survival (`survivesOn_pos_of_eigenfunction`) whenever a positive spatial test function `φ` is
   bounded between positive constants and satisfies the eigenfunction equation with `ρ > 1`, via
   Cauchy–Schwarz lower bounds.
2. The complete whole-line threshold `1 / 2` (`diesOut_univ_of_le_half`,
   `survives_univ_pos_of_half_lt`, `survives_univ_pos_iff`).
3. The finite-box critical rate dichotomy at `λ_c(N)` including critical extinction at
   `λ = λ_c(N)` (`diesOut_boxSet_of_le_criticalRateAlg`,
   `survives_boxSet_pos_of_criticalRateAlg_lt`, `survives_boxSet_pos_iff_criticalRateAlg_lt`),
   and the Athreya–Ney positive eigenvalue characterization
   (`survives_boxSet_pos_iff_exists_pos_eigenvalue`).

## Main declarations

* `Papers.«arxiv-2602.08712».survivesOn_pos_of_eigenfunction`: unified supercritical survival for
  bounded positive eigenfunctions with eigenvalue `ρ > 1`.
* `Papers.«arxiv-2602.08712».diesOut_univ_of_le_half`,
  `Papers.«arxiv-2602.08712».survives_univ_pos_of_half_lt`,
  `Papers.«arxiv-2602.08712».survives_univ_pos_iff`: whole-line survival threshold at `1 / 2`.
* `Papers.«arxiv-2602.08712».diesOut_boxSet_zero`,
  `Papers.«arxiv-2602.08712».diesOut_boxSet_of_le_criticalRateAlg`,
  `Papers.«arxiv-2602.08712».survives_boxSet_pos_of_criticalRateAlg_lt`,
  `Papers.«arxiv-2602.08712».survives_boxSet_pos_iff_criticalRateAlg_lt`,
  `Papers.«arxiv-2602.08712».survives_boxSet_pos_iff_exists_pos_eigenvalue`: finite-box `I_N`
  survival dichotomy at `λ_c(N)` and Athreya–Ney spectral equivalence.

## Source correspondence

* Section 4.3 (`main_15.tex`, lines 107–140): whole-line survival threshold `1 / 2`, finite-box
  survival dichotomy at `λ_c(N)` including critical extinction at `λ = λ_c(N)`, and Athreya–Ney
  positive eigenvalue criterion for `A_N(λ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2602_08712

/-! ### 1. Unified Supercritical Eigenfunction Survival (`ρ > 1`) -/

private lemma measurePreserving_eval_singleTreeMeasure (u : List BrwStep) :
    MeasurePreserving (fun ω : SingleTreeSample ↦ ω u) singleTreeMeasure nodeLocalMeasure := by
  rw [singleTreeMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : List BrwStep ↦ nodeLocalMeasure) u

private lemma lintegral_weightedGenSumENN_sq_step {S : Set ℤ} {lam ρ c_max : ℝ}
    (hlam : 0 < lam) (hρ : 0 ≤ ρ) (hc_max : 0 < c_max) {φ : ℤ → ℝ}
    (hφ_nonneg : ∀ x ∈ S, 0 ≤ φ x) (hφ_max : ∀ x ∈ S, φ x ≤ c_max)
    (heig : ∀ x ∈ S,
      let _ := Classical.propDecidable
      (∑ d : Bool, if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) = ρ * φ x)
    (n : ℕ) {K_n : ℝ} (hK_nonneg : 0 ≤ K_n)
    (hIH : ∀ x ∈ S, ∫⁻ ω : SingleTreeSample,
      (weightedGenSumENN S lam φ x n ω) ^ 2 ∂singleTreeMeasure ≤ ENNReal.ofReal (K_n * φ x))
    {x₀ : ℤ} (hx₀ : x₀ ∈ S) :
    ∫⁻ ω : SingleTreeSample, (weightedGenSumENN S lam φ x₀ (n + 1) ω) ^ 2 ∂singleTreeMeasure ≤
      ENNReal.ofReal
        ((ρ * K_n + 2 * (lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n)) * φ x₀) := by
  classical
  let I (s : BrwStep) (loc : NodeLocalSample) : ℝ≥0∞ :=
    if birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc then 1 else 0
  let W (y : ℤ) (ω : SingleTreeSample) : ℝ≥0∞ := weightedGenSumENN S lam φ y n ω
  have hI_meas (s : BrwStep) : Measurable (I s) :=
    Measurable.ite
      (measurableSet_lt (measurable_birthArrivalAge lam s.1 s.2) measurable_nodeLifetime)
      measurable_const measurable_const
  have hW_meas (y : ℤ) : Measurable (W y) := measurable_weightedGenSumENN S lam φ y n
  have hsq_expand (ω : SingleTreeSample) :
      (weightedGenSumENN S lam φ x₀ (n + 1) ω) ^ 2 =
        ∑' p : BrwStep × BrwStep,
          (I p.1 (ω []) * I p.2 (ω [])) *
            (W (x₀ + dirStep p.1.1) (treeShift p.1 ω) *
              W (x₀ + dirStep p.2.1) (treeShift p.2 ω)) := by
    rw [weightedGenSumENN_succ, ite_eq_left ⟨hx₀, hlam⟩, sq, ennreal_tsum_mul_tsum]
    refine tsum_congr fun p ↦ ?_
    dsimp only [I, W]
    ring
  have hm_pair (p : BrwStep × BrwStep) : Measurable fun ω : SingleTreeSample ↦
      (I p.1 (ω []) * I p.2 (ω [])) *
        (W (x₀ + dirStep p.1.1) (treeShift p.1 ω) * W (x₀ + dirStep p.2.1) (treeShift p.2 ω)) :=
    (((hI_meas p.1).comp (measurable_pi_apply [])).mul
      ((hI_meas p.2).comp (measurable_pi_apply []))).mul
      (((hW_meas _).comp (measurable_treeShift p.1)).mul
        ((hW_meas _).comp (measurable_treeShift p.2)))
  have hterm_pair (p : BrwStep × BrwStep) :
      (∫⁻ ω : SingleTreeSample,
        (I p.1 (ω []) * I p.2 (ω [])) *
          (W (x₀ + dirStep p.1.1) (treeShift p.1 ω) * W (x₀ + dirStep p.2.1) (treeShift p.2 ω))
        ∂singleTreeMeasure) =
      (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
        (∫⁻ ω : SingleTreeSample,
          W (x₀ + dirStep p.1.1) (treeShift p.1 ω) * W (x₀ + dirStep p.2.1) (treeShift p.2 ω)
          ∂singleTreeMeasure) := by
    let f1 : NodeLocalSample → ℝ≥0∞ := fun loc ↦ I p.1 loc * I p.2 loc
    let f2 : (BrwStep → SingleTreeSample) → ℝ≥0∞ := fun rest ↦
      W (x₀ + dirStep p.1.1) (rest p.1) * W (x₀ + dirStep p.2.1) (rest p.2)
    have hf1 : Measurable f1 := (hI_meas p.1).mul (hI_meas p.2)
    have hf2 : Measurable f2 :=
      ((hW_meas _).comp (measurable_pi_apply p.1)).mul ((hW_meas _).comp (measurable_pi_apply p.2))
    have hind : IndepFun (fun ω : SingleTreeSample ↦ f1 (ω []))
        (fun ω : SingleTreeSample ↦ f2 fun s ↦ treeShift s ω) singleTreeMeasure :=
      indepFun_root_treeShift.comp hf1 hf2
    have hmul := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hf1.comp (measurable_pi_apply []))
      (hf2.comp (Measurable.of_eval fun s ↦ measurable_treeShift s)) hind
    dsimp only [Function.comp_def, Pi.mul_apply, f1, f2] at hmul
    rw [hmul, (measurePreserving_eval_singleTreeMeasure []).lintegral_comp hf1]
  have hsplit_diag (p : BrwStep × BrwStep) :
      (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
        (∫⁻ ω : SingleTreeSample,
          W (x₀ + dirStep p.1.1) (treeShift p.1 ω) * W (x₀ + dirStep p.2.1) (treeShift p.2 ω)
          ∂singleTreeMeasure) ≤
      (if p.1 = p.2 then
        (∫⁻ loc : NodeLocalSample, I p.1 loc ∂nodeLocalMeasure) *
          (∫⁻ ω' : SingleTreeSample, (W (x₀ + dirStep p.1.1) ω') ^ 2 ∂singleTreeMeasure)
      else 0) +
      (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
        ((∫⁻ ω' : SingleTreeSample, W (x₀ + dirStep p.1.1) ω' ∂singleTreeMeasure) *
          (∫⁻ ω' : SingleTreeSample, W (x₀ + dirStep p.2.1) ω' ∂singleTreeMeasure)) := by
    by_cases hp : p.1 = p.2
    · rw [ite_eq_left hp]
      refine le_add_of_le_of_nonneg (le_of_eq ?_) zero_le
      rw [← hp]
      have hI_sq : (fun loc : NodeLocalSample ↦ I p.1 loc * I p.1 loc) = I p.1 := by
        ext loc; dsimp only [I]; split_ifs <;> simp
      have hW_sq : (fun ω : SingleTreeSample ↦
          W (x₀ + dirStep p.1.1) (treeShift p.1 ω) * W (x₀ + dirStep p.1.1) (treeShift p.1 ω)) =
          fun ω ↦ (W (x₀ + dirStep p.1.1) (treeShift p.1 ω)) ^ 2 := by
        ext ω; rw [sq]
      rw [hI_sq, hW_sq,
        (measurePreserving_treeShift p.1).lintegral_comp ((hW_meas _).pow_const 2)]
    · rw [ite_eq_right hp, zero_add]
      refine le_of_eq ?_
      congr 1
      have hind_sub : IndepFun
          (fun ω : SingleTreeSample ↦ W (x₀ + dirStep p.1.1) (treeShift p.1 ω))
          (fun ω : SingleTreeSample ↦ W (x₀ + dirStep p.2.1) (treeShift p.2 ω))
          singleTreeMeasure :=
        (iIndepFun_treeShift.indepFun hp).comp (hW_meas _) (hW_meas _)
      have hmul := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        ((hW_meas _).comp (measurable_treeShift p.1))
        ((hW_meas _).comp (measurable_treeShift p.2)) hind_sub
      dsimp only [Function.comp_def, Pi.mul_apply] at hmul
      rw [hmul, (measurePreserving_treeShift p.1).lintegral_comp (hW_meas _),
        (measurePreserving_treeShift p.2).lintegral_comp (hW_meas _)]
  have hI_sum (d : Bool) :
      (∑' k : ℕ, ∫⁻ loc : NodeLocalSample, I (d, k) loc ∂nodeLocalMeasure) =
        ENNReal.ofReal lam := by
    have heq (k : ℕ) : I (d, k) =
        fun loc : NodeLocalSample ↦
          if 0 < lam ∧ birthArrivalAge lam loc d k < nodeLifetime loc then 1 else 0 := by
      ext loc; simp [I, hlam]
    have hm (k : ℕ) : Measurable fun loc : NodeLocalSample ↦
        if 0 < lam ∧ birthArrivalAge lam loc d k < nodeLifetime loc then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite ((MeasurableSet.const (0 < lam)).inter
        (measurableSet_lt (measurable_birthArrivalAge lam d k) measurable_nodeLifetime))
        measurable_const measurable_const
    simp_rw [heq]
    rw [← lintegral_tsum fun k ↦ (hm k).aemeasurable]
    exact lintegral_childCountDir hlam d
  have hdiag_bound :
      (∑' p : BrwStep × BrwStep, if p.1 = p.2 then
        (∫⁻ loc : NodeLocalSample, I p.1 loc ∂nodeLocalMeasure) *
          (∫⁻ ω' : SingleTreeSample, (W (x₀ + dirStep p.1.1) ω') ^ 2 ∂singleTreeMeasure)
        else 0) ≤
      ENNReal.ofReal ((ρ * K_n) * φ x₀) := by
    rw [tsum_prod']
    have hrow (s₁ : BrwStep) :
        (∑' s₂ : BrwStep, if s₁ = s₂ then
          (∫⁻ loc : NodeLocalSample, I s₁ loc ∂nodeLocalMeasure) *
            (∫⁻ ω' : SingleTreeSample, (W (x₀ + dirStep s₁.1) ω') ^ 2 ∂singleTreeMeasure)
          else 0) =
        (∫⁻ loc : NodeLocalSample, I s₁ loc ∂nodeLocalMeasure) *
          (∫⁻ ω' : SingleTreeSample, (W (x₀ + dirStep s₁.1) ω') ^ 2 ∂singleTreeMeasure) := by
      rw [tsum_eq_single s₁ (fun s₂ hs₂ ↦ ite_eq_right (Ne.symm hs₂)), ite_eq_left rfl]
    simp_rw [hrow]
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_right, hI_sum]
    rw [tsum_fintype, ← Finset.mul_sum]
    have hdir (d : Bool) :
        ENNReal.ofReal lam *
          (∫⁻ ω' : SingleTreeSample, (W (x₀ + dirStep d) ω') ^ 2 ∂singleTreeMeasure) ≤
        ENNReal.ofReal (if x₀ + dirStep d ∈ S then lam * (K_n * φ (x₀ + dirStep d)) else 0) := by
      by_cases hd : x₀ + dirStep d ∈ S
      · rw [ite_eq_left hd, ENNReal.ofReal_mul hlam.le]
        exact mul_le_mul_right (hIH _ hd) _
      · have hzero : W (x₀ + dirStep d) = 0 := by
          ext ω'
          rw [Pi.zero_apply]
          dsimp only [W]
          rw [weightedGenSumENN_def]
          refine tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right fun hborn ↦ hd ?_
          have hstays := staysIn_of_isBornTree hborn
          rcases u with ⟨_ | ⟨s, v⟩, hu⟩
          · rw [staysIn_nil] at hstays; exact hstays
          · rw [staysIn_cons] at hstays; exact hstays.1
        rw [ite_eq_right hd, hzero]
        simp
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun d _ ↦ hdir d).trans ?_
    have hnonneg_d (d : Bool) :
        0 ≤ if x₀ + dirStep d ∈ S then lam * (K_n * φ (x₀ + dirStep d)) else 0 := by
      split_ifs with hd
      · exact mul_nonneg hlam.le (mul_nonneg hK_nonneg (hφ_nonneg _ hd))
      · exact le_rfl
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ ↦ hnonneg_d d]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfactor :
        (∑ d : Bool, if x₀ + dirStep d ∈ S then lam * (K_n * φ (x₀ + dirStep d)) else 0) =
          K_n * ∑ d : Bool, if x₀ + dirStep d ∈ S then lam * φ (x₀ + dirStep d) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor, heig x₀ hx₀]
    ring_nf
    exact le_rfl
  let m (d : Bool) : ℝ≥0∞ :=
    ∫⁻ ω' : SingleTreeSample, W (x₀ + dirStep d) ω' ∂singleTreeMeasure
  have hm_eq (d : Bool) :
      m d = ENNReal.ofReal (if x₀ + dirStep d ∈ S then ρ ^ n * φ (x₀ + dirStep d) else 0) := by
    dsimp only [m, W]
    by_cases hd : x₀ + dirStep d ∈ S
    · rw [ite_eq_left hd]
      exact lintegral_weightedGenSumENN_eq hlam hρ hφ_nonneg heig hd n
    · rw [ite_eq_right hd, lintegral_weightedGenSumENN_eq_zero_of_notMem lam φ hd n,
        ENNReal.ofReal_zero]
  have hoff_bound :
      (∑' p : BrwStep × BrwStep,
        (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
          (m p.1.1 * m p.2.1)) ≤
      ENNReal.ofReal ((2 * (lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n)) * φ x₀) := by
    have hrewrite :
        (∑' p : BrwStep × BrwStep,
          (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
            (m p.1.1 * m p.2.1)) =
        ∫⁻ loc : NodeLocalSample,
          (∑' d : Bool, childCountDir lam loc d * m d) ^ 2 ∂nodeLocalMeasure := by
      have hm_off (p : BrwStep × BrwStep) : Measurable fun loc : NodeLocalSample ↦
          (I p.1 loc * I p.2 loc) * (m p.1.1 * m p.2.1) :=
        ((hI_meas p.1).mul (hI_meas p.2)).mul measurable_const
      have hpull (p : BrwStep × BrwStep) :
          (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
            (m p.1.1 * m p.2.1) =
          ∫⁻ loc : NodeLocalSample,
            (I p.1 loc * I p.2 loc) * (m p.1.1 * m p.2.1) ∂nodeLocalMeasure :=
        (lintegral_mul_const _ ((hI_meas p.1).mul (hI_meas p.2))).symm
      simp_rw [hpull]
      rw [← lintegral_tsum fun p ↦ (hm_off p).aemeasurable]
      congr 1; ext loc
      have hdir_child (d : Bool) : childCountDir lam loc d = ∑' k : ℕ, I (d, k) loc := by
        rw [childCountDir_def]; refine tsum_congr fun k ↦ ?_; simp [I, hlam]
      have hsum_step : (∑' d : Bool, childCountDir lam loc d * m d) =
          ∑' s : BrwStep, I s loc * m s.1 := by
        simp_rw [hdir_child, ← ENNReal.tsum_mul_right]
        exact (tsum_prod' (f := fun s : BrwStep ↦ I s loc * m s.1)).symm
      rw [hsum_step, sq, ennreal_tsum_mul_tsum]
      refine tsum_congr fun p ↦ by ring
    rw [hrewrite]
    have hae_le :
        (fun loc : NodeLocalSample ↦ (∑' d : Bool, childCountDir lam loc d * m d) ^ 2)
          ≤ᵐ[nodeLocalMeasure]
        fun loc ↦ 2 * ∑ d : Bool, (natChildCountDir lam loc d : ℝ≥0∞) ^ 2 * (m d) ^ 2 := by
      filter_upwards [ae_natChildCountDir_eq_childCountDir hlam false,
        ae_natChildCountDir_eq_childCountDir hlam true] with loc hF hT
      rw [tsum_fintype, Fintype.sum_bool, Fintype.sum_bool, ← hF, ← hT]
      simpa only [mul_pow] using
        ennreal_add_sq_le ((natChildCountDir lam loc true : ℝ≥0∞) * m true)
          ((natChildCountDir lam loc false : ℝ≥0∞) * m false)
    have hsq_meas (d : Bool) :
        Measurable fun loc : NodeLocalSample ↦ (natChildCountDir lam loc d : ℝ≥0∞) ^ 2 :=
      ((measurable_of_countable (f := fun k : ℕ ↦ (k : ℝ≥0∞))).comp
        (measurable_natChildCountDir lam d)).pow_const 2
    have hsum_meas :
        Measurable fun loc : NodeLocalSample ↦
          ∑ d : Bool, (natChildCountDir lam loc d : ℝ≥0∞) ^ 2 * (m d) ^ 2 :=
      Finset.measurable_fun_sum _ fun d _ ↦ (hsq_meas d).mul measurable_const
    calc
      ∫⁻ loc : NodeLocalSample, (∑' d : Bool, childCountDir lam loc d * m d) ^ 2 ∂nodeLocalMeasure
          ≤ ∫⁻ loc : NodeLocalSample,
              2 * ∑ d : Bool, (natChildCountDir lam loc d : ℝ≥0∞) ^ 2 * (m d) ^ 2
              ∂nodeLocalMeasure := lintegral_mono_ae hae_le
      _ = 2 * ∑ d : Bool,
            (∫⁻ loc : NodeLocalSample, (natChildCountDir lam loc d : ℝ≥0∞) ^ 2 ∂nodeLocalMeasure) *
              (m d) ^ 2 := by
            rw [lintegral_const_mul _ hsum_meas]
            simp_rw [Fintype.sum_bool]
            rw [lintegral_add_left
                (f := fun loc : NodeLocalSample ↦
                  (natChildCountDir lam loc true : ℝ≥0∞) ^ 2 * m true ^ 2)
                ((hsq_meas true).mul measurable_const),
              lintegral_mul_const _ (hsq_meas true), lintegral_mul_const _ (hsq_meas false)]
      _ = 2 * ∑ d : Bool, ENNReal.ofReal (lam + 2 * lam ^ 2) * (m d) ^ 2 := by
            simp_rw [lintegral_sq_natChildCountDir hlam]
      _ ≤ ENNReal.ofReal ((2 * (lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n)) * φ x₀) := by
            have hmd_sq (d : Bool) : (m d) ^ 2 ≤
                ENNReal.ofReal (if x₀ + dirStep d ∈ S then
                  (c_max * ρ ^ (2 * n) / lam) * (lam * φ (x₀ + dirStep d)) else 0) := by
              rw [hm_eq d]
              by_cases hd : x₀ + dirStep d ∈ S
              · have hφ_d := hφ_max _ hd
                have hφ_d0 := hφ_nonneg _ hd
                rw [ite_eq_left hd, ite_eq_left hd, sq,
                  ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hρ n) hφ_d0)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hpow_eq : ρ ^ n * ρ ^ n = ρ ^ (2 * n) := by rw [← pow_add, two_mul]
                have hne : lam ≠ 0 := hlam.ne'
                calc
                  ρ ^ n * φ (x₀ + dirStep d) * (ρ ^ n * φ (x₀ + dirStep d))
                      = (ρ ^ n * ρ ^ n) * φ (x₀ + dirStep d) * φ (x₀ + dirStep d) := by ring
                  _ = ρ ^ (2 * n) * φ (x₀ + dirStep d) * φ (x₀ + dirStep d) := by rw [hpow_eq]
                  _ ≤ ρ ^ (2 * n) * c_max * φ (x₀ + dirStep d) := by gcongr
                  _ = (c_max * ρ ^ (2 * n) / lam) * (lam * φ (x₀ + dirStep d)) := by
                        field_simp [hne]
              · rw [ite_eq_right hd, ite_eq_right hd]; simp
            have hsum_md :
                (∑ d : Bool, ENNReal.ofReal (lam + 2 * lam ^ 2) * (m d) ^ 2) ≤
                  ENNReal.ofReal
                    ((lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n) * φ x₀) := by
              have hterm_md (d : Bool) :
                  ENNReal.ofReal (lam + 2 * lam ^ 2) * (m d) ^ 2 ≤
                    ENNReal.ofReal (if x₀ + dirStep d ∈ S then
                      (lam + 2 * lam ^ 2) * (c_max * ρ ^ (2 * n) / lam) *
                        (lam * φ (x₀ + dirStep d)) else 0) := by
                refine (mul_le_mul_right (hmd_sq d) _).trans_eq ?_
                by_cases hd : x₀ + dirStep d ∈ S
                · rw [ite_eq_left hd, ite_eq_left hd,
                    ← ENNReal.ofReal_mul (by positivity), mul_assoc]
                · rw [ite_eq_right hd, ite_eq_right hd]; simp
              refine (Finset.sum_le_sum fun d _ ↦ hterm_md d).trans ?_
              have hnonneg_term (d : Bool) :
                  0 ≤ if x₀ + dirStep d ∈ S then
                    (lam + 2 * lam ^ 2) * (c_max * ρ ^ (2 * n) / lam) *
                      (lam * φ (x₀ + dirStep d)) else 0 := by
                split_ifs with hd
                · have := hφ_nonneg _ hd; positivity
                · exact le_rfl
              rw [← ENNReal.ofReal_sum_of_nonneg fun d _ ↦ hnonneg_term d]
              refine ENNReal.ofReal_le_ofReal ?_
              have hfac :
                  (∑ d : Bool, if x₀ + dirStep d ∈ S then
                    (lam + 2 * lam ^ 2) * (c_max * ρ ^ (2 * n) / lam) *
                      (lam * φ (x₀ + dirStep d)) else 0) =
                  ((lam + 2 * lam ^ 2) * (c_max * ρ ^ (2 * n) / lam)) *
                    ∑ d : Bool, if x₀ + dirStep d ∈ S then lam * φ (x₀ + dirStep d) else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                split_ifs <;> ring
              rw [hfac, heig x₀ hx₀]
              ring_nf
              exact le_rfl
            calc
              (2 : ℝ≥0∞) * ∑ d : Bool, ENNReal.ofReal (lam + 2 * lam ^ 2) * (m d) ^ 2
                  ≤ (2 : ℝ≥0∞) * ENNReal.ofReal
                      ((lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n) * φ x₀) :=
                    mul_le_mul_right hsum_md _
              _ = ENNReal.ofReal
                    ((2 * (lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n)) * φ x₀) := by
                    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                      ← ENNReal.ofReal_mul (by norm_num)]
                    congr 1; ring
  calc
    ∫⁻ ω : SingleTreeSample, (weightedGenSumENN S lam φ x₀ (n + 1) ω) ^ 2 ∂singleTreeMeasure
        = ∫⁻ ω : SingleTreeSample, ∑' p : BrwStep × BrwStep,
            (I p.1 (ω []) * I p.2 (ω [])) *
              (W (x₀ + dirStep p.1.1) (treeShift p.1 ω) * W (x₀ + dirStep p.2.1) (treeShift p.2 ω))
            ∂singleTreeMeasure := by simp_rw [hsq_expand]
    _ = ∑' p : BrwStep × BrwStep, ∫⁻ ω : SingleTreeSample,
          (I p.1 (ω []) * I p.2 (ω [])) *
            (W (x₀ + dirStep p.1.1) (treeShift p.1 ω) * W (x₀ + dirStep p.2.1) (treeShift p.2 ω))
          ∂singleTreeMeasure := lintegral_tsum fun p ↦ (hm_pair p).aemeasurable
    _ = ∑' p : BrwStep × BrwStep,
          (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
            (∫⁻ ω : SingleTreeSample,
              W (x₀ + dirStep p.1.1) (treeShift p.1 ω) * W (x₀ + dirStep p.2.1) (treeShift p.2 ω)
              ∂singleTreeMeasure) := tsum_congr hterm_pair
    _ ≤ ∑' p : BrwStep × BrwStep,
          ((if p.1 = p.2 then
            (∫⁻ loc : NodeLocalSample, I p.1 loc ∂nodeLocalMeasure) *
              (∫⁻ ω' : SingleTreeSample, (W (x₀ + dirStep p.1.1) ω') ^ 2 ∂singleTreeMeasure)
          else 0) +
          (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
            (m p.1.1 * m p.2.1)) := tsum_le_tsum hsplit_diag
    _ = (∑' p : BrwStep × BrwStep, if p.1 = p.2 then
          (∫⁻ loc : NodeLocalSample, I p.1 loc ∂nodeLocalMeasure) *
            (∫⁻ ω' : SingleTreeSample, (W (x₀ + dirStep p.1.1) ω') ^ 2 ∂singleTreeMeasure)
          else 0) +
        (∑' p : BrwStep × BrwStep,
          (∫⁻ loc : NodeLocalSample, I p.1 loc * I p.2 loc ∂nodeLocalMeasure) *
            (m p.1.1 * m p.2.1)) := tsum_add
    _ ≤ ENNReal.ofReal ((ρ * K_n) * φ x₀) +
          ENNReal.ofReal ((2 * (lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n)) * φ x₀) :=
          add_le_add hdiag_bound hoff_bound
    _ = ENNReal.ofReal
          ((ρ * K_n + 2 * (lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n)) * φ x₀) := by
          have h1 : 0 ≤ (ρ * K_n) * φ x₀ := mul_nonneg (mul_nonneg hρ hK_nonneg) (hφ_nonneg x₀ hx₀)
          have h2 : 0 ≤ (2 * (lam + 2 * lam ^ 2) * (c_max * ρ / lam) * ρ ^ (2 * n)) * φ x₀ := by
            have := hφ_nonneg x₀ hx₀; positivity
          rw [← ENNReal.ofReal_add h1 h2]
          congr 1; ring

/-- Unified supercritical eigenfunction survival theorem: if `φ : ℤ → ℝ` is bounded between two
positive constants on `S`, satisfies the eigenfunction equation
`∑ d : Bool, (if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) = ρ * φ x` on `S` with
`ρ > 1`, and `η₀` has at least one initial individual inside `S`, then the walk survives on `S`
with strictly positive probability. -/
theorem survivesOn_pos_of_eigenfunction (η₀ : ℤ →₀ ℕ) (S : Set ℤ) {lam ρ c_min c_max : ℝ}
    (hlam : 0 < lam) (hρ : 1 < ρ) (hc_min : 0 < c_min)
    {φ : ℤ → ℝ} (hφ_min : ∀ x ∈ S, c_min ≤ φ x) (hφ_max : ∀ x ∈ S, φ x ≤ c_max)
    (heig : ∀ x ∈ S,
      let _ := Classical.propDecidable
      (∑ d : Bool, if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) = ρ * φ x)
    (hη₀ : ∃ x ∈ S, 0 < η₀ x) :
    0 < brwMeasure (survivesOn η₀ S lam) := by
  classical
  obtain ⟨x₀, hx₀, hηx₀⟩ := hη₀
  have hρ0 : 0 ≤ ρ := by linarith
  have hφ_nonneg : ∀ x ∈ S, 0 ≤ φ x := fun x hx ↦ hc_min.le.trans (hφ_min x hx)
  have hc_max_pos : 0 < c_max := hc_min.trans_le ((hφ_min x₀ hx₀).trans (hφ_max x₀ hx₀))
  let C : ℝ := 2 * (lam + 2 * lam ^ 2) * (c_max * ρ / lam)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let K : ℕ → ℝ := Nat.rec c_max (fun n prev ↦ ρ * prev + C * ρ ^ (2 * n))
  have hK_nonneg (n : ℕ) : 0 ≤ K n := by
    induction n with
    | zero => exact hc_max_pos.le
    | succ n ih =>
      change 0 ≤ ρ * K n + C * ρ ^ (2 * n)
      positivity
  have hsecond (n : ℕ) : ∀ x ∈ S,
      ∫⁻ ω : SingleTreeSample, (weightedGenSumENN S lam φ x n ω) ^ 2 ∂singleTreeMeasure ≤
        ENNReal.ofReal (K n * φ x) := by
    induction n with
    | zero =>
      intro x hx
      have hconst : (fun ω : SingleTreeSample ↦ (weightedGenSumENN S lam φ x 0 ω) ^ 2) =
          fun _ ↦ (ENNReal.ofReal (φ x)) ^ 2 := by
        ext ω; simp [weightedGenSumENN_zero, hx]
      rw [hconst, lintegral_const, measure_univ, mul_one, sq,
        ← ENNReal.ofReal_mul (hφ_nonneg x hx)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hφ_max x hx) (hφ_nonneg x hx))
    | succ n ih =>
      intro x hx
      exact lintegral_weightedGenSumENN_sq_step hlam hρ0 hc_max_pos hφ_nonneg hφ_max heig
        n (hK_nonneg n) ih hx
  let M : ℝ := c_max + C / (ρ ^ 2 - ρ)
  have hρ2_sub : 0 < ρ ^ 2 - ρ := by nlinarith
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hK_le (n : ℕ) : K n ≤ M * ρ ^ (2 * n) := by
    induction n with
    | zero =>
      change c_max ≤ M * ρ ^ 0
      rw [pow_zero, mul_one]
      dsimp [M]
      linarith [div_nonneg hC_pos.le hρ2_sub.le]
    | succ n ih =>
      change ρ * K n + C * ρ ^ (2 * n) ≤ M * ρ ^ (2 * (n + 1))
      have hstep : ρ * K n + C * ρ ^ (2 * n) ≤ (ρ * M + C) * ρ ^ (2 * n) := by
        calc
          ρ * K n + C * ρ ^ (2 * n)
              ≤ ρ * (M * ρ ^ (2 * n)) + C * ρ ^ (2 * n) :=
                add_le_add_left (mul_le_mul_of_nonneg_left ih hρ0) _
          _ = (ρ * M + C) * ρ ^ (2 * n) := by ring
      have hcoeff : ρ * M + C ≤ M * ρ ^ 2 := by
        dsimp [M]
        have hne : ρ ^ 2 - ρ ≠ 0 := hρ2_sub.ne'
        have h1 : ρ * (c_max + C / (ρ ^ 2 - ρ)) + C =
            ρ * c_max + ρ ^ 2 * (C / (ρ ^ 2 - ρ)) := by
          field_simp [hne]; ring
        have h2 : ρ * c_max ≤ ρ ^ 2 * c_max :=
          mul_le_mul_of_nonneg_right (by nlinarith) hc_max_pos.le
        linarith
      calc
        ρ * K n + C * ρ ^ (2 * n)
            ≤ (ρ * M + C) * ρ ^ (2 * n) := hstep
        _ ≤ (M * ρ ^ 2) * ρ ^ (2 * n) :=
              mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hρ0 (2 * n))
        _ = M * ρ ^ (2 * (n + 1)) := by
              rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]; ring
  let δ : ℝ≥0∞ := ENNReal.ofReal (φ x₀ / M)
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (div_pos (hc_min.trans_le (hφ_min x₀ hx₀)) hM_pos)
  have hgen_ge_δ (n : ℕ) :
      δ ≤ brwMeasure {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} := by
    let Wn (ω : SingleTreeSample) : ℝ≥0∞ := weightedGenSumENN S lam φ x₀ n ω
    let An : Set SingleTreeSample := {ω : SingleTreeSample | Wn ω ≠ 0}
    have hAn_meas : MeasurableSet An :=
      ((measurable_weightedGenSumENN S lam φ x₀ n) (measurableSet_singleton 0)).compl
    have hWn_prod :
        ∀ ω : SingleTreeSample, Wn ω = Wn ω * An.indicator (1 : SingleTreeSample → ℝ≥0∞) ω := by
      intro ω
      by_cases hω : Wn ω = 0
      · simp [hω]
      · have hmem : ω ∈ An := hω
        simp [An, hmem]
    let indAn : SingleTreeSample → ℝ≥0∞ := An.indicator 1
    have hindAn_meas : Measurable indAn := measurable_const.indicator hAn_meas
    have hcs := lintegral_mul_sq_le singleTreeMeasure
      (measurable_weightedGenSumENN S lam φ x₀ n).aemeasurable
      hindAn_meas.aemeasurable
    have hfirst :
        ∫⁻ ω : SingleTreeSample, Wn ω ∂singleTreeMeasure = ENNReal.ofReal (ρ ^ n * φ x₀) :=
      lintegral_weightedGenSumENN_eq hlam hρ0 hφ_nonneg heig hx₀ n
    have hind_sq : (∫⁻ ω : SingleTreeSample, (indAn ω) ^ 2 ∂singleTreeMeasure) =
        singleTreeMeasure An := by
      have heq : (fun ω : SingleTreeSample ↦ (indAn ω) ^ 2) = indAn := by
        ext ω; by_cases hω : ω ∈ An <;> simp [indAn, hω]
      rw [heq, lintegral_indicator_one hAn_meas]
    have hcs' :
        (ENNReal.ofReal (ρ ^ n * φ x₀)) ^ 2 ≤
          ENNReal.ofReal (M * ρ ^ (2 * n) * φ x₀) * singleTreeMeasure An := by
      have hleft : (∫⁻ ω : SingleTreeSample, Wn ω * indAn ω ∂singleTreeMeasure) ^ 2 =
          (ENNReal.ofReal (ρ ^ n * φ x₀)) ^ 2 := by
        have hint_eq : (∫⁻ ω : SingleTreeSample, Wn ω * indAn ω ∂singleTreeMeasure) =
            ∫⁻ ω : SingleTreeSample, Wn ω ∂singleTreeMeasure := by
          congr 1; ext ω; exact (hWn_prod ω).symm
        rw [hint_eq, hfirst]
      rw [hleft, hind_sq] at hcs
      have hsec_bound :
          (∫⁻ ω : SingleTreeSample, (Wn ω) ^ 2 ∂singleTreeMeasure) ≤
            ENNReal.ofReal (M * ρ ^ (2 * n) * φ x₀) :=
        (hsecond n x₀ hx₀).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK_le n) (hφ_nonneg x₀ hx₀)))
      exact hcs.trans (mul_le_mul_left hsec_bound _)
    have hδ_le_An : δ ≤ singleTreeMeasure An := by
      have hden_real_pos : 0 < M * ρ ^ (2 * n) * φ x₀ :=
        mul_pos (mul_pos hM_pos (pow_pos (zero_lt_one.trans hρ) (2 * n)))
          (hc_min.trans_le (hφ_min x₀ hx₀))
      have hden_pos : 0 < ENNReal.ofReal (M * ρ ^ (2 * n) * φ x₀) :=
        ENNReal.ofReal_pos.mpr hden_real_pos
      have hden_top : ENNReal.ofReal (M * ρ ^ (2 * n) * φ x₀) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdiv_eq :
          (ENNReal.ofReal (ρ ^ n * φ x₀)) ^ 2 / ENNReal.ofReal (M * ρ ^ (2 * n) * φ x₀) = δ := by
        rw [sq, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hρ0 n) (hφ_nonneg x₀ hx₀)),
          ← ENNReal.ofReal_div_of_pos hden_real_pos]
        dsimp only [δ]
        congr 1
        have hρ_ne : ρ ^ (2 * n) ≠ 0 := (pow_pos (zero_lt_one.trans hρ) (2 * n)).ne'
        have hφ_ne : φ x₀ ≠ 0 := (hc_min.trans_le (hφ_min x₀ hx₀)).ne'
        have hM_ne : M ≠ 0 := hM_pos.ne'
        have hpow_eq : ρ ^ n * ρ ^ n = ρ ^ (2 * n) := by rw [← pow_add, two_mul]
        calc
          ρ ^ n * φ x₀ * (ρ ^ n * φ x₀) / (M * ρ ^ (2 * n) * φ x₀)
              = ((ρ ^ n * ρ ^ n) * φ x₀ * φ x₀) / (M * ρ ^ (2 * n) * φ x₀) := by ring
          _ = (ρ ^ (2 * n) * φ x₀ * φ x₀) / (M * ρ ^ (2 * n) * φ x₀) := by rw [hpow_eq]
          _ = φ x₀ / M := by field_simp [hρ_ne, hφ_ne, hM_ne]
      rw [← hdiv_eq, ENNReal.div_le_iff_le_mul (Or.inl hden_pos.ne') (Or.inl hden_top)]
      exact hcs'.trans_eq (mul_comm _ _)
    have hpre_sub : (fun ω : BrwSample ↦ ω (x₀, 0)) ⁻¹' An ⊆
        {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} := by
      intro ω hω
      change Wn (ω (x₀, 0)) ≠ 0 at hω
      by_contra hemp
      rw [Set.mem_ofPred_eq, Set.not_nonempty_iff_eq_empty] at hemp
      apply hω
      dsimp only [Wn]
      rw [weightedGenSumENN_def]
      refine tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right fun hborn ↦ ?_
      have hmem : ((x₀, 0), u.1) ∈ bornGenParticles η₀ S lam n ω := ⟨hηx₀, u.2, hborn⟩
      rw [hemp] at hmem
      exact absurd hmem (Set.notMem_empty _)
    calc
      δ ≤ singleTreeMeasure An := hδ_le_An
      _ = brwMeasure ((fun ω : BrwSample ↦ ω (x₀, 0)) ⁻¹' An) :=
            ((measurePreserving_eval_brwMeasure (x₀, 0)).measure_preimage
              hAn_meas.nullMeasurableSet).symm
      _ ≤ brwMeasure {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} :=
            measure_mono hpre_sub
  have hinter : genSurvivesOn η₀ S lam =
      ⋂ n : ℕ, {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} := by
    ext ω; simp [mem_genSurvivesOn_iff]
  have hanti : Antitone fun n : ℕ ↦ {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} :=
    fun _ _ hmn _ hne ↦ bornGenParticles_nonempty_anti_gen hmn hne
  have hmeas_nonempty (n : ℕ) :
      MeasurableSet {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} := by
    have heq : {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} =
        ⋃ q : InitParticle × List BrwStep, {ω : BrwSample | q ∈ bornGenParticles η₀ S lam n ω} := by
      ext ω; simp [Set.Nonempty]
    rw [heq]
    refine MeasurableSet.iUnion fun q ↦ ?_
    simp_rw [mem_bornGenParticles_iff]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((measurableSet_isBornTree S lam q.1.1 q.2).preimage (measurable_pi_apply q.1)))
  have htendsto := tendsto_measure_iInter_atTop
    (fun n ↦ (hmeas_nonempty n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top brwMeasure _⟩
  rw [measure_congr (survivesOn_ae_eq_genSurvivesOn η₀ S lam), hinter]
  exact hδ_pos.trans_le (ge_of_tendsto' htendsto hgen_ge_δ)

/-! ### 2. Whole-Line `ℤ` and Finite-Box `I_N` Survival Dichotomies -/

private lemma diesOutOn_of_le_zero (η₀ : ℤ →₀ ℕ) (S : Set ℤ) {lam : ℝ} (hlam : lam ≤ 0) :
    brwMeasure (survivesOn η₀ S lam) = 0 := by
  have hemp : genSurvivesOn η₀ S lam = ∅ := by
    ext ω
    simp only [mem_genSurvivesOn_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨1, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty]
    ext ⟨p, u⟩
    simp only [mem_bornGenParticles_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hlen hborn
    cases u with
    | nil => simp at hlen
    | cons s v =>
      rw [isBornTree_cons] at hborn
      linarith [hborn.2.1]
  rw [measure_congr (survivesOn_ae_eq_genSurvivesOn η₀ S lam), hemp, measure_empty]

/-- On the whole line `ℤ`, the branching random walk dies out with probability `1` whenever
`λ ≤ 1 / 2`. -/
theorem diesOut_univ_of_le_half (η₀ : ℤ →₀ ℕ) {lam : ℝ} (hlam : lam ≤ 1 / 2) :
    brwMeasure (survivesOn η₀ Set.univ lam) = 0 := by
  by_cases hpos : 0 < lam
  · refine diesOutOn_of_subharmonic η₀ Set.univ hpos zero_lt_one (φ := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ ?_)
    simp only [Fintype.sum_bool, Set.mem_univ, ↓reduceIte, mul_one]
    linarith
  · exact diesOutOn_of_le_zero η₀ Set.univ (not_lt.mp hpos)

/-- On the whole line `ℤ`, for any nonzero initial configuration `η₀ ≠ 0`, the branching random
walk survives with strictly positive probability whenever `λ > 1 / 2`. -/
theorem survives_univ_pos_of_half_lt {η₀ : ℤ →₀ ℕ} (hη₀ : η₀ ≠ 0) {lam : ℝ} (hlam : 1 / 2 < lam) :
    0 < brwMeasure (survivesOn η₀ Set.univ lam) := by
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr hη₀
  refine survivesOn_pos_of_eigenfunction η₀ Set.univ (by linarith) (by linarith : 1 < 2 * lam)
    zero_lt_one (φ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ ?_)
    ⟨x₀, Set.mem_univ x₀, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₀)⟩
  simp only [Fintype.sum_bool, Set.mem_univ, ↓reduceIte, mul_one]
  ring

/-- Complete survival dichotomy on the whole line `ℤ`: for `η₀ ≠ 0`, survival occurs with strictly
positive probability if and only if `λ > 1 / 2`. -/
theorem survives_univ_pos_iff {η₀ : ℤ →₀ ℕ} (hη₀ : η₀ ≠ 0) (lam : ℝ) :
    0 < brwMeasure (survivesOn η₀ Set.univ lam) ↔ 1 / 2 < lam := by
  refine ⟨fun hpos ↦ ?_, survives_univ_pos_of_half_lt hη₀⟩
  by_contra hle
  push Not at hle
  rw [diesOut_univ_of_le_half η₀ hle] at hpos
  exact lt_irrefl 0 hpos

/-- On the single-site box `I_0 = {0}`, all births leave `I_0` and are suppressed, so the
population dies out with probability `1` for every birth rate `λ`. -/
theorem diesOut_boxSet_zero (η₀ : ℤ →₀ ℕ) (lam : ℝ) :
    brwMeasure (survivesOn η₀ (boxSet 0) lam) = 0 := by
  have hemp : genSurvivesOn η₀ (boxSet 0) lam = ∅ := by
    ext ω
    simp only [mem_genSurvivesOn_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨1, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty]
    ext ⟨p, u⟩
    simp only [mem_bornGenParticles_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hlen hborn
    cases u with
    | nil => simp at hlen
    | cons s v =>
      have hstays := staysIn_of_isBornTree hborn
      rw [staysIn_cons, mem_boxSet_iff] at hstays
      have hnext : p.1 + dirStep s.1 ∈ boxSet 0 := by
        cases v with
        | nil => exact hstays.2
        | cons _ _ => exact hstays.2.1
      rw [mem_boxSet_iff] at hnext
      simp only [Nat.cast_zero, neg_zero] at hstays hnext
      have h0 : p.1 = 0 := by linarith [hstays.1.1, hstays.1.2]
      cases hs : s.1 <;> simp [h0, hs, dirStep_false, dirStep_true] at hnext
  rw [measure_congr (survivesOn_ae_eq_genSurvivesOn η₀ (boxSet 0) lam), hemp, measure_empty]

private def perronSpatial (N : ℕ) (x : ℤ) : ℝ :=
  if hx : x.natAbs ≤ N then liggettPerronVec N ⟨x.natAbs, Nat.lt_succ_of_le hx⟩ else 0

private lemma perronSpatial_sum_neighbors {N : ℕ} (lam : ℝ) {x : ℤ} (hx : x ∈ boxSet N) :
    let _ := Classical.propDecidable
    (∑ d : Bool, if x + dirStep d ∈ boxSet N then lam * perronSpatial N (x + dirStep d) else 0) =
      (lam * (2 * Real.cos (Real.pi / (2 * (N + 1 : ℝ))))) * perronSpatial N x := by
  classical
  intro _
  have hx_abs : x.natAbs ≤ N := mem_boxSet_iff_natAbs_le.mp hx
  have hfold := liggettAdjMatrix_mulVec_natAbs N (liggettPerronVec N) hx_abs
  rw [liggettAdjMatrix_mulVec_perronVec] at hfold
  simp only [Pi.smul_apply, smul_eq_mul] at hfold
  rw [Fintype.sum_bool]
  have hfalse :
      (if x + dirStep false ∈ boxSet N then lam * perronSpatial N (x + dirStep false) else 0) =
        lam * (if h1 : (x - 1).natAbs ≤ N then
          liggettPerronVec N ⟨(x - 1).natAbs, Nat.lt_succ_of_le h1⟩ else 0) := by
    rw [dirStep_false, ← sub_eq_add_neg, mem_boxSet_iff_natAbs_le]
    by_cases h1 : (x - 1).natAbs ≤ N
    · simp [perronSpatial, h1]
    · simp [h1]
  have htrue :
      (if x + dirStep true ∈ boxSet N then lam * perronSpatial N (x + dirStep true) else 0) =
        lam * (if h2 : (x + 1).natAbs ≤ N then
          liggettPerronVec N ⟨(x + 1).natAbs, Nat.lt_succ_of_le h2⟩ else 0) := by
    rw [dirStep_true, mem_boxSet_iff_natAbs_le]
    by_cases h2 : (x + 1).natAbs ≤ N
    · simp [perronSpatial, h2]
    · simp [h2]
  rw [hfalse, htrue, add_comm, ← mul_add]
  simp only [perronSpatial, dite_eq_left_of_eq_true (eq_true hx_abs)]
  rw [mul_assoc]
  congr 1
  convert hfold

/-- Subcritical and critical extinction on `I_N`: for `1 ≤ N` and `λ ≤ λ_c(N)` (including the
critical boundary `λ = λ_c(N)`), the branching random walk restricted to `I_N` dies out with
probability `1`. -/
theorem diesOut_boxSet_of_le_criticalRateAlg {N : ℕ} (hN : 1 ≤ N) (η₀ : ℤ →₀ ℕ) {lam : ℝ}
    (hlam : lam ≤ liggettCriticalRateAlg N) :
    brwMeasure (survivesOn η₀ (boxSet N) lam) = 0 := by
  by_cases hpos : 0 < lam
  · let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (liggettPerronVec N)
    have hc_min : 0 < c_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ liggettPerronVec_pos N j
    have hcos_pos : 0 < Real.cos (Real.pi / (2 * (N + 1 : ℝ))) := by
      have hcrit := liggettCriticalRateAlg_pos hN
      rw [liggettCriticalRateAlg_of_pos hN] at hcrit
      exact pos_of_mul_pos_right (one_div_pos.mp hcrit) zero_le_two
    have hrho_le : lam * (2 * Real.cos (Real.pi / (2 * (N + 1 : ℝ)))) ≤ 1 := by
      rw [liggettCriticalRateAlg_of_pos hN] at hlam
      exact (le_div_iff₀ (mul_pos two_pos hcos_pos)).mp hlam
    refine diesOutOn_of_subharmonic η₀ (boxSet N) hpos hc_min (φ := perronSpatial N)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx_abs : x.natAbs ≤ N := mem_boxSet_iff_natAbs_le.mp hx
      simp only [perronSpatial, dite_eq_left_of_eq_true (eq_true hx_abs)]
      exact Finset.inf'_le _ (Finset.mem_univ _)
    · intro _
      rw [perronSpatial_sum_neighbors lam hx]
      have hx_abs : x.natAbs ≤ N := mem_boxSet_iff_natAbs_le.mp hx
      have hφ_nonneg : 0 ≤ perronSpatial N x := by
        simp only [perronSpatial, dite_eq_left_of_eq_true (eq_true hx_abs)]
        exact (liggettPerronVec_pos N _).le
      exact mul_le_of_le_one_left hφ_nonneg hrho_le
  · exact diesOutOn_of_le_zero η₀ (boxSet N) (not_lt.mp hpos)

/-- Supercritical survival on `I_N`: for `1 ≤ N`, `λ > λ_c(N)`, and any initial configuration `η₀`
with at least one particle inside `I_N`, the branching random walk restricted to `I_N` survives with
strictly positive probability. -/
theorem survives_boxSet_pos_of_criticalRateAlg_lt {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) {lam : ℝ} (hlam : liggettCriticalRateAlg N < lam) :
    0 < brwMeasure (survivesOn η₀ (boxSet N) lam) := by
  have hcrit_pos : 0 < liggettCriticalRateAlg N := liggettCriticalRateAlg_pos hN
  have hpos : 0 < lam := hcrit_pos.trans hlam
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (liggettPerronVec N)
  have hc_min : 0 < c_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ liggettPerronVec_pos N j
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (N + 1 : ℝ))) := by
    rw [liggettCriticalRateAlg_of_pos hN] at hcrit_pos
    exact pos_of_mul_pos_right (one_div_pos.mp hcrit_pos) zero_le_two
  let ρ : ℝ := lam * (2 * Real.cos (Real.pi / (2 * (N + 1 : ℝ))))
  have hρ : 1 < ρ := by
    rw [liggettCriticalRateAlg_of_pos hN] at hlam
    exact (div_lt_iff₀ (mul_pos two_pos hcos_pos)).mp hlam
  refine survivesOn_pos_of_eigenfunction η₀ (boxSet N) hpos hρ hc_min (φ := perronSpatial N)
    (c_max := 1) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) hη₀
  · have hx_abs : x.natAbs ≤ N := mem_boxSet_iff_natAbs_le.mp hx
    simp only [perronSpatial, dite_eq_left_of_eq_true (eq_true hx_abs)]
    exact Finset.inf'_le _ (Finset.mem_univ _)
  · have hx_abs : x.natAbs ≤ N := mem_boxSet_iff_natAbs_le.mp hx
    simp only [perronSpatial, dite_eq_left_of_eq_true (eq_true hx_abs)]
    exact liggettPerronVec_le_one N _
  · exact perronSpatial_sum_neighbors lam hx

/-- Complete finite-box survival dichotomy on `I_N`: for `1 ≤ N` and `∃ x ∈ I_N, 0 < η₀ x`, the
restricted branching random walk survives with strictly positive probability if and only if
`λ > λ_c(N)`. -/
theorem survives_boxSet_pos_iff_criticalRateAlg_lt {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) (lam : ℝ) :
    0 < brwMeasure (survivesOn η₀ (boxSet N) lam) ↔ liggettCriticalRateAlg N < lam := by
  refine ⟨fun hpos ↦ ?_, survives_boxSet_pos_of_criticalRateAlg_lt hN hη₀⟩
  by_contra hle
  push Not at hle
  rw [diesOut_boxSet_of_le_criticalRateAlg hN η₀ hle] at hpos
  exact lt_irrefl 0 hpos

/-- Athreya–Ney spectral survival criterion on `I_N`: for `1 ≤ N`, `λ > 0`, and
`∃ x ∈ I_N, 0 < η₀ x`, the branching random walk restricted to `I_N` survives with strictly
positive probability if and only if the multi-type mean generator `A_N(λ)` has a strictly positive
eigenvalue. -/
theorem survives_boxSet_pos_iff_exists_pos_eigenvalue {N : ℕ} (hN : 1 ≤ N) {η₀ : ℤ →₀ ℕ}
    (hη₀ : ∃ x ∈ boxSet N, 0 < η₀ x) {lam : ℝ} (hlam : 0 < lam) :
    0 < brwMeasure (survivesOn η₀ (boxSet N) lam) ↔
      ∃ μ : ℝ, 0 < μ ∧ Module.End.HasEigenvalue (Matrix.toLin' (liggettGenerator N lam)) μ :=
  (survives_boxSet_pos_iff_criticalRateAlg_lt hN hη₀ lam).trans
    (exists_pos_eigenvalue_liggettGenerator_iff hN hlam).symm

end Papers.arxiv_2602_08712

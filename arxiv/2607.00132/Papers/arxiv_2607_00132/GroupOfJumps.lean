module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Minchev, "On a moment determinacy
   conjecture of Bertoin and Yor", arXiv:2607.00132v1, https://arxiv.org/abs/2607.00132v1, DOI:
   https://doi.org/10.1214/26-ecp829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2607_00132.Defs

import PaperLib.Probability.LevyProcess.ExponentialFunctional
import PaperLib.Probability.LevyProcess.JumpThinning
import PaperLib.Probability.LevyProcess.LargeJumps
import PaperLib.Probability.LevyProcess.RealLevySemigroup
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_00132.GroupOfJumpsCoupling
import Papers.arxiv_2607_00132.GroupOfJumpsMap

/-!
# Group-of-Jumps Subdensity Lower Bound for Positive Jumps

Formalizes `prop:group` (`eq:hI-lower`) of Martin Minchev, *"On a moment determinacy conjecture
of Bertoin and Yor"* (`arXiv:2607.00132`), under standard Lean axioms.

Combining the single-scale coupling estimates (`Papers.«arxiv-2607.00132».GroupOfJumpsCoupling`)
across all disjoint scale intervals `ℐ_m = (ℓ_m, ℓ_{m - 1}]` for `m ≥ m₀` yields a Borel
subdensity `h_I` dominated by `lawExpFunctional hξ` satisfying
`h_I(y) ≥ c₁ * exp (-c₂ * (log (1 / y)) ^ 2)` on `(0, δ₀]`.

## Main declarations

* `Papers.«arxiv-2607.00132».exists_subdensity_expFunctional_lower_bound`: the subdensity lower
  bound (`prop:group`, `eq:hI-lower`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_00132

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal Topology

section Helpers

private lemma scaleSubdensity_alpha_le {m : ℕ} (hm1 : 1 ≤ m)
    {r δ K r₁ R L a p₀_real pM_real c : ℝ} (hr0 : 0 ≤ r) (hδ : 0 < δ)
    (hr₁ : 0 < r₁) (hR : R = r₁ + δ) (hℓ_pos : 0 < scaleLevel L a m)
    (hℓ_le : scaleLevel L a m ≤ L) (hp₀ : 0 ≤ p₀_real) (hpM : 0 ≤ pM_real)
    (hc_pos : 0 < c)
    (hc_pre : c ≤ p₀_real * pM_real * r * Real.exp (-(r * (r₁ + δ + R) * L)) * Real.exp (-K))
    (hc_pow : c ≤ r * δ) :
    ENNReal.ofReal (c * (m : ℝ)⁻¹ * ((c * scaleLevel L a m) ^ (m - 1) /
        ((m - 1 : ℕ).factorial : ℝ))) ≤
      ENNReal.ofReal p₀_real * ENNReal.ofReal pM_real *
        (ENNReal.ofReal (r * Real.exp (-r * (r₁ * scaleLevel L a m))) *
          (ENNReal.ofReal (Real.exp (-(r * (δ * scaleLevel L a m))) *
            (r * (δ * scaleLevel L a m)) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ)) *
          ENNReal.ofReal (Real.exp (-r * (R * scaleLevel L a m)))) *
        ENNReal.ofReal (Real.exp (-K) * (m : ℝ)⁻¹)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hfac_pos : (0 : ℝ) < ((m - 1 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hR_pos : 0 < R := by linarith
  have hexp_comb :
      Real.exp (-(r * (r₁ + δ + R) * L)) ≤
        Real.exp (-r * (r₁ * scaleLevel L a m)) *
          Real.exp (-(r * (δ * scaleLevel L a m))) *
            Real.exp (-r * (R * scaleLevel L a m)) := by
    have hsum : -r * (r₁ * scaleLevel L a m) +
          (-(r * (δ * scaleLevel L a m)) + -r * (R * scaleLevel L a m)) =
        -(r * (r₁ + δ + R) * scaleLevel L a m) := by ring
    have hexp_le : -(r * (r₁ + δ + R) * L) ≤
        -r * (r₁ * scaleLevel L a m) +
          (-(r * (δ * scaleLevel L a m)) + -r * (R * scaleLevel L a m)) := by
      rw [hsum]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hℓ_le (mul_nonneg hr0 (by linarith)))
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq (by rw [Real.exp_add, Real.exp_add, mul_assoc])
  have hpow_le : (c * scaleLevel L a m) ^ (m - 1) ≤ (r * δ * scaleLevel L a m) ^ (m - 1) :=
    pow_le_pow_left₀ (mul_nonneg hc_pos.le hℓ_pos.le)
      (mul_le_mul_of_nonneg_right hc_pow hℓ_pos.le) _
  have hLHS_le : c * (m : ℝ)⁻¹ * ((c * scaleLevel L a m) ^ (m - 1) /
      ((m - 1 : ℕ).factorial : ℝ)) ≤
      (p₀_real * pM_real * r * Real.exp (-(r * (r₁ + δ + R) * L)) * Real.exp (-K)) *
        (m : ℝ)⁻¹ * ((r * δ * scaleLevel L a m) ^ (m - 1) /
          ((m - 1 : ℕ).factorial : ℝ)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right hc_pre (inv_nonneg.mpr hm_pos.le))
      (div_le_div_of_nonneg_right hpow_le hfac_pos.le)
      (div_nonneg (pow_nonneg (mul_nonneg hc_pos.le hℓ_pos.le) _) hfac_pos.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp₀ hpM) hr0)
        (Real.exp_pos _).le) (Real.exp_pos _).le) (inv_nonneg.mpr hm_pos.le))
  have hpre_le :
      p₀_real * pM_real * r * Real.exp (-(r * (r₁ + δ + R) * L)) * Real.exp (-K) ≤
        p₀_real * pM_real * r *
          (Real.exp (-r * (r₁ * scaleLevel L a m)) *
            Real.exp (-(r * (δ * scaleLevel L a m))) *
            Real.exp (-r * (R * scaleLevel L a m))) * Real.exp (-K) := by
    gcongr
  have hα_le :
      c * (m : ℝ)⁻¹ * ((c * scaleLevel L a m) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ)) ≤
        p₀_real * pM_real *
          ((r * Real.exp (-r * (r₁ * scaleLevel L a m))) *
            ((Real.exp (-(r * (δ * scaleLevel L a m))) *
              (r * (δ * scaleLevel L a m)) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ)) *
            Real.exp (-r * (R * scaleLevel L a m))) *
          (Real.exp (-K) * (m : ℝ)⁻¹)) := by
    have hrhs_eq :
        p₀_real * pM_real *
          ((r * Real.exp (-r * (r₁ * scaleLevel L a m))) *
            ((Real.exp (-(r * (δ * scaleLevel L a m))) *
              (r * (δ * scaleLevel L a m)) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ)) *
            Real.exp (-r * (R * scaleLevel L a m))) *
          (Real.exp (-K) * (m : ℝ)⁻¹)) =
        (p₀_real * pM_real * r *
          (Real.exp (-r * (r₁ * scaleLevel L a m)) *
            Real.exp (-(r * (δ * scaleLevel L a m))) *
            Real.exp (-r * (R * scaleLevel L a m))) * Real.exp (-K)) * (m : ℝ)⁻¹ *
          ((r * δ * scaleLevel L a m) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ)) := by ring
    rw [hrhs_eq]
    refine hLHS_le.trans ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpre_le (inv_nonneg.mpr hm_pos.le))
      (div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hr0 hδ.le) hℓ_pos.le) _) hfac_pos.le)
  have hf1 : 0 ≤ r * Real.exp (-r * (r₁ * scaleLevel L a m)) :=
    mul_nonneg hr0 (Real.exp_pos _).le
  have hf2 : 0 ≤ Real.exp (-(r * (δ * scaleLevel L a m))) *
      (r * (δ * scaleLevel L a m)) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ) :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (mul_nonneg hr0 (mul_nonneg hδ.le hℓ_pos.le)) _)) hfac_pos.le
  have hf3 : 0 ≤ Real.exp (-r * (R * scaleLevel L a m)) := (Real.exp_pos _).le
  have hf4 : 0 ≤ Real.exp (-K) * (m : ℝ)⁻¹ :=
    mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hm_pos.le)
  rw [← ENNReal.ofReal_mul hp₀, ← ENNReal.ofReal_mul hf2, ← ENNReal.ofReal_mul hf1,
    ← ENNReal.ofReal_mul (mul_nonneg hf1 (mul_nonneg hf2 hf3)),
    ← ENNReal.ofReal_mul (mul_nonneg hp₀ hpM)]
  exact ENNReal.ofReal_le_ofReal hα_le

private lemma scaleSubmeasure_le_lawExpFunctional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsStandingLevy P ξ) {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (α : ℕ → ℝ)
    (hsingle : ∀ m : ℕ, m₀ ≤ m → ∀ {B : Set ℝ}, MeasurableSet B → B ⊆ scaleInterval L a m →
      ENNReal.ofReal (α m) * volume B ≤ P {ω | expFunctional ξ ω ∈ B}) :
    (volume.restrict (Set.Ioi 0)).withDensity (fun y ↦
        ENNReal.ofReal (if 0 < y ∧ y ≤ scaleLevel L a (m₀ - 1) then
          α (⌊Real.log (L / y) / a⌋₊ + 1) else 0)) ≤
      (lawExpFunctional hξ : Measure ℝ) := by
  let h_I : ℝ → ℝ := fun y ↦
    if 0 < y ∧ y ≤ scaleLevel L a (m₀ - 1) then α (⌊Real.log (L / y) / a⌋₊ + 1) else 0
  intro S
  obtain ⟨B, hSB, hBm, hμB⟩ := exists_measurable_superset (lawExpFunctional hξ : Measure ℝ) S
  refine (measure_mono hSB).trans ?_
  rw [← hμB, coe_lawExpFunctional,
    Measure.map_apply (measurable_expFunctional hξ.isLevyProcess) hBm,
    withDensity_apply _ hBm, Measure.restrict_restrict hBm]
  let B₀ := B ∩ Set.Ioc 0 (scaleLevel L a (m₀ - 1))
  have hB₀_m : MeasurableSet B₀ := hBm.inter measurableSet_Ioc
  have hzero_out : ∀ y ∈ B ∩ Set.Ioi 0, y ∉ B₀ → ENNReal.ofReal (h_I y) = 0 := by
    intro y ⟨hyB, hy0⟩ hy_not
    have hy_gt : ¬ (0 < y ∧ y ≤ scaleLevel L a (m₀ - 1)) := fun h ↦ hy_not ⟨hyB, h⟩
    simp [h_I, hy_gt]
  have hrestrict_eq :
      ∫⁻ y in B ∩ Set.Ioi 0, ENNReal.ofReal (h_I y) = ∫⁻ y in B₀, ENNReal.ofReal (h_I y) := by
    have hsub : B₀ ⊆ B ∩ Set.Ioi 0 := fun y ⟨hyB, hy1, _⟩ ↦ ⟨hyB, hy1⟩
    rw [← lintegral_indicator (hBm.inter measurableSet_Ioi), ← lintegral_indicator hB₀_m]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy0 : y ∈ B₀
    · rw [Set.indicator_of_mem (hsub hy0), Set.indicator_of_mem hy0]
    · rw [Set.indicator_of_notMem hy0]
      by_cases hy1 : y ∈ B ∩ Set.Ioi 0
      · rw [Set.indicator_of_mem hy1, hzero_out y hy1 hy0]
      · rw [Set.indicator_of_notMem hy1]
  have hB₀_union : B₀ = ⋃ n : ℕ, (B ∩ scaleInterval L a (m₀ + n)) := by
    ext y; simp only [B₀, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_iUnion]
    refine ⟨fun ⟨hyB, hy0, hy_le⟩ ↦ ?_, fun ⟨n, hyB, hy_sc⟩ ↦ ?_⟩
    · obtain ⟨hm_ge, _⟩ := mem_scaleInterval_floor_of_mem_Ioc hL ha hm₀ hy0 hy_le
      refine ⟨⌊Real.log (L / y) / a⌋₊ + 1 - m₀, hyB, ?_⟩
      rwa [Nat.add_sub_cancel' hm_ge]
    · rw [scaleInterval_def] at hy_sc
      exact ⟨hyB, (scaleLevel_pos hL a (m₀ + n)).trans hy_sc.1,
        hy_sc.2.trans (scaleLevel_antitone hL.le ha.le (by omega))⟩
  have hdisj_pieces : Pairwise fun n₁ n₂ : ℕ ↦
      Disjoint (B ∩ scaleInterval L a (m₀ + n₁)) (B ∩ scaleInterval L a (m₀ + n₂)) := by
    intro n₁ n₂ hne
    have h1 : m₀ + n₁ ∈ Set.Ici 1 := hm₀.trans (Nat.le_add_right m₀ n₁)
    have h2 : m₀ + n₂ ∈ Set.Ici 1 := hm₀.trans (Nat.le_add_right m₀ n₂)
    exact (pairwiseDisjoint_scaleInterval hL ha h1 h2 (by omega)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hm_pieces (n : ℕ) : MeasurableSet (B ∩ scaleInterval L a (m₀ + n)) :=
    hBm.inter (measurableSet_scaleInterval L a (m₀ + n))
  have hterm_le (n : ℕ) :
      ∫⁻ y in B ∩ scaleInterval L a (m₀ + n), ENNReal.ofReal (h_I y) ≤
        P {ω | expFunctional ξ ω ∈ B ∩ scaleInterval L a (m₀ + n)} := by
    have hconst : Set.EqOn (fun y ↦ ENNReal.ofReal (h_I y))
        (fun _ ↦ ENNReal.ofReal (α (m₀ + n))) (B ∩ scaleInterval L a (m₀ + n)) := by
      intro y ⟨_, hy_sc⟩
      have hfl := floor_add_one_eq_of_mem_scaleInterval hL ha (by omega : 1 ≤ m₀ + n) hy_sc
      rw [scaleInterval_def] at hy_sc
      have hy_gt : 0 < y ∧ y ≤ scaleLevel L a (m₀ - 1) :=
        ⟨(scaleLevel_pos hL a (m₀ + n)).trans hy_sc.1,
          hy_sc.2.trans (scaleLevel_antitone hL.le ha.le (by omega))⟩
      simp [h_I, hy_gt, hfl]
    rw [setLIntegral_congr_fun (hm_pieces n) hconst, setLIntegral_const]
    exact hsingle (m₀ + n) (Nat.le_add_right m₀ n) (hm_pieces n) Set.inter_subset_right
  have hpre_disj : Pairwise fun n₁ n₂ : ℕ ↦
      Disjoint (expFunctional ξ ⁻¹' (B ∩ scaleInterval L a (m₀ + n₁)))
        (expFunctional ξ ⁻¹' (B ∩ scaleInterval L a (m₀ + n₂))) :=
    fun _ _ hne ↦ (hdisj_pieces hne).preimage (expFunctional ξ)
  have hpre_sub : (⋃ n : ℕ, expFunctional ξ ⁻¹' (B ∩ scaleInterval L a (m₀ + n))) ⊆
      expFunctional ξ ⁻¹' B := by
    rw [← Set.preimage_iUnion, ← hB₀_union]
    exact Set.preimage_mono Set.inter_subset_left
  calc ∫⁻ y in B ∩ Set.Ioi 0, ENNReal.ofReal (h_I y)
      = ∫⁻ y in B₀, ENNReal.ofReal (h_I y) := hrestrict_eq
    _ = ∑' n : ℕ, ∫⁻ y in B ∩ scaleInterval L a (m₀ + n), ENNReal.ofReal (h_I y) := by
        rw [hB₀_union, lintegral_iUnion hm_pieces hdisj_pieces]
    _ ≤ ∑' n : ℕ, P {ω | expFunctional ξ ω ∈ B ∩ scaleInterval L a (m₀ + n)} :=
        tsum_le_tsum hterm_le
    _ = P (⋃ n : ℕ, expFunctional ξ ⁻¹' (B ∩ scaleInterval L a (m₀ + n))) :=
        (measure_iUnion hpre_disj fun n ↦
          (measurable_expFunctional hξ.isLevyProcess) (hm_pieces n)).symm
    _ ≤ P (expFunctional ξ ⁻¹' B) := measure_mono hpre_sub

private lemma scaleDensity_log_quad_lower_bound {c L a : ℝ} (hc_pos : 0 < c) (hL : 0 < L)
    (ha : 0 < a) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    let q := min 1 (c * L)
    let C₁ := |Real.log c| + 1 + |Real.log q| + 1 + a
    let c₂ := C₁ * ((2 + a) / a) ^ 2
    let δ₀ := min (scaleLevel L a (m₀ - 1)) (min (Real.exp (-1)) (Real.exp (-|Real.log L|)))
    ∀ y ∈ Set.Ioc 0 δ₀,
      Real.exp (-c₂ * (Real.log (1 / y)) ^ 2) ≤
        c * ((⌊Real.log (L / y) / a⌋₊ + 1 : ℕ) : ℝ)⁻¹ *
          ((c * scaleLevel L a (⌊Real.log (L / y) / a⌋₊ + 1)) ^
              ((⌊Real.log (L / y) / a⌋₊ + 1) - 1) /
            (((⌊Real.log (L / y) / a⌋₊ + 1 - 1 : ℕ).factorial : ℝ))) := by
  intro q C₁ c₂ δ₀ y hy
  have hq_pos : 0 < q := lt_min one_pos (mul_pos hc_pos hL)
  have hq_le1 : q ≤ 1 := min_le_left _ _
  have hq_le_cL : q ≤ c * L := min_le_right _ _
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hy_pos : 0 < y := hy.1
  have hy_sc0 : y ≤ scaleLevel L a (m₀ - 1) := hy.2.trans (min_le_left _ _)
  have hy_e1 : y ≤ Real.exp (-1) := hy.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hy_eL : y ≤ Real.exp (-|Real.log L|) :=
    hy.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  let m : ℕ := ⌊Real.log (L / y) / a⌋₊ + 1
  obtain ⟨hm_ge, hy_sc⟩ := mem_scaleInterval_floor_of_mem_Ioc hL ha hm₀ hy_pos hy_sc0
  have hm1 : 1 ≤ m := hm₀.trans hm_ge
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg m) hm_real
  have hm_one_le_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := hm_real.trans hm_sq
  have hfac_le : ((m - 1 : ℕ).factorial : ℝ) ≤ Real.exp ((m : ℝ) ^ 2) := by
    have h1 : ((m - 1 : ℕ).factorial : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le m 1)
    have h2 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast Nat.factorial_le_pow m
    have h3 : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    have h4 : (m : ℝ) ^ m ≤ (Real.exp (m : ℝ)) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) h3 m
    have h5 : (Real.exp (m : ℝ)) ^ m = Real.exp ((m : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    exact h1.trans (h2.trans (h4.trans_eq h5))
  have hpow_ge :
      Real.exp (-(|Real.log q| + a) * (m : ℝ) ^ 2) ≤ (c * scaleLevel L a m) ^ (m - 1) := by
    have h_step1 : (c * scaleLevel L a m) ^ (m - 1) =
        (c * L) ^ (m - 1) * Real.exp (-a * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
      rw [scaleLevel_def, ← mul_assoc, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have h_step2 : q ^ m ≤ (c * L) ^ (m - 1) :=
      (pow_le_pow_of_le_one hq_pos.le hq_le1 (Nat.sub_le m 1)).trans
        (pow_le_pow_left₀ hq_pos.le hq_le_cL (m - 1))
    have h_step3 : Real.exp (-|Real.log q| * (m : ℝ)) ≤ q ^ m := by
      rw [show q ^ m = Real.exp ((m : ℝ) * Real.log q) by
        rw [← Real.rpow_natCast q m, Real.rpow_def_of_pos hq_pos, mul_comm]]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_comm (m : ℝ)]
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) (Nat.cast_nonneg m)
    have h_step4 : Real.exp (-a * (m : ℝ) ^ 2) ≤
        Real.exp (-a * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.sub_le m 1)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Nat.cast_nonneg m))
    have h_step0 : Real.exp (-|Real.log q| * (m : ℝ) ^ 2) ≤ Real.exp (-|Real.log q| * (m : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm_sq (neg_nonpos.mpr (abs_nonneg _)))
    calc Real.exp (-(|Real.log q| + a) * (m : ℝ) ^ 2)
        = Real.exp (-|Real.log q| * (m : ℝ) ^ 2) * Real.exp (-a * (m : ℝ) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-|Real.log q| * (m : ℝ)) *
            Real.exp (-a * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul h_step0 h_step4 (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ (c * L) ^ (m - 1) * Real.exp (-a * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (h_step3.trans h_step2) (Real.exp_pos _).le
      _ = (c * scaleLevel L a m) ^ (m - 1) := h_step1.symm
  have hc_ge : Real.exp (-|Real.log c| * (m : ℝ) ^ 2) ≤ c := by
    calc Real.exp (-|Real.log c| * (m : ℝ) ^ 2)
        ≤ Real.exp (-|Real.log c| * 1) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left hm_one_le_sq (neg_nonpos.mpr (abs_nonneg _)))
      _ = Real.exp (-|Real.log c|) := by rw [mul_one]
      _ ≤ Real.exp (Real.log c) := Real.exp_le_exp.mpr (neg_abs_le _)
      _ = c := Real.exp_log hc_pos
  have hminv_ge : Real.exp (-(m : ℝ) ^ 2) ≤ (m : ℝ)⁻¹ := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hm_le_exp : (m : ℝ) ≤ Real.exp ((m : ℝ) ^ 2) :=
      hm_sq.trans (by linarith [Real.add_one_le_exp ((m : ℝ) ^ 2)])
    rw [Real.exp_neg, inv_eq_one_div, ← one_div]
    exact one_div_le_one_div_of_le hm_pos hm_le_exp
  have hfacinv_ge : Real.exp (-(m : ℝ) ^ 2) ≤ (((m - 1 : ℕ).factorial : ℝ))⁻¹ := by
    rw [Real.exp_neg, inv_eq_one_div, ← one_div]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac_le
  have hα_exp : Real.exp (-C₁ * (m : ℝ) ^ 2) ≤
      c * (m : ℝ)⁻¹ * ((c * scaleLevel L a m) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ)) := by
    have hpow_nn : 0 ≤ (c * scaleLevel L a m) ^ (m - 1) :=
      pow_nonneg (mul_nonneg hc_pos.le (scaleLevel_pos hL a m).le) _
    have hfacinv_nn : 0 ≤ (((m - 1 : ℕ).factorial : ℝ))⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    calc Real.exp (-C₁ * (m : ℝ) ^ 2)
        = Real.exp (-|Real.log c| * (m : ℝ) ^ 2) * Real.exp (-(m : ℝ) ^ 2) *
            (Real.exp (-(|Real.log q| + a) * (m : ℝ) ^ 2) * Real.exp (-(m : ℝ) ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
          dsimp only [C₁]; ring
      _ ≤ c * (m : ℝ)⁻¹ * ((c * scaleLevel L a m) ^ (m - 1) * (((m - 1 : ℕ).factorial : ℝ))⁻¹) :=
          mul_le_mul (mul_le_mul hc_ge hminv_ge (Real.exp_pos _).le hc_pos.le)
            (mul_le_mul hpow_ge hfacinv_ge (Real.exp_pos _).le hpow_nn)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (mul_nonneg hc_pos.le (inv_nonneg.mpr (Nat.cast_nonneg m)))
      _ = c * (m : ℝ)⁻¹ * ((c * scaleLevel L a m) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ)) := by
          rw [div_eq_mul_inv]
  have hlog_ge1 : 1 ≤ Real.log (1 / y) := by
    have h1y : Real.exp 1 ≤ 1 / y := by
      rw [le_div_iff₀ hy_pos]
      have h' : Real.exp 1 * y ≤ Real.exp 1 * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left hy_e1 (Real.exp_pos _).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / y) := Real.log_le_log (Real.exp_pos 1) h1y
  have hlog_absL : |Real.log L| ≤ Real.log (1 / y) := by
    have h1y : Real.exp |Real.log L| ≤ 1 / y := by
      rw [le_div_iff₀ hy_pos]
      have h' : Real.exp |Real.log L| * y ≤ Real.exp |Real.log L| * Real.exp (-|Real.log L|) :=
        mul_le_mul_of_nonneg_left hy_eL (Real.exp_pos _).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    calc |Real.log L| = Real.log (Real.exp |Real.log L|) := (Real.log_exp _).symm
      _ ≤ Real.log (1 / y) := Real.log_le_log (Real.exp_pos _) h1y
  have hm_le_log : (m : ℝ) ≤ ((2 + a) / a) * Real.log (1 / y) := by
    have h_ineq : a * ((m - 1 : ℕ) : ℝ) ≤ Real.log (L / y) := by
      have hexp : Real.exp (a * ((m - 1 : ℕ) : ℝ)) ≤ L / y := by
        rw [le_div_iff₀ hy_pos]
        rw [scaleInterval_def] at hy_sc
        have hy2 : y ≤ L * (Real.exp (a * ((m - 1 : ℕ) : ℝ)))⁻¹ := by
          simpa [m, scaleLevel_def, Real.exp_neg, neg_mul] using hy_sc.2
        simpa [mul_comm] using (le_mul_inv_iff₀ (Real.exp_pos _)).mp hy2
      calc a * ((m - 1 : ℕ) : ℝ) = Real.log (Real.exp (a * ((m - 1 : ℕ) : ℝ))) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (L / y) := Real.log_le_log (Real.exp_pos _) hexp
    have hlog_split : Real.log (L / y) = Real.log L + Real.log (1 / y) := by
      rw [one_div, Real.log_div hL.ne' hy_pos.ne', Real.log_inv]; ring
    have ham : a * (m : ℝ) ≤ (2 + a) * Real.log (1 / y) := by
      rw [Nat.cast_pred hm1] at h_ineq
      have hlogL_le : Real.log L ≤ Real.log (1 / y) := (le_abs_self _).trans hlog_absL
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith [mul_comm (m : ℝ) a]
  have hC_sq : C₁ * (m : ℝ) ^ 2 ≤ c₂ * (Real.log (1 / y)) ^ 2 := by
    have hsq : (m : ℝ) ^ 2 ≤ ((2 + a) / a) ^ 2 * (Real.log (1 / y)) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_log 2
    calc C₁ * (m : ℝ) ^ 2
        ≤ C₁ * (((2 + a) / a) ^ 2 * (Real.log (1 / y)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hC₁_pos.le
      _ = c₂ * (Real.log (1 / y)) ^ 2 := by dsimp only [c₂]; ring
  have hneg_sq : -c₂ * (Real.log (1 / y)) ^ 2 ≤ -C₁ * (m : ℝ) ^ 2 := by
    linarith [hC_sq]
  exact (Real.exp_le_exp.mpr hneg_sq).trans hα_exp

end Helpers

section MainLowerBound

/-- **Subdensity lower bound in the positive-jump case** (`prop:group`, `eq:hI-lower`):
under the standing assumptions, if `Π ((0, ∞)) > 0`, there exist constants `c₁, c₂, δ₀ > 0` and
a Borel measurable density `h : ℝ → ℝ` with `0 ≤ h` everywhere, defining an absolutely
continuous submeasure `(volume.restrict (Set.Ioi 0)).withDensity (fun y ↦ ENNReal.ofReal (h y)) ≤
(lawExpFunctional hξ : Measure ℝ)` such that `c₁ * exp (-c₂ * (log (1 / y)) ^ 2) ≤ h y` for all
`y ∈ (0, δ₀]`. -/
theorem exists_subdensity_expFunctional_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsStandingLevy P ξ)
    (hpos : 0 < levyMeasureOf hξ (Set.Ioi 0)) :
    ∃ (h : ℝ → ℝ) (c₁ c₂ δ₀ : ℝ),
      Measurable h ∧ (∀ y : ℝ, 0 ≤ h y) ∧
      (volume.restrict (Set.Ioi 0)).withDensity (fun y ↦ ENNReal.ofReal (h y)) ≤
        (lawExpFunctional hξ : Measure ℝ) ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < δ₀ ∧
      ∀ y ∈ Set.Ioc 0 δ₀, c₁ * Real.exp (-c₂ * (Real.log (1 / y)) ^ 2) ≤ h y := by
  have hprob := hξ.isProbabilityMeasure
  have hlevy_pos : 0 < hξ.isLevyProcess.realLevyTriplet.levyMeasure (Set.Ioi 0) := by
    rwa [levyMeasureOf_def] at hpos
  obtain ⟨a, ha, hνa_pos, _⟩ := exists_pos_measure_Ici_pos_and_singleton_zero
    hξ.isLevyProcess.realLevyTriplet.isLevyMeasure hlevy_pos
  let K : ℝ := 1
  have hK : 0 < K := one_pos
  obtain ⟨A₀, hA₀, hE_eta_meas, hp₀⟩ := exists_smallJump_bdd_pos hξ.isLevyProcess ha hK
  let r₀ : ℝ := (16 * Real.exp K)⁻¹
  let δ : ℝ := (16 * Real.exp K)⁻¹
  let r₁ : ℝ := 2 * Real.exp (K + a)
  let R : ℝ := r₁ + δ
  have hr₀ : 0 < r₀ := by positivity
  have hδ : 0 < δ := by positivity
  have hr₁ : 0 < r₁ := by positivity
  have hrr : r₀ ≤ r₁ := by
    have hexp_ge : 1 ≤ Real.exp K := Real.one_le_exp hK.le
    have hexp_ge2 : 1 ≤ Real.exp (K + a) := Real.one_le_exp (by linarith)
    calc r₀ = (16 * Real.exp K)⁻¹ := rfl
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      _ ≤ 2 * Real.exp (K + a) := by linarith
  have hc1 : Real.exp K * (r₀ + δ) < 1 / 4 := by
    dsimp only [r₀, δ]
    rw [show (16 * Real.exp K)⁻¹ + (16 * Real.exp K)⁻¹ = (8 * Real.exp K)⁻¹ by ring,
      show Real.exp K * (8 * Real.exp K)⁻¹ = 1 / 8 by field_simp [(Real.exp_pos K).ne']]
    norm_num
  have hc4 : Real.exp a < Real.exp (-K) * r₁ := by
    dsimp only [r₁]
    rw [Real.exp_neg, Real.exp_add]
    have hcancel : (Real.exp K)⁻¹ * (2 * (Real.exp K * Real.exp a)) = 2 * Real.exp a := by
      field_simp [(Real.exp_pos K).ne']
    rw [hcancel]
    linarith [Real.exp_pos a]
  obtain ⟨nM, hnM⟩ : ∃ n : ℕ, 0 < P {ω | expFunctional ξ ω ≤ (n : ℝ) + 1} := by
    have huniv : (⋃ n : ℕ, {ω | expFunctional ξ ω ≤ (n : ℝ) + 1}) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (expFunctional ξ ω)
      exact ⟨n, by linarith⟩
    by_contra! hall
    have h0 : P (⋃ n : ℕ, {ω | expFunctional ξ ω ≤ (n : ℝ) + 1}) = 0 :=
      measure_iUnion_null fun n ↦ le_antisymm (hall n) bot_le
    rw [huniv, measure_univ] at h0
    exact one_ne_zero h0
  let M : ℝ := (nM : ℝ) + 1
  have hM : 0 < M := by positivity
  let L : ℝ := 8 * Real.exp K * M
  have hL : 0 < L := by positivity
  have hc2 : Real.exp K * M ≤ L / 8 := by dsimp only [L]; linarith
  have hten1 : Tendsto (fun m : ℕ ↦ R * scaleLevel L a m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := R)).mul (tendsto_scaleLevel_atTop L ha)
  have hten2 : Tendsto (fun m : ℕ ↦ Real.exp (-a * (m : ℝ)) * (Real.exp K * R)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ Real.exp (-a * (m : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_nhds (x := -a)).neg_mul_atTop
          (neg_neg_of_pos ha) tendsto_natCast_atTop_atTop)
    simpa only [zero_mul] using h0.mul (tendsto_const_nhds (x := Real.exp K * R))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hten1.eventually_le_const hA₀)
  obtain ⟨m₂, hm₂⟩ :=
    eventually_atTop.mp (hten2.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
  let m₀ : ℕ := max 1 (max m₁ m₂)
  have hm₀ : 1 ≤ m₀ := le_max_left _ _
  let ν := hξ.isLevyProcess.realLevyTriplet.levyMeasure
  let νa := ν.restrict (Set.Ici a)
  let r : ℝ≥0 := (ν (Set.Ici a)).toNNReal
  have hfin_νa :=
    isFiniteMeasure_levy_restrict_Ici hξ.isLevyProcess.realLevyTriplet.isLevyMeasure ha
  have hνa_ne_top : ν (Set.Ici a) ≠ ∞ := by
    have : νa Set.univ ≠ ∞ := measure_ne_top νa Set.univ
    rwa [Measure.restrict_apply_univ] at this
  have hr_pos : 0 < r := ENNReal.toNNReal_pos hνa_pos.ne' hνa_ne_top
  let E_eta : Set Ω := {ω | ∀ s ∈ Set.Icc (0 : ℝ) A₀, |smallJumpPart ξ a s ω| ≤ K}
  let p₀_real : ℝ := (P E_eta).toReal
  let pM_real : ℝ := (P {ω | expFunctional ξ ω ≤ M}).toReal
  have hp₀_pos : 0 < p₀_real := ENNReal.toReal_pos hp₀.ne' (measure_ne_top P E_eta)
  have hpM_pos : 0 < pM_real := ENNReal.toReal_pos hnM.ne' (measure_ne_top P _)
  let c_pre : ℝ := p₀_real * pM_real * (r : ℝ) *
    Real.exp (-((r : ℝ) * (r₁ + δ + R) * L)) * Real.exp (-K)
  let c_pow : ℝ := (r : ℝ) * δ
  let c : ℝ := min c_pre c_pow
  have hc_pre : 0 < c_pre := by positivity
  have hc_pow : 0 < c_pow := mul_pos (NNReal.coe_pos.mpr hr_pos) hδ
  have hc_pos : 0 < c := lt_min hc_pre hc_pow
  let α (m : ℕ) : ℝ :=
    c * (m : ℝ)⁻¹ * ((c * scaleLevel L a m) ^ (m - 1) / ((m - 1 : ℕ).factorial : ℝ))
  have hα_pos (m : ℕ) (hm : 1 ≤ m) : 0 < α m := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hℓ' : 0 < scaleLevel L a m := scaleLevel_pos hL a m
    have hfac : (0 : ℝ) < ((m - 1 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact mul_pos (mul_pos hc_pos (inv_pos.mpr hm'))
      (div_pos (pow_pos (mul_pos hc_pos hℓ') _) hfac)
  let h_I (y : ℝ) : ℝ :=
    if 0 < y ∧ y ≤ scaleLevel L a (m₀ - 1) then α (⌊Real.log (L / y) / a⌋₊ + 1) else 0
  have hm_hI : Measurable h_I := by
    have hm_div : Measurable (fun y : ℝ ↦ L / y) := measurable_const.div measurable_id
    have hm_idx : Measurable (fun y : ℝ ↦ α (⌊Real.log (L / y) / a⌋₊ + 1)) :=
      (measurable_from_top (f := α)).comp
        ((Measurable.nat_floor ((Real.measurable_log.comp hm_div).div_const a)).add_const 1)
    have hm_set : MeasurableSet {y : ℝ | 0 < y ∧ y ≤ scaleLevel L a (m₀ - 1)} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const)
    exact hm_idx.ite hm_set measurable_const
  have hnn_hI (y : ℝ) : 0 ≤ h_I y := by
    by_cases hy : 0 < y ∧ y ≤ scaleLevel L a (m₀ - 1)
    · simp only [h_I, hy]
      exact (hα_pos _ (Nat.succ_pos _)).le
    · simp only [h_I, hy, ite_false, le_rfl]
  have hsingle_scale (m : ℕ) (hm_ge : m₀ ≤ m) {B : Set ℝ} (hBm : MeasurableSet B)
      (hB : B ⊆ scaleInterval L a m) :
      ENNReal.ofReal (α m) * volume B ≤ P {ω | expFunctional ξ ω ∈ B} := by
    have hm1 : 1 ≤ m := hm₀.trans hm_ge
    have hmA : R * scaleLevel L a m ≤ A₀ :=
      hm₁ m ((le_max_left m₁ m₂).trans ((le_max_right 1 _).trans hm_ge))
    have hc3 : Real.exp (-a * (m : ℝ)) * (Real.exp K * R) < 1 / 4 :=
      hm₂ m ((le_max_right m₁ m₂).trans ((le_max_right 1 _).trans hm_ge))
    have hsc := scaleSubdensity_single_scale hξ ha hr₀ hδ hr₁ hrr rfl hM hL hc1 hc2 hc4
      hνa_pos hE_eta_meas hm1 hmA hc3 hBm hB
    have hℓ_le : scaleLevel L a m ≤ L := by
      simpa only [scaleLevel_def, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using
        scaleLevel_antitone hL.le ha.le (Nat.zero_le m)
    have hp₀_eq : ENNReal.ofReal p₀_real = P E_eta := ENNReal.ofReal_toReal (measure_ne_top P E_eta)
    have hpM_eq : ENNReal.ofReal pM_real = P {ω | expFunctional ξ ω ≤ M} :=
      ENNReal.ofReal_toReal (measure_ne_top P _)
    have hcoeff_enn := scaleSubdensity_alpha_le hm1 r.coe_nonneg hδ hr₁ rfl
      (scaleLevel_pos hL a m) hℓ_le hp₀_pos.le hpM_pos.le hc_pos (min_le_left _ _)
      (min_le_right _ _)
    rw [hp₀_eq, hpM_eq] at hcoeff_enn
    exact (mul_le_mul_of_nonneg_right hcoeff_enn bot_le).trans hsc
  have hsub_meas := scaleSubmeasure_le_lawExpFunctional hξ hL ha hm₀ α hsingle_scale
  let q : ℝ := min 1 (c * L)
  have hq_pos : 0 < q := lt_min one_pos (mul_pos hc_pos hL)
  let C₁ : ℝ := |Real.log c| + 1 + |Real.log q| + 1 + a
  have hC₁_pos : 0 < C₁ := by positivity
  let c₂ : ℝ := C₁ * ((2 + a) / a) ^ 2
  have hc₂_pos : 0 < c₂ := by positivity
  let δ₀ : ℝ := min (scaleLevel L a (m₀ - 1)) (min (Real.exp (-1)) (Real.exp (-|Real.log L|)))
  have hδ₀_pos : 0 < δ₀ := lt_min (scaleLevel_pos hL a (m₀ - 1))
    (lt_min (Real.exp_pos _) (Real.exp_pos _))
  refine ⟨h_I, 1, c₂, δ₀, hm_hI, hnn_hI, hsub_meas, one_pos, hc₂_pos, hδ₀_pos, fun y hy ↦ ?_⟩
  have hy_sc0 : y ≤ scaleLevel L a (m₀ - 1) := hy.2.trans (min_le_left _ _)
  simp only [h_I, hy.1, hy_sc0, and_self, ↓reduceIte, one_mul]
  exact scaleDensity_log_quad_lower_bound hc_pos hL ha hm₀ y hy

end MainLowerBound

end Papers.arxiv_2607_00132

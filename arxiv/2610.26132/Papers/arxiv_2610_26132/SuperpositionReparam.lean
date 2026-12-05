module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2610_26132.Defs
public import Papers.arxiv_2610_26132.SuperpositionCoords

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Measure Uniqueness and Physical-Time Reparametrization for Superposition

This module provides the measure uniqueness theorems from `C^1` test integrals in 1D and 2D,
constructs the physical-time reparametrization `reparametrizeAngleTrajectory` of stopped
artificial-time angle trajectories on `characteristicAngleDomain` together with its measurability,
and proves smoothness of the integrated artificial-time flow test function.

## Main declarations

- `Papers.«arxiv-2610.26132».measure_eq_of_integral_contDiff_1d`
- `Papers.«arxiv-2610.26132».measure_eq_of_integral_contDiff_2d`
- `Papers.«arxiv-2610.26132».reparametrizeAngleTrajectory`
- `Papers.«arxiv-2610.26132».reparametrizeAngleTrajectory_tau`
- `Papers.«arxiv-2610.26132».reparametrizeAngleTrajectory_gamma_comp_fst`
- `Papers.«arxiv-2610.26132».reparametrizeAngleTrajectory_init`
- `Papers.«arxiv-2610.26132».reparametrizeAngleTrajectory_term`
- `Papers.«arxiv-2610.26132».measurable_reparametrizeAngleTrajectory`
- `Papers.«arxiv-2610.26132».contDiff_integral_flow`
- `Papers.«arxiv-2610.26132».integral_flow_eq_interval`

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Section 4,
`\label{prop:compactified_superposition}`).
-/

public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2610_26132

/-! ### Smooth Left Step Approximation and Measure Uniqueness from `C^1` Test Integrals -/

private lemma exists_smooth_left_cutoff (a R δ : ℝ) (_hR : 0 < R) (hδ : 0 < δ) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ x, 0 ≤ s x ∧ s x ≤ 1) ∧
      (∀ x ∈ Icc (a - R) a, s x = 1) ∧
      (∀ x, a + δ ≤ x → s x = 0) := by
  have hsub : Icc (a - R) a ⊆ Ioo (a - R - 1) (a + δ) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨s, hs_cd, hs_rng, hs_one, -, hs_tsupp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hsub
  refine ⟨s, hs_cd, fun x ↦ hs_rng ⟨x, rfl⟩,
    fun x hx ↦ interior_subset (hs_one hx), fun x hx ↦ ?_⟩
  by_contra hne
  have hmem := hs_tsupp (subset_tsupport s (Function.mem_support.mpr hne))
  linarith [hmem.2]

/-- Two compactly supported finite Borel measures on `ℝ` having equal integrals against all `C^1`
test functions are equal. -/
theorem measure_eq_of_integral_contDiff_1d {M : ℝ} (hM : 0 < M)
    {μ₁ μ₂ : Measure ℝ} (h1_fin : IsFiniteMeasure μ₁) (h2_fin : IsFiniteMeasure μ₂)
    (h1_supp : μ₁ (Icc (-M) M)ᶜ = 0) (h2_supp : μ₂ (Icc (-M) M)ᶜ = 0)
    (heq : ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → ∫ x, w x ∂μ₁ = ∫ x, w x ∂μ₂) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_Iic μ₁ μ₂ fun a ↦ ?_
  by_cases ha_lo : a < -M
  · have hsub : Iic a ⊆ (Icc (-M) M)ᶜ := fun x hx hmem ↦ by linarith [mem_Iic.mp hx, hmem.1]
    rw [measure_mono_null hsub h1_supp, measure_mono_null hsub h2_supp]
  · push Not at ha_lo
    by_cases ha_hi : M ≤ a
    · have hsub : Icc (-M) M ⊆ Iic a := fun x hx ↦ hx.2.trans ha_hi
      have h1_univ : μ₁ (Iic a) = μ₁ univ := by
        refine le_antisymm (measure_mono (subset_univ _)) ?_
        calc μ₁ univ = μ₁ (Icc (-M) M) + μ₁ (Icc (-M) M)ᶜ :=
              (measure_add_measure_compl isCompact_Icc.measurableSet).symm
          _ = μ₁ (Icc (-M) M) := by rw [h1_supp, add_zero]
          _ ≤ μ₁ (Iic a) := measure_mono hsub
      have h2_univ : μ₂ (Iic a) = μ₂ univ := by
        refine le_antisymm (measure_mono (subset_univ _)) ?_
        calc μ₂ univ = μ₂ (Icc (-M) M) + μ₂ (Icc (-M) M)ᶜ :=
              (measure_add_measure_compl isCompact_Icc.measurableSet).symm
          _ = μ₂ (Icc (-M) M) := by rw [h2_supp, add_zero]
          _ ≤ μ₂ (Iic a) := measure_mono hsub
      have hone := heq (fun _ ↦ 1) contDiff_const
      simp only [integral_const, smul_eq_mul, mul_one] at hone
      rw [h1_univ, h2_univ, ← ENNReal.ofReal_toReal (measure_ne_top μ₁ univ),
        ← ENNReal.ofReal_toReal (measure_ne_top μ₂ univ)]
      change ENNReal.ofReal (μ₁.real univ) = ENNReal.ofReal (μ₂.real univ)
      rw [hone]
    · push Not at ha_hi
      let R := 2 * M + 1
      have hR : 0 < R := by dsimp [R]; linarith
      choose s hs_cd hs_rng hs_one hs_zero using
        fun n : ℕ ↦ exists_smooth_left_cutoff a R (1 / ((n : ℝ) + 1)) hR (by positivity)
      have hlim : ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ (Icc (-M) M)ᶜ = 0 →
          Tendsto (fun n ↦ ∫ x, s n x ∂μ) atTop (𝓝 (μ.real (Iic a))) := by
        intro μ hμ_fin hμ_supp
        have hconv : Tendsto (fun n ↦ ∫ x, s n x ∂μ) atTop
            (𝓝 (∫ x, (Iic a).indicator (fun _ ↦ (1 : ℝ)) x ∂μ)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun n ↦ (hs_cd n).continuous.aestronglyMeasurable) (integrable_const 1)
            (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
          · rw [Real.norm_eq_abs, abs_of_nonneg (hs_rng n x).1]
            exact (hs_rng n x).2
          · filter_upwards [ae_iff.mpr hμ_supp] with x hx
            by_cases hxa : x ≤ a
            · have hmem : x ∈ Icc (a - R) a := ⟨by dsimp [R]; linarith [hx.1], hxa⟩
              have hind : (Iic a).indicator (fun _ ↦ (1 : ℝ)) x = 1 := indicator_of_mem hxa _
              rw [hind]
              exact tendsto_const_nhds.congr fun n ↦ (hs_one n x hmem).symm
            · push Not at hxa
              have hind : (Iic a).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
                indicator_of_notMem hxa.not_ge _
              rw [hind]
              obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - a))
              refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
              refine hs_zero n x ?_
              have hpos : 0 < x - a := sub_pos.mpr hxa
              have hlt : 1 / (x - a) < (n : ℝ) + 1 :=
                lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
              have hdiv : 1 / ((n : ℝ) + 1) ≤ x - a := by
                rw [div_le_iff₀ (by positivity)]
                have := (div_lt_iff₀ hpos).mp hlt
                linarith
              linarith
        rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one] at hconv
        exact hconv
      have h1_lim := hlim μ₁ h1_fin h1_supp
      have h2_lim := hlim μ₂ h2_fin h2_supp
      have heq_seq : (fun n ↦ ∫ x, s n x ∂μ₁) = (fun n ↦ ∫ x, s n x ∂μ₂) :=
        funext fun n ↦ heq (s n) ((hs_cd n).of_le (by simp))
      rw [heq_seq] at h1_lim
      have hreal_eq := tendsto_nhds_unique h1_lim h2_lim
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ (Iic a)),
        ← ENNReal.ofReal_toReal (measure_ne_top μ₂ (Iic a))]
      exact congrArg ENNReal.ofReal hreal_eq

/-- Two compactly supported finite Borel measures on `ℝ × ℝ` having equal integrals against all
`C^1` test functions are equal. -/
theorem measure_eq_of_integral_contDiff_2d {M : ℝ} (hM : 0 < M)
    {μ₁ μ₂ : Measure (ℝ × ℝ)} (h1_fin : IsFiniteMeasure μ₁) (h2_fin : IsFiniteMeasure μ₂)
    (h1_supp : μ₁ (Icc (-M) M ×ˢ Icc (-M) M)ᶜ = 0)
    (h2_supp : μ₂ (Icc (-M) M ×ˢ Icc (-M) M)ᶜ = 0)
    (heq : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ 1 w → ∫ p, w p ∂μ₁ = ∫ p, w p ∂μ₂) :
    μ₁ = μ₂ := by
  let K2 := Icc (-M) M ×ˢ Icc (-M) M
  have hrect : ∀ q : ℝ × ℝ, μ₁ (Iic q.1 ×ˢ Iic q.2) = μ₂ (Iic q.1 ×ˢ Iic q.2) := by
    intro q
    let R := 2 * M + |q.1| + |q.2| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    choose s1 hs1_cd hs1_rng hs1_one hs1_zero using
      fun n : ℕ ↦ exists_smooth_left_cutoff q.1 R (1 / ((n : ℝ) + 1)) hR (by positivity)
    choose s2 hs2_cd hs2_rng hs2_one hs2_zero using
      fun n : ℕ ↦ exists_smooth_left_cutoff q.2 R (1 / ((n : ℝ) + 1)) hR (by positivity)
    let s : ℕ → ℝ × ℝ → ℝ := fun n p ↦ s1 n p.1 * s2 n p.2
    have hs_cd : ∀ n, ContDiff ℝ 1 (s n) := fun n ↦
      (((hs1_cd n).of_le (by simp)).comp contDiff_fst).mul
        (((hs2_cd n).of_le (by simp)).comp contDiff_snd)
    have hmeas_rect : MeasurableSet (Iic q.1 ×ˢ Iic q.2) :=
      measurableSet_Iic.prod measurableSet_Iic
    have hlim : ∀ μ : Measure (ℝ × ℝ), IsFiniteMeasure μ → μ K2ᶜ = 0 →
        Tendsto (fun n ↦ ∫ p, s n p ∂μ) atTop (𝓝 (μ.real (Iic q.1 ×ˢ Iic q.2))) := by
      intro μ hμ_fin hμ_supp
      have hconv : Tendsto (fun n ↦ ∫ p, s n p ∂μ) atTop
          (𝓝 (∫ p, (Iic q.1 ×ˢ Iic q.2).indicator (fun _ ↦ (1 : ℝ)) p ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (hs_cd n).continuous.aestronglyMeasurable) (integrable_const 1)
          (fun n ↦ Eventually.of_forall fun p ↦ ?_) ?_
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hs1_rng n p.1).1 (hs2_rng n p.2).1)]
          exact (mul_le_mul (hs1_rng n p.1).2 (hs2_rng n p.2).2
            (hs2_rng n p.2).1 zero_le_one).trans_eq (one_mul 1)
        · filter_upwards [ae_iff.mpr hμ_supp] with p hp
          have hp_mem : p ∈ Icc (-M) M ×ˢ Icc (-M) M := hp
          have h1_lim : Tendsto (fun n ↦ s1 n p.1) atTop
              (𝓝 ((Iic q.1).indicator (fun _ ↦ (1 : ℝ)) p.1)) := by
            by_cases h1 : p.1 ≤ q.1
            · rw [indicator_of_mem h1]
              have hmem : p.1 ∈ Icc (q.1 - R) q.1 := by
                refine ⟨?_, h1⟩
                dsimp [R]; linarith [hp_mem.1.1, le_abs_self q.1, abs_nonneg q.2, hM]
              exact tendsto_const_nhds.congr fun n ↦ (hs1_one n p.1 hmem).symm
            · push Not at h1
              rw [indicator_of_notMem h1.not_ge]
              obtain ⟨N, hN⟩ := exists_nat_gt (1 / (p.1 - q.1))
              refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ hs1_zero n p.1 ?_
              have hpos : 0 < p.1 - q.1 := sub_pos.mpr h1
              have hlt : 1 / (p.1 - q.1) < (n : ℝ) + 1 :=
                lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
              have hdiv : 1 / ((n : ℝ) + 1) ≤ p.1 - q.1 := by
                rw [div_le_iff₀ (by positivity)]
                have := (div_lt_iff₀ hpos).mp hlt
                linarith
              linarith
          have h2_lim : Tendsto (fun n ↦ s2 n p.2) atTop
              (𝓝 ((Iic q.2).indicator (fun _ ↦ (1 : ℝ)) p.2)) := by
            by_cases h2 : p.2 ≤ q.2
            · rw [indicator_of_mem h2]
              have hmem : p.2 ∈ Icc (q.2 - R) q.2 := by
                refine ⟨?_, h2⟩
                dsimp [R]; linarith [hp_mem.2.1, le_abs_self q.2, abs_nonneg q.1, hM]
              exact tendsto_const_nhds.congr fun n ↦ (hs2_one n p.2 hmem).symm
            · push Not at h2
              rw [indicator_of_notMem h2.not_ge]
              obtain ⟨N, hN⟩ := exists_nat_gt (1 / (p.2 - q.2))
              refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ hs2_zero n p.2 ?_
              have hpos : 0 < p.2 - q.2 := sub_pos.mpr h2
              have hlt : 1 / (p.2 - q.2) < (n : ℝ) + 1 :=
                lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
              have hdiv : 1 / ((n : ℝ) + 1) ≤ p.2 - q.2 := by
                rw [div_le_iff₀ (by positivity)]
                have := (div_lt_iff₀ hpos).mp hlt
                linarith
              linarith
          have hind_prod : (Iic q.1 ×ˢ Iic q.2).indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p =
              (Iic q.1).indicator (fun _ ↦ (1 : ℝ)) p.1 *
                (Iic q.2).indicator (fun _ ↦ (1 : ℝ)) p.2 := by
            by_cases h1 : p.1 ≤ q.1 <;> by_cases h2 : p.2 ≤ q.2 <;>
              simp [Set.indicator, Prod.le_def, h1, h2]
          rw [hind_prod]
          exact h1_lim.mul h2_lim
      rw [integral_indicator hmeas_rect, setIntegral_const, smul_eq_mul, mul_one] at hconv
      exact hconv
    have h1_lim := hlim μ₁ h1_fin h1_supp
    have h2_lim := hlim μ₂ h2_fin h2_supp
    have heq_seq : (fun n ↦ ∫ p, s n p ∂μ₁) = (fun n ↦ ∫ p, s n p ∂μ₂) :=
      funext fun n ↦ heq (s n) (hs_cd n)
    rw [heq_seq] at h1_lim
    have hreal_eq := tendsto_nhds_unique h1_lim h2_lim
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ _),
      ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
    exact congrArg ENNReal.ofReal hreal_eq
  let C : Set (Set (ℝ × ℝ)) := Set.image2 (· ×ˢ ·) (Set.range Iic) (Set.range Iic)
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨_, ⟨a₁, rfl⟩, _, ⟨b₁, rfl⟩, rfl⟩ _ ⟨_, ⟨a₂, rfl⟩, _, ⟨b₂, rfl⟩, rfl⟩ _
    exact ⟨Iic (min a₁ a₂), ⟨min a₁ a₂, rfl⟩, Iic (min b₁ b₂), ⟨min b₁ b₂, rfl⟩, by
      ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_Iic, le_min_iff]; tauto⟩
  have hgen1 : MeasurableSpace.generateFrom (Set.range (Iic : ℝ → Set ℝ)) =
      (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Iic (α := ℝ)).symm.trans (BorelSpace.measurable_eq (α := ℝ)).symm
  have hSpan : IsCountablySpanning (Set.range (Iic : ℝ → Set ℝ)) :=
    ⟨fun n : ℕ ↦ Iic (n : ℝ), fun n ↦ ⟨(n : ℝ), rfl⟩,
      iUnion_eq_univ_iff.mpr fun x ↦ exists_nat_ge x⟩
  have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    generateFrom_eq_prod hgen1 hgen1 hSpan hSpan
  have h_univ : μ₁ univ = μ₂ univ := by
    have hone := heq (fun _ ↦ 1) contDiff_const
    simp only [integral_const, smul_eq_mul, mul_one] at hone
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ univ),
      ← ENNReal.ofReal_toReal (measure_ne_top μ₂ univ)]
    change ENNReal.ofReal (μ₁.real univ) = ENNReal.ofReal (μ₂.real univ)
    rw [hone]
  refine MeasureTheory.ext_of_generate_finite C hC_gen.symm hC_pi ?_ h_univ
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact hrect (a, b)

/-! ### Physical-Time Reparametrization of Stopped Artificial-Time Trajectories -/

private noncomputable def angleStopParam (f : ℝ[X]) (q : ℕ) (u : ℝ × ℝ) (t : ℝ) : ℝ :=
  sSup {v ∈ Icc 0 u.2 | (artFlow f q v (0, u.1)).1 ≤ t}

private lemma angleStopParam_nonneg (f : ℝ[X]) (q : ℕ) (u : ℝ × ℝ) (t : ℝ) :
    0 ≤ angleStopParam f q u t :=
  Real.sSup_nonneg fun _ hv ↦ hv.1.1

private lemma artFlow_fst_monotoneOn {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax S : ℝ} (hT : 0 < T) {u : ℝ × ℝ}
    (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) :
    MonotoneOn (fun v ↦ (artFlow f q v (0, u.1)).1) (Icc 0 u.2) := by
  obtain ⟨-, hI0_sub⟩ := initialAngleSet_isCompact_and_subset hq hq0 xMin xMax
  have hα₀_ioo := hI0_sub hu.1.1
  have hbox : ∀ v ∈ Icc 0 u.2, artFlow f q v (0, u.1) ∈ angleBox T := by
    intro v hv
    have h0_mem : (0, u.1) ∈ angleBox T :=
      ⟨⟨le_rfl, hT.le⟩, ⟨hα₀_ioo.1.le, hα₀_ioo.2.le⟩⟩
    by_contra hnot
    exact artFlow_nonreturn f hq hq0 hT h0_mem hv.1 hv.2 hnot hu.2
  have hderiv : ∀ v ∈ Icc 0 u.2, HasDerivAt (fun s ↦ (artFlow f q s (0, u.1)).1)
      ((angleParam q (artFlow f q v (0, u.1)).2).2 ^ integrabilityExponent f.natDegree) v :=
    fun v hv ↦ hasDerivAt_artFlow_fst_of_mem_Icc f hq hq0 (hbox v hv).2
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u.2)
    (fun v hv ↦ (hderiv v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    fun v hv ↦ ?_
  have hv_icc : v ∈ Icc 0 u.2 := interior_subset hv
  rw [(hderiv v hv_icc).deriv]
  have hm := angleParam_mem_compactStateSpace hq hq0 (hbox v hv_icc).2
  rw [mem_compactStateSpace_iff] at hm
  exact pow_nonneg hm.2 _

private lemma le_angleStopParam_iff_of_pos {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax S : ℝ} (hT : 0 < T) {u : ℝ × ℝ}
    (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) {t r : ℝ} (hr : 0 < r) :
    r ≤ angleStopParam f q u t ↔ r ≤ u.2 ∧ (artFlow f q r (0, u.1)).1 ≤ t := by
  let A : Set ℝ := {v ∈ Icc 0 u.2 | (artFlow f q v (0, u.1)).1 ≤ t}
  have hA_bdd : BddAbove A := ⟨u.2, fun _ hv ↦ hv.1.2⟩
  have hcont_t : Continuous (fun v : ℝ ↦ (artFlow f q v (0, u.1)).1) :=
    continuous_fst.comp ((contDiff_artFlow f hq hq0).continuous.comp
      (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), u.1)))))
  have hA_closed : IsClosed A := isClosed_Icc.inter (isClosed_le hcont_t continuous_const)
  have hmono := artFlow_fst_monotoneOn hq hq0 hT hu
  constructor
  · intro hr_le
    have hA_ne : A.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      change r ≤ sSup A at hr_le
      rw [hempty, Real.sSup_empty] at hr_le
      linarith
    have hs_mem : sSup A ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
    refine ⟨hr_le.trans hs_mem.1.2, ?_⟩
    exact (hmono ⟨hr.le, hr_le.trans hs_mem.1.2⟩ hs_mem.1 hr_le).trans hs_mem.2
  · rintro ⟨hr_le, ht_le⟩
    exact le_csSup hA_bdd ⟨⟨hr.le, hr_le⟩, ht_le⟩

private lemma reparametrizeAngleTrajectory_props (f : ℝ[X]) {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) {T xMin xMax S : ℝ} (hT : 0 < T)
    {u : ℝ × ℝ} (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) :
    let τ : ℝ := (artFlow f q u.2 (0, u.1)).1
    let γ : ℝ → ℝ × ℝ := fun t ↦ angleParam q (artFlow f q (angleStopParam f q u t) (0, u.1)).2
    γ 0 ∈ compactInitialSet q xMin xMax ∧
    (∀ t ∈ Icc 0 τ, γ t ∈ compactStateSpace q) ∧
    (∀ t ∈ Ico 0 τ, 0 < (γ t).2) ∧
    ContinuousOn γ (Icc 0 τ) ∧
    (∀ t ∈ Ioo 0 τ, HasDerivAt γ
      ((γ t).2 ^ (-(integrabilityExponent f.natDegree : ℤ)) •
        (MvPolynomial.eval ![(γ t).1, (γ t).2] (compactVectorFieldZ f q),
         MvPolynomial.eval ![(γ t).1, (γ t).2] (compactVectorFieldW f q))) t) := by
  let α₀ := u.1
  let θ_stop := u.2
  have hα₀_init : α₀ ∈ initialAngleSet q xMin xMax := hu.1.1
  have hθ_icc : θ_stop ∈ Icc 0 S := hu.1.2
  have hstop_box : artFlow f q θ_stop (0, α₀) ∈ angleBox T := hu.2
  obtain ⟨-, hI0_sub⟩ := initialAngleSet_isCompact_and_subset hq hq0 xMin xMax
  have hα₀_ioo : α₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := hI0_sub hα₀_init
  have hinit_pt : angleParam q α₀ ∈ compactInitialSet q xMin xMax := by
    have hα₀_mem : α₀ ∈ angleOfPoint '' compactInitialSet q xMin xMax := by
      rwa [← initialAngleSet_def]
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := hα₀_mem
    have hp₀_st : p₀ ∈ compactStateSpace q := by
      rw [mem_compactInitialSet_iff] at hp₀; exact hp₀.1
    rw [← hp₀_eq, angleParam_angleOfPoint hq hq0 hp₀_st]
    exact hp₀
  let τ : ℝ := (artFlow f q u.2 (0, u.1)).1
  let γ : ℝ → ℝ × ℝ := fun t ↦ angleParam q (artFlow f q (angleStopParam f q u t) (0, u.1)).2
  suffices hres : γ 0 ∈ compactInitialSet q xMin xMax ∧
      (∀ t ∈ Icc 0 τ, γ t ∈ compactStateSpace q) ∧
      (∀ t ∈ Ico 0 τ, 0 < (γ t).2) ∧
      ContinuousOn γ (Icc 0 τ) ∧
      (∀ t ∈ Ioo 0 τ, HasDerivAt γ
        ((γ t).2 ^ (-(integrabilityExponent f.natDegree : ℤ)) •
          (MvPolynomial.eval ![(γ t).1, (γ t).2] (compactVectorFieldZ f q),
           MvPolynomial.eval ![(γ t).1, (γ t).2] (compactVectorFieldW f q))) t) by
    exact hres
  have hγ0_eq : angleStopParam f q u 0 = 0 → γ 0 = angleParam q α₀ := fun h0 ↦ by
    dsimp [γ]
    rw [h0, artFlow_zero]
  by_cases hθ0 : θ_stop = 0
  · have hstop0 : angleStopParam f q u 0 = 0 := by
      dsimp [angleStopParam]
      have heq : {v ∈ Icc (0 : ℝ) θ_stop | (artFlow f q v (0, α₀)).1 ≤ 0} = {0} := by
        ext v
        simp only [hθ0, Icc_self, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl, by simp [artFlow_zero]⟩
      change sSup {v ∈ Icc (0 : ℝ) θ_stop | (artFlow f q v (0, α₀)).1 ≤ 0} = 0
      rw [heq, csSup_singleton]
    have hτ0 : τ = 0 := by
      change (artFlow f q θ_stop (0, α₀)).1 = 0
      rw [hθ0, artFlow_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hγ0_eq hstop0]; exact hinit_pt
    · intro t ht
      rw [hτ0, Icc_self, mem_singleton_iff] at ht
      subst ht
      rw [hγ0_eq hstop0]
      exact angleParam_mem_compactStateSpace hq hq0 ⟨hα₀_ioo.1.le, hα₀_ioo.2.le⟩
    · intro t ht
      rw [hτ0] at ht
      exact False.elim (by linarith [ht.1, ht.2])
    · rw [hτ0, Icc_self]
      exact continuousOn_singleton _ _
    · intro t ht
      rw [hτ0] at ht
      exact False.elim (by linarith [ht.1, ht.2])
  · have hθ_pos : 0 < θ_stop := lt_of_le_of_ne hθ_icc.1 (Ne.symm hθ0)
    let tOf : ℝ → ℝ := fun v ↦ (artFlow f q v (0, u.1)).1
    let αOf : ℝ → ℝ := fun v ↦ (artFlow f q v (0, u.1)).2
    let θOf : ℝ → ℝ := fun t ↦ angleStopParam f q u t
    have hbox_seg : ∀ v ∈ Icc 0 θ_stop, artFlow f q v (0, α₀) ∈ angleBox T := by
      intro v hv
      have h0_mem : (0, α₀) ∈ angleBox T :=
        ⟨⟨le_rfl, hT.le⟩, ⟨hα₀_ioo.1.le, hα₀_ioo.2.le⟩⟩
      by_contra hnot
      exact artFlow_nonreturn f hq hq0 hT h0_mem hv.1 hv.2 hnot hstop_box
    have ht_deriv : ∀ v ∈ Icc 0 θ_stop,
        HasDerivAt tOf ((angleParam q (αOf v)).2 ^ integrabilityExponent f.natDegree) v :=
      fun v hv ↦ hasDerivAt_artFlow_fst_of_mem_Icc f hq hq0 (hbox_seg v hv).2
    have hα_deriv : ∀ v ∈ Icc 0 θ_stop, HasDerivAt αOf (angularVelocity f q (αOf v)) v :=
      fun v hv ↦ hasDerivAt_artFlow_snd_of_mem_Icc f hq hq0 (hbox_seg v hv).2
    have ht_deriv_pos : ∀ v ∈ Ico 0 θ_stop,
        0 < (angleParam q (αOf v)).2 ^ integrabilityExponent f.natDegree := fun v hv ↦
      pow_pos (angleParam_snd_pos hq hq0
        (artFlow_snd_mem_Ioo_of_init f hq hq0 hα₀_ioo hbox_seg hv)) _
    have ht_cont : ContinuousOn tOf (Icc 0 θ_stop) := fun v hv ↦
      (ht_deriv v hv).continuousAt.continuousWithinAt
    have ht_strict : StrictMonoOn tOf (Icc 0 θ_stop) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ_stop) ht_cont (fun v hv ↦ ?_)
      rw [interior_Icc] at hv
      rw [(ht_deriv v ⟨hv.1.le, hv.2.le⟩).deriv]
      exact ht_deriv_pos v ⟨hv.1.le, hv.2⟩
    have ht0 : tOf 0 = 0 := by simp [tOf, artFlow_zero]
    have hinv_prop : ∀ t ∈ Icc 0 τ, θOf t ∈ Icc 0 θ_stop ∧ tOf (θOf t) = t := by
      intro t ht
      have himg : t ∈ tOf '' Icc 0 θ_stop := by
        have hsub := intermediate_value_Icc hθ_pos.le ht_cont
        rw [ht0] at hsub
        exact hsub ht
      obtain ⟨v₀, hv₀, htv₀⟩ := himg
      have heq_sup : θOf t = v₀ := by
        refine le_antisymm ?_ ?_
        · refine csSup_le ⟨0, ⟨le_rfl, hθ_pos.le⟩, by simpa [tOf, artFlow_zero] using ht.1⟩ ?_
          rintro v ⟨hv, htv⟩
          by_contra hgt
          have hlt := ht_strict hv₀ hv (not_le.mp hgt)
          linarith
        · exact le_csSup ⟨θ_stop, fun _ h ↦ h.1.2⟩ ⟨hv₀, htv₀.le⟩
      rw [heq_sup]
      exact ⟨hv₀, htv₀⟩
    have hstop0 : angleStopParam f q u 0 = 0 := by
      have h0 := hinv_prop 0 ⟨le_rfl, hstop_box.1.1⟩
      exact ht_strict.injOn h0.1 ⟨le_rfl, hθ_pos.le⟩ (h0.2.trans ht0.symm)
    have hθOf_cont : ContinuousOn θOf (Icc 0 τ) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      by_contra hno
      push Not at hno
      have hseq : ∀ n : ℕ, ∃ t' ∈ Icc 0 τ,
          dist t' t < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (θOf t') (θOf t) :=
        fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
      choose t' ht'_mem ht'_dist hθ'_dist using hseq
      obtain ⟨vStar, hvStar_mem, φ, hφ_mono, hv_lim⟩ :=
        isCompact_Icc.tendsto_subseq fun n ↦ (hinv_prop (t' n) (ht'_mem n)).1
      have ht'_lim : Tendsto (fun n ↦ t' (φ n)) atTop (𝓝 t) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
        refine ⟨N, fun n hn ↦ lt_of_lt_of_le (ht'_dist (φ n)) ?_⟩
        have hlt : 1 / η < (φ n : ℝ) + 1 := by
          have h1 : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast (hφ_mono.id_le n).trans' hn
          linarith
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hη).mp hlt
        linarith
      have htOf_lim : Tendsto (fun n ↦ t' (φ n)) atTop (𝓝 (tOf vStar)) := by
        have h1 := (ht_cont vStar hvStar_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
            (Eventually.of_forall fun n ↦ (hinv_prop (t' (φ n)) (ht'_mem (φ n))).1))
        exact h1.congr fun n ↦ (hinv_prop (t' (φ n)) (ht'_mem (φ n))).2
      have htv_eq : tOf vStar = t := tendsto_nhds_unique htOf_lim ht'_lim
      have hvStar_eq : vStar = θOf t :=
        ht_strict.injOn hvStar_mem (hinv_prop t ht).1 (htv_eq.trans (hinv_prop t ht).2.symm)
      subst hvStar_eq
      have hdist_lim : Tendsto (fun n ↦ dist (θOf (t' (φ n))) (θOf t)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hv_lim
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hdist_lim (Iio_mem_nhds hε))
      have hN_lt : dist (θOf (t' (φ N))) (θOf t) < ε := hN N le_rfl
      linarith [hθ'_dist (φ N)]
    have htau_eq : tOf θ_stop = τ := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hγ0_eq hstop0]; exact hinit_pt
    · intro t ht
      exact angleParam_mem_compactStateSpace hq hq0 (hbox_seg (θOf t) (hinv_prop t ht).1).2
    · intro t ht
      obtain ⟨hv_icc, htv⟩ := hinv_prop t ⟨ht.1, ht.2.le⟩
      have hv_ne_top : θOf t ≠ θ_stop := fun h1 ↦ by
        rw [h1, htau_eq] at htv
        exact ht.2.ne htv.symm
      have hv_ico : θOf t ∈ Ico 0 θ_stop := ⟨hv_icc.1, lt_of_le_of_ne hv_icc.2 hv_ne_top⟩
      exact angleParam_snd_pos hq hq0
        (artFlow_snd_mem_Ioo_of_init f hq hq0 hα₀_ioo hbox_seg hv_ico)
    · have hα_cont : Continuous (fun v ↦ angleParam q (artFlow f q v (0, u.1)).2) :=
        (contDiff_angleParam hq hq0).continuous.comp
          (continuous_snd.comp ((contDiff_artFlow f hq hq0).continuous.comp
            (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), u.1))))))
      exact hα_cont.continuousOn.comp hθOf_cont (mapsTo_univ _ _)
    · intro t ht
      obtain ⟨hv_icc, htv⟩ := hinv_prop t ⟨ht.1.le, ht.2.le⟩
      have hv_ne_top : θOf t ≠ θ_stop := fun h1 ↦ by
        rw [h1, htau_eq] at htv
        exact ht.2.ne htv.symm
      have hv_ico : θOf t ∈ Ico 0 θ_stop := ⟨hv_icc.1, lt_of_le_of_ne hv_icc.2 hv_ne_top⟩
      have hα_ioo := artFlow_snd_mem_Ioo_of_init f hq hq0 hα₀_ioo hbox_seg hv_ico
      have hwv_pos : 0 < (angleParam q (αOf (θOf t))).2 := angleParam_snd_pos hq hq0 hα_ioo
      let ρ := integrabilityExponent f.natDegree
      have hρ_ne : (angleParam q (αOf (θOf t))).2 ^ ρ ≠ 0 := pow_ne_zero _ hwv_pos.ne'
      have hfg : ∀ᶠ y in 𝓝 t, tOf (θOf y) = y :=
        Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun y hy ↦ (hinv_prop y hy).2
      have hθ_d : HasDerivAt θOf ((angleParam q (αOf (θOf t))).2 ^ ρ)⁻¹ t :=
        HasDerivAt.of_local_left_inverse (hθOf_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
          (ht_deriv (θOf t) hv_icc) hρ_ne hfg
      have hθ_d' : HasDerivAt θOf ((angleParam q (αOf (θOf t))).2 ^ (-(ρ : ℤ))) t := by
        convert hθ_d using 1
        rw [zpow_neg, zpow_natCast]
      have hαt_d := (hα_deriv (θOf t) hv_icc).comp t hθ_d'
      have hZ_cd : ContDiff ℝ ⊤ (fun r ↦ (angleParam q r).1) :=
        contDiff_fst.comp (contDiff_angleParam hq hq0)
      have hW_cd : ContDiff ℝ ⊤ (fun r ↦ (angleParam q r).2) :=
        contDiff_snd.comp (contDiff_angleParam hq hq0)
      have hZ_d := (((hZ_cd.differentiable (by decide)).differentiableAt
        (x := αOf (θOf t))).hasDerivAt).comp t hαt_d
      have hW_d := (((hW_cd.differentiable (by decide)).differentiableAt
        (x := αOf (θOf t))).hasDerivAt).comp t hαt_d
      obtain ⟨hvZ, hvW⟩ := angleParam_vectorField_eq f hq hq0 (αOf (θOf t))
      have hZ_d' : HasDerivAt (fun s ↦ (γ s).1)
          ((γ t).2 ^ (-(ρ : ℤ)) *
            MvPolynomial.eval ![(γ t).1, (γ t).2] (compactVectorFieldZ f q)) t := by
        refine hZ_d.congr_deriv ?_
        have heq_mul : deriv (fun s ↦ (angleParam q s).1) (αOf (θOf t)) *
            (angularVelocity f q (αOf (θOf t)) *
              (angleParam q (αOf (θOf t))).2 ^ (-(ρ : ℤ))) =
            (angleParam q (αOf (θOf t))).2 ^ (-(ρ : ℤ)) *
              (deriv (fun s ↦ (angleParam q s).1) (αOf (θOf t)) *
                angularVelocity f q (αOf (θOf t))) := by ring
        rw [heq_mul, hvZ]
      have hW_d' : HasDerivAt (fun s ↦ (γ s).2)
          ((γ t).2 ^ (-(ρ : ℤ)) *
            MvPolynomial.eval ![(γ t).1, (γ t).2] (compactVectorFieldW f q)) t := by
        refine hW_d.congr_deriv ?_
        have heq_mul : deriv (fun s ↦ (angleParam q s).2) (αOf (θOf t)) *
            (angularVelocity f q (αOf (θOf t)) *
              (angleParam q (αOf (θOf t))).2 ^ (-(ρ : ℤ))) =
            (angleParam q (αOf (θOf t))).2 ^ (-(ρ : ℤ)) *
              (deriv (fun s ↦ (angleParam q s).2) (αOf (θOf t)) *
                angularVelocity f q (αOf (θOf t))) := by ring
        rw [heq_mul, hvW]
      exact hZ_d'.prodMk hW_d'

/-- Physical-time reparametrization of the artificial-time trajectory starting at angle `u.1` and
stopped at artificial time `u.2`, for `u ∈ characteristicAngleDomain f q T xMin xMax S`. -/
noncomputable def reparametrizeAngleTrajectory (f : ℝ[X]) {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) {T xMin xMax S : ℝ} (hT : 0 < T)
    {u : ℝ × ℝ} (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) :
    StoppedCompactifiedTrajectory f q T xMin xMax where
  tau := (artFlow f q u.2 (0, u.1)).1
  htau := hu.2.1
  gamma := fun t ↦ angleParam q (artFlow f q (angleStopParam f q u t) (0, u.1)).2
  hinit := (reparametrizeAngleTrajectory_props f hq hq0 hT hu).1
  hmem := (reparametrizeAngleTrajectory_props f hq hq0 hT hu).2.1
  hpos_w := (reparametrizeAngleTrajectory_props f hq hq0 hT hu).2.2.1
  hcont := (reparametrizeAngleTrajectory_props f hq hq0 hT hu).2.2.2.1
  hderiv := (reparametrizeAngleTrajectory_props f hq hq0 hT hu).2.2.2.2

/-- Stopping physical time of `reparametrizeAngleTrajectory`. -/
theorem reparametrizeAngleTrajectory_tau (f : ℝ[X]) {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) {T xMin xMax S : ℝ} (hT : 0 < T)
    {u : ℝ × ℝ} (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) :
    (reparametrizeAngleTrajectory f hq hq0 hT hu).tau = (artFlow f q u.2 (0, u.1)).1 := by
  rfl

private lemma reparametrizeAngleTrajectory_gamma_def (f : ℝ[X]) {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) {T xMin xMax S : ℝ} (hT : 0 < T)
    {u : ℝ × ℝ} (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) (t : ℝ) :
    (reparametrizeAngleTrajectory f hq hq0 hT hu).gamma t =
      angleParam q (artFlow f q (angleStopParam f q u t) (0, u.1)).2 := rfl

private lemma angleStopParam_comp_fst_eq {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax S : ℝ} (hT : 0 < T) {u : ℝ × ℝ}
    (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) (hu2_pos : 0 < u.2)
    {v : ℝ} (hv : v ∈ Icc 0 u.2) :
    angleStopParam f q u ((artFlow f q v (0, u.1)).1) = v := by
  obtain ⟨-, hI0_sub⟩ := initialAngleSet_isCompact_and_subset hq hq0 xMin xMax
  have hα₀_ioo := hI0_sub hu.1.1
  have hbox : ∀ s ∈ Icc 0 u.2, artFlow f q s (0, u.1) ∈ angleBox T := by
    intro s hs
    have h0_mem : (0, u.1) ∈ angleBox T :=
      ⟨⟨le_rfl, hT.le⟩, ⟨hα₀_ioo.1.le, hα₀_ioo.2.le⟩⟩
    by_contra hnot
    exact artFlow_nonreturn f hq hq0 hT h0_mem hs.1 hs.2 hnot hu.2
  have ht_deriv : ∀ s ∈ Icc 0 u.2, HasDerivAt (fun r ↦ (artFlow f q r (0, u.1)).1)
      ((angleParam q (artFlow f q s (0, u.1)).2).2 ^ integrabilityExponent f.natDegree) s :=
    fun s hs ↦ hasDerivAt_artFlow_fst_of_mem_Icc f hq hq0 (hbox s hs).2
  have hstrict : StrictMonoOn (fun s ↦ (artFlow f q s (0, u.1)).1) (Icc 0 u.2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u.2)
      (fun s hs ↦ (ht_deriv s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(ht_deriv s ⟨hs.1.le, hs.2.le⟩).deriv]
    exact pow_pos (angleParam_snd_pos hq hq0
      (artFlow_snd_mem_Ioo_of_init f hq hq0 hα₀_ioo hbox ⟨hs.1.le, hs.2⟩)) _
  refine le_antisymm ?_ (le_csSup ⟨u.2, fun _ h ↦ h.1.2⟩ ⟨hv, le_rfl⟩)
  refine csSup_le ⟨0, ⟨le_rfl, hu2_pos.le⟩, hstrict.monotoneOn ⟨le_rfl, hu2_pos.le⟩ hv hv.1⟩ ?_
  rintro w ⟨hw, htw⟩
  by_contra hgt
  exact (not_le.mpr (hstrict hv hw (not_le.mp hgt))) htw

/-- Evaluating the reparametrized physical-time curve at `t(v)` recovers the artificial-time
state at `v ∈ [0, u.2]`. -/
theorem reparametrizeAngleTrajectory_gamma_comp_fst {f : ℝ[X]} {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) {T xMin xMax S : ℝ} (hT : 0 < T) {u : ℝ × ℝ}
    (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) (hu2_pos : 0 < u.2)
    {v : ℝ} (hv : v ∈ Icc 0 u.2) :
    (reparametrizeAngleTrajectory f hq hq0 hT hu).gamma ((artFlow f q v (0, u.1)).1) =
      angleParam q (artFlow f q v (0, u.1)).2 := by
  rw [reparametrizeAngleTrajectory_gamma_def,
    angleStopParam_comp_fst_eq hq hq0 hT hu hu2_pos hv]

/-- Initial endpoint of `reparametrizeAngleTrajectory` in compactified coordinates. -/
theorem reparametrizeAngleTrajectory_init {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax S : ℝ} (hT : 0 < T) {u : ℝ × ℝ}
    (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) :
    (0, (reparametrizeAngleTrajectory f hq hq0 hT hu).gamma 0) = angleChartMap q (0, u.1) := by
  rw [reparametrizeAngleTrajectory_gamma_def]
  have h0_eq : angleStopParam f q u 0 = 0 := by
    rcases eq_or_lt_of_le hu.1.2.1 with h0 | hpos
    · have heq : {v ∈ Icc (0 : ℝ) u.2 | (artFlow f q v (0, u.1)).1 ≤ 0} = {0} := by
        ext v
        simp only [← h0, Icc_self, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl, by simp [artFlow_zero]⟩
      change sSup {v ∈ Icc (0 : ℝ) u.2 | (artFlow f q v (0, u.1)).1 ≤ 0} = 0
      rw [heq, csSup_singleton]
    · simpa [artFlow_zero] using
        angleStopParam_comp_fst_eq hq hq0 hT hu hpos ⟨le_rfl, hpos.le⟩
  rw [h0_eq, artFlow_zero, angleChartMap_def]

/-- Terminal endpoint of `reparametrizeAngleTrajectory` in compactified coordinates. -/
theorem reparametrizeAngleTrajectory_term {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax S : ℝ} (hT : 0 < T) {u : ℝ × ℝ}
    (hu : u ∈ characteristicAngleDomain f q T xMin xMax S) :
    ((reparametrizeAngleTrajectory f hq hq0 hT hu).tau,
      (reparametrizeAngleTrajectory f hq hq0 hT hu).gamma
        (reparametrizeAngleTrajectory f hq hq0 hT hu).tau) =
      angleChartMap q (artFlow f q u.2 (0, u.1)) := by
  rw [reparametrizeAngleTrajectory_tau, reparametrizeAngleTrajectory_gamma_def]
  have hu2_eq : angleStopParam f q u (artFlow f q u.2 (0, u.1)).1 = u.2 := by
    rcases eq_or_lt_of_le hu.1.2.1 with h0 | hpos
    · have heq : {v ∈ Icc (0 : ℝ) u.2 | (artFlow f q v (0, u.1)).1 ≤
          (artFlow f q u.2 (0, u.1)).1} = {0} := by
        ext v
        simp only [← h0, Icc_self, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · exact And.left
        · rintro rfl; exact ⟨rfl, le_rfl⟩
      change sSup {v ∈ Icc (0 : ℝ) u.2 |
        (artFlow f q v (0, u.1)).1 ≤ (artFlow f q u.2 (0, u.1)).1} = u.2
      rw [heq, csSup_singleton, ← h0]
    · exact angleStopParam_comp_fst_eq hq hq0 hT hu hpos ⟨hpos.le, le_rfl⟩
  rw [hu2_eq, angleChartMap_def]

private lemma measurableSet_characteristicAngleDomain {f : ℝ[X]} {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) (T xMin xMax S : ℝ) :
    MeasurableSet (characteristicAngleDomain f q T xMin xMax S) := by
  obtain ⟨hI0_comp, -⟩ := initialAngleSet_isCompact_and_subset hq hq0 xMin xMax
  have hF_cont : Continuous (fun u : ℝ × ℝ ↦ artFlow f q u.2 (0, u.1)) :=
    (contDiff_artFlow f hq hq0).continuous.comp
      (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
  have hB_closed : IsClosed (angleBox T) := (isCompact_Icc.prod isCompact_Icc).isClosed
  exact ((hI0_comp.isClosed.prod isClosed_Icc).inter (hB_closed.preimage hF_cont)).measurableSet

private noncomputable def angleStopParamPiece (f : ℝ[X]) (q : ℕ) (T xMin xMax S t : ℝ)
    [DecidablePred (· ∈ characteristicAngleDomain f q T xMin xMax S)] (u : ℝ × ℝ) : ℝ :=
  if u ∈ characteristicAngleDomain f q T xMin xMax S then angleStopParam f q u t else 0

private lemma measurable_angleStopParamPiece {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax S : ℝ} (hT : 0 < T) (t : ℝ)
    [DecidablePred (· ∈ characteristicAngleDomain f q T xMin xMax S)] :
    Measurable (angleStopParamPiece f q T xMin xMax S t) := by
  have hD_meas := measurableSet_characteristicAngleDomain (f := f) hq hq0 T xMin xMax S
  refine measurable_of_Ici fun r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · have huniv : angleStopParamPiece f q T xMin xMax S t ⁻¹' Ici r = univ := by
      ext u
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true, angleStopParamPiece]
      split_ifs
      · exact hr.trans (angleStopParam_nonneg f q u t)
      · exact hr
    rw [huniv]
    exact MeasurableSet.univ
  · have heq : angleStopParamPiece f q T xMin xMax S t ⁻¹' Ici r =
        characteristicAngleDomain f q T xMin xMax S ∩
          {u : ℝ × ℝ | r ≤ u.2} ∩ {u : ℝ × ℝ | (artFlow f q r (0, u.1)).1 ≤ t} := by
      ext u
      simp only [mem_preimage, mem_Ici, mem_inter_iff, mem_ofPred_eq, angleStopParamPiece]
      by_cases hu : u ∈ characteristicAngleDomain f q T xMin xMax S
      · simp only [hu, ite_true, true_and]
        exact le_angleStopParam_iff_of_pos hq hq0 hT hu hr
      · simp only [hu, ite_false, false_and, iff_false, not_le]
        exact hr
    rw [heq]
    have hcont_r : Continuous (fun u : ℝ × ℝ ↦ (artFlow f q r (0, u.1)).1) :=
      continuous_fst.comp ((contDiff_artFlow f hq hq0).continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_fst)))
    exact (hD_meas.inter (isClosed_le continuous_const continuous_snd).measurableSet).inter
      (isClosed_le hcont_r continuous_const).measurableSet

/-- Measurability of the reparametrization map from characteristic coordinates `(α₀, θ_stop)` into
`StoppedCompactifiedTrajectory`. -/
theorem measurable_reparametrizeAngleTrajectory {f : ℝ[X]} {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) {T xMin xMax S : ℝ} (hT : 0 < T)
    (sBase : StoppedCompactifiedTrajectory f q T xMin xMax)
    [DecidablePred (· ∈ characteristicAngleDomain f q T xMin xMax S)] :
    Measurable fun u : ℝ × ℝ ↦
      if hu : u ∈ characteristicAngleDomain f q T xMin xMax S then
        reparametrizeAngleTrajectory f hq hq0 hT hu
      else sBase := by
  have hD_meas := measurableSet_characteristicAngleDomain (f := f) hq hq0 T xMin xMax S
  let P : ℝ × ℝ → StoppedCompactifiedTrajectory f q T xMin xMax := fun u ↦
    if hu : u ∈ characteristicAngleDomain f q T xMin xMax S then
      reparametrizeAngleTrajectory f hq hq0 hT hu
    else sBase
  have htau_meas : Measurable (fun u ↦ (P u).tau) := by
    have hcont : Continuous (fun u : ℝ × ℝ ↦ (artFlow f q u.2 (0, u.1)).1) :=
      continuous_fst.comp ((contDiff_artFlow f hq hq0).continuous.comp
        (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)))
    have heq : (fun u ↦ (P u).tau) = fun u ↦
        if u ∈ characteristicAngleDomain f q T xMin xMax S then (artFlow f q u.2 (0, u.1)).1
        else sBase.tau := by
      funext u
      by_cases hu : u ∈ characteristicAngleDomain f q T xMin xMax S
      · simp [P, hu, reparametrizeAngleTrajectory_tau]
      · simp [P, hu]
    rw [heq]
    exact Measurable.ite hD_meas hcont.measurable measurable_const
  have hgamma_meas : ∀ t : ℝ, Measurable (fun u ↦ (P u).gamma t) := by
    intro t
    have hg₁_meas : Measurable (angleStopParamPiece f q T xMin xMax S t) :=
      measurable_angleStopParamPiece hq hq0 hT t
    let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ angleParam q (artFlow f q p.1 (0, p.2)).2
    let ψ : ℝ × ℝ → ℝ × ℝ := fun u ↦ (angleStopParamPiece f q T xMin xMax S t u, u.1)
    have hpar_cont : Continuous φ :=
      (contDiff_angleParam hq hq0).continuous.comp
        (continuous_snd.comp ((contDiff_artFlow f hq hq0).continuous.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))
    have hcomp_meas : Measurable (φ ∘ ψ) :=
      hpar_cont.measurable.comp (hg₁_meas.prodMk measurable_fst)
    have heq : (fun u ↦ (P u).gamma t) = fun u ↦
        if u ∈ characteristicAngleDomain f q T xMin xMax S then (φ ∘ ψ) u else sBase.gamma t := by
      funext u
      by_cases hu : u ∈ characteristicAngleDomain f q T xMin xMax S
      · simp only [P, dite_eq_left hu, reparametrizeAngleTrajectory_gamma_def, φ, ψ,
          Function.comp_apply, angleStopParamPiece, ite_eq_left hu]
      · simp [P, hu]
    rw [heq]
    exact Measurable.ite hD_meas hcomp_meas measurable_const
  have hpair_meas : Measurable (fun u ↦ ((P u).tau, (P u).gamma)) :=
    htau_meas.prodMk (Measurable.of_eval hgamma_meas)
  intro s hs
  change (MeasurableSpace.comap
    (fun x : StoppedCompactifiedTrajectory f q T xMin xMax ↦ (x.tau, x.gamma))
    inferInstance).MeasurableSet' s at hs
  rcases hs with ⟨u, hu, rfl⟩
  exact hpair_meas hu

/-! ### Smoothness and Derivative of the Integrated Flow Test Function -/

/-- The integrated flow functional `u ↦ u.2 * ∫₀¹ w(artFlow(u.2 s, (0, u.1))) ds` is `C^1` whenever
`w` is `C^1`. -/
theorem contDiff_integral_flow {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun u : ℝ × ℝ ↦ u.2 * ∫ s in (0 : ℝ)..1, w (artFlow f q (u.2 * s) (0, u.1))) := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ w (artFlow f q (p.1.2 * p.2) (0, p.1.1))
  have hH_cd : ContDiff ℝ 1 H := by
    have hmap : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ artFlow f q (p.1.2 * p.2) (0, p.1.1)) :=
      (contDiff_artFlow f hq hq0).comp
        (((contDiff_snd.comp contDiff_fst).mul contDiff_snd).prodMk
          (contDiff_const.prodMk (contDiff_fst.comp contDiff_fst)))
    exact hw.comp (hmap.of_le (by simp))
  let K : ℝ × ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..1, H (u, s)
  have hK_cd : ContDiff ℝ 1 K := by
    rw [contDiff_one_iff_fderiv]
    let fd_inl : (ℝ × ℝ) × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
      (fderiv ℝ H p).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
    have hfd_inl_cont : Continuous fd_inl :=
      (hH_cd.continuous_fderiv one_ne_zero).clm_comp continuous_const
    have hfd_slice : ∀ (s : ℝ) (u : ℝ × ℝ), fderiv ℝ (fun x ↦ H (x, s)) u = fd_inl (u, s) := by
      intro s u
      have htot := ((hH_cd.differentiable one_ne_zero (u, s)).hasFDerivAt)
      have hinl : HasFDerivAt (fun x : ℝ × ℝ ↦ (x, s))
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) u :=
        (hasFDerivAt_id u).prodMk (hasFDerivAt_const s u)
      exact (htot.comp u hinl).fderiv
    have hder_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ‖fderiv ℝ (fun x ↦ H (x, p.2)) p.1‖) := by
      have heq : (fun p : (ℝ × ℝ) × ℝ ↦ ‖fderiv ℝ (fun x ↦ H (x, p.2)) p.1‖) =
          fun p ↦ ‖fd_inl p‖ := funext fun p ↦ by rw [hfd_slice]
      rw [heq]
      exact continuous_norm.comp hfd_inl_cont
    have hm_fd : ∀ u : ℝ × ℝ, Continuous (fun s ↦ fderiv ℝ (fun x ↦ H (x, s)) u) := by
      intro u
      have heq : (fun s ↦ fderiv ℝ (fun x ↦ H (x, s)) u) = fun s ↦ fd_inl (u, s) :=
        funext fun s ↦ hfd_slice s u
      rw [heq]
      exact hfd_inl_cont.comp (continuous_const.prodMk continuous_id)
    have hhas : ∀ u : ℝ × ℝ, HasFDerivAt K (∫ s in Ioc 0 1, fderiv ℝ (fun x ↦ H (x, s)) u) u := by
      intro u₀
      have hbox_comp : IsCompact (Metric.closedBall u₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
        (isCompact_closedBall u₀ 1).prod isCompact_Icc
      obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hder_cont.continuousOn
      have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := volume.restrict (Ioc 0 1))
        (F := fun u s ↦ H (u, s)) (F' := fun u s ↦ fderiv ℝ (fun x ↦ H (x, s)) u) (x₀ := u₀)
        (Metric.ball_mem_nhds u₀ zero_lt_one)
        (Eventually.of_forall fun u ↦
          (hH_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hH_cd.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
        (hm_fd u₀).aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs u hu
          have hbound := hM (u, s) ⟨Metric.ball_subset_closedBall hu, Ioc_subset_Icc_self hs⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbound
          exact hbound)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (Eventually.of_forall fun s u _ ↦
          ((hH_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable
            one_ne_zero u).hasFDerivAt)
      have hK_eq : (fun u ↦ ∫ s in Ioc 0 1, H (u, s)) = K := funext fun u ↦ by
        dsimp [K]; rw [intervalIntegral.integral_of_le zero_le_one]
      rwa [hK_eq] at hres
    refine ⟨fun u ↦ (hhas u).differentiableAt, ?_⟩
    have heq_fd : fderiv ℝ K = fun u ↦ ∫ s in Ioc 0 1, fderiv ℝ (fun x ↦ H (x, s)) u :=
      funext fun u ↦ (hhas u).fderiv
    rw [heq_fd, continuous_iff_continuousAt]
    intro u₀
    have hbox_comp : IsCompact (Metric.closedBall u₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall u₀ 1).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hder_cont.continuousOn
    refine continuousAt_of_dominated (μ := volume.restrict (Ioc 0 1))
      (bound := fun _ ↦ M) (Eventually.of_forall fun u ↦ (hm_fd u).aestronglyMeasurable) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hbound := hM (u, s) ⟨Metric.ball_subset_closedBall hu, Ioc_subset_Icc_self hs⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbound
      exact hbound
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      have hfd_u : Continuous (fun u ↦ fderiv ℝ (fun x ↦ H (x, s)) u) := by
        have heq : (fun u ↦ fderiv ℝ (fun x ↦ H (x, s)) u) = fun u ↦ fd_inl (u, s) :=
          funext fun u ↦ hfd_slice s u
        rw [heq]
        exact hfd_inl_cont.comp (continuous_id.prodMk continuous_const)
      exact hfd_u.continuousAt
  exact contDiff_snd.mul hK_cd

/-- Change of variables converting `θ * ∫₀¹ w(artFlow(θ s, (0, y))) ds` into
`∫₀^θ w(artFlow(v, (0, y))) dv`. -/
theorem integral_flow_eq_interval {f : ℝ[X]} {q : ℕ} (w : ℝ × ℝ → ℝ) (y θ : ℝ) :
    θ * ∫ s in (0 : ℝ)..1, w (artFlow f q (θ * s) (0, y)) =
      ∫ v in (0 : ℝ)..θ, w (artFlow f q v (0, y)) := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [intervalIntegral.integral_comp_mul_left (c := θ)
      (f := fun v ↦ w (artFlow f q v (0, y))) hθ, mul_zero, mul_one, smul_eq_mul,
      mul_inv_cancel_left₀ hθ]

end Papers.arxiv_2610_26132

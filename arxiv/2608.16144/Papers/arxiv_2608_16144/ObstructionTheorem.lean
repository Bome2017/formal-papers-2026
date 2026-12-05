module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.DivergenceBridges
public import Papers.arxiv_2608_16144.LaplaceEstimates
public import Papers.arxiv_2608_16144.ObstructionAnalytic
public import Papers.arxiv_2608_16144.ObstructionDist

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2608_16144.GaussianMoments
import TauCeti.Probability.Moments.Basic

/-!
# Failure of Uniform Separation, Direct Divergence Lower Bound, and Obstruction Theorem

This module formalizes Sections 12.4 (`sec:failure US`), 12.5 (`sec:lower bound`), and the full
infinite-order obstruction theorem (`thm:obstruction`) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`),
under standard Lean axioms:

## Main declarations

* Section 12.4 — failure of uniform separation (`sec:failure US`, `eq:ce-parity`, `eq:psi-bj`):
  `Papers.arxiv_2608_16144.complexMGF_obstructionMeasure_add_pi_I`,
  `Papers.arxiv_2608_16144.tendsto_obstructionPsi_obstructionCenter`,
  `Papers.arxiv_2608_16144.tendsto_laplaceDefectA_obstructionCenter`,
  `Papers.arxiv_2608_16144.tendsto_mgf_obstructionCenter_atTop`,
  `Papers.arxiv_2608_16144.tendsto_tiltedModulus_obstructionCenter_pi`,
  `Papers.arxiv_2608_16144.not_condUS_obstructionMeasure`,
  `Papers.arxiv_2608_16144.obstructionTiltedRatioSet`,
  `Papers.arxiv_2608_16144.obstructionTiltedRatioSet_nonempty`,
  `Papers.arxiv_2608_16144.bddAbove_obstructionTiltedRatioSet`,
  `Papers.arxiv_2608_16144.sSup_obstructionTiltedRatioSet_eq_one`,
  `Papers.arxiv_2608_16144.iSup_tiltedModulus_obstructionMeasure_eq_one`,
  `Papers.arxiv_2608_16144.tendsto_expTiltMeasure_obstructionCenter_sub_one`, and
  `Papers.arxiv_2608_16144.tendsto_expTiltMeasure_obstructionCenter_add_one`.
* Section 12.5 — direct combinatorial and Stirling lower bound (`sec:lower bound`,
  `eq:ce-ratio-lower-bound`, `eq:bound-lim`):
  `Papers.arxiv_2608_16144.obstructionParityD`,
  `Papers.arxiv_2608_16144.obstructionHalfCount`,
  `Papers.arxiv_2608_16144.sumMass_obstruction_center_ge`,
  `Papers.arxiv_2608_16144.le_supRatioGamma_obstruction`,
  `Papers.arxiv_2608_16144.le_exp_toReal_maxDiv_obstruction`,
  `Papers.arxiv_2608_16144.tendsto_sqrt_two_pi_mul_choose_halfCount`,
  `Papers.arxiv_2608_16144.tendsto_obstruction_lower_bound_two`,
  `Papers.arxiv_2608_16144.two_le_liminf_supRatioGamma_obstruction`,
  `Papers.arxiv_2608_16144.two_le_liminf_ofReal_supRatioGamma_obstruction`, and
  `Papers.arxiv_2608_16144.ofReal_log_two_le_liminf_maxDiv_obstruction`.
* Canonical i.i.d. realization and main theorem (`thm:obstruction`, `eq:ce-divergence`):
  `Papers.arxiv_2608_16144.obstructionIIDMeasure`,
  `Papers.arxiv_2608_16144.obstructionCoord`, and
  `Papers.arxiv_2608_16144.thm_obstruction`.

## Source correspondence

* Section 1.2 (`thm:obstruction`, `eq:ce-divergence`, lines 307--324), Section 12.4
  (`sec:failure US`, `eq:ce-parity`, `eq:psi-bj`, lines 2911--2944), and Section 12.5
  (`sec:lower bound`, `eq:ce-ratio-lower-bound`, `eq:bound-lim`, lines 2949--3005) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Failure of Uniform Separation (`sec:failure US`, `eq:ce-parity`, `eq:psi-bj`) -/

private lemma cexp_add_pi_I_mul_of_odd (t : ℝ) {k : ℤ} (hk : Odd k) :
    Complex.exp (((t : ℂ) + (Real.pi : ℂ) * Complex.I) * (k : ℂ)) =
      -((Real.exp (t * (k : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := hk
  have hsplit : ((t : ℂ) + (Real.pi : ℂ) * Complex.I) * (((2 * m + 1 : ℤ) : ℝ) : ℂ) =
      ((t * ((2 * m + 1 : ℤ) : ℝ) : ℝ) : ℂ) +
        ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [Complex.ofReal_intCast] at hsplit
  rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I, one_zpow, one_mul, Complex.exp_pi_mul_I,
    ← Complex.ofReal_exp]
  ring

/-- Parity identity `L(t + iπ) = 2 * p_0 - L(t)` for the complex moment generating function of
`obstructionMeasure`, arising because every nonzero support point is odd. -/
theorem complexMGF_obstructionMeasure_add_pi_I (t : ℝ) :
    complexMGF id obstructionMeasure ((t : ℂ) + (Real.pi : ℂ) * Complex.I) =
      ((2 * obstructionPMF 0 - mgf id obstructionMeasure t : ℝ) : ℂ) := by
  let z : ℂ := (t : ℂ) + (Real.pi : ℂ) * Complex.I
  have hnorm : ∀ k : ℤ, ‖Complex.exp (z * ((k : ℝ) : ℂ))‖ = ‖Real.exp (t * (k : ℝ))‖ :=
    fun k ↦ by
      rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
      congr 1
      dsimp [z]
      simp [Complex.add_re, Complex.mul_re]
  have hf_rem : Summable (fun k : ℤ ↦
      obstructionRemotePMF k * ‖Complex.exp (z * ((k : ℝ) : ℂ))‖) :=
    (summable_remote_exp_mul t).1.congr fun k ↦ by rw [hnorm]
  rw [complexMGF]
  simp only [id_eq]
  rw [integral_obstructionMeasure (E := ℂ)
    (f := fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) hf_rem]
  have h1 : Complex.exp (z * ((1 : ℝ) : ℂ)) = -((Real.exp t : ℝ) : ℂ) := by
    have h := cexp_add_pi_I_mul_of_odd t odd_one
    simpa only [Int.cast_one, mul_one, Complex.ofReal_one] using h
  have hm1 : Complex.exp (z * ((-1 : ℝ) : ℂ)) = -((Real.exp (-t) : ℝ) : ℂ) := by
    have h := cexp_add_pi_I_mul_of_odd t odd_one.neg
    simpa only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Complex.ofReal_neg,
      Complex.ofReal_one] using h
  have hrem_term : (fun k : ℤ ↦
      obstructionRemotePMF k • Complex.exp (z * ((k : ℝ) : ℂ))) =
      fun k : ℤ ↦ -((obstructionRemotePMF k * Real.exp (t * (k : ℝ)) : ℝ) : ℂ) := by
    ext k
    by_cases hk : k ∈ Set.range remotePoint
    · rcases hk with ⟨p, rfl⟩
      rw [Complex.real_smul,
        show ((remotePoint p : ℝ) : ℂ) = (remotePoint p : ℂ) by norm_cast,
        cexp_add_pi_I_mul_of_odd t (odd_remotePoint p)]
      push_cast; ring
    · simp [obstructionRemotePMF_eq_zero_of_not_mem_range hk]
  have hrem_sum : (∑' k : ℤ,
      obstructionRemotePMF k • Complex.exp (z * ((k : ℝ) : ℂ))) =
      -((∑' j : ℕ, remoteBlockSum j (fun k ↦ Real.exp (t * (k : ℝ))) : ℝ) : ℂ) := by
    rw [hrem_term, tsum_neg, ← Complex.ofReal_tsum, (summable_remote_exp_mul t).2.2]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1, hm1, hrem_sum,
    Complex.real_smul, Complex.real_smul, mgf_obstructionMeasure_eq, obstructionPMF_zero,
    Real.cosh_eq]
  push_cast
  ring

private lemma tendsto_obstructionRemainderDelta_center_zero :
    Tendsto (fun j : ℕ ↦ obstructionRemainderDelta j (obstructionCenter j)) atTop (𝓝 0) := by
  have harg : Tendsto (fun j : ℕ ↦ ((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      tendsto_natCast_atTop_atTop
  have hexp0 : Tendsto (fun j : ℕ ↦ Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4))
      atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg)).congr fun j ↦ by
      simp only [Function.comp_apply, neg_div]
  have h6 : Tendsto (fun j : ℕ ↦ 6 * Real.exp (-((10 * ((j : ℝ) + 1) - 5) ^ 2) / 4))
      atTop (𝓝 0) := by
    simpa using hexp0.const_mul 6
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6
    (fun j ↦ obstructionRemainderDelta_nonneg j _) obstructionRemainderDelta_center_le

/-- Peak convergence `obstructionPsi (obstructionCenter j) → 1` as `j → ∞`. -/
theorem tendsto_obstructionPsi_obstructionCenter :
    Tendsto (fun j : ℕ ↦ obstructionPsi (obstructionCenter j)) atTop (𝓝 1) := by
  have heq : (fun j : ℕ ↦ obstructionPsi (obstructionCenter j)) =
      fun j : ℕ ↦ obstructionOmega j + obstructionRemainderDelta j (obstructionCenter j) := by
    ext j
    have hd := obstructionRemainderDelta_def j (obstructionCenter j)
    rw [sub_self, obstructionPeakG_zero, mul_one] at hd
    linarith
  rw [heq, show (1 : ℝ) = 1 + 0 by norm_num]
  exact tendsto_obstructionOmega_one.add tendsto_obstructionRemainderDelta_center_zero

/-- Defect convergence `laplaceDefectA obstructionMeasure (obstructionCenter j) → 0` as
`j → ∞`. -/
theorem tendsto_laplaceDefectA_obstructionCenter :
    Tendsto (fun j : ℕ ↦ laplaceDefectA obstructionMeasure (obstructionCenter j))
      atTop (𝓝 0) := by
  have heq : (fun j : ℕ ↦ laplaceDefectA obstructionMeasure (obstructionCenter j)) =
      fun j : ℕ ↦ -Real.log (obstructionPsi (obstructionCenter j)) :=
    funext fun j ↦ laplaceDefectA_obstructionMeasure_eq _
  rw [heq, show (0 : ℝ) = -Real.log 1 by simp]
  exact ((Real.continuousAt_log one_ne_zero).tendsto.comp
    tendsto_obstructionPsi_obstructionCenter).neg

/-- Divergence `mgf id obstructionMeasure (obstructionCenter j) → ∞` as `j → ∞`. -/
theorem tendsto_mgf_obstructionCenter_atTop :
    Tendsto (fun j : ℕ ↦ mgf id obstructionMeasure (obstructionCenter j)) atTop atTop := by
  have heq : (fun j : ℕ ↦ mgf id obstructionMeasure (obstructionCenter j)) =
      fun j : ℕ ↦ Real.exp ((obstructionCenter j : ℝ) ^ 2 / 2) *
        obstructionPsi (obstructionCenter j) := by
    ext j
    rw [obstructionPsi_def, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hsq : Tendsto (fun j : ℕ ↦ (obstructionCenter j : ℝ) ^ 2 / 2) atTop atTop := by
    refine tendsto_atTop_mono (fun j : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have hj_lo : 10 * ((j : ℝ) + 1) ≤ (obstructionCenter j : ℝ) := by
      rw [obstructionCenter_def]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [heq]
  exact (Real.tendsto_exp_atTop.comp hsq).atTop_mul_pos zero_lt_one
    tendsto_obstructionPsi_obstructionCenter

/-- Along `t_j = obstructionCenter j` and `u = π`, the normalized complex MGF modulus
`‖L(b_j + iπ)‖ / L(b_j)` converges to `1`. -/
theorem tendsto_tiltedModulus_obstructionCenter_pi :
    Tendsto (fun j : ℕ ↦
      ‖complexMGF id obstructionMeasure
          ((obstructionCenter j : ℂ) + (Real.pi : ℂ) * Complex.I)‖ /
        mgf id obstructionMeasure (obstructionCenter j)) atTop (𝓝 1) := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have heq : (fun j : ℕ ↦
      ‖complexMGF id obstructionMeasure
          ((obstructionCenter j : ℂ) + (Real.pi : ℂ) * Complex.I)‖ /
        mgf id obstructionMeasure (obstructionCenter j)) =
      fun j : ℕ ↦
        |2 * obstructionPMF 0 / mgf id obstructionMeasure (obstructionCenter j) - 1| := by
    ext j
    have hpos : 0 < mgf id obstructionMeasure (obstructionCenter j) :=
      mgf_pos (integrable_exp_mul_obstructionMeasure _)
    rw [← Complex.ofReal_intCast (obstructionCenter j), complexMGF_obstructionMeasure_add_pi_I,
      Complex.norm_real, Real.norm_eq_abs, div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
  rw [show (1 : ℝ) = |0 - 1| by norm_num, heq]
  exact (((tendsto_const_nhds (x := 2 * obstructionPMF 0)).div_atTop
    tendsto_mgf_obstructionCenter_atTop).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs

/-- `obstructionMeasure` violates the uniform separation condition `CondUS` at lattice span `1`.
-/
theorem not_condUS_obstructionMeasure : ¬ CondUS obstructionMeasure 1 := by
  rw [condUS_def]
  intro hUS
  have hη : Real.pi / 2 ∈ Set.Ioo 0 (Real.pi / 1) := by
    rw [div_one]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨δ, hδ, ρ, hρ, hbd⟩ := hUS (Real.pi / 2) hη
  have hev : ∀ᶠ j : ℕ in atTop,
      ‖complexMGF id obstructionMeasure
          ((obstructionCenter j : ℂ) + (Real.pi : ℂ) * Complex.I)‖ /
        mgf id obstructionMeasure (obstructionCenter j) ≤ ρ := by
    filter_upwards [tendsto_laplaceDefectA_obstructionCenter.eventually (Iio_mem_nhds hδ)]
      with j hj
    refine hbd (obstructionCenter j) hj.le Real.pi ?_ ?_
    · rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]
    · rw [abs_of_pos Real.pi_pos, div_one]
  linarith [le_of_tendsto tendsto_tiltedModulus_obstructionCenter_pi hev, hρ.2]

/-- Set of normalized complex MGF moduli `‖L(t + iu)‖ / L(t)` of `obstructionMeasure` over
`laplaceDefectA obstructionMeasure t ≤ δ` and `η ≤ |u| ≤ π`. -/
def obstructionTiltedRatioSet (η δ : ℝ) : Set ℝ :=
  {r : ℝ | ∃ t u : ℝ, laplaceDefectA obstructionMeasure t ≤ δ ∧
    η ≤ |u| ∧ |u| ≤ Real.pi ∧
    r = ‖complexMGF id obstructionMeasure ((t : ℂ) + (u : ℂ) * Complex.I)‖ /
      mgf id obstructionMeasure t}

/-- Definitional unfolding of `obstructionTiltedRatioSet`. -/
theorem obstructionTiltedRatioSet_def (η δ : ℝ) :
    obstructionTiltedRatioSet η δ =
      {r : ℝ | ∃ t u : ℝ, laplaceDefectA obstructionMeasure t ≤ δ ∧
        η ≤ |u| ∧ |u| ≤ Real.pi ∧
        r = ‖complexMGF id obstructionMeasure ((t : ℂ) + (u : ℂ) * Complex.I)‖ /
          mgf id obstructionMeasure t} := by rfl

/-- Nonemptiness of `obstructionTiltedRatioSet η δ` for `η ∈ (0, π)` and `δ > 0`. -/
theorem obstructionTiltedRatioSet_nonempty {η δ : ℝ} (hη : η ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 < δ) : (obstructionTiltedRatioSet η δ).Nonempty := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  refine ⟨_, 0, Real.pi, ?_, ?_, ?_, rfl⟩
  · rw [laplaceDefectA_zero]; exact hδ.le
  · rw [abs_of_pos Real.pi_pos]; exact hη.2.le
  · rw [abs_of_pos Real.pi_pos]

/-- `obstructionTiltedRatioSet η δ` is bounded above by `1`. -/
theorem bddAbove_obstructionTiltedRatioSet (η δ : ℝ) :
    BddAbove (obstructionTiltedRatioSet η δ) := by
  refine ⟨1, ?_⟩
  rintro r ⟨t, u, -, -, -, rfl⟩
  exact norm_complexMGF_div_mgf_le_one obstructionMeasure t u

/-- Exact supremum `sSup (obstructionTiltedRatioSet η δ) = 1` for every `η ∈ (0, π)` and
`δ > 0`. -/
theorem sSup_obstructionTiltedRatioSet_eq_one {η δ : ℝ} (hη : η ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 < δ) : sSup (obstructionTiltedRatioSet η δ) = 1 := by
  apply le_antisymm
  · refine csSup_le (obstructionTiltedRatioSet_nonempty hη hδ) ?_
    rintro r ⟨t, u, -, -, -, rfl⟩
    exact norm_complexMGF_div_mgf_le_one obstructionMeasure t u
  · refine le_of_tendsto tendsto_tiltedModulus_obstructionCenter_pi ?_
    filter_upwards [tendsto_laplaceDefectA_obstructionCenter.eventually (Iio_mem_nhds hδ)]
      with j hj
    refine le_csSup (bddAbove_obstructionTiltedRatioSet η δ) ⟨obstructionCenter j, Real.pi,
      hj.le, ?_, ?_, rfl⟩
    · rw [abs_of_pos Real.pi_pos]; exact hη.2.le
    · rw [abs_of_pos Real.pi_pos]

/-- Iterated indexed supremum form of `sup_{A(t) ≤ δ} sup_{η ≤ |u| ≤ π} ‖L(t + iu)‖ / L(t) = 1`
for every `η ∈ (0, π)` and `δ > 0`. -/
theorem iSup_tiltedModulus_obstructionMeasure_eq_one {η δ : ℝ}
    (hη : η ∈ Set.Ioo 0 Real.pi) (hδ : 0 < δ) :
    (⨆ (t : {t : ℝ // laplaceDefectA obstructionMeasure t ≤ δ})
      (u : {u : ℝ // η ≤ |u| ∧ |u| ≤ Real.pi}),
      ‖complexMGF id obstructionMeasure (((t : ℝ) : ℂ) + ((u : ℝ) : ℂ) * Complex.I)‖ /
        mgf id obstructionMeasure (t : ℝ)) = 1 := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have : Nonempty {t : ℝ // laplaceDefectA obstructionMeasure t ≤ δ} :=
    ⟨⟨0, by rw [laplaceDefectA_zero]; exact hδ.le⟩⟩
  let uPi : {u : ℝ // η ≤ |u| ∧ |u| ≤ Real.pi} :=
    ⟨Real.pi, by rw [abs_of_pos Real.pi_pos]; exact ⟨hη.2.le, le_rfl⟩⟩
  have : Nonempty {u : ℝ // η ≤ |u| ∧ |u| ≤ Real.pi} := ⟨uPi⟩
  have hbdd_in : ∀ t : {t : ℝ // laplaceDefectA obstructionMeasure t ≤ δ},
      BddAbove (Set.range fun u : {u : ℝ // η ≤ |u| ∧ |u| ≤ Real.pi} ↦
        ‖complexMGF id obstructionMeasure (((t : ℝ) : ℂ) + ((u : ℝ) : ℂ) * Complex.I)‖ /
          mgf id obstructionMeasure (t : ℝ)) :=
    fun t ↦ ⟨1, by rintro _ ⟨u, rfl⟩; exact norm_complexMGF_div_mgf_le_one _ _ _⟩
  have hbdd_out : BddAbove (Set.range fun t : {t : ℝ // laplaceDefectA obstructionMeasure t ≤ δ} ↦
      ⨆ u : {u : ℝ // η ≤ |u| ∧ |u| ≤ Real.pi},
        ‖complexMGF id obstructionMeasure (((t : ℝ) : ℂ) + ((u : ℝ) : ℂ) * Complex.I)‖ /
          mgf id obstructionMeasure (t : ℝ)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact ciSup_le fun u ↦ norm_complexMGF_div_mgf_le_one _ _ _⟩
  apply le_antisymm
  · exact ciSup_le fun t ↦ ciSup_le fun u ↦ norm_complexMGF_div_mgf_le_one _ _ _
  · refine le_of_tendsto tendsto_tiltedModulus_obstructionCenter_pi ?_
    filter_upwards [tendsto_laplaceDefectA_obstructionCenter.eventually (Iio_mem_nhds hδ)]
      with j hj
    let tj : {t : ℝ // laplaceDefectA obstructionMeasure t ≤ δ} := ⟨obstructionCenter j, hj.le⟩
    exact (le_ciSup (hbdd_in tj) uPi).trans (le_ciSup hbdd_out tj)

private lemma expTiltMeasure_obstructionMeasure_real_singleton (t : ℝ) (k : ℤ) :
    (expTiltMeasure obstructionMeasure t).real {(k : ℝ)} =
      Real.exp (t * (k : ℝ)) * obstructionPMF k / mgf id obstructionMeasure t := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have hpos : 0 < mgf id obstructionMeasure t :=
    mgf_pos (integrable_exp_mul_obstructionMeasure t)
  rw [measureReal_def, expTiltMeasure_def, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, obstructionMeasure_singleton_int,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hpos.le),
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (Real.exp_pos _).le hpos.le)
      (obstructionPMF_nonneg k)), div_mul_eq_mul_div]

/-- Asymptotic mass `(expTiltMeasure obstructionMeasure b_j).real {b_j - 1} → 1 / 2` as
`j → ∞` for the exponentially tilted law at `t = obstructionCenter j`. -/
theorem tendsto_expTiltMeasure_obstructionCenter_sub_one :
    Tendsto (fun j : ℕ ↦
      (expTiltMeasure obstructionMeasure (obstructionCenter j)).real
        {((obstructionCenter j - 1 : ℤ) : ℝ)}) atTop (𝓝 (1 / 2)) := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have heq : (fun j : ℕ ↦
      (expTiltMeasure obstructionMeasure (obstructionCenter j)).real
        {((obstructionCenter j - 1 : ℤ) : ℝ)}) =
      fun j : ℕ ↦ (obstructionOmega j / 2) / obstructionPsi (obstructionCenter j) := by
    ext j
    have hpt : obstructionCenter j - 1 = remotePoint (j, 0) := (remotePoint_zero j).symm
    rw [expTiltMeasure_obstructionMeasure_real_singleton, hpt, obstructionPMF_remotePoint,
      obstructionRemotePMF_remotePoint, remotePoint_zero, obstructionPsi_def]
    set b : ℝ := (obstructionCenter j : ℝ)
    have hpos : 0 < mgf id obstructionMeasure b :=
      mgf_pos (X := id) (integrable_exp_mul_obstructionMeasure b)
    have hexp : Real.exp (b * ((obstructionCenter j - 1 : ℤ) : ℝ)) *
        (obstructionOmega j / 2 *
          Real.exp ((-((obstructionCenter j - 1 : ℤ) : ℝ) ^ 2 + 1) / 2)) =
        (obstructionOmega j / 2) * Real.exp (b ^ 2 / 2) := by
      rw [Int.cast_sub, Int.cast_one, mul_left_comm, ← Real.exp_add]
      congr 2; dsimp [b]; ring
    rw [hexp, Real.exp_neg]
    field_simp [(Real.exp_pos (b ^ 2 / 2)).ne', hpos.ne']
  rw [heq, show (1 / 2 : ℝ) = (1 / 2) / 1 by norm_num]
  exact (tendsto_obstructionOmega_one.div_const 2).div
    tendsto_obstructionPsi_obstructionCenter one_ne_zero

/-- Asymptotic mass `(expTiltMeasure obstructionMeasure b_j).real {b_j + 1} → 1 / 2` as
`j → ∞` for the exponentially tilted law at `t = obstructionCenter j`. -/
theorem tendsto_expTiltMeasure_obstructionCenter_add_one :
    Tendsto (fun j : ℕ ↦
      (expTiltMeasure obstructionMeasure (obstructionCenter j)).real
        {((obstructionCenter j + 1 : ℤ) : ℝ)}) atTop (𝓝 (1 / 2)) := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have heq : (fun j : ℕ ↦
      (expTiltMeasure obstructionMeasure (obstructionCenter j)).real
        {((obstructionCenter j + 1 : ℤ) : ℝ)}) =
      fun j : ℕ ↦ (obstructionOmega j / 2) / obstructionPsi (obstructionCenter j) := by
    ext j
    have hpt : obstructionCenter j + 1 = remotePoint (j, 1) := (remotePoint_one j).symm
    rw [expTiltMeasure_obstructionMeasure_real_singleton, hpt, obstructionPMF_remotePoint,
      obstructionRemotePMF_remotePoint, remotePoint_one, obstructionPsi_def]
    set b : ℝ := (obstructionCenter j : ℝ)
    have hpos : 0 < mgf id obstructionMeasure b :=
      mgf_pos (X := id) (integrable_exp_mul_obstructionMeasure b)
    have hexp : Real.exp (b * ((obstructionCenter j + 1 : ℤ) : ℝ)) *
        (obstructionOmega j / 2 *
          Real.exp ((-((obstructionCenter j + 1 : ℤ) : ℝ) ^ 2 + 1) / 2)) =
        (obstructionOmega j / 2) * Real.exp (b ^ 2 / 2) := by
      rw [Int.cast_add, Int.cast_one, mul_left_comm, ← Real.exp_add]
      congr 2; dsimp [b]; ring
    rw [hexp, Real.exp_neg]
    field_simp [(Real.exp_pos (b ^ 2 / 2)).ne', hpos.ne']
  rw [heq, show (1 / 2 : ℝ) = (1 / 2) / 1 by norm_num]
  exact (tendsto_obstructionOmega_one.div_const 2).div
    tendsto_obstructionPsi_obstructionCenter one_ne_zero

/-! ### 2. Direct Combinatorial & Stirling Lower Bound (`sec:lower bound`) -/

/-- Parity indicator `d_n = n % 2` (`0` for even `n`, `1` for odd `n`). -/
def obstructionParityD (n : ℕ) : ℕ := n % 2

/-- Definitional unfolding of `obstructionParityD`. -/
theorem obstructionParityD_def (n : ℕ) : obstructionParityD n = n % 2 := by rfl

/-- Upper half-count `ℓ_n = (n + (n % 2)) / 2`. -/
def obstructionHalfCount (n : ℕ) : ℕ := (n + n % 2) / 2

/-- Definitional unfolding of `obstructionHalfCount`. -/
theorem obstructionHalfCount_def (n : ℕ) : obstructionHalfCount n = (n + n % 2) / 2 := by rfl

private lemma obstructionHalfCount_le (n : ℕ) : obstructionHalfCount n ≤ n := by
  rw [obstructionHalfCount_def]; omega

private lemma two_mul_obstructionHalfCount (n : ℕ) :
    2 * obstructionHalfCount n = n + obstructionParityD n := by
  rw [obstructionHalfCount_def, obstructionParityD_def]; omega

private def blockConfig (n j : ℕ) (s : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ s then ((obstructionCenter j + 1 : ℤ) : ℝ) else ((obstructionCenter j - 1 : ℤ) : ℝ)

private lemma blockConfig_injective (n j : ℕ) : Function.Injective (blockConfig n j) := by
  intro s₁ s₂ h
  ext i
  have hi := congrFun h i
  dsimp [blockConfig] at hi
  by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp only [h1, h2, ↓reduceIte] at hi ⊢
  · exact absurd (Int.cast_injective hi) (by omega)
  · exact absurd (Int.cast_injective hi) (by omega)

private lemma sum_blockConfig_eq {n : ℕ} (j : ℕ) {s : Finset (Fin n)}
    (hs : s.card = obstructionHalfCount n) :
    ∑ i : Fin n, blockConfig n j s i =
      (((n : ℤ) * obstructionCenter j + (obstructionParityD n : ℤ) : ℤ) : ℝ) := by
  have hterm : ∀ i : Fin n, blockConfig n j s i =
      ((obstructionCenter j : ℝ) - 1) + (if i ∈ s then (2 : ℝ) else 0) := fun i ↦ by
    dsimp [blockConfig]; split_ifs <;> push_cast <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hs, nsmul_eq_mul]
  have h2 := two_mul_obstructionHalfCount n
  have h2R : 2 * (obstructionHalfCount n : ℝ) = (n : ℝ) + (obstructionParityD n : ℝ) := by
    exact_mod_cast h2
  push_cast
  linarith

private lemma prod_obstructionMeasure_blockConfig {n : ℕ} (j : ℕ) {s : Finset (Fin n)}
    (hs : s.card = obstructionHalfCount n) :
    (∏ i : Fin n, obstructionMeasure {blockConfig n j s i}).toReal =
      (2 : ℝ) ^ (-(n : ℤ)) * (obstructionOmega j) ^ n *
        Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
          (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ)) := by
  set b : ℝ := (obstructionCenter j : ℝ)
  have hfac_enn : ∀ i : Fin n, obstructionMeasure {blockConfig n j s i} =
      ENNReal.ofReal ((obstructionOmega j / 2) *
        Real.exp (-b ^ 2 / 2 + b * (if i ∈ s then (-1 : ℝ) else 1))) := fun i ↦ by
    dsimp [blockConfig]
    split_ifs with hi
    · rw [obstructionMeasure_singleton_int,
        show obstructionCenter j + 1 = remotePoint (j, 1) from (remotePoint_one j).symm,
        obstructionPMF_remotePoint, obstructionRemotePMF_remotePoint, remotePoint_one]
      congr 2; push_cast; dsimp [b]; ring_nf
    · rw [obstructionMeasure_singleton_int,
        show obstructionCenter j - 1 = remotePoint (j, 0) from (remotePoint_zero j).symm,
        obstructionPMF_remotePoint, obstructionRemotePMF_remotePoint, remotePoint_zero]
      congr 2; push_cast; dsimp [b]; ring_nf
  simp_rw [hfac_enn]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (obstructionOmega_pos j).le two_pos.le) (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (obstructionOmega_pos j).le two_pos.le) (Real.exp_pos _).le),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hsum_sign : ∑ i : Fin n, (if i ∈ s then (-1 : ℝ) else 1) =
      -(obstructionParityD n : ℝ) := by
    have h1 : ∀ i : Fin n, (if i ∈ s then (-1 : ℝ) else 1) =
        1 + if i ∈ s then (-2 : ℝ) else 0 := fun i ↦ by split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hs,
      nsmul_eq_mul]
    have h2 : 2 * (obstructionHalfCount n : ℝ) = (n : ℝ) + (obstructionParityD n : ℝ) := by
      exact_mod_cast two_mul_obstructionHalfCount n
    linarith
  have hexp_sum : ∑ i : Fin n, (-b ^ 2 / 2 + b * (if i ∈ s then (-1 : ℝ) else 1)) =
      -(n : ℝ) * b ^ 2 / 2 - b * (obstructionParityD n : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_sign]
    ring
  rw [hexp_sum, div_pow, zpow_neg, zpow_natCast]
  ring

/-- Combinatorial lower bound on `sumMass P X 0 1 n (n * b_j + d_n)` obtained by restricting to
`(Fin n → {b_j - 1, b_j + 1})` configurations with `obstructionHalfCount n` upper steps. -/
theorem sumMass_obstruction_center_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (h_law : ∀ i, P.map (X i) = obstructionMeasure) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
        (obstructionOmega j) ^ n *
        Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
          (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ)) ≤
      sumMass P X 0 1 n ((n : ℤ) * obstructionCenter j + (obstructionParityD n : ℤ)) := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  let Y : Ω → (Fin n → ℝ) := fun ω i ↦ X i ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.mpr fun i ↦ hX i
  have hpi : P.map Y = Measure.pi (fun _ : Fin n ↦ obstructionMeasure) := by
    have hm := (h_indep.precomp Fin.val_injective).map_fun_eq_pi_map (fun i : Fin n ↦ hX i)
    simpa only [Y, h_law] using hm
  let Φ : (Fin n → ℝ) → ℝ := fun y ↦ (∑ i : Fin n, y i) / Real.sqrt n
  have hΦ : Measurable Φ := (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_pi_apply i).div_const _
  have hSn_eq : normalizedSum X n = Φ ∘ Y := by
    ext ω; dsimp [Φ, Y]
    rw [normalizedSum_def, Fin.sum_univ_eq_sum_range (fun m ↦ X m ω) n]
  let k₀ : ℤ := (n : ℤ) * obstructionCenter j + (obstructionParityD n : ℤ)
  have hlaw_pi : normalizedSumLaw P X n =
      (Measure.pi fun _ : Fin n ↦ obstructionMeasure).map Φ := by
    rw [normalizedSumLaw_def, hSn_eq, ← hpi,
      (AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hY).symm]
  let A : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard (obstructionHalfCount n)
  let U : Set (Fin n → ℝ) := ⋃ s ∈ A, {blockConfig n j s}
  have hsqn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hpre : Φ ⁻¹' {latticePoint 0 1 n k₀} =
      {y : Fin n → ℝ | ∑ i : Fin n, y i = (k₀ : ℝ)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Φ,
      latticePoint_def, mul_zero, zero_add, mul_one]
    exact div_left_inj₀ hsqn.ne'
  have hU_sub : U ⊆ Φ ⁻¹' {latticePoint 0 1 n k₀} := by
    rw [hpre]
    intro y hy
    simp only [U, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨s, hsA, rfl⟩ := hy
    exact sum_blockConfig_eq j (Finset.mem_powersetCard.mp hsA).2
  have hdisj : Set.PairwiseDisjoint (A : Set (Finset (Fin n)))
      (fun s ↦ ({blockConfig n j s} : Set (Fin n → ℝ))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr ((blockConfig_injective n j).ne hne)
  have hmono : (Measure.pi fun _ : Fin n ↦ obstructionMeasure) U ≤
      normalizedSumLaw P X n {latticePoint 0 1 n k₀} := by
    rw [hlaw_pi, Measure.map_apply hΦ (measurableSet_singleton _)]
    exact measure_mono hU_sub
  have hU_eval : ((Measure.pi fun _ : Fin n ↦ obstructionMeasure) U).toReal =
      (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
        (obstructionOmega j) ^ n *
        Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
          (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ)) := by
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hsing : ∀ s ∈ A,
        ((Measure.pi fun _ : Fin n ↦ obstructionMeasure) {blockConfig n j s}).toReal =
          (2 : ℝ) ^ (-(n : ℤ)) * (obstructionOmega j) ^ n *
            Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
              (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ)) := fun s hsA ↦ by
      have hpi_sing : ({blockConfig n j s} : Set (Fin n → ℝ)) =
          Set.univ.pi fun i : Fin n ↦ {blockConfig n j s i} := by
        ext y; simp [funext_iff]
      rw [hpi_sing, Measure.pi_pi,
        prod_obstructionMeasure_blockConfig j (Finset.mem_powersetCard.mp hsA).2]
    rw [Finset.sum_congr rfl hsing, Finset.sum_const,
      show A.card = n.choose (obstructionHalfCount n) by
        simp [A, Finset.card_powersetCard, Fintype.card_fin],
      nsmul_eq_mul]
    ring
  rw [sumMass_def, measureReal_def, ← hU_eval]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hmono

private lemma bddAbove_obstruction_sumMass_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (h_law : ∀ i, P.map (X i) = obstructionMeasure)
    {n : ℕ} (hn : 1 ≤ n) :
    BddAbove (Set.range fun k : ℤ ↦ sumMass P X 0 1 n k / quantizedGaussianWeight 0 1 n k) := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n) :=
    isProbabilityMeasure_normalizedSumLaw hX n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hSn : AEMeasurable (normalizedSum X n) P := by
    rw [show normalizedSum X n = fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / Real.sqrt n from
      funext (normalizedSum_def X n)]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _
  refine ⟨Real.sqrt (2 * Real.pi * (n : ℝ)), ?_⟩
  rintro _ ⟨k, rfl⟩
  let x : ℝ := latticePoint 0 1 n k
  let t : ℝ := x / Real.sqrt n
  have hxt : Real.sqrt n * t = x := mul_div_cancel₀ x hsqn.ne'
  have hint_i : ∀ i, Integrable (fun ω ↦ Real.exp (t * X i ω)) P := fun i ↦ by
    have hi : Integrable (fun y : ℝ ↦ Real.exp (t * y)) (P.map (X i)) :=
      h_law i ▸ integrable_exp_mul_obstructionMeasure t
    exact (integrable_map_measure (by fun_prop) (hX i)).mp hi
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, X i ω)) P :=
    h_indep.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ hX i) (fun i _ ↦ hint_i i)
  have hfn : ((fun y : ℝ ↦ Real.exp (Real.sqrt n * t * y)) ∘ normalizedSum X n) =
      fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range n, X i ω) := by
    ext ω; dsimp only [Function.comp_apply]; rw [normalizedSum_def]; congr 1
    field_simp [hsqn.ne']
  have hint_ν : Integrable (fun y : ℝ ↦ Real.exp (Real.sqrt n * t * y))
      (normalizedSumLaw P X n) := by
    rw [normalizedSumLaw_def]
    exact (integrable_map_measure (by fun_prop) hSn).mpr (hfn.symm ▸ hint_sum)
  have hmgf_ν : mgf id (normalizedSumLaw P X n) (Real.sqrt n * t) =
      (mgf id obstructionMeasure t) ^ n := by
    rw [normalizedSumLaw_def, mgf_id_map hSn]
    have h1 : mgf (normalizedSum X n) P (Real.sqrt n * t) =
        mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P t :=
      integral_congr_ae (ae_of_all _ fun ω ↦ congrFun hfn ω)
    have h2 : ∀ i, mgf (X i) P t = mgf id obstructionMeasure t := fun i ↦ by
      rw [← mgf_id_map (hX i), h_law i]
    rw [h1, h_indep.mgf_sum_of_aemeasurable (fun i _ ↦ hX i)]
    simp_rw [h2, Finset.prod_const, Finset.card_range]
  have hmarkov : sumMass P X 0 1 n k * Real.exp (x ^ 2) ≤ Real.exp (x ^ 2 / 2) := by
    have hsing : ∫ y in {x}, Real.exp (Real.sqrt n * t * y) ∂normalizedSumLaw P X n =
        sumMass P X 0 1 n k * Real.exp (x ^ 2) := by
      rw [MeasureTheory.integral_singleton, smul_eq_mul, sumMass_def, hxt, sq]
    have hle1 : sumMass P X 0 1 n k * Real.exp (x ^ 2) ≤
        mgf id (normalizedSumLaw P X n) (Real.sqrt n * t) := by
      rw [← hsing, mgf]
      simpa only [id_eq] using setIntegral_le_integral hint_ν
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hle2 : (mgf id obstructionMeasure t) ^ n ≤ Real.exp (x ^ 2 / 2) := by
      calc (mgf id obstructionMeasure t) ^ n
          ≤ (Real.exp (t ^ 2 / 2)) ^ n :=
            pow_le_pow_left₀ mgf_nonneg (condSG_obstructionMeasure.mgf_le t) n
        _ = Real.exp ((n : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (x ^ 2 / 2) := by
            congr 1; dsimp [t]
            rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    exact hle1.trans (hmgf_ν.trans_le hle2)
  have hp_le : sumMass P X 0 1 n k ≤ Real.exp (-(x ^ 2 / 2)) := by
    calc sumMass P X 0 1 n k
        = (sumMass P X 0 1 n k * Real.exp (x ^ 2)) * Real.exp (-(x ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2)) :=
            mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos _).le
      _ = Real.exp (-(x ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [div_le_iff₀ (quantizedGaussianWeight_pos zero_lt_one hn k)]
  refine hp_le.trans_eq ?_
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [quantizedGaussianWeight_def, latticeSpanN_def, stdGaussianPDF_eq,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  dsimp [x]
  field_simp [hsqn.ne', h2pi.ne']

/-- Exact finite-`n` lower bound on `supRatioGamma P X 0 1 n` obtained after dividing by the
quantized Gaussian weight at `n * b_j + d_n` and letting `j → ∞`. -/
theorem le_supRatioGamma_obstruction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (h_law : ∀ i, P.map (X i) = obstructionMeasure) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
        (2 : ℝ) ^ (-(n : ℤ)) * Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) ≤
      supRatioGamma P X 0 1 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hbdd := bddAbove_obstruction_sumMass_ratio h_indep hX h_law hn
  have hj_le : ∀ j : ℕ,
      Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
        (2 : ℝ) ^ (-(n : ℤ)) * (obstructionOmega j) ^ n *
        Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) ≤
      supRatioGamma P X 0 1 n := fun j ↦ by
    let k_j : ℤ := (n : ℤ) * obstructionCenter j + (obstructionParityD n : ℤ)
    have hq_pos := quantizedGaussianWeight_pos (a := 0) zero_lt_one hn k_j
    have hq_eq : quantizedGaussianWeight 0 1 n k_j =
        (Real.sqrt (2 * Real.pi * (n : ℝ)))⁻¹ *
          Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
            (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ) -
            (obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) := by
      rw [quantizedGaussianWeight_def, latticeSpanN_def, stdGaussianPDF_eq, latticePoint_def,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hlat_sq : -(((n : ℝ) * 0 + (k_j : ℝ) * 1) / Real.sqrt n) ^ 2 / 2 =
          -(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
            (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ) -
            (obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ)) := by
        dsimp [k_j]; push_cast
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']; ring
      rw [show -((((n : ℝ) * 0 + (k_j : ℝ) * 1) / Real.sqrt n) ^ 2 / 2) =
        -(((n : ℝ) * 0 + (k_j : ℝ) * 1) / Real.sqrt n) ^ 2 / 2 by ring, hlat_sq]
      field_simp [hsqn.ne', h2pi.ne']
    have hdiv : Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
        (2 : ℝ) ^ (-(n : ℤ)) * (obstructionOmega j) ^ n *
        Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) ≤
        sumMass P X 0 1 n k_j / quantizedGaussianWeight 0 1 n k_j := by
      rw [le_div_iff₀ hq_pos, hq_eq]
      refine (?_ : _ = (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
          (obstructionOmega j) ^ n *
          Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
            (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ))).trans_le
        (sumMass_obstruction_center_ge h_indep hX h_law hn j)
      have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (n : ℝ)) := by positivity
      have hexp_mul : Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) *
          Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
            (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ) -
            (obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) =
          Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
            (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
            (2 : ℝ) ^ (-(n : ℤ)) * (obstructionOmega j) ^ n *
            Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) *
            ((Real.sqrt (2 * Real.pi * (n : ℝ)))⁻¹ *
              Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
                (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ) -
                (obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))))
          = (Real.sqrt (2 * Real.pi * (n : ℝ)) * (Real.sqrt (2 * Real.pi * (n : ℝ)))⁻¹) *
              ((n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
                (obstructionOmega j) ^ n) *
              (Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) *
                Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
                  (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ) -
                  (obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ)))) := by ring
        _ = (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
              (obstructionOmega j) ^ n *
              Real.exp (-(n : ℝ) * (obstructionCenter j : ℝ) ^ 2 / 2 -
                (obstructionCenter j : ℝ) * (obstructionParityD n : ℝ)) := by
            rw [mul_inv_cancel₀ hsq_pos.ne', one_mul, hexp_mul]
    rw [supRatioGamma_def]
    exact hdiv.trans (le_ciSup hbdd k_j)
  have htend : Tendsto (fun j : ℕ ↦
      Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
        (2 : ℝ) ^ (-(n : ℤ)) * (obstructionOmega j) ^ n *
        Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))))
      atTop (𝓝 (Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
        (2 : ℝ) ^ (-(n : ℤ)) * Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))))) := by
    have h1 := ((tendsto_obstructionOmega_one.pow n).const_mul
      (Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
        (2 : ℝ) ^ (-(n : ℤ)))).mul_const
      (Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))))
    simpa [one_pow] using h1
  exact le_of_tendsto htend (Eventually.of_forall hj_le)

private lemma maxDiv_obstruction_eq_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (h_law : ∀ i, P.map (X i) = obstructionMeasure) {n : ℕ} (hn : 1 ≤ n) :
    maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure 0 1 n) =
      ENNReal.ofReal
        (Real.log (quantizedGaussianMassSum 0 1 n * supRatioGamma P X 0 1 n)) ∧
      1 ≤ quantizedGaussianMassSum 0 1 n * supRatioGamma P X 0 1 n := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let ν := normalizedSumLaw P X n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedSumLaw hX n
  have hν : IsLatticeLaw ν ((n : ℝ) * 0 / Real.sqrt n) (latticeSpanN 1 n) :=
    isLatticeLaw_normalizedSumLaw hX h_law isLatticeLaw_obstructionMeasure hn
  have hbdd : BddAbove (Set.range fun k : ℤ ↦
      ν.real {latticePoint 0 1 n k} / quantizedGaussianWeight 0 1 n k) := by
    simpa only [ν, ← sumMass_def] using
      bddAbove_obstruction_sumMass_ratio h_indep hX h_law hn
  have hQ_pos := quantizedGaussianMassSum_pos (a := 0) zero_lt_one hn
  have h1_le : 1 ≤ quantizedGaussianMassSum 0 1 n * supRatioGamma P X 0 1 n := by
    have hsum1 : ∑' k : ℤ, sumMass P X 0 1 n k = 1 := by
      simpa only [ν, sumMass_def, latticePoint_eq_add] using hν.tsum_measureReal_singleton_eq_one
    have hs1 : Summable fun k : ℤ ↦ sumMass P X 0 1 n k := by
      simpa only [ν, sumMass_def, latticePoint_eq_add] using
        hν.hasSum_measureReal_singleton.summable
    have hle : ∀ k : ℤ, sumMass P X 0 1 n k ≤
        supRatioGamma P X 0 1 n * quantizedGaussianWeight 0 1 n k := fun k ↦ by
      have hk := le_ciSup (bddAbove_obstruction_sumMass_ratio h_indep hX h_law hn) k
      rw [← supRatioGamma_def] at hk
      exact (div_le_iff₀ (quantizedGaussianWeight_pos zero_lt_one hn k)).mp hk
    have hsum_le := hs1.tsum_le_tsum hle
      ((summable_quantizedGaussianWeight zero_lt_one hn).mul_left (supRatioGamma P X 0 1 n))
    rw [hsum1, tsum_mul_left, ← quantizedGaussianMassSum_def, mul_comm] at hsum_le
    exact hsum_le
  have hΓ_pos : 0 < supRatioGamma P X 0 1 n :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h1_le) hQ_pos.le
  refine ⟨?_, h1_le⟩
  rw [maxDiv_lattice_eq_ofReal_log_supRatio zero_lt_one hn hν hbdd,
    show latticeSupRatio ν 0 1 n = supRatioGamma P X 0 1 n from rfl,
    add_comm, ← Real.log_mul hQ_pos.ne' hΓ_pos.ne']

/-- Finite-`n` exponential max-divergence lower bound:
`Q_n * √(2π n) * C(n, ℓ_n) * 2^{-n} * exp (d_n^2 / (2n)) ≤ exp (D_∞(S_n ‖ Z_n))`. -/
theorem le_exp_toReal_maxDiv_obstruction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (h_law : ∀ i, P.map (X i) = obstructionMeasure) {n : ℕ} (hn : 1 ≤ n) :
    quantizedGaussianMassSum 0 1 n * Real.sqrt (2 * Real.pi * (n : ℝ)) *
        (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
        Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) ≤
      Real.exp (maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure 0 1 n)).toReal := by
  obtain ⟨heq, h1_le⟩ := maxDiv_obstruction_eq_ofReal h_indep hX h_law hn
  have hQ_pos := quantizedGaussianMassSum_pos (a := 0) zero_lt_one hn
  rw [heq, ENNReal.toReal_ofReal (Real.log_nonneg h1_le),
    Real.exp_log (zero_lt_one.trans_le h1_le)]
  have hle := mul_le_mul_of_nonneg_left (le_supRatioGamma_obstruction h_indep hX h_law hn)
    hQ_pos.le
  linarith [show quantizedGaussianMassSum 0 1 n *
      (Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
        (2 : ℝ) ^ (-(n : ℤ)) * Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ)))) =
    quantizedGaussianMassSum 0 1 n * Real.sqrt (2 * Real.pi * (n : ℝ)) *
      (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) *
      Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) by ring]

private lemma tendsto_even_central_binomial :
    Tendsto (fun m : ℕ ↦ Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) *
      (((2 * m).choose (obstructionHalfCount (2 * m))) : ℝ) *
      (2 : ℝ) ^ (-((2 * m : ℕ) : ℤ))) atTop (𝓝 2) := by
  have heq : ∀ᶠ m : ℕ in atTop,
      Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) *
          (((2 * m).choose (obstructionHalfCount (2 * m))) : ℝ) *
          (2 : ℝ) ^ (-((2 * m : ℕ) : ℤ)) =
        2 * Real.sqrt Real.pi * Stirling.stirlingSeq (2 * m) /
          (Stirling.stirlingSeq m) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsm_pos : 0 < Stirling.stirlingSeq m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact Stirling.stirlingSeq'_pos k
    have hhalf : obstructionHalfCount (2 * m) = m := by
      rw [obstructionHalfCount_def]; omega
    rw [hhalf]
    have hfac : (((2 * m).choose m : ℝ)) * ((m.factorial : ℝ) ^ 2) =
        ((2 * m).factorial : ℝ) := by
      have hn := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      rw [show 2 * m - m = m by omega] at hn
      exact_mod_cast (by simpa [sq, mul_assoc] using hn)
    have hst_m : (m.factorial : ℝ) = Stirling.stirlingSeq m *
        Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
      rw [mul_assoc, Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
    have hst_2m : ((2 * m).factorial : ℝ) = Stirling.stirlingSeq (2 * m) *
        (2 * Real.sqrt (m : ℝ)) *
        ((2 : ℝ) ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by
      have hraw : ((2 * m).factorial : ℝ) = Stirling.stirlingSeq (2 * m) *
          (Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) * (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)) := by
        rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
      have hsq4 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, show 2 * (2 * (m : ℝ)) = 2 ^ 2 * (m : ℝ) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hpow2 : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
          (2 : ℝ) ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow]
      rw [hraw, hsq4, hpow2]; ring
    have hsq_m : ((m.factorial : ℝ) ^ 2) =
        (Stirling.stirlingSeq m) ^ 2 * (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
      rw [hst_m, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2]
    have hchoose : (((2 * m).choose m : ℝ)) =
        Stirling.stirlingSeq (2 * m) * (2 : ℝ) ^ (2 * m) /
          ((Stirling.stirlingSeq m) ^ 2 * Real.sqrt (m : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      have cancel1 : (((2 * m).choose m : ℝ) *
          ((Stirling.stirlingSeq m) ^ 2 * Real.sqrt (m : ℝ))) *
          (2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) =
          (Stirling.stirlingSeq (2 * m) * (2 : ℝ) ^ (2 * m)) *
            (2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by
        calc (((2 * m).choose m : ℝ) *
              ((Stirling.stirlingSeq m) ^ 2 * Real.sqrt (m : ℝ))) *
              (2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m))
            = (((2 * m).choose m : ℝ)) * ((Stirling.stirlingSeq m) ^ 2 *
                (2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))) *
                ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by ring
          _ = (((2 * m).choose m : ℝ)) * ((m.factorial : ℝ) ^ 2) := by
                rw [Real.mul_self_sqrt hm_pos.le, ← hsq_m]
          _ = ((2 * m).factorial : ℝ) := hfac
          _ = (Stirling.stirlingSeq (2 * m) * (2 : ℝ) ^ (2 * m)) *
                (2 * Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ (2 * m)) := by
                rw [hst_2m]; ring
      exact mul_right_cancel₀ (by positivity) cancel1
    have hsqrt_2pi : Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) =
        2 * Real.sqrt Real.pi * Real.sqrt (m : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        show 2 * Real.pi * (2 * (m : ℝ)) = (2 ^ 2 * Real.pi) * (m : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [hsqrt_2pi, hchoose, zpow_neg, zpow_natCast]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    have hsqm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    field_simp [hsm_pos.ne', hpow_pos.ne', hsqm_pos.ne']
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have h2m : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (2 * m)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.const_mul_atTop' two_pos)
  have hpi_ne : (Real.sqrt Real.pi) ^ 2 ≠ 0 := by positivity
  have hlim : 2 * Real.sqrt Real.pi * Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 2 := by
    rw [sq, mul_assoc]; exact mul_div_cancel_right₀ 2 (by positivity)
  have hraw : Tendsto (fun m : ℕ ↦
      2 * Real.sqrt Real.pi * Stirling.stirlingSeq (2 * m) /
        (Stirling.stirlingSeq m) ^ 2) atTop
      (𝓝 (2 * Real.sqrt Real.pi * Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2)) :=
    (h2m.const_mul (2 * Real.sqrt Real.pi)).div
      (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2) hpi_ne
  rwa [hlim] at hraw

private lemma tendsto_odd_central_binomial :
    Tendsto (fun m : ℕ ↦ Real.sqrt (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ)) *
      (((2 * m + 1).choose (obstructionHalfCount (2 * m + 1))) : ℝ) *
      (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℤ)))) atTop (𝓝 2) := by
  let fEven : ℕ → ℝ := fun m ↦ Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) *
    (((2 * m).choose (obstructionHalfCount (2 * m))) : ℝ) *
    (2 : ℝ) ^ (-(((2 * m : ℕ) : ℤ)))
  have heq : ∀ᶠ m : ℕ in atTop,
      Real.sqrt (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ)) *
          (((2 * m + 1).choose (obstructionHalfCount (2 * m + 1))) : ℝ) *
          (2 : ℝ) ^ (-(((2 * m + 1 : ℕ) : ℤ))) =
        fEven m * (Real.sqrt (1 + 1 / (2 * (m : ℝ))) *
          ((2 - 1 / ((m : ℝ) + 1)) / 2)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hhalf_e : obstructionHalfCount (2 * m) = m := by
      rw [obstructionHalfCount_def]; omega
    have hhalf_o : obstructionHalfCount (2 * m + 1) = m + 1 := by
      rw [obstructionHalfCount_def]; omega
    have hchoose_rel : (((2 * m + 1).choose (m + 1) : ℝ)) =
        (((2 * m).choose m : ℝ)) * ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m + 1)
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      rw [show 2 * m + 1 - (m + 1) = m by omega, Nat.factorial_succ m,
        Nat.factorial_succ (2 * m)] at h1
      rw [show 2 * m - m = m by omega] at h2
      have h1R : (((2 * m + 1).choose (m + 1) : ℝ)) * ((m : ℝ) + 1) *
          ((m.factorial : ℝ) * (m.factorial : ℝ)) =
          (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
        have hc :
            (((2 * m + 1).choose (m + 1) * ((m + 1) * m.factorial) * m.factorial : ℕ) : ℝ) =
              (((2 * m + 1) * (2 * m).factorial : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at hc; linarith
      have h2R : (((2 * m).choose m : ℝ)) * ((m.factorial : ℝ) * (m.factorial : ℝ)) =
          ((2 * m).factorial : ℝ) := by
        have hc : (((2 * m).choose m * m.factorial * m.factorial : ℕ) : ℝ) =
            ((2 * m).factorial : ℝ) := by exact_mod_cast h2
        push_cast at hc; linarith
      have hfac_ne : (m.factorial : ℝ) * (m.factorial : ℝ) ≠ 0 := by positivity
      have hlin : (((2 * m + 1).choose (m + 1) : ℝ)) * ((m : ℝ) + 1) =
          (((2 * m).choose m : ℝ)) * (2 * (m : ℝ) + 1) := by
        apply mul_right_cancel₀ hfac_ne
        calc (((2 * m + 1).choose (m + 1) : ℝ)) * ((m : ℝ) + 1) *
              ((m.factorial : ℝ) * (m.factorial : ℝ))
            = (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := h1R
          _ = (2 * (m : ℝ) + 1) *
              ((((2 * m).choose m : ℝ)) * ((m.factorial : ℝ) * (m.factorial : ℝ))) := by
                rw [← h2R]
          _ = (((2 * m).choose m : ℝ)) * (2 * (m : ℝ) + 1) *
              ((m.factorial : ℝ) * (m.factorial : ℝ)) := by ring
      rw [← mul_div_assoc, eq_div_iff (by positivity : (m : ℝ) + 1 ≠ 0)]
      exact hlin
    have hsqrt_rel : Real.sqrt (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ)) =
        Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) *
          Real.sqrt (1 + 1 / (2 * (m : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; push_cast; field_simp [hm_pos.ne']
    have hzpow_rel : (2 : ℝ) ^ (-(2 * (m : ℤ) + 1)) =
        (2 : ℝ) ^ (-(2 * (m : ℤ))) * (1 / 2) := by
      rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg_one, one_div]
    have hfrac : (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * (1 / 2) =
        (2 - 1 / ((m : ℝ) + 1)) / 2 := by
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
    dsimp [fEven]
    rw [hhalf_e, hhalf_o, hsqrt_rel, hchoose_rel]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hzpow_rel]
    calc Real.sqrt (2 * Real.pi * (2 * (m : ℝ))) *
          Real.sqrt (1 + 1 / (2 * (m : ℝ))) *
          ((((2 * m).choose m : ℝ)) * ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1))) *
          ((2 : ℝ) ^ (-(2 * (m : ℤ))) * (1 / 2))
        = (Real.sqrt (2 * Real.pi * (2 * (m : ℝ))) * (((2 * m).choose m : ℝ)) *
            (2 : ℝ) ^ (-(2 * (m : ℤ)))) *
            (Real.sqrt (1 + 1 / (2 * (m : ℝ))) *
              ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * (1 / 2))) := by ring
      _ = _ := by rw [hfrac]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hinv1 : Tendsto (fun m : ℕ ↦ 1 / (2 * (m : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hinv2 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt1 : Tendsto (fun m : ℕ ↦ Real.sqrt (1 + 1 / (2 * (m : ℝ)))) atTop (𝓝 1) := by
    have h0 := (Real.continuous_sqrt.tendsto (1 + 0)).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add hinv1)
    rwa [add_zero, Real.sqrt_one] at h0
  have hrat1 : Tendsto (fun m : ℕ ↦ (2 - 1 / ((m : ℝ) + 1)) / 2) atTop (𝓝 1) := by
    have h0 := ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv2).div_const (2 : ℝ)
    rwa [sub_zero, div_self two_ne_zero] at h0
  have hprod : Tendsto (fun m : ℕ ↦ fEven m *
      (Real.sqrt (1 + 1 / (2 * (m : ℝ))) * ((2 - 1 / ((m : ℝ) + 1)) / 2)))
      atTop (𝓝 (2 * (1 * 1))) :=
    tendsto_even_central_binomial.mul (hsqrt1.mul hrat1)
  rwa [mul_one, mul_one] at hprod

/-- Central binomial Stirling asymptotic
`√(2π n) * C(n, ℓ_n) * 2^{-n} → 2` as `n → ∞`. -/
theorem tendsto_sqrt_two_pi_mul_choose_halfCount :
    Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.pi * (n : ℝ)) *
      (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp tendsto_even_central_binomial ε hε
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp tendsto_odd_central_binomial ε hε
  refine ⟨2 * max M₁ M₂ + 2, fun n hn ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq]
    exact hM₁ (n / 2) (by omega)
  · have hn_eq : n = 2 * (n / 2) + 1 := by omega
    rw [hn_eq]
    exact hM₂ (n / 2) (by omega)

/-- Asymptotic evaluation
`lim_{n → ∞} Q_n * √(2π n) * C(n, ℓ_n) * 2^{-n} * exp (d_n^2 / (2n)) = 2`. -/
theorem tendsto_obstruction_lower_bound_two :
    Tendsto (fun n : ℕ ↦ quantizedGaussianMassSum 0 1 n *
      Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
      (2 : ℝ) ^ (-(n : ℤ)) * Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))))
      atTop (𝓝 2) := by
  have hd_zero : Tendsto (fun n : ℕ ↦ (obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hd_le : (obstructionParityD n : ℝ) ≤ 1 := by
      rw [obstructionParityD_def]; exact_mod_cast (by omega : n % 2 ≤ 1)
    have hd_sq : (obstructionParityD n : ℝ) ^ 2 ≤ 1 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (obstructionParityD n)]
    exact div_le_div_of_nonneg_right hd_sq (by positivity)
  have hexp_one : Tendsto (fun n : ℕ ↦
      Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ)))) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp hd_zero
  have hQ := tendsto_quantizedGaussianMassSum_one 0 zero_lt_one
  have hprod := (hQ.mul tendsto_sqrt_two_pi_mul_choose_halfCount).mul hexp_one
  refine (hprod.congr fun n ↦ ?_).trans_eq (by norm_num)
  ring

/-- Unconditional extended-real limit inferior bound
`2 ≤ liminf (fun n ↦ ENNReal.ofReal (supRatioGamma P X 0 1 n)) atTop`. -/
theorem two_le_liminf_ofReal_supRatioGamma_obstruction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (h_law : ∀ i, P.map (X i) = obstructionMeasure) :
    (2 : ℝ≥0∞) ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (supRatioGamma P X 0 1 n)) atTop := by
  let g : ℕ → ℝ := fun n ↦ Real.sqrt (2 * Real.pi * (n : ℝ)) *
    (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
  have hg : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (g n)) atTop (𝓝 (2 : ℝ≥0∞)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.continuous_ofReal.tendsto 2).comp tendsto_sqrt_two_pi_mul_choose_halfCount
  rw [← hg.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) :=
    Real.one_le_exp (by positivity)
  exact (le_mul_of_one_le_right (by dsimp [g]; positivity) h1).trans
    (le_supRatioGamma_obstruction h_indep hX h_law hn)

/-- Real-valued limit inferior bound `2 ≤ liminf (supRatioGamma P X 0 1) atTop` when
`supRatioGamma P X 0 1` is cobounded under `(· ≥ ·)` along `atTop`. -/
theorem two_le_liminf_supRatioGamma_obstruction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (h_law : ∀ i, P.map (X i) = obstructionMeasure)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (supRatioGamma P X 0 1)) :
    2 ≤ liminf (supRatioGamma P X 0 1) atTop := by
  let g : ℕ → ℝ := fun n ↦ Real.sqrt (2 * Real.pi * (n : ℝ)) *
    (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
  have hbdd_g : IsBoundedUnder (· ≥ ·) atTop g :=
    tendsto_sqrt_two_pi_mul_choose_halfCount.isBoundedUnder_ge
  rw [← (tendsto_sqrt_two_pi_mul_choose_halfCount : Tendsto g atTop (𝓝 2)).liminf_eq]
  refine liminf_le_liminf ?_ hbdd_g hcobdd
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : 1 ≤ Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ))) :=
    Real.one_le_exp (by positivity)
  have hg_nonneg : 0 ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) *
      (n.choose (obstructionHalfCount n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  exact (le_mul_of_one_le_right hg_nonneg h1).trans
    (le_supRatioGamma_obstruction h_indep hX h_law hn)

/-- Asymptotic max-divergence lower bound `log 2 ≤ liminf_{n → ∞} D_∞(S_n ‖ Z_n)` for any
i.i.d. sequence with marginal law `obstructionMeasure`. -/
theorem ofReal_log_two_le_liminf_maxDiv_obstruction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) (h_law : ∀ i, P.map (X i) = obstructionMeasure) :
    ENNReal.ofReal (Real.log 2) ≤
      liminf (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure 0 1 n))
        atTop := by
  let B : ℕ → ℝ := fun n ↦ quantizedGaussianMassSum 0 1 n *
    Real.sqrt (2 * Real.pi * (n : ℝ)) * (n.choose (obstructionHalfCount n) : ℝ) *
    (2 : ℝ) ^ (-(n : ℤ)) * Real.exp ((obstructionParityD n : ℝ) ^ 2 / (2 * (n : ℝ)))
  have hlog : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log (B n))) atTop
      (𝓝 (ENNReal.ofReal (Real.log 2))) :=
    (ENNReal.continuous_ofReal.tendsto (Real.log 2)).comp
      ((Real.continuousAt_log two_ne_zero).tendsto.comp tendsto_obstruction_lower_bound_two)
  rw [← hlog.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨heq, _⟩ := maxDiv_obstruction_eq_ofReal h_indep hX h_law hn
  have hQ_pos := quantizedGaussianMassSum_pos (a := 0) zero_lt_one hn
  have hchos_pos : (0 : ℝ) < (n.choose (obstructionHalfCount n) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (obstructionHalfCount_le n))
  have hB_pos : 0 < B n := by dsimp [B]; positivity
  have hB_le : B n ≤ quantizedGaussianMassSum 0 1 n * supRatioGamma P X 0 1 n := by
    have hle := mul_le_mul_of_nonneg_left (le_supRatioGamma_obstruction h_indep hX h_law hn)
      hQ_pos.le
    dsimp [B]; linarith
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log hB_pos hB_le)

/-! ### 3. Canonical I.I.D. Realization and Full Obstruction Theorem (`thm:obstruction`) -/

/-- Infinite product probability measure `⨂_{i : ℕ} obstructionMeasure` on `ℕ → ℝ`. -/
def obstructionIIDMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ obstructionMeasure)

/-- Definitional unfolding of `obstructionIIDMeasure`. -/
theorem obstructionIIDMeasure_def :
    obstructionIIDMeasure = Measure.infinitePi (fun _ : ℕ ↦ obstructionMeasure) := by rfl

/-- Coordinate random variables `X_i(ω) = ω i` on `ℕ → ℝ`. -/
def obstructionCoord (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

/-- Definitional unfolding of `obstructionCoord`. -/
theorem obstructionCoord_def (i : ℕ) (ω : ℕ → ℝ) : obstructionCoord i ω = ω i := by rfl

/-- `obstructionIIDMeasure` is a probability measure on `ℕ → ℝ`. -/
theorem isProbabilityMeasure_obstructionIIDMeasure :
    IsProbabilityMeasure obstructionIIDMeasure := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  rw [obstructionIIDMeasure_def]
  infer_instance

/-- Mutual independence of the coordinate projections `obstructionCoord` under
`obstructionIIDMeasure`. -/
theorem iIndepFun_obstructionCoord :
    iIndepFun obstructionCoord obstructionIIDMeasure := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  rw [obstructionIIDMeasure_def, show obstructionCoord = fun i (ω : ℕ → ℝ) ↦ id (ω i) from rfl]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ obstructionMeasure) (fun _ ↦ measurable_id)

/-- Marginal distribution `obstructionIIDMeasure.map (obstructionCoord i) = obstructionMeasure`.
-/
theorem map_obstructionCoord (i : ℕ) :
    obstructionIIDMeasure.map (obstructionCoord i) = obstructionMeasure := by
  have : IsProbabilityMeasure obstructionMeasure := isProbabilityMeasure_obstructionMeasure
  rw [obstructionIIDMeasure_def, show obstructionCoord i = fun ω : ℕ → ℝ ↦ ω i from rfl]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ obstructionMeasure) i

/-- Full infinite-order Rényi CLT obstruction: there exist a probability space `(Ω, P)`, an i.i.d.
sequence `X : ℕ → Ω → ℝ` with symmetric lattice marginal `μ` of mean `0`, variance `1`, and
maximal span `1` such that `L(t) < exp (t^2 / 2)` for every `t ≠ 0`,
`lim_{A(t) → 0} |A''(t)| = 0`, yet the uniform-separation modulus supremum equals `1` for all
`η ∈ (0, π)` and `δ > 0` (`¬ CondUS μ 1`), and
`liminf_{n → ∞} D_∞(S_n ‖ Z_n) ≥ log 2`. -/
theorem thm_obstruction :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (X : ℕ → Ω → ℝ) (μ : Measure ℝ),
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure μ ∧
      iIndepFun X P ∧
      (∀ i : ℕ, Measurable (X i)) ∧
      (∀ i : ℕ, P.map (X i) = μ) ∧
      μ.map Neg.neg = μ ∧
      ∫ x : ℝ, x ∂μ = 0 ∧
      ∫ x : ℝ, x ^ 2 ∂μ = 1 ∧
      Var[id; μ] = 1 ∧
      IsMaximalLatticeSpan μ 0 1 ∧
      (∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) ∧
      (∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (t ^ 2 / 2)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ,
        laplaceDefectA μ t ≤ δ → |iteratedDeriv 2 (laplaceDefectA μ) t| ≤ ε) ∧
      ¬ CondUS μ 1 ∧
      (∀ η ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ δ > 0,
        sSup {r : ℝ | ∃ t u : ℝ, laplaceDefectA μ t ≤ δ ∧ η ≤ |u| ∧ |u| ≤ Real.pi ∧
          r = ‖complexMGF id μ ((t : ℂ) + (u : ℂ) * Complex.I)‖ / mgf id μ t} = 1) ∧
      ENNReal.ofReal (Real.log 2) ≤
        liminf (fun n : ℕ ↦ maxDiv (normalizedSumLaw P X n) (quantizedGaussianMeasure 0 1 n))
          atTop := by
  have hmeas : ∀ i : ℕ, Measurable (obstructionCoord i) := fun i ↦ by
    rw [show obstructionCoord i = fun ω : ℕ → ℝ ↦ ω i from funext (obstructionCoord_def i)]
    exact measurable_pi_apply i
  refine ⟨ℕ → ℝ, inferInstance, obstructionIIDMeasure, obstructionCoord, obstructionMeasure,
    isProbabilityMeasure_obstructionIIDMeasure,
    isProbabilityMeasure_obstructionMeasure,
    iIndepFun_obstructionCoord,
    hmeas,
    map_obstructionCoord,
    obstructionMeasure_neg_map,
    integral_id_obstructionMeasure,
    integral_sq_obstructionMeasure,
    variance_id_obstructionMeasure,
    isMaximalLatticeSpan_obstructionMeasure,
    integrable_exp_mul_obstructionMeasure,
    fun t ht ↦ mgf_obstructionMeasure_lt_exp_half_sq ht,
    obstruction_strong_curvature,
    not_condUS_obstructionMeasure,
    fun η hη δ hδ ↦ sSup_obstructionTiltedRatioSet_eq_one hη hδ,
    ofReal_log_two_le_liminf_maxDiv_obstruction iIndepFun_obstructionCoord
      (fun i ↦ (hmeas i).aemeasurable) map_obstructionCoord⟩

end Papers.arxiv_2608_16144

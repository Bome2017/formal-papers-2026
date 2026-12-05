module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh Chau Le, Thi My Kieu Tran, "A phase
   field model of coupled crack and dislocations: emission, blunting, and the necessity of
   dissipative toughening", arXiv:2608.04781 (v1), https://arxiv.org/abs/2608.04781v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04781.VariationalModel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Slip-Chord Potential and Convex Duality

Formalization of the one-dimensional slip-chord potential $Q(s) = \int_0^s \tau(s')\,ds'$,
micro-stress $q(s) = Q(s) - c$, oscillation $\mathrm{osc}_{[0,L]} Q$, integration by parts,
and the three boundary-condition duality equivalences (i)–(iii) from Section 3.2 and Appendix A of
`arXiv:2608.04781v1` (`PCD_F.tex`) under standard Lean axioms.

## Source correspondence (`PCD_F.tex`)

- `\label{sec:crit-dual}`, `\eqref{eq:Q}`, `\eqref{eq:qcond}`: `slipLine`, `chordStress`,
  `chordPotential`, `microStress`, `chordOsc`, `microStress_midpoint_le`,
  `exists_microStress_le_iff_chordOsc`, `pinnedPinned_duality_iff`,
  `exists_microStress_pinnedFree_iff`, `pinnedFree_duality_iff`,
  `exists_microStress_freeFree_iff`, `freeFree_duality_iff`.
- `\label{app:duality}`, `\eqref{eq:1dcrit}`, `\eqref{eq:ibp}`: `chord_ibp_hasDerivWithinAt`,
  `chord_ibp_ac`, `chord_ibp_contDiff`, `exists_c1_pinnedPinned_work_near_half_osc`,
  `isLUB_pinnedPinned_work_c1`, `exists_c1_pinnedFree_work_near_tail`, `isLUB_pinnedFree_work_c1`,
  `freeFree_threshold_vanishes_of_integral_ne_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2608_04781

/-! ### 1. Characteristic Lines, Potential $Q$, and Oscillation (`\eqref{eq:Q}`) -/

section ChordCoordinatesAndOscillation

/-- Characteristic slip line $\mathbf{x}(s) = \mathbf{x}_0 + s \mathbf{s}(\varphi)$ parametrized
by arclength $s$ along the slip direction $\mathbf{s}(\varphi)$. -/
noncomputable def slipLine (x₀ : EuclideanSpace ℝ (Fin 2)) (φ s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  x₀ + s • slipDir φ

lemma slipLine_def (x₀ : EuclideanSpace ℝ (Fin 2)) (φ s : ℝ) :
    slipLine x₀ φ s = x₀ + s • slipDir φ := by rw [slipLine]

@[simp, grind =]
lemma slipLine_zero (x₀ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) : slipLine x₀ φ 0 = x₀ := by
  simp [slipLine_def]

/-- Resolved shear stress restricted to the characteristic slip line $\mathbf{x}(s)$. -/
noncomputable def chordStress (x₀ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ)
    (τ : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ) : ℝ :=
  τ (slipLine x₀ φ s)

lemma chordStress_def (x₀ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ)
    (τ : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ) :
    chordStress x₀ φ τ s = τ (slipLine x₀ φ s) := by rw [chordStress]

/-- Antiderivative $Q(s) = \int_0^s \tau(s')\,ds'$ along a slip chord (`\eqref{eq:Q}`). -/
noncomputable def chordPotential (τ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ s' in (0 : ℝ)..s, τ s'

lemma chordPotential_def (τ : ℝ → ℝ) (s : ℝ) :
    chordPotential τ s = ∫ s' in (0 : ℝ)..s, τ s' := by rw [chordPotential]

@[simp, grind =]
lemma chordPotential_zero (τ : ℝ → ℝ) : chordPotential τ 0 = 0 := by simp [chordPotential_def]

/-- Micro-stress field $q(s) = Q(s) - c$ (`\eqref{eq:qcond}`). -/
noncomputable def microStress (τ : ℝ → ℝ) (c s : ℝ) : ℝ := chordPotential τ s - c

lemma microStress_def (τ : ℝ → ℝ) (c s : ℝ) :
    microStress τ c s = chordPotential τ s - c := by rw [microStress]

/-- Oscillation $\mathrm{osc}_{[0,L]} Q = \sup_{[0,L]} Q - \inf_{[0,L]} Q$. -/
noncomputable def chordOsc (Q : ℝ → ℝ) (L : ℝ) : ℝ := sSup (Q '' Icc 0 L) - sInf (Q '' Icc 0 L)

lemma chordOsc_def (Q : ℝ → ℝ) (L : ℝ) :
    chordOsc Q L = sSup (Q '' Icc 0 L) - sInf (Q '' Icc 0 L) := by rw [chordOsc]

/-- Tail-integral identity $Q(s) - Q(L) = -\int_s^L \tau(s')\,ds'$. -/
theorem chordPotential_sub_end {τ : ℝ → ℝ} {L s : ℝ}
    (hτ : ContinuousOn τ (Icc 0 L)) (hs : s ∈ Icc 0 L) :
    chordPotential τ s - chordPotential τ L = -∫ u in s..L, τ u := by
  have his := (hτ.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hsl := (hτ.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc (μ := volume) hs.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals his hsl
  rw [chordPotential_def, chordPotential_def]; linarith

/-- Continuity of $Q(s) = \int_0^s \tau(s')\,ds'$ on $[0, L]$. -/
theorem continuousOn_chordPotential {τ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L)) : ContinuousOn (chordPotential τ) (Icc 0 L) := by
  have hint : IntegrableOn τ (uIcc 0 L) volume := by rw [uIcc_of_le hL]; exact hτ.integrableOn_Icc
  rw [show chordPotential τ = fun x ↦ ∫ t in (0 : ℝ)..x, τ t from funext (chordPotential_def τ)]
  simpa only [uIcc_of_le hL] using intervalIntegral.continuousOn_primitive_interval hint

/-- On $(0, L)$, the chord potential $Q$ has derivative $\tau(s)$. -/
theorem hasDerivAt_chordPotential {τ : ℝ → ℝ} {L s : ℝ}
    (hτ : ContinuousOn τ (Icc 0 L)) (hs : s ∈ Ioo 0 L) :
    HasDerivAt (chordPotential τ) (τ s) s := by
  have hi :=
    (hτ.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc (μ := volume) hs.1.le
  have hnhds : Icc 0 L ∈ nhds s := Icc_mem_nhds hs.1 hs.2
  have hsm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
    (hτ.aestronglyMeasurable (μ := volume) measurableSet_Icc) hnhds
  exact intervalIntegral.integral_hasDerivAt_right hi hsm (hτ.continuousAt hnhds)

/-- On $[0, L]$, `chordPotential τ` is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_chordPotential {τ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L)) : AbsolutelyContinuousOnInterval (chordPotential τ) 0 L := by
  rw [show chordPotential τ = fun x ↦ ∫ v in (0 : ℝ)..x, τ v from funext (chordPotential_def τ)]
  exact (hτ.intervalIntegrable_of_Icc hL).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc

/-- Attainment of the supremum and infimum of continuous $Q$ on $[0, L]$ at $s_-$ and $s_+$. -/
theorem chordOsc_eq_sub_extremizers {Q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hQ : ContinuousOn Q (Icc 0 L)) :
    ∃ smin ∈ Icc 0 L, ∃ smax ∈ Icc 0 L,
      IsMinOn Q (Icc 0 L) smin ∧ IsMaxOn Q (Icc 0 L) smax ∧
      sInf (Q '' Icc 0 L) = Q smin ∧ sSup (Q '' Icc 0 L) = Q smax ∧
      chordOsc Q L = Q smax - Q smin := by
  have hne : (Icc (0 : ℝ) L).Nonempty := ⟨0, left_mem_Icc.mpr hL⟩
  obtain ⟨smin, hsmin_mem, hsmin⟩ := isCompact_Icc.exists_isMinOn hne hQ
  obtain ⟨smax, hsmax_mem, hsmax⟩ := isCompact_Icc.exists_isMaxOn hne hQ
  have hsup : sSup (Q '' Icc 0 L) = Q smax := le_antisymm
    (csSup_le (hne.image Q) (by rintro y ⟨s, hs, rfl⟩; exact hsmax hs))
    (le_csSup ⟨Q smax, by rintro y ⟨s, hs, rfl⟩; exact hsmax hs⟩ ⟨smax, hsmax_mem, rfl⟩)
  have hinf : sInf (Q '' Icc 0 L) = Q smin := le_antisymm
    (csInf_le ⟨Q smin, by rintro y ⟨s, hs, rfl⟩; exact hsmin hs⟩ ⟨smin, hsmin_mem, rfl⟩)
    (le_csInf (hne.image Q) (by rintro y ⟨s, hs, rfl⟩; exact hsmin hs))
  refine ⟨smin, hsmin_mem, smax, hsmax_mem, hsmin, hsmax, hinf, hsup, ?_⟩
  rw [chordOsc_def, hsup, hinf]

/-- Nonnegativity of `chordOsc Q L` for continuous $Q$ on $[0, L]$. -/
theorem chordOsc_nonneg {Q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hQ : ContinuousOn Q (Icc 0 L)) :
    0 ≤ chordOsc Q L := by
  obtain ⟨_, _, _, hsmax_mem, hsmin, _, _, _, hosc⟩ := chordOsc_eq_sub_extremizers hL hQ
  rw [hosc]; exact sub_nonneg.mpr (hsmin hsmax_mem)

/-- Pairwise bound $|Q(s_1) - Q(s_2)| \le \mathrm{osc}_{[0,L]} Q$. -/
theorem abs_sub_le_chordOsc {Q : ℝ → ℝ} {L s₁ s₂ : ℝ} (hL : 0 ≤ L)
    (hQ : ContinuousOn Q (Icc 0 L)) (hs₁ : s₁ ∈ Icc 0 L) (hs₂ : s₂ ∈ Icc 0 L) :
    |Q s₁ - Q s₂| ≤ chordOsc Q L := by
  obtain ⟨smin, _, smax, _, hsmin, hsmax, _, _, hosc⟩ := chordOsc_eq_sub_extremizers hL hQ
  have h1 : Q s₁ ≤ Q smax := hsmax hs₁; have h2 : Q smin ≤ Q s₂ := hsmin hs₂
  have h3 : Q s₂ ≤ Q smax := hsmax hs₂; have h4 : Q smin ≤ Q s₁ := hsmin hs₁
  rw [hosc, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

/-- Upper bound on `chordOsc Q L` from a uniform pairwise difference bound. -/
theorem chordOsc_le_of_forall_abs_sub {Q : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hQ : ContinuousOn Q (Icc 0 L))
    (hM : ∀ s₁ ∈ Icc 0 L, ∀ s₂ ∈ Icc 0 L, |Q s₁ - Q s₂| ≤ M) : chordOsc Q L ≤ M := by
  obtain ⟨_, hsmin_mem, _, hsmax_mem, _, _, _, _, hosc⟩ := chordOsc_eq_sub_extremizers hL hQ
  rw [hosc]; exact (le_abs_self _).trans (hM _ hsmax_mem _ hsmin_mem)

end ChordCoordinatesAndOscillation

/-! ### 2. Integration by Parts and Smooth Trial Functions (`\eqref{eq:ibp}`) -/

section IntegrationByPartsAndTrials

/-- One-dimensional integration by parts (`\eqref{eq:ibp}`) for `HasDerivWithinAt` trials. -/
theorem chord_ibp_hasDerivWithinAt {τ v v' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L))
    (hv : ∀ s ∈ Icc 0 L, HasDerivWithinAt v (v' s) (Icc 0 L) s)
    (hv' : IntervalIntegrable v' volume 0 L) (c : ℝ) :
    ∫ s in (0 : ℝ)..L, τ s * v s =
      (chordPotential τ L - c) * v L - (chordPotential τ 0 - c) * v 0 -
        ∫ s in (0 : ℝ)..L, (chordPotential τ s - c) * v' s := by
  rcases eq_or_lt_of_le hL with rfl | _
  · simp
  have hQcont : ContinuousOn (fun s ↦ chordPotential τ s - c) [[(0 : ℝ), L]] := by
    rw [uIcc_of_le hL]; exact (continuousOn_chordPotential hL hτ).sub continuousOn_const
  have hvcont : ContinuousOn v [[(0 : ℝ), L]] := by
    rw [uIcc_of_le hL]; exact fun s hs ↦ (hv s hs).continuousWithinAt
  have hQderiv : ∀ s ∈ Ioo (min 0 L) (max 0 L),
      HasDerivWithinAt (fun x ↦ chordPotential τ x - c) (τ s) (Ioi s) s := fun s hs ↦ by
    rw [min_eq_left hL, max_eq_right hL] at hs
    exact ((hasDerivAt_chordPotential hτ hs).sub_const c).hasDerivWithinAt
  have hvderiv : ∀ s ∈ Ioo (min 0 L) (max 0 L), HasDerivWithinAt v (v' s) (Ioi s) s :=
    fun s hs ↦ by
      rw [min_eq_left hL, max_eq_right hL] at hs
      exact ((hv s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hQcont hvcont hQderiv hvderiv (hτ.intervalIntegrable_of_Icc hL) hv'
  linarith

/-- One-dimensional integration by parts (`\eqref{eq:ibp}`) for AC trial slips on $[0, L]$. -/
theorem chord_ibp_ac {τ v : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hτ : ContinuousOn τ (Icc 0 L))
    (hv : AbsolutelyContinuousOnInterval v 0 L) (c : ℝ) :
    ∫ s in (0 : ℝ)..L, τ s * v s =
      (chordPotential τ L - c) * v L - (chordPotential τ 0 - c) * v 0 -
        ∫ s in (0 : ℝ)..L, (chordPotential τ s - c) * deriv v s := by
  rcases eq_or_lt_of_le hL with rfl | _
  · simp
  have hQac : AbsolutelyContinuousOnInterval (fun s ↦ chordPotential τ s - c) 0 L :=
    (absolutelyContinuousOnInterval_chordPotential hL hτ).sub
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hibp := hQac.integral_mul_deriv_eq_deriv_mul hv
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) L →
      deriv (fun x ↦ chordPotential τ x - c) s * v s = τ s * v s := by
    have hneq : ({0, L} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact (Set.toFinite {0, L}).measure_zero volume
    filter_upwards [hneq] with s hs_not hsI
    rw [uIoc_of_le hL] at hsI
    have hs_oo : s ∈ Ioo 0 L := ⟨hsI.1, lt_of_le_of_ne hsI.2 (fun h ↦ hs_not (by simp [h]))⟩
    rw [(hasDerivAt_chordPotential hτ hs_oo |>.sub_const c).deriv]
  rw [intervalIntegral.integral_congr_ae hae] at hibp; linarith

/-- Integration by parts (`\eqref{eq:ibp}`) specialized to $C^1$ trial functions $v$. -/
theorem chord_ibp_contDiff {τ v : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hτ : ContinuousOn τ (Icc 0 L))
    (hv : ContDiff ℝ 1 v) (c : ℝ) :
    ∫ s in (0 : ℝ)..L, τ s * v s =
      (chordPotential τ L - c) * v L - (chordPotential τ 0 - c) * v 0 -
        ∫ s in (0 : ℝ)..L, (chordPotential τ s - c) * deriv v s :=
  chord_ibp_ac hL hτ hv.contDiffOn.absolutelyContinuousOnInterval c

private def smoothBump (u : ℝ) : ℝ := max 0 (6 * u * (1 - u))

private lemma continuous_smoothBump : Continuous smoothBump := by
  rw [show smoothBump = fun u ↦ max 0 (6 * u * (1 - u)) from rfl]; fun_prop

private lemma smoothBump_nonneg (u : ℝ) : 0 ≤ smoothBump u := le_max_left _ _

private lemma smoothBump_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Ioo 0 1) :
    smoothBump u = 0 := by
  rw [smoothBump, max_eq_left_iff]; rw [mem_Ioo, not_and_or] at hu
  rcases hu with h0 | h1
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h0))
      (by linarith [le_of_not_gt h0])
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (by linarith [le_of_not_gt h1])) (by linarith [le_of_not_gt h1])

private lemma smoothBump_eq_on_Icc {u : ℝ} (hu : u ∈ Icc 0 1) :
    smoothBump u = 6 * u * (1 - u) := by
  rw [smoothBump, max_eq_right]
  exact mul_nonneg (mul_nonneg (by norm_num) hu.1) (by linarith [hu.2])

private lemma integral_smoothBump_unit : ∫ u in (0 : ℝ)..1, smoothBump u = 1 := by
  have hcongr : EqOn smoothBump (fun u : ℝ ↦ 6 * u - 6 * u ^ 2) [[(0 : ℝ), 1]] := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu; rw [smoothBump_eq_on_Icc hu]; ring
  have hd : ∀ u ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * u - 6 * u ^ 2) u := fun u _ ↦ by
    convert (((hasDerivAt_pow 2 u).const_mul 3).sub ((hasDerivAt_pow 3 u).const_mul 2)) using 1
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
  norm_num

private noncomputable def smoothStep (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, smoothBump u

private lemma smoothStep_hasDerivAt (t : ℝ) : HasDerivAt smoothStep (smoothBump t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_smoothBump.intervalIntegrable 0 t)
    (continuous_smoothBump.stronglyMeasurableAtFilter volume (nhds t))
    continuous_smoothBump.continuousAt

private lemma contDiff_one_smoothStep : ContDiff ℝ 1 smoothStep := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (smoothStep_hasDerivAt t).differentiableAt,
    by rw [show deriv smoothStep = smoothBump from funext fun t ↦ (smoothStep_hasDerivAt t).deriv]
       exact continuous_smoothBump⟩

private lemma smoothStep_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothStep t = 0 := by
  rw [smoothStep, intervalIntegral.integral_symm, neg_eq_zero,
    intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) _, intervalIntegral.integral_zero]
  filter_upwards with u hu; rw [uIoc_of_le ht] at hu
  exact smoothBump_eq_zero_of_not_mem_Ioo (fun h ↦ by linarith [h.1, hu.2])

private lemma smoothStep_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothStep t = 1 := by
  rw [smoothStep, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_smoothBump.intervalIntegrable 0 1)
    (continuous_smoothBump.intervalIntegrable 1 t), integral_smoothBump_unit]
  have hzero : ∫ u in (1 : ℝ)..t, smoothBump u = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    filter_upwards with u hu; rw [uIoc_of_le ht] at hu
    exact smoothBump_eq_zero_of_not_mem_Ioo (fun h ↦ by linarith [h.2, hu.1])
  rw [hzero, add_zero]

private lemma smoothStep_mem_Icc (t : ℝ) : smoothStep t ∈ Icc 0 1 := by
  rcases le_total t 0 with ht0 | ht0
  · rw [smoothStep_eq_zero_of_nonpos ht0]; norm_num
  rcases le_total 1 t with ht1 | ht1
  · rw [smoothStep_eq_one_of_one_le ht1]; norm_num
  refine ⟨intervalIntegral.integral_nonneg ht0 fun u _ ↦ smoothBump_nonneg u, ?_⟩
  rw [← integral_smoothBump_unit]
  exact intervalIntegral.integral_mono_interval (le_refl 0) ht0 ht1
    (Filter.Eventually.of_forall fun u ↦ smoothBump_nonneg u)
    (continuous_smoothBump.intervalIntegrable 0 1)

private noncomputable def shiftedStep (a d s : ℝ) : ℝ := smoothStep ((s - a) / d)

private lemma shiftedStep_hasDerivAt (a d s : ℝ) :
    HasDerivAt (shiftedStep a d) (smoothBump ((s - a) / d) / d) s := by
  have haff : HasDerivAt (fun x ↦ (x - a) / d) (1 / d) s := by
    simpa using ((hasDerivAt_id s).sub_const a).div_const d
  change HasDerivAt (fun x ↦ smoothStep ((x - a) / d)) (smoothBump ((s - a) / d) / d) s
  simpa only [Function.comp_def, mul_one_div] using
    (smoothStep_hasDerivAt ((s - a) / d)).comp s haff

private lemma contDiff_one_shiftedStep (a d : ℝ) : ContDiff ℝ 1 (shiftedStep a d) :=
  contDiff_one_smoothStep.comp ((contDiff_id.sub contDiff_const).div_const d)

private lemma shiftedStep_eq_zero_of_le {a d s : ℝ} (hd : 0 < d) (hs : s ≤ a) :
    shiftedStep a d s = 0 :=
  smoothStep_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hd.le)

private lemma shiftedStep_eq_one_of_le {a d s : ℝ} (hd : 0 < d) (hs : a + d ≤ s) :
    shiftedStep a d s = 1 :=
  smoothStep_eq_one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

private lemma deriv_shiftedStep_nonneg {a d s : ℝ} (hd : 0 < d) :
    0 ≤ deriv (shiftedStep a d) s := by
  rw [(shiftedStep_hasDerivAt a d s).deriv]; exact div_nonneg (smoothBump_nonneg _) hd.le

private lemma continuous_deriv_shiftedStep (a d : ℝ) : Continuous (deriv (shiftedStep a d)) := by
  rw [show deriv (shiftedStep a d) = fun s ↦ smoothBump ((s - a) / d) / d from
    funext fun s ↦ (shiftedStep_hasDerivAt a d s).deriv]
  exact (continuous_smoothBump.comp ((continuous_id.sub continuous_const).div_const d)).div_const d

private lemma deriv_shiftedStep_eq_zero_of_not_mem {a d s : ℝ} (hd : 0 < d)
    (hs : s ∉ Ioo a (a + d)) : deriv (shiftedStep a d) s = 0 := by
  rw [(shiftedStep_hasDerivAt a d s).deriv]
  have hnot : (s - a) / d ∉ Ioo 0 1 := fun h ↦ by
    apply hs; rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd] at h; exact ⟨by linarith, by linarith⟩
  rw [smoothBump_eq_zero_of_not_mem_Ioo hnot, zero_div]

private lemma integral_deriv_shiftedStep_unit {a d A B : ℝ} (hd : 0 < d) (hA : A ≤ a)
    (hB : a + d ≤ B) : ∫ s in A..B, deriv (shiftedStep a d) s = 1 := by
  have hderiv : ∀ s ∈ uIcc A B, HasDerivAt (shiftedStep a d) (deriv (shiftedStep a d) s) s :=
    fun s _ ↦ (shiftedStep_hasDerivAt a d s).differentiableAt.hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_deriv_shiftedStep a d).intervalIntegrable A B),
    shiftedStep_eq_one_of_le hd hB, shiftedStep_eq_zero_of_le hd hA, sub_zero]

private lemma abs_integral_mul_deriv_shiftedStep_sub_le {f : ℝ → ℝ} {L u δ ε : ℝ}
    (hδ : 0 < δ) (hu0 : 0 ≤ u - δ) (huL : u + δ ≤ L) (hf_cont : ContinuousOn f (Icc 0 L))
    (hf_close : ∀ s ∈ Icc (u - δ) (u + δ), |f s - f u| ≤ ε) :
    |(∫ s in (0 : ℝ)..L, f s * deriv (shiftedStep (u - δ) (2 * δ)) s) - f u| ≤ ε := by
  set a := u - δ; set d := 2 * δ; have hd : 0 < d := by positivity
  have had : a + d = u + δ := by dsimp only [a, d]; ring
  have hint_d := continuous_deriv_shiftedStep a d; have h0L : (0 : ℝ) ≤ L := by linarith
  have hi_p := (hf_cont.mul hint_d.continuousOn).intervalIntegrable_of_Icc (μ := volume) h0L
  have hsub : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ L →
      IntervalIntegrable (fun s ↦ f s * deriv (shiftedStep a d) s) volume x y :=
    fun hx hxy hy ↦ hi_p.mono_set (by
      rw [uIcc_of_le hxy, uIcc_of_le h0L]; exact Icc_subset_Icc hx hy)
  have hz : ∀ (A B : ℝ) (_ : A ≤ B) (hdis : ∀ s ∈ uIoc A B, s ∉ Ioo a (a + d)),
      ∫ s in A..B, f s * deriv (shiftedStep a d) s = 0 := fun A B _ hdis ↦ by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    filter_upwards with s hs; rw [deriv_shiftedStep_eq_zero_of_not_mem hd (hdis s hs), mul_zero]
  have hleft := hz 0 a hu0 (fun s hs h ↦ by rw [uIoc_of_le hu0] at hs; linarith [h.1, hs.2])
  have hright := hz (a + d) L (by linarith)
    (fun s hs h ↦ by rw [uIoc_of_le (by linarith : a + d ≤ L)] at hs; linarith [h.2, hs.1])
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (x := 0) (y := a) le_rfl hu0 (by linarith))
    (hsub (x := a) (y := L) hu0 (by linarith) le_rfl)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (x := a) (y := a + d) hu0 (by linarith) (by linarith))
    (hsub (x := a + d) (y := L) (by linarith) (by linarith) le_rfl)
  have hmid : ∫ s in (0 : ℝ)..L, f s * deriv (shiftedStep a d) s =
      ∫ s in a..(a + d), f s * deriv (shiftedStep a d) s := by linarith
  have hunit := integral_deriv_shiftedStep_unit hd (le_refl a) (le_refl (a + d))
  have hf_ad : ContinuousOn f (Icc a (a + d)) := hf_cont.mono (Icc_subset_Icc hu0 (by linarith))
  have hi_sub : IntervalIntegrable (fun s ↦ (f s - f u) * deriv (shiftedStep a d) s) volume
      a (a + d) :=
    ((hf_ad.sub continuousOn_const).mul hint_d.continuousOn).intervalIntegrable_of_Icc (by linarith)
  rw [show (∫ s in (0 : ℝ)..L, f s * deriv (shiftedStep a d) s) - f u =
      ∫ s in a..(a + d), (f s - f u) * deriv (shiftedStep a d) s by
    rw [hmid]
    nth_rw 1 [ ← show ∫ s in a..(a + d), f u * deriv (shiftedStep a d) s = f u by
      rw [intervalIntegral.integral_const_mul, hunit, mul_one] ]
    have hi1 : IntervalIntegrable
        (fun s ↦ f s * deriv (shiftedStep a d) s) volume a (a + d) :=
      (hf_ad.mul hint_d.continuousOn).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable
        (fun s ↦ f u * deriv (shiftedStep a d) s) volume a (a + d) :=
      (continuousOn_const.mul hint_d.continuousOn).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring]
  calc |∫ s in a..(a + d), (f s - f u) * deriv (shiftedStep a d) s|
      ≤ ∫ s in a..(a + d), |(f s - f u) * deriv (shiftedStep a d) s| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ s in a..(a + d), ε * deriv (shiftedStep a d) s := by
        refine intervalIntegral.integral_mono_on (by linarith) hi_sub.abs
          ((continuousOn_const.mul hint_d.continuousOn).intervalIntegrable_of_Icc (by linarith))
          fun s hs ↦ ?_
        rw [abs_mul, abs_of_nonneg (deriv_shiftedStep_nonneg hd)]
        exact mul_le_mul_of_nonneg_right (hf_close s (by rwa [← had])) (deriv_shiftedStep_nonneg hd)
    _ = ε := by rw [intervalIntegral.integral_const_mul, hunit, mul_one]

private noncomputable def c1BumpRaw (u : ℝ) : ℝ := smoothStep u * (1 - smoothStep u)

private lemma contDiff_one_c1BumpRaw : ContDiff ℝ 1 c1BumpRaw :=
  contDiff_one_smoothStep.mul (contDiff_const.sub contDiff_one_smoothStep)

private lemma c1BumpRaw_nonneg (u : ℝ) : 0 ≤ c1BumpRaw u :=
  mul_nonneg (smoothStep_mem_Icc u).1 (sub_nonneg.mpr (smoothStep_mem_Icc u).2)

private lemma c1BumpRaw_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Ioo 0 1) :
    c1BumpRaw u = 0 := by
  rw [c1BumpRaw]; rw [mem_Ioo, not_and_or] at hu
  rcases hu with h0 | h1
  · rw [smoothStep_eq_zero_of_nonpos (le_of_not_gt h0), zero_mul]
  · rw [smoothStep_eq_one_of_one_le (le_of_not_gt h1), sub_self, mul_zero]

private lemma integral_c1BumpRaw_pos : 0 < ∫ u in (0 : ℝ)..1, c1BumpRaw u := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (smoothStep 0) (smoothStep 1) := by
    rw [smoothStep_eq_zero_of_nonpos le_rfl, smoothStep_eq_one_of_one_le le_rfl]; norm_num
  obtain ⟨c, hc, hch⟩ := intermediate_value_Icc zero_le_one
    contDiff_one_smoothStep.continuous.continuousOn hmem
  refine intervalIntegral.integral_pos (by norm_num) contDiff_one_c1BumpRaw.continuous.continuousOn
    (fun u _ ↦ c1BumpRaw_nonneg u) ⟨c, hc, ?_⟩
  rw [c1BumpRaw, hch]; norm_num

/-- Normalized $C^1$ unit-integral bump function supported on $(0, 1)$. -/
noncomputable def c1Bump (u : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, c1BumpRaw x)⁻¹ * c1BumpRaw u

lemma contDiff_one_c1Bump : ContDiff ℝ 1 c1Bump := contDiff_const.mul contDiff_one_c1BumpRaw

lemma c1Bump_nonneg (u : ℝ) : 0 ≤ c1Bump u :=
  mul_nonneg (inv_nonneg.mpr integral_c1BumpRaw_pos.le) (c1BumpRaw_nonneg u)

lemma c1Bump_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Ioo 0 1) : c1Bump u = 0 := by
  rw [c1Bump, c1BumpRaw_eq_zero_of_not_mem_Ioo hu, mul_zero]

lemma integral_c1Bump_unit : ∫ u in (0 : ℝ)..1, c1Bump u = 1 := by
  rw [show c1Bump = fun u ↦ (∫ x in (0 : ℝ)..1, c1BumpRaw x)⁻¹ * c1BumpRaw u from rfl,
    intervalIntegral.integral_const_mul, inv_mul_cancel₀ integral_c1BumpRaw_pos.ne']

end IntegrationByPartsAndTrials

/-! ### 3. Dual Criterion and Sharpness for Cases (i)–(iii) -/

section OneDimDuality

private lemma abs_integral_mul_le_of_ibp_vanish {τ v : ℝ → ℝ} {L c qc : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L)) (hv : AbsolutelyContinuousOnInterval v 0 L)
    (h0 : (chordPotential τ 0 - c) * v 0 = 0) (hL_bd : (chordPotential τ L - c) * v L = 0)
    (hc : ∀ s ∈ Icc 0 L, |microStress τ c s| ≤ qc) :
    |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s| := by
  have hibp := chord_ibp_ac hL hτ hv c
  rw [hL_bd, h0, sub_zero, zero_sub] at hibp; rw [hibp, abs_neg]
  have hi_d := hv.intervalIntegrable_deriv
  have hi_p := hi_d.continuousOn_mul (by
    simpa [uIcc_of_le hL] using
      (continuousOn_chordPotential hL hτ).sub (continuousOn_const (c := c)))
  calc |∫ s in (0 : ℝ)..L, (chordPotential τ s - c) * deriv v s|
      ≤ ∫ s in (0 : ℝ)..L, |(chordPotential τ s - c) * deriv v s| :=
        intervalIntegral.abs_integral_le_integral_abs hL
    _ ≤ ∫ s in (0 : ℝ)..L, qc * |deriv v s| := by
        refine intervalIntegral.integral_mono_on hL hi_p.abs (hi_d.abs.const_mul qc) fun s hs ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [microStress_def] using hc s hs) (abs_nonneg _)
    _ = qc * ∫ s in (0 : ℝ)..L, |deriv v s| := intervalIntegral.integral_const_mul _ _

/-- Optimal midpoint constant $c^* = \frac{1}{2}(\max_{[0,L]} Q + \min_{[0,L]} Q)$ achieves
$|Q(s) - c^*| \le \frac{1}{2}\mathrm{osc}_{[0,L]} Q$ on $[0, L]$. -/
theorem microStress_midpoint_le {τ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    let cStar :=
      (1 / 2 : ℝ) * (sSup (chordPotential τ '' Icc 0 L) + sInf (chordPotential τ '' Icc 0 L))
    ∀ s ∈ Icc 0 L, |microStress τ cStar s| ≤ (1 / 2 : ℝ) * chordOsc (chordPotential τ) L := by
  intro cStar s hs
  obtain ⟨smin, _, smax, _, hsmin, hsmax, hinf, hsup, hosc⟩ :=
    chordOsc_eq_sub_extremizers hL (continuousOn_chordPotential hL hτ)
  have hcStar : cStar = (1 / 2 : ℝ) * (chordPotential τ smax + chordPotential τ smin) := by
    dsimp only [cStar]; rw [hsup, hinf]
  have hlo : chordPotential τ smin ≤ chordPotential τ s := hsmin hs
  have hhi : chordPotential τ s ≤ chordPotential τ smax := hsmax hs
  rw [microStress_def, hcStar, hosc, abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Case (i) multiplier characterization**: $\exists c,\, |Q - c| \le q_c$ on $[0, L]$ if and
only if $\mathrm{osc}_{[0,L]} Q \le 2 q_c$ (`\eqref{eq:qcond}` (i)). -/
theorem exists_microStress_le_iff_chordOsc {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∃ c : ℝ, ∀ s ∈ Icc 0 L, |microStress τ c s| ≤ qc) ↔
      chordOsc (chordPotential τ) L ≤ 2 * qc := by
  constructor
  · rintro ⟨c, hc⟩
    refine chordOsc_le_of_forall_abs_sub hL (continuousOn_chordPotential hL hτ)
      fun s₁ hs₁ s₂ hs₂ ↦ ?_
    have h1 := hc s₁ hs₁; have h2 := hc s₂ hs₂; rw [microStress_def] at h1 h2
    calc |chordPotential τ s₁ - chordPotential τ s₂|
        = |(chordPotential τ s₁ - c) - (chordPotential τ s₂ - c)| := by ring_nf
      _ ≤ |chordPotential τ s₁ - c| + |chordPotential τ s₂ - c| := abs_sub _ _
      _ ≤ 2 * qc := by linarith
  · intro hosc
    refine ⟨(1 / 2 : ℝ) *
      (sSup (chordPotential τ '' Icc 0 L) + sInf (chordPotential τ '' Icc 0 L)), fun s hs ↦ ?_⟩
    exact (microStress_midpoint_le hL hτ s hs).trans (by linarith)

/-- Forward IBP bound for pinned–pinned AC trial slips (`v 0 = 0`, `v L = 0`). -/
theorem abs_integral_mul_le_of_pinnedPinned_ac {τ v : ℝ → ℝ} {L c qc : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L)) (hv : AbsolutelyContinuousOnInterval v 0 L)
    (hv0 : v 0 = 0) (hvL : v L = 0) (hc : ∀ s ∈ Icc 0 L, |microStress τ c s| ≤ qc) :
    |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s| :=
  abs_integral_mul_le_of_ibp_vanish hL hτ hv (by rw [hv0, mul_zero]) (by rw [hvL, mul_zero]) hc

private lemma exists_interior_near {Q : ℝ → ℝ} {L s ε : ℝ} (hL : 0 < L)
    (hQ : ContinuousOn Q (Icc 0 L)) (hs : s ∈ Icc 0 L) (hε : 0 < ε) :
    ∃ u ∈ Ioo 0 L, |Q u - Q s| < ε := by
  have hc := hQ s hs; rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨d, hd, hQd⟩ := hc ε hε
  set r := min (d / 2) (L / 4); have hr : 0 < r := by positivity
  have hrL : r ≤ L / 4 := min_le_right _ _; have hrd : r ≤ d / 2 := min_le_left _ _
  refine ⟨if s < L / 2 then s + r else s - r, ?_, ?_⟩
  · split_ifs with h
    · exact ⟨by linarith [hs.1], by linarith⟩
    · have := le_of_not_gt h; exact ⟨by linarith, by linarith [hs.2]⟩
  · split_ifs with h
    · simpa only [Real.dist_eq] using hQd ⟨by linarith [hs.1], by linarith⟩
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]; linarith)
    · have := le_of_not_gt h
      simpa only [Real.dist_eq] using hQd ⟨by linarith, by linarith [hs.2]⟩
        (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr]; linarith)

private lemma shiftedStep_approx_at {F : ℝ → ℝ} {L u ε : ℝ} (_hL : 0 < L)
    (hF : ContinuousOn F (Icc 0 L)) (hu : u ∈ Ioo 0 L) (hε : 0 < ε) :
    ∃ δ₀ > 0, 0 < u - δ₀ ∧ u + δ₀ < L ∧ ∀ δ ∈ Ioo 0 δ₀,
      |(∫ s in (0 : ℝ)..L, F s * deriv (shiftedStep (u - δ) (2 * δ)) s) - F u| ≤ ε := by
  have hc := hF u (Ioo_subset_Icc_self hu); rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨d, hd, hFd⟩ := hc ε hε
  have hu0 : 0 < u := hu.1; have huL : 0 < L - u := sub_pos.mpr hu.2
  refine ⟨min (d / 2) (min (u / 2) ((L - u) / 2)), by positivity,
    by linarith [min_le_right (d / 2) (min (u / 2) ((L - u) / 2)),
      min_le_left (u / 2) ((L - u) / 2)],
    by linarith [min_le_right (d / 2) (min (u / 2) ((L - u) / 2)),
      min_le_right (u / 2) ((L - u) / 2)],
    fun δ hδ ↦ ?_⟩
  have hδu : δ < u / 2 := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδLu : δ < (L - u) / 2 := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδd : δ < d / 2 := hδ.2.trans_le (min_le_left _ _)
  refine abs_integral_mul_deriv_shiftedStep_sub_le hδ.1 (by linarith) (by linarith) hF
    fun s hs ↦ (hFd ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)).le

private lemma twoStep_trial_bv (L u w δ sg : ℝ) (hδ : 0 < δ) (hu0 : 0 < u - δ)
    (huw : u + δ < w - δ) (hwL : w + δ < L) (hsg : |sg| = 1) :
    let v : ℝ → ℝ := fun s ↦ (sg / 2 : ℝ) *
      (shiftedStep (u - δ) (2 * δ) s - shiftedStep (w - δ) (2 * δ) s)
    ContDiff ℝ 1 v ∧ v 0 = 0 ∧ v L = 0 ∧ (∫ s in (0 : ℝ)..L, |deriv v s| = 1) ∧
      (∀ s, deriv v s = (sg / 2 : ℝ) *
        (deriv (shiftedStep (u - δ) (2 * δ)) s - deriv (shiftedStep (w - δ) (2 * δ)) s)) := by
  intro v
  have hv_c1 : ContDiff ℝ 1 v :=
    contDiff_const.mul ((contDiff_one_shiftedStep _ _).sub (contDiff_one_shiftedStep _ _))
  have hv0 : v 0 = 0 := by
    dsimp only [v]
    rw [shiftedStep_eq_zero_of_le (by positivity) hu0.le,
      shiftedStep_eq_zero_of_le (by positivity) (by linarith), sub_self, mul_zero]
  have hvL : v L = 0 := by
    dsimp only [v]
    rw [shiftedStep_eq_one_of_le (by positivity) (by linarith),
      shiftedStep_eq_one_of_le (by positivity) (by linarith), sub_self, mul_zero]
  have hv_deriv : ∀ s, deriv v s = (sg / 2 : ℝ) *
      (deriv (shiftedStep (u - δ) (2 * δ)) s - deriv (shiftedStep (w - δ) (2 * δ)) s) := fun s ↦ by
    have h1 := shiftedStep_hasDerivAt (u - δ) (2 * δ) s
    have h2 := shiftedStep_hasDerivAt (w - δ) (2 * δ) s
    change deriv (fun y ↦ (sg / 2 : ℝ) *
      (shiftedStep (u - δ) (2 * δ) - shiftedStep (w - δ) (2 * δ)) y) s = _
    rw [((h1.sub h2).const_mul (sg / 2 : ℝ)).deriv, h1.deriv, h2.deriv]
  have hdisj : ∀ s, |deriv v s| = (1 / 2 : ℝ) *
      (deriv (shiftedStep (u - δ) (2 * δ)) s + deriv (shiftedStep (w - δ) (2 * δ)) s) := fun s ↦ by
    rw [hv_deriv s, abs_mul, abs_div, hsg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rcases le_or_gt s (u + δ) with _ | _
    · rw [deriv_shiftedStep_eq_zero_of_not_mem (a := w - δ) (by positivity)
        (fun h ↦ by linarith [h.1]), sub_zero, add_zero,
        abs_of_nonneg (deriv_shiftedStep_nonneg (by positivity))]
    · rw [deriv_shiftedStep_eq_zero_of_not_mem (a := u - δ) (by positivity)
        (fun h ↦ by linarith [h.2]), zero_sub, zero_add, abs_neg,
        abs_of_nonneg (deriv_shiftedStep_nonneg (by positivity))]
  have hbv : ∫ s in (0 : ℝ)..L, |deriv v s| = 1 := by
    rw [show (fun s ↦ |deriv v s|) = fun s ↦ (1 / 2 : ℝ) *
      (deriv (shiftedStep (u - δ) (2 * δ)) s + deriv (shiftedStep (w - δ) (2 * δ)) s) from
      funext hdisj, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((continuous_deriv_shiftedStep _ _).intervalIntegrable 0 L)
        ((continuous_deriv_shiftedStep _ _).intervalIntegrable 0 L),
      integral_deriv_shiftedStep_unit (a := u - δ) (d := 2 * δ)
        (by positivity) hu0.le (by linarith),
      integral_deriv_shiftedStep_unit (a := w - δ) (d := 2 * δ)
        (by positivity) (by linarith) (by linarith)]
    norm_num
  exact ⟨hv_c1, hv0, hvL, hbv, hv_deriv⟩

/-- **Case (i) $C^1$ sharpness**: on $[0, L]$ ($0 < L$), smooth pinned–pinned trial slips with unit
BV cost $\int_0^L |v'| = 1$ achieve work arbitrarily close to
$\frac{1}{2}\mathrm{osc}_{[0,L]} Q$. -/
theorem exists_c1_pinnedPinned_work_near_half_osc {τ : ℝ → ℝ} {L ε : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) (hε : 0 < ε) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 1 v ∧ v 0 = 0 ∧ v L = 0 ∧
      (∫ s in (0 : ℝ)..L, |deriv v s| = 1) ∧
      (1 / 2 : ℝ) * chordOsc (chordPotential τ) L - ε < ∫ s in (0 : ℝ)..L, τ s * v s := by
  have hQcont := continuousOn_chordPotential hL.le hτ
  obtain ⟨smin, hsmin_mem, smax, hsmax_mem, _, _, _, _, hosc⟩ :=
    chordOsc_eq_sub_extremizers hL.le hQcont
  rcases lt_or_ge ((1 / 2 : ℝ) * chordOsc (chordPotential τ) L - ε) 0 with hneg | hge
  · set u : ℝ := L / 3; set w : ℝ := 2 * L / 3; set δ : ℝ := L / 12
    set I₀ := ∫ s in (0 : ℝ)..L, τ s * ((1 / 2 : ℝ) *
      (shiftedStep (u - δ) (2 * δ) s - shiftedStep (w - δ) (2 * δ) s))
    set sg : ℝ := if 0 ≤ I₀ then 1 else -1
    have hsg : |sg| = 1 := by dsimp only [sg]; split_ifs <;> norm_num
    obtain ⟨hv_c1, hv0, hvL, hbv, _⟩ := twoStep_trial_bv L u w δ sg (by positivity)
      (by dsimp only [u, δ]; linarith) (by dsimp only [u, w, δ]; linarith)
      (by dsimp only [w, δ]; linarith) hsg
    refine ⟨_, hv_c1, hv0, hvL, hbv, ?_⟩
    have heq : ∫ s in (0 : ℝ)..L, τ s * ((sg / 2 : ℝ) *
        (shiftedStep (u - δ) (2 * δ) s - shiftedStep (w - δ) (2 * δ) s)) = sg * I₀ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
    have hnn : 0 ≤ sg * I₀ := by dsimp only [sg]; split_ifs with h <;> linarith
    rw [heq]; linarith
  · obtain ⟨a', ha'_mem, ha'_close⟩ := exists_interior_near hL hQcont hsmin_mem (half_pos hε)
    obtain ⟨b', hb'_mem, hb'_close⟩ := exists_interior_near hL hQcont hsmax_mem (half_pos hε)
    have hab_ne : a' ≠ b' := fun heq ↦ by
      have h1 := (abs_lt.mp ha'_close).2; have h2 := (abs_lt.mp hb'_close).1
      rw [heq] at h1; linarith [hosc]
    set u := min a' b'; set w := max a' b'
    have hu_mem : u ∈ Ioo 0 L := ⟨lt_min ha'_mem.1 hb'_mem.1, min_lt_of_left_lt ha'_mem.2⟩
    have hw_mem : w ∈ Ioo 0 L := ⟨lt_max_of_lt_left ha'_mem.1, max_lt ha'_mem.2 hb'_mem.2⟩
    have huw : u < w := min_lt_max.mpr hab_ne
    obtain ⟨δu, hδu, hu0, _, hIu_fn⟩ :=
      shiftedStep_approx_at hL hQcont hu_mem (by positivity : 0 < ε / 4)
    obtain ⟨δw, hδw, _, hwL, hIw_fn⟩ :=
      shiftedStep_approx_at hL hQcont hw_mem (by positivity : 0 < ε / 4)
    set δ : ℝ := min (min (δu / 2) (δw / 2)) ((w - u) / 4)
    have hδ : 0 < δ := by have : 0 < w - u := sub_pos.mpr huw; positivity
    have hδ_du : δ ∈ Ioo 0 δu :=
      ⟨hδ, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδu))⟩
    have hδ_dw : δ ∈ Ioo 0 δw :=
      ⟨hδ, (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδw))⟩
    have hδ_wu : δ ≤ (w - u) / 4 := min_le_right _ _
    set sg : ℝ := if 0 ≤ chordPotential τ w - chordPotential τ u then 1 else -1
    have hsg : |sg| = 1 := by dsimp only [sg]; split_ifs <;> norm_num
    obtain ⟨hv_c1, hv0, hvL, hbv, hv_deriv⟩ := twoStep_trial_bv L u w δ sg hδ
      (by linarith [hδ_du.2]) (by linarith) (by linarith [hδ_dw.2]) hsg
    let v : ℝ → ℝ := fun s ↦ (sg / 2 : ℝ) *
      (shiftedStep (u - δ) (2 * δ) s - shiftedStep (w - δ) (2 * δ) s)
    have hv0' : v 0 = 0 := hv0; have hvL' : v L = 0 := hvL
    have hwork_eq : ∫ s in (0 : ℝ)..L, τ s * v s = (sg / 2 : ℝ) *
        ((∫ s in (0 : ℝ)..L, chordPotential τ s * deriv (shiftedStep (w - δ) (2 * δ)) s) -
          (∫ s in (0 : ℝ)..L, chordPotential τ s * deriv (shiftedStep (u - δ) (2 * δ)) s)) := by
      have hibp := chord_ibp_contDiff hL.le hτ hv_c1 0
      change ∫ s in (0 : ℝ)..L, τ s * v s =
        (chordPotential τ L - 0) * v L - (chordPotential τ 0 - 0) * v 0 -
          ∫ s in (0 : ℝ)..L, (chordPotential τ s - 0) * deriv v s at hibp
      rw [hv0', hvL', mul_zero, mul_zero, sub_zero, zero_sub] at hibp
      have h1i : IntervalIntegrable
          (fun s ↦ chordPotential τ s * deriv (shiftedStep (u - δ) (2 * δ)) s) volume 0 L :=
        (hQcont.mul
          (continuous_deriv_shiftedStep (u - δ) (2 * δ)).continuousOn).intervalIntegrable_of_Icc
          (μ := volume) hL.le
      have h2i : IntervalIntegrable
          (fun s ↦ chordPotential τ s * deriv (shiftedStep (w - δ) (2 * δ)) s) volume 0 L :=
        (hQcont.mul
          (continuous_deriv_shiftedStep (w - δ) (2 * δ)).continuousOn).intervalIntegrable_of_Icc
          (μ := volume) hL.le
      have hcongr : ∫ s in (0 : ℝ)..L, (chordPotential τ s - 0) * deriv v s = (sg / 2 : ℝ) *
          ((∫ s in (0 : ℝ)..L, chordPotential τ s * deriv (shiftedStep (u - δ) (2 * δ)) s) -
            (∫ s in (0 : ℝ)..L, chordPotential τ s * deriv (shiftedStep (w - δ) (2 * δ)) s)) := by
        rw [← intervalIntegral.integral_sub h1i h2i, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [hv_deriv s]; ring
      rw [hibp, hcongr]; ring
    have hsg_mul : sg * (chordPotential τ w - chordPotential τ u) =
        |chordPotential τ b' - chordPotential τ a'| := by
      have h1 : sg * (chordPotential τ w - chordPotential τ u) =
          |chordPotential τ w - chordPotential τ u| := by
        dsimp only [sg]; split_ifs with h <;>
          [rw [one_mul, abs_of_nonneg h]; (rw [abs_of_neg (not_le.mp h)]; ring)]
      rw [h1]; rcases le_total a' b' with hab | hba
      · simp only [u, w, min_eq_left hab, max_eq_right hab]
      · simp only [u, w, min_eq_right hba, max_eq_left hba, abs_sub_comm]
    have hba_close : chordOsc (chordPotential τ) L - ε <
        |chordPotential τ b' - chordPotential τ a'| := by
      have h1 := (abs_lt.mp hb'_close).1; have h2 := (abs_lt.mp ha'_close).2
      rw [hosc]; exact (by linarith : chordPotential τ smax - chordPotential τ smin - ε <
        chordPotential τ b' - chordPotential τ a').trans_le (le_abs_self _)
    set Iw := ∫ s in (0 : ℝ)..L, chordPotential τ s * deriv (shiftedStep (w - δ) (2 * δ)) s
    set Iu := ∫ s in (0 : ℝ)..L, chordPotential τ s * deriv (shiftedStep (u - δ) (2 * δ)) s
    have hIwIu : |sg * ((Iw - Iu) - (chordPotential τ w - chordPotential τ u))| ≤ ε / 2 := by
      rw [abs_mul, hsg, one_mul]
      calc |(Iw - Iu) - (chordPotential τ w - chordPotential τ u)|
          = |(Iw - chordPotential τ w) - (Iu - chordPotential τ u)| := by ring_nf
        _ ≤ |Iw - chordPotential τ w| + |Iu - chordPotential τ u| := abs_sub _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add (hIw_fn δ hδ_dw) (hIu_fn δ hδ_du)
        _ = ε / 2 := by ring
    refine ⟨v, hv_c1, hv0, hvL, hbv, ?_⟩
    have h1 := (abs_le.mp hIwIu).1; rw [hwork_eq]
    linarith [show (sg / 2 : ℝ) * (Iw - Iu) = (1 / 2 : ℝ) * (sg * (Iw - Iu)) by ring]

/-- **Case (i) equivalence for $C^1$ pinned–pinned trials** (`\label{sec:crit-dual}`,
`\eqref{eq:qcond}` (i)). -/
theorem pinnedPinned_c1_iff_chordOsc {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v L = 0 →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      chordOsc (chordPotential τ) L ≤ 2 * qc := by
  constructor
  · intro hvar; by_contra hlt; push Not at hlt
    obtain ⟨v, hv_c1, hv0, hvL, hbv, hwork⟩ := exists_c1_pinnedPinned_work_near_half_osc
      hL hτ (by linarith : 0 < ((1 / 2 : ℝ) * chordOsc (chordPotential τ) L - qc) / 2)
    have hle := hvar v hv_c1 hv0 hvL; rw [hbv, mul_one] at hle
    have hlt2 := lt_of_lt_of_le hwork (le_abs_self _); linarith
  · intro hosc v hv_c1 hv0 hvL
    obtain ⟨c, hc⟩ := (exists_microStress_le_iff_chordOsc hL.le hτ).mpr hosc
    exact abs_integral_mul_le_of_pinnedPinned_ac hL.le hτ
      hv_c1.contDiffOn.absolutelyContinuousOnInterval hv0 hvL hc

/-- **Case (i) equivalence for AC pinned–pinned trials** (`\eqref{eq:qcond}` (i)). -/
theorem pinnedPinned_ac_iff_chordOsc {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 L → v 0 = 0 → v L = 0 →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      chordOsc (chordPotential τ) L ≤ 2 * qc :=
  ⟨fun hvar ↦ (pinnedPinned_c1_iff_chordOsc hL hτ).mp fun v hv hv0 hvL ↦
      hvar v hv.contDiffOn.absolutelyContinuousOnInterval hv0 hvL,
   fun hosc _v hv_ac hv0 hvL ↦ by
     obtain ⟨c, hc⟩ := (exists_microStress_le_iff_chordOsc hL.le hτ).mpr hosc
     exact abs_integral_mul_le_of_pinnedPinned_ac hL.le hτ hv_ac hv0 hvL hc⟩

/-- Full **Case (i) duality equivalence** (`\eqref{eq:qcond}` (i)): 1D criterion iff admissible
micro-stress $q(s) = Q(s) - c$. -/
theorem pinnedPinned_duality_iff {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 → v L = 0 →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      (∃ c : ℝ, ∀ s ∈ Icc 0 L, |microStress τ c s| ≤ qc) :=
  (pinnedPinned_c1_iff_chordOsc hL hτ).trans (exists_microStress_le_iff_chordOsc hL.le hτ).symm

/-- Sharpness supremum: $\sup_{\int |v'| \le 1,\, v(0)=v(L)=0}
\int_0^L \tau v\,ds = \frac{1}{2}\mathrm{osc}_{[0,L]} Q$ over $C^1$ trials. -/
theorem isLUB_pinnedPinned_work_c1 {τ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    IsLUB
      {r : ℝ | ∃ v : ℝ → ℝ, ContDiff ℝ 1 v ∧ v 0 = 0 ∧ v L = 0 ∧
        (∫ s in (0 : ℝ)..L, |deriv v s| ≤ 1) ∧ r = ∫ s in (0 : ℝ)..L, τ s * v s}
      ((1 / 2 : ℝ) * chordOsc (chordPotential τ) L) := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨v, hv_c1, hv0, hvL, hbv, rfl⟩
    have hle := (pinnedPinned_c1_iff_chordOsc hL hτ).mpr
      (le_of_eq (by ring : chordOsc (chordPotential τ) L =
        2 * ((1 / 2 : ℝ) * chordOsc (chordPotential τ) L))) v hv_c1 hv0 hvL
    have hosc_nn := chordOsc_nonneg hL.le (continuousOn_chordPotential hL.le hτ)
    exact (le_abs_self _).trans (hle.trans (by nlinarith))
  · intro M hM; by_contra hlt; push Not at hlt
    obtain ⟨v, hv_c1, hv0, hvL, hbv, hwork⟩ :=
      exists_c1_pinnedPinned_work_near_half_osc hL hτ (sub_pos.mpr hlt)
    have hmem := hM ⟨v, hv_c1, hv0, hvL, hbv.le, rfl⟩; linarith

/-- **Case (ii) multiplier characterization**: pinned at $0$, free at $L$ (`\eqref{eq:qcond}` (ii)).
-/
theorem exists_microStress_pinnedFree_iff {τ : ℝ → ℝ} {L qc : ℝ}
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∃ c : ℝ, (∀ s ∈ Icc 0 L, |microStress τ c s| ≤ qc) ∧ microStress τ c L = 0) ↔
      ∀ s ∈ Icc 0 L, |∫ u in s..L, τ u| ≤ qc := by
  constructor
  · rintro ⟨c, hc, hcL⟩ s hs
    rw [microStress_def, sub_eq_zero] at hcL
    have h1 := hc s hs
    rw [microStress_def, ← hcL, chordPotential_sub_end hτ hs, abs_neg] at h1; exact h1
  · intro hbound
    refine ⟨chordPotential τ L, fun s hs ↦ ?_, by rw [microStress_def, sub_self]⟩
    rw [microStress_def, chordPotential_sub_end hτ hs, abs_neg]; exact hbound s hs

/-- Forward IBP bound for pinned–free AC trial slips (`v 0 = 0`, `v L` unconstrained). -/
theorem abs_integral_mul_le_of_pinnedFree_ac {τ v : ℝ → ℝ} {L qc : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L)) (hv : AbsolutelyContinuousOnInterval v 0 L)
    (hv0 : v 0 = 0) (hbound : ∀ s ∈ Icc 0 L, |∫ u in s..L, τ u| ≤ qc) :
    |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s| :=
  abs_integral_mul_le_of_ibp_vanish hL hτ hv (by rw [hv0, mul_zero]) (by rw [sub_self, zero_mul])
    fun s hs ↦ by simpa [microStress_def, chordPotential_sub_end hτ hs] using hbound s hs

/-- **Case (ii) $C^1$ sharpness**: smoothed step ramp exiting at the free end $s = L$ achieves
work within $\varepsilon$ of $|\int_{s^*}^L \tau|$ with unit BV cost. -/
theorem exists_c1_pinnedFree_work_near_tail {τ : ℝ → ℝ} {L sStar ε : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) (hsStar : sStar ∈ Icc 0 L) (hε : 0 < ε) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 1 v ∧ v 0 = 0 ∧ (∫ s in (0 : ℝ)..L, |deriv v s| = 1) ∧
      |∫ u in sStar..L, τ u| - ε < ∫ s in (0 : ℝ)..L, τ s * v s := by
  let qTail : ℝ → ℝ := fun s ↦ chordPotential τ L - chordPotential τ s
  have hqCont : ContinuousOn qTail (Icc 0 L) :=
    continuousOn_const.sub (continuousOn_chordPotential hL.le hτ)
  have hq_val : qTail sStar = ∫ u in sStar..L, τ u := by
    dsimp only [qTail]; linarith [chordPotential_sub_end hτ hsStar]
  obtain ⟨u, hu_mem, hu_close⟩ := exists_interior_near hL hqCont hsStar (half_pos hε)
  obtain ⟨δ₀, hδ₀, hu0, huL, hIu_fn⟩ := shiftedStep_approx_at hL hqCont hu_mem (half_pos hε)
  set δ : ℝ := δ₀ / 2
  have hδ : δ ∈ Ioo 0 δ₀ := ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  set sg : ℝ := if 0 ≤ qTail u then 1 else -1
  set v : ℝ → ℝ := fun s ↦ sg * shiftedStep (u - δ) (2 * δ) s
  have hv_c1 : ContDiff ℝ 1 v := contDiff_const.mul (contDiff_one_shiftedStep _ _)
  have hv0 : v 0 = 0 := by
    dsimp only [v]; rw [shiftedStep_eq_zero_of_le (by positivity) (by linarith [hδ.2]), mul_zero]
  have hsg_abs : |sg| = 1 := by dsimp only [sg]; split_ifs <;> norm_num
  have hv_deriv : ∀ s, deriv v s = sg * deriv (shiftedStep (u - δ) (2 * δ)) s := fun s ↦ by
    have h1 := shiftedStep_hasDerivAt (u - δ) (2 * δ) s
    change deriv (fun y ↦ sg * shiftedStep (u - δ) (2 * δ) y) s = _
    rw [(h1.const_mul sg).deriv, h1.deriv]
  have hbv : ∫ s in (0 : ℝ)..L, |deriv v s| = 1 := by
    rw [show (fun s ↦ |deriv v s|) = fun s ↦ deriv (shiftedStep (u - δ) (2 * δ)) s from
      funext fun s ↦ by rw [hv_deriv s, abs_mul, hsg_abs, one_mul,
        abs_of_nonneg (deriv_shiftedStep_nonneg (by positivity))],
      integral_deriv_shiftedStep_unit (by positivity) (by linarith [hδ.2]) (by linarith [hδ.2])]
  have hwork_eq : ∫ s in (0 : ℝ)..L, τ s * v s =
      sg * ∫ s in (0 : ℝ)..L, qTail s * deriv (shiftedStep (u - δ) (2 * δ)) s := by
    have hibp := chord_ibp_contDiff hL.le hτ hv_c1 (chordPotential τ L)
    rw [sub_self, zero_mul, hv0, mul_zero, sub_zero, zero_sub] at hibp
    have hcongr : ∫ s in (0 : ℝ)..L, (chordPotential τ s - chordPotential τ L) * deriv v s =
        -(sg * ∫ s in (0 : ℝ)..L, qTail s * deriv (shiftedStep (u - δ) (2 * δ)) s) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [hv_deriv s]; dsimp only [qTail]; ring
    rw [hibp, hcongr, neg_neg]
  set Iu := ∫ s in (0 : ℝ)..L, qTail s * deriv (shiftedStep (u - δ) (2 * δ)) s
  have hsg_est : |sg * (Iu - qTail u)| ≤ ε / 2 := by
    rw [abs_mul, hsg_abs, one_mul]; exact hIu_fn δ hδ
  have hsg_mul : sg * qTail u = |qTail u| := by
    dsimp only [sg]; split_ifs with h <;>
      [rw [one_mul, abs_of_nonneg h]; (rw [abs_of_neg (not_le.mp h)]; ring)]
  have hq_tri : |qTail sStar| - |qTail u - qTail sStar| ≤ |qTail u| := by
    have h := abs_sub_abs_le_abs_sub (qTail sStar) (qTail u)
    rw [abs_sub_comm (qTail sStar) (qTail u)] at h; linarith
  refine ⟨v, hv_c1, hv0, hbv, ?_⟩
  rw [← hq_val, hwork_eq]
  have h1 := (abs_le.mp hsg_est).1
  have h2 : |qTail u| - ε / 2 ≤ sg * Iu := by rw [← hsg_mul]; linarith
  linarith

/-- **Case (ii) equivalence for $C^1$ pinned–free trials** (`\eqref{eq:qcond}` (ii)). -/
theorem pinnedFree_c1_iff {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      ∀ s ∈ Icc 0 L, |∫ u in s..L, τ u| ≤ qc := by
  constructor
  · intro hvar s hs; by_contra hgt; push Not at hgt
    obtain ⟨v, hv_c1, hv0, hbv, hwork⟩ := exists_c1_pinnedFree_work_near_tail
      hL hτ hs (by linarith : 0 < (|∫ u in s..L, τ u| - qc) / 2)
    have hle := hvar v hv_c1 hv0; rw [hbv, mul_one] at hle
    have hlt := lt_of_lt_of_le hwork (le_abs_self _); linarith
  · intro hbound v hv_c1 hv0
    exact abs_integral_mul_le_of_pinnedFree_ac hL.le hτ
      hv_c1.contDiffOn.absolutelyContinuousOnInterval hv0 hbound

/-- **Case (ii) equivalence for AC pinned–free trials** (`\eqref{eq:qcond}` (ii)). -/
theorem pinnedFree_ac_iff {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 L → v 0 = 0 →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      ∀ s ∈ Icc 0 L, |∫ u in s..L, τ u| ≤ qc :=
  ⟨fun hvar ↦ (pinnedFree_c1_iff hL hτ).mp fun v hv hv0 ↦
      hvar v hv.contDiffOn.absolutelyContinuousOnInterval hv0,
   fun hbound _v hv_ac hv0 ↦ abs_integral_mul_le_of_pinnedFree_ac hL.le hτ hv_ac hv0 hbound⟩

/-- Full **Case (ii) duality equivalence** (`\eqref{eq:qcond}` (ii)). -/
theorem pinnedFree_duality_iff {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 1 v → v 0 = 0 →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      (∃ c : ℝ, (∀ s ∈ Icc 0 L, |microStress τ c s| ≤ qc) ∧ microStress τ c L = 0) :=
  (pinnedFree_c1_iff hL hτ).trans (exists_microStress_pinnedFree_iff hτ).symm

/-- Sharpness supremum for Case (ii): $\sup_{\int |v'| \le 1,\, v(0)=0} \int_0^L \tau v\,ds =
\sup_{s \in [0,L]} |\int_s^L \tau|$ over $C^1$ trials. -/
theorem isLUB_pinnedFree_work_c1 {τ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    IsLUB
      {r : ℝ | ∃ v : ℝ → ℝ, ContDiff ℝ 1 v ∧ v 0 = 0 ∧
        (∫ s in (0 : ℝ)..L, |deriv v s| ≤ 1) ∧ r = ∫ s in (0 : ℝ)..L, τ s * v s}
      (sSup ((fun s ↦ |∫ u in s..L, τ u|) '' Icc 0 L)) := by
  let g : ℝ → ℝ := fun s ↦ |chordPotential τ L - chordPotential τ s|
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    (continuousOn_const.sub (continuousOn_chordPotential hL.le hτ)).abs
  have hg_eq : ∀ s ∈ Icc 0 L, g s = |∫ u in s..L, τ u| := fun s hs ↦ by
    dsimp only [g]
    have hsub := chordPotential_sub_end hτ hs
    rw [show chordPotential τ L - chordPotential τ s = ∫ u in s..L, τ u by linarith]
  have him_eq : (fun s ↦ |∫ u in s..L, τ u|) '' Icc 0 L = g '' Icc 0 L := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, hg_eq s hs⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, (hg_eq s hs).symm⟩
  have hne : (Icc (0 : ℝ) L).Nonempty := ⟨0, left_mem_Icc.mpr hL.le⟩
  obtain ⟨sStar, hsStar_mem, hsStar_max⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  have hsup : sSup ((fun s ↦ |∫ u in s..L, τ u|) '' Icc 0 L) = |∫ u in sStar..L, τ u| := by
    rw [him_eq, ← hg_eq sStar hsStar_mem]
    exact le_antisymm (csSup_le (hne.image g) (by rintro y ⟨s, hs, rfl⟩; exact hsStar_max hs))
      (le_csSup ⟨g sStar, by rintro y ⟨s, hs, rfl⟩; exact hsStar_max hs⟩ ⟨sStar, hsStar_mem, rfl⟩)
  rw [hsup]; refine ⟨?_, ?_⟩
  · rintro r ⟨v, hv_c1, hv0, hbv, rfl⟩
    have hle := (pinnedFree_c1_iff (qc := |∫ u in sStar..L, τ u|) hL hτ).mpr (fun s hs ↦ by
      rw [← hg_eq s hs, ← hg_eq sStar hsStar_mem]; exact hsStar_max hs) v hv_c1 hv0
    have hnn := abs_nonneg (∫ u in sStar..L, τ u)
    exact (le_abs_self _).trans (hle.trans (by nlinarith))
  · intro M hM; by_contra hlt; push Not at hlt
    obtain ⟨v, hv_c1, hv0, hbv, hwork⟩ :=
      exists_c1_pinnedFree_work_near_tail hL hτ hsStar_mem (sub_pos.mpr hlt)
    have hmem := hM ⟨v, hv_c1, hv0, hbv.le, rfl⟩; linarith

/-- **Case (iii) multiplier characterization**: free at both $0$ and $L$ (`\eqref{eq:qcond}` (iii)).
-/
theorem exists_microStress_freeFree_iff {τ : ℝ → ℝ} {L qc : ℝ} :
    (∃ c : ℝ, (∀ s ∈ Icc 0 L, |microStress τ c s| ≤ qc) ∧
        microStress τ c 0 = 0 ∧ microStress τ c L = 0) ↔
      (∫ s in (0 : ℝ)..L, τ s = 0) ∧ (∀ s ∈ Icc 0 L, |chordPotential τ s| ≤ qc) := by
  constructor
  · rintro ⟨c, hc, hc0, hcL⟩
    rw [microStress_def, chordPotential_zero, zero_sub, neg_eq_zero] at hc0; subst hc0
    rw [microStress_def, sub_zero, chordPotential_def] at hcL
    exact ⟨hcL, fun s hs ↦ by simpa only [microStress_def, sub_zero] using hc s hs⟩
  · rintro ⟨hbal, hbound⟩
    refine ⟨0, fun s hs ↦ by simpa only [microStress_def, sub_zero] using hbound s hs,
      by simp [microStress_def], ?_⟩
    simpa only [microStress_def, sub_zero, chordPotential_def] using hbal

/-- Forward IBP bound for free–free AC trial slips under chord balance $\int_0^L \tau = 0$. -/
theorem abs_integral_mul_le_of_freeFree_ac {τ v : ℝ → ℝ} {L qc : ℝ} (hL : 0 ≤ L)
    (hτ : ContinuousOn τ (Icc 0 L)) (hv : AbsolutelyContinuousOnInterval v 0 L)
    (hbal : ∫ s in (0 : ℝ)..L, τ s = 0) (hbound : ∀ s ∈ Icc 0 L, |chordPotential τ s| ≤ qc) :
    |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s| :=
  abs_integral_mul_le_of_ibp_vanish (c := 0) hL hτ hv (by simp)
    (by rw [chordPotential_def, hbal, sub_zero, zero_mul])
    fun s hs ↦ by simpa only [microStress_def, sub_zero] using hbound s hs

/-- **Case (iii) zero-threshold failure**: if chord balance $\int_0^L \tau \ne 0$ fails,
$v \equiv 1$ extracts nonzero work at zero BV cost, so no threshold $q_c$ works. -/
theorem freeFree_threshold_vanishes_of_integral_ne_zero {τ : ℝ → ℝ} {L : ℝ}
    (hbal : ∫ s in (0 : ℝ)..L, τ s ≠ 0) (qc : ℝ) :
    ¬ ∀ v : ℝ → ℝ, ContDiff ℝ 1 v →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s| := by
  intro hvar; have h := hvar (fun _ ↦ 1) contDiff_const
  simp only [mul_one, deriv_const', abs_zero, intervalIntegral.integral_zero, mul_zero] at h
  exact hbal (abs_nonpos_iff.mp h)

/-- **Case (iii) equivalence for $C^1$ free–free trials** (`\eqref{eq:qcond}` (iii)). -/
theorem freeFree_c1_iff {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 1 v →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      (∫ s in (0 : ℝ)..L, τ s = 0) ∧ (∀ s ∈ Icc 0 L, |chordPotential τ s| ≤ qc) := by
  constructor
  · intro hvar
    have hbal : ∫ s in (0 : ℝ)..L, τ s = 0 := by
      by_contra hne; exact freeFree_threshold_vanishes_of_integral_ne_zero hne qc hvar
    have htail := (pinnedFree_c1_iff hL hτ).mp fun v hv _ ↦ hvar v hv
    refine ⟨hbal, fun s hs ↦ ?_⟩
    have hsub := chordPotential_sub_end hτ hs
    have hQL : chordPotential τ L = 0 := by rw [chordPotential_def, hbal]
    rw [show chordPotential τ s = -(∫ u in s..L, τ u) by linarith, abs_neg]
    exact htail s hs
  · rintro ⟨hbal, hbound⟩ v hv_c1
    exact abs_integral_mul_le_of_freeFree_ac hL.le hτ
      hv_c1.contDiffOn.absolutelyContinuousOnInterval hbal hbound

/-- **Case (iii) equivalence for AC free–free trials** (`\eqref{eq:qcond}` (iii)). -/
theorem freeFree_ac_iff {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 L →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      (∫ s in (0 : ℝ)..L, τ s = 0) ∧ (∀ s ∈ Icc 0 L, |chordPotential τ s| ≤ qc) :=
  ⟨fun hvar ↦ (freeFree_c1_iff hL hτ).mp fun v hv ↦
      hvar v hv.contDiffOn.absolutelyContinuousOnInterval,
   fun ⟨hbal, hbound⟩ _v hv_ac ↦ abs_integral_mul_le_of_freeFree_ac hL.le hτ hv_ac hbal hbound⟩

/-- Full **Case (iii) duality equivalence** (`\eqref{eq:qcond}` (iii)). -/
theorem freeFree_duality_iff {τ : ℝ → ℝ} {L qc : ℝ} (hL : 0 < L)
    (hτ : ContinuousOn τ (Icc 0 L)) :
    (∀ v : ℝ → ℝ, ContDiff ℝ 1 v →
      |∫ s in (0 : ℝ)..L, τ s * v s| ≤ qc * ∫ s in (0 : ℝ)..L, |deriv v s|) ↔
      (∃ c : ℝ, (∀ s ∈ Icc 0 L, |microStress τ c s| ≤ qc) ∧
        microStress τ c 0 = 0 ∧ microStress τ c L = 0) :=
  (freeFree_c1_iff hL hτ).trans exists_microStress_freeFree_iff.symm

end OneDimDuality

end Papers.arxiv_2608_04781

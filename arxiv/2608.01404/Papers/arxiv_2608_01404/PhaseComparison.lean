module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, "A proof of the Szegő
   conjecture on Jacobi extrema", arXiv:2608.01404, https://arxiv.org/abs/2608.01404. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_01404/README.md.
-/

public import Papers.arxiv_2608_01404.AngularPrufer

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Prüfer Phase Monotonicity, Equal-Phase Comparison, and the Szegő Conjecture on Jacobi Extrema

Establishes strict monotonicity and exact range `[0, n π]` of `Polynomial.jacobiPruferPhase`,
defines `Polynomial.jacobiInvPhase`, `Polynomial.jacobiNormCoeff`, and `Polynomial.jacobiPhaseAmp`,
proves consecutive-degree comparisons for all three quantities, and deduces the main extremum
inequality for `Polynomial.jacobiPoly` throughout `-1 / 2 < α, β`, settling Szegő's 1975 conjecture.

## Main declarations

* Phase monotonicity: `Polynomial.jacobiPruferPhaseSpeed_pos`,
  `Polynomial.deriv_jacobiPruferPhase_pos`, `Polynomial.strictMonoOn_jacobiPruferPhase`.
* Phase range, inverse phase & extrema: `Polynomial.jacobiPruferPhase_pi`,
  `Polynomial.bijOn_jacobiPruferPhase`, `Polynomial.jacobiInvPhase`,
  `Polynomial.jacobiPruferPhaseHomeomorph`, `Polynomial.jacobiInvPhase_zero`,
  `Polynomial.jacobiInvPhase_nat_mul_pi`, `Polynomial.jacobiInvPhase_jacobiPruferPhase`,
  `Polynomial.jacobiPruferPhase_jacobiInvPhase`, `Polynomial.jacobiInvPhase_mem_Icc`,
  `Polynomial.jacobiInvPhase_mem_Ioo`, `Polynomial.strictMonoOn_jacobiInvPhase`,
  `Polynomial.continuousOn_jacobiInvPhase`, `Polynomial.hasDerivAt_jacobiInvPhase`,
  `Polynomial.jacobiExtremum_eq_cos_jacobiInvPhase`,
  `Polynomial.eval_normalizedJacobiPoly_jacobiExtremum_eq`,
  `Polynomial.abs_eval_normalizedJacobiPoly_jacobiExtremum_eq_amp`.
* Consecutive comparisons: `Polynomial.jacobiPruferPhase_lt_succ`,
  `Polynomial.jacobiInvPhase_succ_lt`, `Polynomial.jacobiNormCoeff`,
  `Polynomial.jacobiNormCoeff_lt_succ`, `Polynomial.jacobiPhaseAmp`,
  `Polynomial.jacobiPhaseAmp_zero`, `Polynomial.jacobiPhaseAmp_pos`,
  `Polynomial.continuousOn_jacobiPhaseAmp`, `Polynomial.jacobiPhaseAmp_succ_lt`.
* Main Jacobi extremum theorem & Szegő conjecture:
  `Polynomial.abs_eval_normalizedJacobiPoly_jacobiExtremum_succ_lt`,
  `Polynomial.abs_eval_jacobiPoly_div_eval_one_succ_lt`,
  `Polynomial.abs_eval_jacobiPoly_div_eval_one_succ_lt_of_strictAntiOn`,
  `Polynomial.szego_conjecture_jacobi_extrema`, `Polynomial.jacobiPoly_extremum_unordered_witness`.

## Source correspondence

* `SzegoConj.tex`:
  - `\label{lem:phase-monotonicity}`: `Polynomial.jacobiPruferPhaseSpeed_pos` through
    `Polynomial.strictMonoOn_jacobiPruferPhase`.
  - `\label{lem:phase-range}`: `Polynomial.jacobiPruferPhase_pi` through
    `Polynomial.abs_eval_normalizedJacobiPoly_jacobiExtremum_eq_amp`.
  - `\label{lem:phase-comparison}`: `Polynomial.jacobiPruferPhase_lt_succ`,
    `Polynomial.jacobiInvPhase_succ_lt`.
  - `\label{lem:q-comparison}`: `Polynomial.jacobiNormCoeff`, `Polynomial.jacobiNormCoeff_lt_succ`.
  - `\label{prop:amplitude-comparison}`: `Polynomial.jacobiPhaseAmp` through
    `Polynomial.jacobiPhaseAmp_succ_lt`.
  - `\label{thm:main}`: `Polynomial.abs_eval_normalizedJacobiPoly_jacobiExtremum_succ_lt` through
    `Polynomial.abs_eval_jacobiPoly_div_eval_one_succ_lt_of_strictAntiOn`.
  - `\label{conj:szego-askey}`: `Polynomial.szego_conjecture_jacobi_extrema`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_01404

open Filter Set Topology _root_.Polynomial

namespace Polynomial

/-! ### 1. Strict Monotonicity of the Prüfer Phase -/

section PhaseMonotonicity

private lemma hasDerivAt_jacobiPruferPhaseSpeed_of_eq_zero {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hz : jacobiPruferPhaseSpeed α β n θ = 0) :
    HasDerivAt (jacobiPruferPhaseSpeed α β n) (-deriv (jacobiAngularCoeff α β) θ *
      (Real.sin (jacobiPruferPhase α β n θ) * Real.cos (jacobiPruferPhase α β n θ))) θ := by
  have hH := (hasDerivAt_jacobiAngularCoeff α β hθ).differentiableAt.hasDerivAt
  have hφ := hasDerivAt_jacobiPruferPhase hα hβ hn θ
  have hsub := (hasDerivAt_const θ (jacobiFreq α β n)).sub (hH.mul (hφ.sin.mul hφ.cos))
  have hev : (fun t ↦ jacobiFreq α β n - jacobiAngularCoeff α β t *
      (Real.sin (jacobiPruferPhase α β n t) * Real.cos (jacobiPruferPhase α β n t))) =ᶠ[𝓝 θ]
      jacobiPruferPhaseSpeed α β n := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hn ht, mul_assoc]
  exact (hsub.congr_of_eventuallyEq hev.symm).congr_deriv
    (by dsimp only [Pi.mul_apply]; rw [hz]; ring)

/-- Positivity `0 < jacobiPruferPhaseSpeed α β n θ` on `[0, π]` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiPruferPhaseSpeed_pos {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    0 < jacobiPruferPhaseSpeed α β n θ := by
  set θ₀ := jacobiCoeffZero α β; have hω := jacobiFreq_pos hα hβ hn
  have hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi := jacobiCoeffZero_mem_Ioo hα hβ
  have hcont := (contDiff_jacobiPruferPhaseSpeed hα hβ hn).continuous
  have hspd0 : 0 < jacobiPruferPhaseSpeed α β n 0 := by
    rw [jacobiPruferPhaseSpeed_zero hα hβ hn]; exact div_pos hω (by linarith)
  have hspd_pi : 0 < jacobiPruferPhaseSpeed α β n Real.pi := by
    rw [jacobiPruferPhaseSpeed_pi hα hβ hn]; exact div_pos hω (by linarith)
  have hspd_θ₀ : jacobiPruferPhaseSpeed α β n θ₀ = jacobiFreq α β n := by
    rw [jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hn hθ₀, jacobiAngularCoeff_jacobiCoeffZero hα hβ]
    ring
  rcases le_or_gt θ θ₀ with hle | hgt
  · rcases eq_or_lt_of_le hθ.1 with rfl | hpos
    · exact hspd0
    · refine TauCeti.lt_image_of_deriv_pos_boundary (g' := fun t ↦ -deriv (jacobiAngularCoeff α β)
          t * (Real.sin (jacobiPruferPhase α β n t) * Real.cos (jacobiPruferPhase α β n t)))
        hcont.continuousOn (fun t ht hzt ↦ ?_) hspd0.le ⟨hpos, hle⟩
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ by linarith [h.symm ▸ hzt, hspd0]
      have htθ₀ : t < θ₀ := lt_of_le_of_ne ht.2 fun h ↦ by linarith [h ▸ hzt, hspd_θ₀, hω]
      have htIoo : t ∈ Set.Ioo 0 Real.pi := ⟨ht0, htθ₀.trans hθ₀.2⟩
      have hprod : jacobiAngularCoeff α β t *
          (Real.sin (jacobiPruferPhase α β n t) * Real.cos (jacobiPruferPhase α β n t)) =
          jacobiFreq α β n := by linarith [jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hn htIoo, hzt]
      exact ⟨hasDerivAt_jacobiPruferPhaseSpeed_of_eq_zero hα hβ hn htIoo hzt, mul_pos
        (neg_pos.mpr (deriv_jacobiAngularCoeff_neg hα hβ htIoo))
        (pos_of_mul_pos_right (hprod.symm ▸ hω)
          ((jacobiAngularCoeff_pos_iff hα hβ htIoo).mpr htθ₀).le)⟩
  · rcases eq_or_lt_of_le hθ.2 with rfl | hlt_pi
    · exact hspd_pi
    · refine neg_neg_iff_pos.mp (TauCeti.image_lt_of_deriv_pos_boundary
        (g := fun t ↦ -jacobiPruferPhaseSpeed α β n t) (g' := fun t ↦ deriv (jacobiAngularCoeff α β)
          t * (Real.sin (jacobiPruferPhase α β n t) * Real.cos (jacobiPruferPhase α β n t)))
        hcont.neg.continuousOn (fun t ht hzt ↦ ?_) (neg_nonpos.mpr hspd_pi.le) ⟨hgt.le, hlt_pi⟩)
      have hzt' : jacobiPruferPhaseSpeed α β n t = 0 := neg_eq_zero.mp hzt
      have htθ₀ : θ₀ < t := lt_of_le_of_ne ht.1 fun h ↦ by linarith [h ▸ hzt', hspd_θ₀, hω]
      have htIoo : t ∈ Set.Ioo 0 Real.pi :=
        ⟨hθ₀.1.trans htθ₀, lt_of_le_of_ne ht.2 fun h ↦ by linarith [h ▸ hzt', hspd_pi]⟩
      have hprod : (-jacobiAngularCoeff α β t) *
          (-(Real.sin (jacobiPruferPhase α β n t) * Real.cos (jacobiPruferPhase α β n t))) =
          jacobiFreq α β n := by linarith [jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hn htIoo, hzt']
      have hsc_neg : Real.sin (jacobiPruferPhase α β n t) *
          Real.cos (jacobiPruferPhase α β n t) < 0 := by
        linarith [pos_of_mul_pos_right (hprod.symm ▸ hω)
          (neg_pos.mpr ((jacobiAngularCoeff_neg_iff hα hβ htIoo).mpr htθ₀)).le]
      exact ⟨(hasDerivAt_jacobiPruferPhaseSpeed_of_eq_zero hα hβ hn htIoo hzt').neg.congr_deriv
        (by ring), mul_pos_of_neg_of_neg (deriv_jacobiAngularCoeff_neg hα hβ htIoo) hsc_neg⟩

/-- Positivity `0 < deriv (jacobiPruferPhase α β n) θ` on `(0, π)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem deriv_jacobiPruferPhase_pos {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < deriv (jacobiPruferPhase α β n) θ :=
  deriv_jacobiPruferPhase hα hβ hn θ ▸ jacobiPruferPhaseSpeed_pos hα hβ hn (Ioo_subset_Icc_self hθ)

/-- Strict monotonicity of `jacobiPruferPhase α β n` on `[0, π]` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem strictMonoOn_jacobiPruferPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : StrictMonoOn (jacobiPruferPhase α β n) (Set.Icc 0 Real.pi) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
    (contDiff_jacobiPruferPhase hα hβ hn).continuous.continuousOn
    fun _ hθ ↦ deriv_jacobiPruferPhase_pos hα hβ hn (by rwa [interior_Icc] at hθ)

end PhaseMonotonicity

/-! ### 2. Phase Range, Homeomorphism, Inverse Phase, and Extrema Parametrization -/

section PhaseRange

/-- Total Prüfer phase `jacobiPruferPhase α β n π = n π` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiPruferPhase_pi {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : jacobiPruferPhase α β n Real.pi = (n : ℝ) * Real.pi := by
  set φ := jacobiPruferPhase α β n
  have hmono := strictMonoOn_jacobiPruferPhase hα hβ hn
  have hcont : ContinuousOn φ (Set.Icc 0 Real.pi) :=
    (contDiff_jacobiPruferPhase hα hβ hn).continuous.continuousOn
  obtain ⟨m_int, hm_pi⟩ := Real.sin_eq_zero_iff.mp
    ((deriv_jacobiAngularY_eq_zero_iff hα hβ hn Real.pi).mp (deriv_jacobiAngularY_pi α β n))
  have hφ_pos : 0 < φ Real.pi := by
    simpa [φ, jacobiPruferPhase_zero] using
      hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
  have hm_pos : 0 < m_int := by
    exact_mod_cast (pos_of_mul_pos_left (hm_pi ▸ hφ_pos) Real.pi_pos.le : (0 : ℝ) < m_int)
  set m : ℕ := m_int.toNat
  have hm_eq : (m : ℝ) * Real.pi = φ Real.pi := by
    have : (m : ℤ) = m_int := Int.toNat_of_nonneg hm_pos.le; exact_mod_cast (this.symm ▸ hm_pi)
  have hP1 := eval_one_jacobiPoly_pos (α := α) (by linarith) β n
  have hnm : n ≤ m := by
    have hex : ∀ i : Fin n, ∃ j : Fin m,
        ((2 * (j : ℝ) + 1) * Real.pi / 2) = φ (Real.arccos (jacobiZero α β n i)) := fun i ↦ by
      have hx := jacobiZero_mem_Ioo (α := α) (β := β) (by linarith) (by linarith) n i
      set θ := Real.arccos (jacobiZero α β n i)
      have hθ0 : 0 < θ := Real.arccos_pos.mpr hx.2; have hθpi : θ < Real.pi :=
        Real.arccos_lt_pi.mpr hx.1
      have hY0 : jacobiAngularY α β n θ = 0 := by
        rw [jacobiAngularY_def, eval_normalizedJacobiPoly, Real.cos_arccos hx.1.le hx.2.le,
          eval_jacobiZero (α := α) (β := β) (by linarith) (by linarith) n i, zero_div]
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp ((jacobiAngularY_eq_zero_iff hα hβ hn θ).mp hY0)
      have hφ_gt : 0 < φ θ := by
        simpa [φ, jacobiPruferPhase_zero] using
          hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi.le⟩ hθ0
      have hφ_lt : φ θ < (m : ℝ) * Real.pi :=
        hm_eq ▸ hmono ⟨hθ0.le, hθpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθpi
      have hk_gt : 0 < 2 * (k : ℝ) + 1 := pos_of_mul_pos_left
        (by linarith [hk, hφ_gt] : 0 < (2 * (k : ℝ) + 1) * Real.pi) Real.pi_pos.le
      have hk_lt : 2 * (k : ℝ) + 1 < 2 * (m : ℝ) := lt_of_mul_lt_mul_right
        (by linarith [hk, hφ_lt] : (2 * (k : ℝ) + 1) * Real.pi < (2 * (m : ℝ)) * Real.pi)
        Real.pi_pos.le
      have hk_nn : 0 ≤ k := by
        have : (-1 : ℤ) < 2 * k := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (k : ℝ))
        omega
      have hk_m : k.toNat < m := by
        have : 2 * k + 1 < 2 * (m : ℤ) := by exact_mod_cast hk_lt
        omega
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
      exact ⟨⟨k.toNat, hk_m⟩, by simpa [hcast] using hk.symm⟩
    choose f hf using hex
    refine Fintype.card_fin n ▸ Fintype.card_fin m ▸ Fintype.card_le_of_injective f fun i₁ i₂ h ↦ ?_
    have hx₁ := jacobiZero_mem_Ioo (α := α) (β := β) (by linarith) (by linarith) n i₁
    have hx₂ := jacobiZero_mem_Ioo (α := α) (β := β) (by linarith) (by linarith) n i₂
    have hcos_eq := congrArg Real.cos (hmono.injOn
      ⟨(Real.arccos_pos.mpr hx₁.2).le, (Real.arccos_lt_pi.mpr hx₁.1).le⟩
      ⟨(Real.arccos_pos.mpr hx₂.2).le, (Real.arccos_lt_pi.mpr hx₂.1).le⟩
      (by change φ _ = φ _; rw [← hf i₁, ← hf i₂, h]))
    rw [Real.cos_arccos hx₁.1.le hx₁.2.le, Real.cos_arccos hx₂.1.le hx₂.2.le] at hcos_eq
    exact (strictMono_jacobiZero (α := α) (β := β) (by linarith) (by linarith) n).injective hcos_eq
  have hmn : m ≤ n := by
    have hex : ∀ j : Fin m, ∃ i : Fin n, ∃ θ ∈ Set.Icc 0 Real.pi,
        φ θ = ((j : ℝ) + 1 / 2) * Real.pi ∧ jacobiZero α β n i = Real.cos θ := fun j ↦ by
      set s := ((j : ℝ) + 1 / 2) * Real.pi
      have hs0 : 0 < s := mul_pos (by positivity) Real.pi_pos
      have hsm : s < φ Real.pi := hm_eq ▸ mul_lt_mul_of_pos_right
        (by linarith [show ((j : ℕ) : ℝ) + 1 ≤ m by exact_mod_cast j.isLt]) Real.pi_pos
      obtain ⟨θ, hθIcc, hφθ⟩ := intermediate_value_Icc Real.pi_pos.le hcont
        ⟨by simpa [φ, jacobiPruferPhase_zero] using hs0.le, hsm.le⟩
      have hcos_s : Real.cos s = 0 := by
        dsimp only [s]; rw [add_mul, one_div, inv_mul_eq_div, Real.cos_add_pi_div_two]
        simp [Real.sin_nat_mul_pi]
      have hY0 := (jacobiAngularY_eq_zero_iff hα hβ hn θ).mpr (by dsimp only [φ] at hφθ; rwa [hφθ])
      rw [jacobiAngularY_def, eval_normalizedJacobiPoly, div_eq_zero_iff] at hY0
      obtain ⟨i, hi⟩ := (mem_roots_jacobiPoly_iff_exists_jacobiZero (by linarith) (by linarith)).mp
        ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by linarith) β n)).mpr
          (hY0.resolve_right hP1.ne'))
      exact ⟨i, θ, hθIcc, hφθ, hi⟩
    choose g hg using hex
    refine Fintype.card_fin m ▸ Fintype.card_fin n ▸ Fintype.card_le_of_injective g fun j₁ j₂ h ↦ ?_
    obtain ⟨θ₁, hθ₁, hφ₁, hcos₁⟩ := hg j₁; obtain ⟨θ₂, hθ₂, hφ₂, hcos₂⟩ := hg j₂
    have hθ_eq : θ₁ = θ₂ := Real.strictAntiOn_cos.injOn hθ₁ hθ₂ (by rw [← hcos₁, ← hcos₂, h])
    have hval := mul_right_cancel₀ Real.pi_ne_zero (hφ₁.symm.trans (hθ_eq ▸ hφ₂))
    ext; exact_mod_cast (by linarith : ((j₁ : ℕ) : ℝ) = ((j₂ : ℕ) : ℝ))
  rw [← hm_eq, le_antisymm hmn hnm]

/-- `jacobiPruferPhase α β n` bijects `[0, π]` onto `[0, n π]` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem bijOn_jacobiPruferPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) :
    Set.BijOn (jacobiPruferPhase α β n) (Set.Icc 0 Real.pi) (Set.Icc 0 ((n : ℝ) * Real.pi)) := by
  have hmono := strictMonoOn_jacobiPruferPhase hα hβ hn; have hpi := jacobiPruferPhase_pi hα hβ hn
  refine ⟨fun θ hθ ↦ ⟨?_, ?_⟩, hmono.injOn, fun s hs ↦ ?_⟩
  · simpa [jacobiPruferPhase_zero] using hmono.monotoneOn ⟨le_rfl, Real.pi_pos.le⟩ hθ hθ.1
  · simpa [hpi] using hmono.monotoneOn hθ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  · exact intermediate_value_Icc Real.pi_pos.le
      (contDiff_jacobiPruferPhase hα hβ hn).continuous.continuousOn
      (by simpa [jacobiPruferPhase_zero, hpi] using hs)

/-- Inverse Prüfer phase `Θ_n = φ_n⁻¹` on `[0, n π]`. -/
noncomputable def jacobiInvPhase (α β : ℝ) (n : ℕ) : ℝ → ℝ :=
  Function.invFunOn (jacobiPruferPhase α β n) (Set.Icc 0 Real.pi)

theorem jacobiInvPhase_def (α β : ℝ) (n : ℕ) :
    jacobiInvPhase α β n = Function.invFunOn (jacobiPruferPhase α β n) (Set.Icc 0 Real.pi) := by rfl

/-- Left-inverse identity `Θ_n(φ_n(θ)) = θ` for `θ ∈ [0, π]` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiInvPhase_jacobiPruferPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    jacobiInvPhase α β n (jacobiPruferPhase α β n θ) = θ :=
  (bijOn_jacobiPruferPhase hα hβ hn).invOn_invFunOn.1 hθ

/-- Right-inverse identity `φ_n(Θ_n(s)) = s` for `s ∈ [0, n π]` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiPruferPhase_jacobiInvPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Icc 0 ((n : ℝ) * Real.pi)) :
    jacobiPruferPhase α β n (jacobiInvPhase α β n s) = s :=
  (bijOn_jacobiPruferPhase hα hβ hn).invOn_invFunOn.2 hs

/-- `jacobiInvPhase α β n` maps `[0, n π]` into `[0, π]` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiInvPhase_mem_Icc {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Icc 0 ((n : ℝ) * Real.pi)) :
    jacobiInvPhase α β n s ∈ Set.Icc 0 Real.pi :=
  Function.invFunOn_mem ((bijOn_jacobiPruferPhase hα hβ hn).surjOn hs)

@[simp, grind =]
theorem jacobiInvPhase_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ} (hn : 1 ≤ n) :
    jacobiInvPhase α β n 0 = 0 := by
  simpa [jacobiPruferPhase_zero] using jacobiInvPhase_jacobiPruferPhase hα hβ hn
    ⟨le_rfl, Real.pi_pos.le⟩

/-- Right-endpoint value `Θ_n(n π) = π` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiInvPhase_nat_mul_pi {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : jacobiInvPhase α β n ((n : ℝ) * Real.pi) = Real.pi := by
  simpa [jacobiPruferPhase_pi hα hβ hn] using jacobiInvPhase_jacobiPruferPhase hα hβ hn
    ⟨Real.pi_pos.le, le_rfl⟩

/-- `jacobiInvPhase α β n` maps `(0, n π)` into `(0, π)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiInvPhase_mem_Ioo {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo 0 ((n : ℝ) * Real.pi)) :
    jacobiInvPhase α β n s ∈ Set.Ioo 0 Real.pi := by
  have hIcc := jacobiInvPhase_mem_Icc hα hβ hn (Ioo_subset_Icc_self hs)
  have hinv := jacobiPruferPhase_jacobiInvPhase hα hβ hn (Ioo_subset_Icc_self hs)
  refine ⟨lt_of_le_of_ne hIcc.1 fun h0 ↦ ?_, lt_of_le_of_ne hIcc.2 fun hpi ↦ ?_⟩
  · rw [← h0, jacobiPruferPhase_zero] at hinv; exact hs.1.ne hinv
  · rw [hpi, jacobiPruferPhase_pi hα hβ hn] at hinv; exact hs.2.ne' hinv

/-- Bundled homeomorphism between `[0, π]` and `[0, n π]` via `jacobiPruferPhase α β n`
(`-1 / 2 < α, β`, `1 ≤ n`). -/
noncomputable def jacobiPruferPhaseHomeomorph {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n : ℕ} (hn : 1 ≤ n) : Set.Icc (0 : ℝ) Real.pi ≃ₜ Set.Icc (0 : ℝ) ((n : ℝ) * Real.pi) :=
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun θ ↦ ⟨jacobiPruferPhase α β n θ,
              (bijOn_jacobiPruferPhase hα hβ hn).mapsTo θ.2⟩
            invFun := fun s ↦ ⟨jacobiInvPhase α β n s, jacobiInvPhase_mem_Icc hα hβ hn s.2⟩
            left_inv := fun θ ↦ Subtype.ext (jacobiInvPhase_jacobiPruferPhase hα hβ hn θ.2)
            right_inv := fun s ↦ Subtype.ext (jacobiPruferPhase_jacobiInvPhase hα hβ hn s.2) })
    (((contDiff_jacobiPruferPhase hα hβ hn).continuous.comp continuous_subtype_val).subtype_mk _)

@[simp, grind =]
theorem coe_jacobiPruferPhaseHomeomorph_apply {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n : ℕ} (hn : 1 ≤ n) (θ : Set.Icc (0 : ℝ) Real.pi) :
    (jacobiPruferPhaseHomeomorph hα hβ hn θ : ℝ) = jacobiPruferPhase α β n θ := by rfl

@[simp, grind =]
theorem coe_jacobiPruferPhaseHomeomorph_symm_apply {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n : ℕ} (hn : 1 ≤ n) (s : Set.Icc (0 : ℝ) ((n : ℝ) * Real.pi)) :
    ((jacobiPruferPhaseHomeomorph hα hβ hn).symm s : ℝ) = jacobiInvPhase α β n s := by rfl

/-- Strict monotonicity of `jacobiInvPhase α β n` on `[0, n π]` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem strictMonoOn_jacobiInvPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : StrictMonoOn (jacobiInvPhase α β n) (Set.Icc 0 ((n : ℝ) * Real.pi)) :=
  fun _ hs₁ _ hs₂ hlt ↦ by
    rwa [← (strictMonoOn_jacobiPruferPhase hα hβ hn).lt_iff_lt (jacobiInvPhase_mem_Icc hα hβ hn hs₁)
      (jacobiInvPhase_mem_Icc hα hβ hn hs₂), jacobiPruferPhase_jacobiInvPhase hα hβ hn hs₁,
      jacobiPruferPhase_jacobiInvPhase hα hβ hn hs₂]

/-- Continuity of `jacobiInvPhase α β n` on `[0, n π]` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem continuousOn_jacobiInvPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) : ContinuousOn (jacobiInvPhase α β n) (Set.Icc 0 ((n : ℝ) * Real.pi)) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (jacobiPruferPhaseHomeomorph hα hβ hn).continuous_symm)

/-- Derivative of `jacobiInvPhase α β n` on `(0, n π)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem hasDerivAt_jacobiInvPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo 0 ((n : ℝ) * Real.pi)) :
    HasDerivAt (jacobiInvPhase α β n)
      (deriv (jacobiPruferPhase α β n) (jacobiInvPhase α β n s))⁻¹ s := by
  have hIcc : Set.Icc 0 ((n : ℝ) * Real.pi) ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  refine HasDerivAt.of_local_left_inverse ((continuousOn_jacobiInvPhase hα hβ hn).continuousAt hIcc)
    ((hasDerivAt_jacobiPruferPhase hα hβ hn _).congr_deriv
      (deriv_jacobiPruferPhase hα hβ hn _).symm)
    (deriv_jacobiPruferPhase_pos hα hβ hn (jacobiInvPhase_mem_Ioo hα hβ hn hs)).ne' ?_
  filter_upwards [hIcc] with y hy using jacobiPruferPhase_jacobiInvPhase hα hβ hn hy

/-- Phase parametrization `x_{k,n} = cos(Θ_n(k π))` of Jacobi extrema (`-1 / 2 < α, β`, `1 ≤ n`,
`k ≤ n`). -/
theorem jacobiExtremum_eq_cos_jacobiInvPhase {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    jacobiExtremum α β n k = Real.cos (jacobiInvPhase α β n ((k : ℝ) * Real.pi)) := by
  let x : ℕ → ℝ := fun j ↦ Real.cos (jacobiInvPhase α β n ((j : ℝ) * Real.pi))
  have hsIcc : ∀ {j : ℕ}, j ≤ n → (j : ℝ) * Real.pi ∈ Set.Icc 0 ((n : ℝ) * Real.pi) :=
    fun {j} hj ↦ ⟨mul_nonneg (Nat.cast_nonneg j) Real.pi_pos.le,
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) Real.pi_pos.le⟩
  have hanti : StrictAntiOn x (Set.Iic n) := fun i hi j hj hij ↦
    Real.strictAntiOn_cos (jacobiInvPhase_mem_Icc hα hβ hn (hsIcc hi))
      (jacobiInvPhase_mem_Icc hα hβ hn (hsIcc hj)) (strictMonoOn_jacobiInvPhase hα hβ hn (hsIcc hi)
        (hsIcc hj) (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos))
  have him : x '' Set.Iic n = jacobiLocalMaxSet α β n := by
    ext y; constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Set.mem_Iic] at hj; rw [mem_jacobiLocalMaxSet_iff (by linarith) (by linarith) hn]
      rcases eq_or_ne j 0 with rfl | hj0
      · left; dsimp only [x]
        rw [Nat.cast_zero, zero_mul, jacobiInvPhase_zero hα hβ hn, Real.cos_zero]
      · rcases lt_or_eq_of_le hj with hlt | rfl
        · right; right
          have hsIoo : (j : ℝ) * Real.pi ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) :=
            ⟨mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos,
              mul_lt_mul_of_pos_right (by exact_mod_cast hlt) Real.pi_pos⟩
          set θ := jacobiInvPhase α β n ((j : ℝ) * Real.pi)
          have hθ := jacobiInvPhase_mem_Ioo hα hβ hn hsIoo
          have hdY0 : deriv (jacobiAngularY α β n) θ = 0 :=
            (deriv_jacobiAngularY_eq_zero_iff hα hβ hn θ).mpr (by
              rw [jacobiPruferPhase_jacobiInvPhase hα hβ hn (Ioo_subset_Icc_self hsIoo)]
              exact Real.sin_nat_mul_pi j)
          rw [deriv_jacobiAngularY] at hdY0
          have hdp0 := (mul_eq_zero.mp hdY0).resolve_left
            (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
          conv_lhs at hdp0 => rw [show n = (n - 1) + 1 by omega,
            derivative_normalizedJacobiPoly_succ (by linarith) β (n - 1)]
          rw [eval_mul, eval_C] at hdp0
          have hc_ne : (((n - 1 : ℕ) : ℝ) + 1) * (((n - 1 : ℕ) : ℝ) + α + β + 2) /
              (2 * (α + 1)) ≠ 0 := by
            have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            exact div_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
          have hp0 := (mul_eq_zero.mp hdp0).resolve_left hc_ne
          rw [eval_normalizedJacobiPoly, div_eq_zero_iff] at hp0
          exact hp0.resolve_right
            (eval_one_jacobiPoly_pos (α := α + 1) (by linarith) (β + 1) (n - 1)).ne'
        · right; left; dsimp only [x]; rw [jacobiInvPhase_nat_mul_pi hα hβ hn, Real.cos_pi]
    · intro hy
      rcases (mem_jacobiLocalMaxSet_iff (by linarith) (by linarith) hn).mp hy with rfl | rfl | hr
      · exact ⟨0, Set.mem_Iic.mpr (Nat.zero_le n), by
          dsimp only [x]; rw [Nat.cast_zero, zero_mul, jacobiInvPhase_zero hα hβ hn, Real.cos_zero]⟩
      · exact ⟨n, Set.mem_Iic.mpr le_rfl, by
          dsimp only [x]; rw [jacobiInvPhase_nat_mul_pi hα hβ hn, Real.cos_pi]⟩
      · have hyIoo := mem_Ioo_of_mem_roots_jacobiPoly (by linarith) (by linarith)
          ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by linarith) (β + 1) (n - 1))).mpr hr)
        set θ := Real.arccos y
        have hθIoo : θ ∈ Set.Ioo 0 Real.pi :=
          ⟨Real.arccos_pos.mpr hyIoo.2, Real.arccos_lt_pi.mpr hyIoo.1⟩
        have hcosθ : Real.cos θ = y := Real.cos_arccos hyIoo.1.le hyIoo.2.le
        have hdY0 : deriv (jacobiAngularY α β n) θ = 0 := by
          rw [deriv_jacobiAngularY, hcosθ]
          conv_lhs => arg 2; rw [show n = (n - 1) + 1 by omega,
            derivative_normalizedJacobiPoly_succ (by linarith) β (n - 1)]
          rw [eval_mul, eval_normalizedJacobiPoly, hr.eq_zero, zero_div, mul_zero, mul_zero]
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp
          ((deriv_jacobiAngularY_eq_zero_iff hα hβ hn θ).mp hdY0)
        have hφ_gt : 0 < jacobiPruferPhase α β n θ := by
          simpa [jacobiPruferPhase_zero] using strictMonoOn_jacobiPruferPhase hα hβ hn
            ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hθIoo) hθIoo.1
        have hφ_lt : jacobiPruferPhase α β n θ < (n : ℝ) * Real.pi := by
          simpa [jacobiPruferPhase_pi hα hβ hn] using strictMonoOn_jacobiPruferPhase hα hβ hn
            (Ioo_subset_Icc_self hθIoo) ⟨Real.pi_pos.le, le_rfl⟩ hθIoo.2
        have hm_pos : 0 < m := by
          exact_mod_cast (pos_of_mul_pos_left (hm ▸ hφ_gt) Real.pi_pos.le : (0 : ℝ) < m)
        have hm_lt : m < (n : ℤ) := by
          exact_mod_cast (lt_of_mul_lt_mul_right (hm ▸ hφ_lt) Real.pi_pos.le : (m : ℝ) < n)
        have hcast : ((m.toNat : ℕ) : ℝ) * Real.pi = jacobiPruferPhase α β n θ := by
          have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le; exact_mod_cast (this.symm ▸ hm)
        refine ⟨m.toNat, Set.mem_Iic.mpr (by omega), ?_⟩; dsimp only [x]
        rw [hcast, jacobiInvPhase_jacobiPruferPhase hα hβ hn (Ioo_subset_Icc_self hθIoo), hcosθ]
  exact (eq_jacobiExtremum_of_strictAntiOn (by linarith) (by linarith) hn hanti him k hkn).symm

/-- Signed value `p_n^{(α, β)}(x_{k,n}) = (-1)^k r_n(Θ_n(k π))` (`-1 / 2 < α, β`, `1 ≤ n`, `k ≤ n`).
-/
theorem eval_normalizedJacobiPoly_jacobiExtremum_eq {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (normalizedJacobiPoly α β n).eval (jacobiExtremum α β n k) =
      (-1 : ℝ) ^ k * jacobiPruferAmp α β n (jacobiInvPhase α β n ((k : ℝ) * Real.pi)) := by
  rw [jacobiExtremum_eq_cos_jacobiInvPhase hα hβ hn hkn, ← jacobiAngularY_def,
    jacobiAngularY_eq_mul_cos hα hβ hn, jacobiPruferPhase_jacobiInvPhase hα hβ hn
      ⟨mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le,
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) Real.pi_pos.le⟩,
    Real.cos_nat_mul_pi, mul_comm]

/-- Modulus `|p_n^{(α, β)}(x_{k,n})| = r_n(Θ_n(k π))` (`-1 / 2 < α, β`, `1 ≤ n`, `k ≤ n`). -/
theorem abs_eval_normalizedJacobiPoly_jacobiExtremum_eq_amp {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    |(normalizedJacobiPoly α β n).eval (jacobiExtremum α β n k)| =
      jacobiPruferAmp α β n (jacobiInvPhase α β n ((k : ℝ) * Real.pi)) := by
  rw [eval_normalizedJacobiPoly_jacobiExtremum_eq hα hβ hn hkn, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_pos (jacobiPruferAmp_pos hα hβ hn _)]

end PhaseRange

/-! ### 3. Comparison of Consecutive Phases and Inverse Phases -/

section PhaseComparison

/-- Strict consecutive phase growth `φ_n(θ) < φ_{n+1}(θ)` throughout `(0, π)` (`-1 / 2 < α, β`,
`1 ≤ n`). -/
theorem jacobiPruferPhase_lt_succ {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    jacobiPruferPhase α β n θ < jacobiPruferPhase α β (n + 1) θ := by
  have hn1 : 1 ≤ n + 1 := by omega
  let g : ℝ → ℝ := fun t ↦ jacobiPruferPhase α β (n + 1) t - jacobiPruferPhase α β n t
  let g' : ℝ → ℝ := fun t ↦ jacobiPruferPhaseSpeed α β (n + 1) t - jacobiPruferPhaseSpeed α β n t
  have hg_cont := ((contDiff_jacobiPruferPhase hα hβ hn1).continuous.sub
    (contDiff_jacobiPruferPhase hα hβ hn).continuous).continuousOn (s := Set.Icc 0 θ)
  refine sub_pos.mp (TauCeti.lt_image_of_deriv_pos_boundary (g := g) (g' := g') hg_cont
    (fun t ht hzt ↦ ?_) (by dsimp only [g]; simp) ⟨hθ.1, le_rfl⟩)
  refine ⟨(hasDerivAt_jacobiPruferPhase hα hβ hn1 t).sub
    (hasDerivAt_jacobiPruferPhase hα hβ hn t), ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · dsimp only [g']
    rw [jacobiPruferPhaseSpeed_zero hα hβ hn1, jacobiPruferPhaseSpeed_zero hα hβ hn, ← sub_div]
    exact div_pos (sub_pos.mpr (jacobiFreq_lt_succ hα hβ n)) (by linarith)
  · have htIoo : t ∈ Set.Ioo 0 Real.pi := ⟨ht0, ht.2.trans_lt hθ.2⟩
    dsimp only [g']; rw [jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hn1 htIoo,
      jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hn htIoo, sub_eq_zero.mp hzt]
    linarith [jacobiFreq_lt_succ hα hβ n]

/-- Strict consecutive inverse-phase decrease `Θ_{n+1}(s) < Θ_n(s)` for `s ∈ (0, n π]`
(`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiInvPhase_succ_lt {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioc 0 ((n : ℝ) * Real.pi)) :
    jacobiInvPhase α β (n + 1) s < jacobiInvPhase α β n s := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hs_lt_succ : s < ((n + 1 : ℕ) : ℝ) * Real.pi :=
    hs.2.trans_lt (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self n) Real.pi_pos)
  have hsIcc_succ : s ∈ Set.Icc 0 (((n + 1 : ℕ) : ℝ) * Real.pi) := ⟨hs.1.le, hs_lt_succ.le⟩
  rcases lt_or_eq_of_le hs.2 with hlt | rfl
  · have hsIoo : s ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) := ⟨hs.1, hlt⟩
    have hθn := jacobiInvPhase_mem_Ioo hα hβ hn hsIoo
    rw [← (strictMonoOn_jacobiPruferPhase hα hβ hn1).lt_iff_lt
        (jacobiInvPhase_mem_Icc hα hβ hn1 hsIcc_succ) (Ioo_subset_Icc_self hθn),
      jacobiPruferPhase_jacobiInvPhase hα hβ hn1 hsIcc_succ]
    exact (jacobiPruferPhase_jacobiInvPhase hα hβ hn (Ioo_subset_Icc_self hsIoo)).symm.trans_lt
      (jacobiPruferPhase_lt_succ hα hβ hn hθn)
  · rw [jacobiInvPhase_nat_mul_pi hα hβ hn]
    exact (jacobiInvPhase_mem_Ioo hα hβ hn1 ⟨hs.1, hs_lt_succ⟩).2

end PhaseComparison

/-! ### 4. Comparison of the Frequency-Normalized Coefficient -/

section NormalizedCoefficient

private lemma mem_Ioo_succ_mul_pi {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo 0 ((n : ℝ) * Real.pi)) :
    s ∈ Set.Ioo 0 (((n + 1 : ℕ) : ℝ) * Real.pi) :=
  ⟨hs.1, hs.2.trans (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self n) Real.pi_pos)⟩

/-- Frequency-normalized angular coefficient `q_j(s) = H(Θ_j(s)) / ω_j` at phase `s`. -/
noncomputable def jacobiNormCoeff (α β : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  jacobiAngularCoeff α β (jacobiInvPhase α β j s) / jacobiFreq α β j

theorem jacobiNormCoeff_def (α β : ℝ) (j : ℕ) (s : ℝ) :
    jacobiNormCoeff α β j s = jacobiAngularCoeff α β (jacobiInvPhase α β j s) / jacobiFreq α β j :=
  by rfl

private noncomputable def jacobiCoeffRatio (α β θ : ℝ) : ℝ :=
  -deriv (jacobiAngularCoeff α β) θ / jacobiAngularCoeff α β θ ^ 2

private lemma jacobiCoeffRatio_eq_on_Ioo_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {θ : ℝ} (hθ₀ : θ ∈ Set.Ioo 0 (jacobiCoeffZero α β)) :
    jacobiCoeffRatio α β θ =
      (1 + Real.tan (θ / 2) ^ 2) * (α + 1 / 2 + (β + 1 / 2) * Real.tan (θ / 2) ^ 2) /
        (2 * (α + 1 / 2 - (β + 1 / 2) * Real.tan (θ / 2) ^ 2) ^ 2) := by
  have hθ : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, hθ₀.2.trans (jacobiCoeffZero_mem_Ioo hα hβ).2⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hH_eq : jacobiAngularCoeff α β θ =
      (α + 1 / 2 - (β + 1 / 2) * Real.tan (θ / 2) ^ 2) / Real.tan (θ / 2) := by
    rw [jacobiAngularCoeff_eq_cot_sub_tan α β hθ, Real.tan_eq_sin_div_cos]
    field_simp [hs.ne', hc.ne']
  have htan_pos : 0 < Real.tan (θ / 2) := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hnum_pos := (div_pos_iff_of_pos_right htan_pos).mp
    (hH_eq ▸ (jacobiAngularCoeff_pos_iff hα hβ hθ).mpr hθ₀.2)
  have hdH : -deriv (jacobiAngularCoeff α β) θ =
      (1 + Real.tan (θ / 2) ^ 2) * (α + 1 / 2 + (β + 1 / 2) * Real.tan (θ / 2) ^ 2) /
        (2 * Real.tan (θ / 2) ^ 2) := by
    rw [(hasDerivAt_jacobiAngularCoeff α β hθ).deriv, Real.tan_eq_sin_div_cos]
    field_simp [hs.ne', hc.ne']; rw [Real.cos_sq_add_sin_sq (θ / 2)]; ring
  rw [jacobiCoeffRatio, hdH, hH_eq]; field_simp [htan_pos.ne', hnum_pos.ne']

private lemma strictMonoOn_jacobiCoeffRatio {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    StrictMonoOn (jacobiCoeffRatio α β) (Set.Ioo 0 (jacobiCoeffZero α β)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt; have hcz := jacobiCoeffZero_mem_Ioo hα hβ
  have hθ₁_pi : θ₁ ∈ Set.Ioo 0 Real.pi := ⟨hθ₁.1, hθ₁.2.trans hcz.2⟩
  have hθ₂_pi : θ₂ ∈ Set.Ioo 0 Real.pi := ⟨hθ₂.1, hθ₂.2.trans hcz.2⟩
  set A := α + 1 / 2; set B := β + 1 / 2
  have hA : 0 < A := by dsimp only [A]; linarith
  have hB : 0 < B := by dsimp only [B]; linarith
  set u₁ := Real.tan (θ₁ / 2); set u₂ := Real.tan (θ₂ / 2)
  have hu₁_pos := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ₁_pi.1) (by linarith [hθ₁_pi.2])
  have hu_lt : u₁ < u₂ := Real.strictMonoOn_tan
    (⟨by linarith [hθ₁_pi.1, Real.pi_pos], by linarith [hθ₁_pi.2]⟩ :
      θ₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (⟨by linarith [hθ₂_pi.1, Real.pi_pos], by linarith [hθ₂_pi.2]⟩ :
      θ₂ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (by linarith)
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans hu_lt; set v₁ := u₁ ^ 2; set v₂ := u₂ ^ 2
  have hv₁_pos : 0 < v₁ := sq_pos_of_pos hu₁_pos
  have hv_lt : v₁ < v₂ := sq_lt_sq.mpr (by rwa [abs_of_pos hu₁_pos, abs_of_pos hu₂_pos])
  have hs₂ := Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₂_pi.1) (by linarith [hθ₂_pi.2, Real.pi_pos])
  have hc₂ : 0 < Real.cos (θ₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₂_pi.1, Real.pi_pos], by linarith [hθ₂_pi.2]⟩
  have hH₂_eq : jacobiAngularCoeff α β θ₂ = (A - B * v₂) / u₂ := by
    rw [jacobiAngularCoeff_eq_cot_sub_tan α β hθ₂_pi]; dsimp only [A, B, v₂, u₂]
    rw [Real.tan_eq_sin_div_cos]; field_simp [hs₂.ne', hc₂.ne']
  have hr₂ : 0 < A - B * v₂ := (div_pos_iff_of_pos_right hu₂_pos).mp
    (hH₂_eq ▸ (jacobiAngularCoeff_pos_iff hα hβ hθ₂_pi).mpr hθ₂.2)
  have hr₁ : 0 < A - B * v₁ := by nlinarith
  rw [jacobiCoeffRatio_eq_on_Ioo_zero hα hβ hθ₁, jacobiCoeffRatio_eq_on_Ioo_zero hα hβ hθ₂]
  change (1 + v₁) * (A + B * v₁) / (2 * (A - B * v₁) ^ 2) <
    (1 + v₂) * (A + B * v₂) / (2 * (A - B * v₂) ^ 2)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hd_pos : 0 < v₂ - v₁ := sub_pos.mpr hv_lt
  have hdiff : (1 + v₂) * (A + B * v₂) * (2 * (A - B * v₁) ^ 2) -
      (1 + v₁) * (A + B * v₁) * (2 * (A - B * v₂) ^ 2) =
      2 * (v₂ - v₁) * (A * (A * B * (v₂ - v₁) + A * (A - B * v₁) + 3 * (A - B * v₂) * B * v₁) +
        B * (2 * A * (A - B * v₁) + (A - B * v₂) * (A + B * v₁))) := by ring
  linarith [show 0 < 2 * (v₂ - v₁) *
    (A * (A * B * (v₂ - v₁) + A * (A - B * v₁) + 3 * (A - B * v₂) * B * v₁) +
      B * (2 * A * (A - B * v₁) + (A - B * v₂) * (A + B * v₁))) by positivity]

private lemma tendsto_sub_taylor_div_pow {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ (f x - taylorWithinEval f m Set.univ 0 x) / x ^ m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (hf.continuous_iteratedDeriv (m + 1) (by simp)).continuousOn
  set C := max M 0
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun x ↦ C / (Nat.factorial (m + 1) : ℝ) * x)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := m) (M := C) (x₀ := 0) (x := x)
      (fun t _ ↦ (hf.of_le (by simp)).contDiffAt) fun t ht ↦
        (hM t ⟨(Set.uIoo_of_lt hx.1 ▸ ht).1.le, (Set.uIoo_of_lt hx.1 ▸ ht).2.le.trans hx.2.le⟩
          |>.trans (le_max_left M 0))
    rw [sub_zero, abs_of_pos hx.1] at hrem
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hx.1, div_le_iff₀ (pow_pos hx.1 m)]
    exact hrem.trans_eq (by rw [pow_succ]; ring)
  · have ht0 := tendsto_id.const_mul (C / (Nat.factorial (m + 1) : ℝ)) (x := 𝓝 (0 : ℝ))
    rw [mul_zero] at ht0; exact ht0.mono_left nhdsWithin_le_nhds

private lemma taylorWithinEval_univ_three (f : ℝ → ℝ) (x : ℝ) :
    taylorWithinEval f 3 Set.univ 0 x = f 0 + deriv f 0 * x + deriv (deriv f) 0 / 2 * x ^ 2 +
      deriv (deriv (deriv f)) 0 / 6 * x ^ 3 := by
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
    iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, sub_zero, smul_eq_mul]; norm_num; ring

private lemma deriv_zero_of_even {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0)
    (heven : ∀ x : ℝ, g (-x) = g x) : deriv g 0 = 0 := by
  have hg0 : DifferentiableAt ℝ g (-(0 : ℝ)) := by rwa [neg_zero]
  have h1 := hg0.hasDerivAt.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg; rw [neg_zero] at h1
  have h2 := hg.hasDerivAt; nth_rw 1 [← _root_.funext heven] at h2; linarith [h1.unique h2]

private lemma tendsto_sin_sub_div_cube :
    Tendsto (fun x : ℝ ↦ (Real.sin x - x) / x ^ 3) (𝓝[>] 0) (𝓝 (-(1 / 6 : ℝ))) := by
  have hd2 : deriv (deriv Real.sin) = fun x ↦ -Real.sin x := by rw [Real.deriv_sin, Real.deriv_cos']
  have hd3 : deriv (deriv (deriv Real.sin)) = fun x ↦ -Real.cos x := by
    rw [hd2]; ext x; exact (Real.hasDerivAt_sin x).neg.deriv
  have heq : (fun x : ℝ ↦ (Real.sin x - x) / x ^ 3) =ᶠ[𝓝[>] 0]
      fun x ↦ (Real.sin x - taylorWithinEval Real.sin 3 Set.univ 0 x) / x ^ 3 - 1 / 6 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [taylorWithinEval_univ_three, hd3, hd2, Real.deriv_sin]
    simp only [Real.sin_zero, Real.cos_zero]; field_simp [hx.ne']; ring
  exact (((tendsto_sub_taylor_div_pow Real.contDiff_sin 3).sub_const (1 / 6)).congr' heq.symm).trans
    (by norm_num)

private lemma tendsto_jacobiAngularCoeff_sub_div {α β : ℝ} :
    Tendsto (fun θ : ℝ ↦ (jacobiAngularCoeff α β θ - (2 * α + 1) / θ) / θ) (𝓝[>] 0)
      (𝓝 (-((α + 1 / 2 + 3 * (β + 1 / 2)) / 6))) := by
  have hcos : Tendsto (fun θ : ℝ ↦ (Real.cos θ - (1 - θ ^ 2 / 2)) / θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hd2 : deriv (deriv Real.cos) = fun x ↦ -Real.cos x := by
      rw [Real.deriv_cos']; ext x; exact (Real.hasDerivAt_sin x).neg.deriv
    refine (tendsto_sub_taylor_div_pow Real.contDiff_cos 2).congr fun θ ↦ ?_
    rw [TauCeti.taylorWithinEval_univ_two, hd2, Real.deriv_cos']
    simp only [Real.cos_zero, Real.sin_zero]; ring
  have hg_lim := (((hcos.const_mul (α + β + 1)).sub
    (tendsto_sin_sub_div_cube.const_mul (2 * α + 1))).sub_const ((α + β + 1) / 2))
  rw [show (α + β + 1) * 0 - (2 * α + 1) * -(1 / 6 : ℝ) - (α + β + 1) / 2 =
    -((α + 1 / 2 + 3 * (β + 1 / 2)) / 6) by ring] at hg_lim
  have hsin_lim : Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul, Real.cos_zero] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  have hdiv := hg_lim.div hsin_lim one_ne_zero; rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  dsimp only [Pi.div_apply]; rw [jacobiAngularCoeff_def]
  field_simp [hθ.1.ne', (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne']; ring

private lemma tendsto_sin_mul_cos_sub_div_cube :
    Tendsto (fun x : ℝ ↦ (Real.sin x * Real.cos x - x) / x ^ 3) (𝓝[>] 0) (𝓝 (-(2 / 3 : ℝ))) := by
  have h2 : Tendsto (fun x : ℝ ↦ 2 * x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_id.const_mul (2 : ℝ) (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using mul_pos two_pos hx)
  have hlim := (tendsto_sin_sub_div_cube.comp h2).const_mul 4
  rw [show (4 : ℝ) * -(1 / 6 : ℝ) = -(2 / 3 : ℝ) by norm_num] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]; rw [Real.sin_two_mul]; field_simp [hx.ne']; ring

theorem tendsto_jacobiNormCoeff_sub_div {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun s : ℝ ↦ (jacobiNormCoeff α β j s - (2 * α + 1) / ((2 * α + 2) * s)) / s) (𝓝[>] 0)
      (𝓝 (8 * (α + 1 / 2) ^ 2 / (3 * (2 * α + 2) * (2 * α + 4)) -
        3 * ((α + 1 / 2 + 3 * (β + 1 / 2)) / 6) * (2 * α + 2) /
          ((2 * α + 4) * jacobiFreq α β j ^ 2))) := by
  set A := α + 1 / 2; set B := β + 1 / 2; set δ := (A + 3 * B) / 6
  set ω := jacobiFreq α β j; set φ := jacobiPruferPhase α β j
  set spd := jacobiPruferPhaseSpeed α β j; set Θ := jacobiInvPhase α β j
  have hω : 0 < ω := jacobiFreq_pos hα hβ hj; have hA_pos : 0 < A := by dsimp only [A]; linarith
  have h2A1 : 2 * α + 2 = 2 * A + 1 := by dsimp only [A]; ring
  have h2A3 : 2 * α + 4 = 2 * A + 3 := by dsimp only [A]; ring
  set κ := ω / (2 * A + 1); have hκ_pos : 0 < κ := div_pos hω (by linarith)
  have hω_eq : ω = (2 * A + 1) * κ := by dsimp only [κ]; field_simp [(by linarith : 2 * A + 1 ≠ 0)]
  have hφ_cd := contDiff_jacobiPruferPhase hα hβ hj
  have hspd_cd := contDiff_jacobiPruferPhaseSpeed hα hβ hj
  have hdφ_eq : deriv φ = spd := _root_.funext (deriv_jacobiPruferPhase hα hβ hj)
  have hspd0 : spd 0 = κ := by
    dsimp only [spd, κ, ω]; rw [jacobiPruferPhaseSpeed_zero hα hβ hj, h2A1]
  have hdspd0 : deriv spd 0 = 0 := deriv_zero_of_even
    ((hspd_cd.differentiable (by simp)).differentiableAt) (jacobiPruferPhaseSpeed_neg α β j)
  set η := deriv (deriv spd) 0 / 6
  have htay_φ : ∀ θ : ℝ, taylorWithinEval φ 3 Set.univ 0 θ = κ * θ + η * θ ^ 3 := fun θ ↦ by
    rw [taylorWithinEval_univ_three,
      show deriv (deriv (deriv φ)) = deriv (deriv spd) by rw [hdφ_eq],
      show deriv (deriv φ) = deriv spd by rw [hdφ_eq], hdφ_eq, hspd0, hdspd0]
    dsimp only [φ, η]; rw [jacobiPruferPhase_zero]; ring
  have hφ_cube : Tendsto (fun θ : ℝ ↦ (φ θ - κ * θ) / θ ^ 3) (𝓝[>] 0) (𝓝 η) :=
    (((tendsto_sub_taylor_div_pow hφ_cd 3).add_const η).congr' (by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      rw [htay_φ θ]; field_simp [hθ.ne']; ring)).trans (by rw [zero_add])
  have hspd_sq : Tendsto (fun θ : ℝ ↦ (spd θ - κ) / θ ^ 2) (𝓝[>] 0) (𝓝 (3 * η)) :=
    (((tendsto_sub_taylor_div_pow (f := spd) hspd_cd 2).add_const (3 * η)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      rw [TauCeti.taylorWithinEval_univ_two, hspd0, hdspd0]; dsimp only [η]
      field_simp [hθ.ne']; ring)).trans (by rw [zero_add])
  have hφ_slope : Tendsto (fun θ : ℝ ↦ φ θ / θ) (𝓝[>] 0) (𝓝 κ) := by
    rw [← hspd0]; dsimp only [φ, spd]; simpa [jacobiPruferPhase_zero, div_eq_inv_mul] using
      (hasDerivAt_jacobiPruferPhase hα hβ hj 0).tendsto_slope_zero_right
  have hφ_nhds : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨by simpa [φ, jacobiPruferPhase_zero] using
      (hasDerivAt_jacobiPruferPhase hα hβ hj 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      ?_⟩
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    simpa [φ, jacobiPruferPhase_zero] using strictMonoOn_jacobiPruferPhase hα hβ hj
      ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hθ) hθ.1
  have hsc_slope : Tendsto (fun x : ℝ ↦ Real.sin x * Real.cos x / x) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.sin x * Real.cos x) 1 0 :=
      ((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).congr_deriv
        (by rw [Real.sin_zero, Real.cos_zero]; ring)
    simpa [Real.sin_zero, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have hode_lim := (((hspd_sq.add (hφ_cube.const_mul (2 * A))).add
    (((tendsto_sin_mul_cos_sub_div_cube.comp hφ_nhds).mul (hφ_slope.pow 3)).const_mul (2 * A))).add
    (((tendsto_jacobiAngularCoeff_sub_div (α := α) (β := β)).mul
      (hsc_slope.comp hφ_nhds)).mul hφ_slope))
  have hode_zero : (fun θ : ℝ ↦ (spd θ - κ) / θ ^ 2 + 2 * A * ((φ θ - κ * θ) / θ ^ 3) +
      2 * A * (((Real.sin (φ θ) * Real.cos (φ θ) - φ θ) / φ θ ^ 3) * (φ θ / θ) ^ 3) +
      ((jacobiAngularCoeff α β θ - (2 * α + 1) / θ) / θ) *
        (Real.sin (φ θ) * Real.cos (φ θ) / φ θ) * (φ θ / θ)) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hφ_pos : 0 < φ θ := by
      simpa [φ, jacobiPruferPhase_zero] using strictMonoOn_jacobiPruferPhase hα hβ hj
        ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hθ) hθ.1
    rw [Pi.zero_apply, show spd θ = ω - jacobiAngularCoeff α β θ * (Real.sin (φ θ) * Real.cos (φ θ))
      by dsimp only [spd, ω, φ]; rw [jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hj hθ, mul_assoc],
      hω_eq, show 2 * α + 1 = 2 * A by dsimp only [A]; ring]
    field_simp [hθ.1.ne', hφ_pos.ne']; ring
  have hη_rel : 3 * η + 2 * A * η + 2 * A * (-(2 / 3 : ℝ) * κ ^ 3) + (-δ) * 1 * κ = 0 :=
    tendsto_nhds_unique (hode_lim.congr' hode_zero) tendsto_const_nhds
  have hη_val : η = (4 * A / 3 * κ ^ 3 + δ * κ) / (2 * A + 3) := by
    rw [eq_div_iff (by linarith : 2 * A + 3 ≠ 0)]; linarith
  have hjpi_pos : 0 < (j : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
  have hΘ_nhds : Tendsto Θ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    have hcont0 := (continuousOn_jacobiInvPhase hα hβ hj) 0 ⟨le_rfl, hjpi_pos.le⟩
    have hle := (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self).trans
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGE hjpi_pos))
    refine ⟨by simpa [Θ, jacobiInvPhase_zero hα hβ hj] using hcont0.tendsto.mono_left hle, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hjpi_pos] with s hs using (jacobiInvPhase_mem_Ioo hα hβ hj hs).1
  have hs_div_Θ : Tendsto (fun s : ℝ ↦ s / Θ s) (𝓝[>] 0) (𝓝 κ) :=
    (hφ_slope.comp hΘ_nhds).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hjpi_pos] with s hs
      dsimp only [Function.comp_apply, φ, Θ]
      rw [jacobiPruferPhase_jacobiInvPhase hα hβ hj (Ioo_subset_Icc_self hs)])
  have hΘ_div_s : Tendsto (fun s : ℝ ↦ Θ s / s) (𝓝[>] 0) (𝓝 κ⁻¹) :=
    (hs_div_Θ.inv₀ hκ_pos.ne').congr fun s ↦ inv_div s (Θ s)
  have hΘ_cube : Tendsto (fun s : ℝ ↦ (Θ s - s / κ) / s ^ 3) (𝓝[>] 0) (𝓝 (-η / κ ^ 4)) := by
    have hcomp := (((hφ_cube.comp hΘ_nhds).const_mul (-κ⁻¹)).mul (hΘ_div_s.pow 3))
    rw [show -κ⁻¹ * η * (κ⁻¹) ^ 3 = -η / κ ^ 4 by field_simp [hκ_pos.ne']] at hcomp
    refine hcomp.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hjpi_pos] with s hs
    have hΘ_pos : 0 < Θ s := (jacobiInvPhase_mem_Ioo hα hβ hj hs).1
    dsimp only [Function.comp_apply]
    rw [show φ (Θ s) = s from jacobiPruferPhase_jacobiInvPhase hα hβ hj (Ioo_subset_Icc_self hs)]
    field_simp [hs.1.ne', hΘ_pos.ne', hκ_pos.ne']; ring
  have hq_lim := (((tendsto_jacobiAngularCoeff_sub_div (α := α) (β := β)).comp hΘ_nhds |>.mul
    hΘ_div_s).const_mul ω⁻¹).sub ((hΘ_cube.mul hs_div_Θ).const_mul ((2 * α + 1) / (2 * α + 2)))
  have htarget : ω⁻¹ * (-δ * κ⁻¹) - (2 * α + 1) / (2 * α + 2) * (-η / κ ^ 4 * κ) =
      8 * A ^ 2 / (3 * (2 * α + 2) * (2 * α + 4)) -
        3 * δ * (2 * α + 2) / ((2 * α + 4) * ω ^ 2) := by
    rw [hη_val, show 2 * α + 1 = 2 * A by dsimp only [A]; ring, h2A1, h2A3]; dsimp only [κ]
    field_simp [hω.ne', (by linarith : 2 * A + 1 ≠ 0), (by linarith : 2 * A + 3 ≠ 0)]; ring
  rw [htarget] at hq_lim; refine hq_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hjpi_pos] with s hs
  have hΘ_pos : 0 < Θ s := (jacobiInvPhase_mem_Ioo hα hβ hj hs).1
  dsimp only [Function.comp_apply]; rw [jacobiNormCoeff_def]
  change _ = (jacobiAngularCoeff α β (Θ s) / ω - _) / s
  rw [hω_eq, show 2 * α + 1 = 2 * A by dsimp only [A]; ring, h2A1]
  field_simp [hs.1.ne', hΘ_pos.ne', hκ_pos.ne', (by linarith : 2 * A + 1 ≠ 0)]; ring

private lemma one_sub_jacobiNormCoeff_mul_sin_mul_cos_eq {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : s ∈ Set.Ioo 0 ((j : ℝ) * Real.pi)) :
    1 - jacobiNormCoeff α β j s * (Real.sin s * Real.cos s) =
      deriv (jacobiPruferPhase α β j) (jacobiInvPhase α β j s) / jacobiFreq α β j := by
  rw [deriv_jacobiPruferPhase hα hβ hj,
    jacobiPruferPhaseSpeed_eq_on_Ioo hα hβ hj (jacobiInvPhase_mem_Ioo hα hβ hj hs),
    jacobiPruferPhase_jacobiInvPhase hα hβ hj (Ioo_subset_Icc_self hs), jacobiNormCoeff_def]
  field_simp [(jacobiFreq_pos hα hβ hj).ne']

theorem one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : s ∈ Set.Ioo 0 ((j : ℝ) * Real.pi)) :
    0 < 1 - jacobiNormCoeff α β j s * (Real.sin s * Real.cos s) :=
  one_sub_jacobiNormCoeff_mul_sin_mul_cos_eq hα hβ hj hs ▸ div_pos
    (deriv_jacobiPruferPhase_pos hα hβ hj (jacobiInvPhase_mem_Ioo hα hβ hj hs))
    (jacobiFreq_pos hα hβ hj)

theorem hasDerivAt_jacobiNormCoeff {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : s ∈ Set.Ioo 0 ((j : ℝ) * Real.pi)) :
    HasDerivAt (jacobiNormCoeff α β j)
      (deriv (jacobiAngularCoeff α β) (jacobiInvPhase α β j s) /
        (jacobiFreq α β j ^ 2 * (1 - jacobiNormCoeff α β j s * (Real.sin s * Real.cos s)))) s := by
  have hθ := jacobiInvPhase_mem_Ioo hα hβ hj hs
  have hcomp := ((hasDerivAt_jacobiAngularCoeff α β hθ).differentiableAt.hasDerivAt.comp s
    (hasDerivAt_jacobiInvPhase hα hβ hj hs)).div_const (jacobiFreq α β j)
  change HasDerivAt (jacobiNormCoeff α β j) _ s at hcomp; refine hcomp.congr_deriv ?_
  rw [one_sub_jacobiNormCoeff_mul_sin_mul_cos_eq hα hβ hj hs]
  field_simp [(jacobiFreq_pos hα hβ hj).ne', (deriv_jacobiPruferPhase_pos hα hβ hj hθ).ne']

private lemma jacobiNormCoeff_lt_succ_of_lt_phase_zero {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo 0 ((n : ℝ) * Real.pi))
    (hlt_s₀ : s < jacobiPruferPhase α β n (jacobiCoeffZero α β)) :
    jacobiNormCoeff α β n s < jacobiNormCoeff α β (n + 1) s := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hωn := jacobiFreq_pos hα hβ hn; have hωn1 := jacobiFreq_pos hα hβ hn1
  set θ₀ := jacobiCoeffZero α β; have hθ₀ := jacobiCoeffZero_mem_Ioo hα hβ
  set δ := (α + 1 / 2 + 3 * (β + 1 / 2)) / 6
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hdiff_lim := (tendsto_jacobiNormCoeff_sub_div hα hβ hn1).sub
    (tendsto_jacobiNormCoeff_sub_div hα hβ hn)
  set C_pos := 3 * δ * (2 * α + 2) / (2 * α + 4) *
    (1 / jacobiFreq α β n ^ 2 - 1 / jacobiFreq α β (n + 1) ^ 2)
  have hlim_eq : (8 * (α + 1 / 2) ^ 2 / (3 * (2 * α + 2) * (2 * α + 4)) -
      3 * δ * (2 * α + 2) / ((2 * α + 4) * jacobiFreq α β (n + 1) ^ 2)) -
      (8 * (α + 1 / 2) ^ 2 / (3 * (2 * α + 2) * (2 * α + 4)) -
        3 * δ * (2 * α + 2) / ((2 * α + 4) * jacobiFreq α β n ^ 2)) = C_pos := by
    rw [sub_sub_sub_cancel_left]; dsimp only [C_pos]
    field_simp [hωn.ne', hωn1.ne', (by linarith : 2 * α + 4 ≠ 0)]
  rw [hlim_eq] at hdiff_lim
  have hC_pos : 0 < C_pos := by
    dsimp only [C_pos]
    have hsq_lt : jacobiFreq α β n ^ 2 < jacobiFreq α β (n + 1) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hωn, abs_of_pos hωn1]; exact jacobiFreq_lt_succ hα hβ n)
    exact mul_pos (div_pos (mul_pos (mul_pos three_pos hδ_pos) (by linarith)) (by linarith))
      (sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hωn) hsq_lt))
  have hdiff_lim' : Tendsto
      (fun t : ℝ ↦ (jacobiNormCoeff α β (n + 1) t - jacobiNormCoeff α β n t) / t)
      (𝓝[>] 0) (𝓝 C_pos) := hdiff_lim.congr fun _ ↦ by ring
  obtain ⟨a, ha_gt, haIoo⟩ :=
    (((hdiff_lim'.eventually (eventually_gt_nhds hC_pos)).and (Ioo_mem_nhdsGT hs.1))).exists
  let f : ℝ → ℝ := fun t ↦ jacobiNormCoeff α β (n + 1) t - jacobiNormCoeff α β n t
  let f' : ℝ → ℝ := fun t ↦
    deriv (jacobiAngularCoeff α β) (jacobiInvPhase α β (n + 1) t) / (jacobiFreq α β (n + 1) ^ 2 *
      (1 - jacobiNormCoeff α β (n + 1) t * (Real.sin t * Real.cos t))) -
    deriv (jacobiAngularCoeff α β) (jacobiInvPhase α β n t) /
      (jacobiFreq α β n ^ 2 * (1 - jacobiNormCoeff α β n t * (Real.sin t * Real.cos t)))
  have hf_deriv : ∀ t ∈ Set.Icc a s, HasDerivAt f (f' t) t := fun t ht ↦ by
    have ht_n : t ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) := ⟨haIoo.1.trans_le ht.1, ht.2.trans_lt hs.2⟩
    exact (hasDerivAt_jacobiNormCoeff hα hβ hn1 (mem_Ioo_succ_mul_pi ht_n)).sub
      (hasDerivAt_jacobiNormCoeff hα hβ hn ht_n)
  refine sub_pos.mp (TauCeti.lt_image_of_deriv_pos_boundary (g := f) (g' := f')
    (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt) (fun t ht hzt ↦ ?_)
    ((div_pos_iff_of_pos_right haIoo.1).mp ha_gt).le ⟨haIoo.2, le_rfl⟩)
  refine ⟨hf_deriv t ht, ?_⟩
  have ht_n : t ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) := ⟨haIoo.1.trans_le ht.1, ht.2.trans_lt hs.2⟩
  have ht_n1 := mem_Ioo_succ_mul_pi ht_n
  have hq_eq : jacobiNormCoeff α β (n + 1) t = jacobiNormCoeff α β n t := sub_eq_zero.mp hzt
  have hθt_n := jacobiInvPhase_mem_Ioo hα hβ hn ht_n
  have hθt_n1 := jacobiInvPhase_mem_Ioo hα hβ hn1 ht_n1
  have hθt_lt_θ₀ : jacobiInvPhase α β n t < θ₀ := by
    have hs₀_Icc := (bijOn_jacobiPruferPhase hα hβ hn).mapsTo (Ioo_subset_Icc_self hθ₀)
    simpa [jacobiInvPhase_jacobiPruferPhase hα hβ hn (Ioo_subset_Icc_self hθ₀)] using
      strictMonoOn_jacobiInvPhase hα hβ hn (Ioo_subset_Icc_self ht_n) hs₀_Icc (ht.2.trans_lt hlt_s₀)
  have hΘ_lt := jacobiInvPhase_succ_lt hα hβ hn ⟨ht_n.1, ht_n.2.le⟩
  have hL_lt := strictMonoOn_jacobiCoeffRatio hα hβ ⟨hθt_n1.1, hΘ_lt.trans hθt_lt_θ₀⟩
    ⟨hθt_n.1, hθt_lt_θ₀⟩ hΘ_lt
  have hHn_pos := (jacobiAngularCoeff_pos_iff hα hβ hθt_n).mpr hθt_lt_θ₀
  have hHn1_pos := (jacobiAngularCoeff_pos_iff hα hβ hθt_n1).mpr (hΘ_lt.trans hθt_lt_θ₀)
  have hq_pos : 0 < jacobiNormCoeff α β n t := by
    rw [jacobiNormCoeff_def]; exact div_pos hHn_pos hωn
  have hden_pos := one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hα hβ hn ht_n
  have hd1 : deriv (jacobiAngularCoeff α β) (jacobiInvPhase α β (n + 1) t) /
      jacobiFreq α β (n + 1) ^ 2 = -jacobiCoeffRatio α β (jacobiInvPhase α β (n + 1) t) *
        jacobiNormCoeff α β (n + 1) t ^ 2 := by
    rw [jacobiCoeffRatio, jacobiNormCoeff_def]; field_simp [hωn1.ne', hHn1_pos.ne']
  have hd0 : deriv (jacobiAngularCoeff α β) (jacobiInvPhase α β n t) / jacobiFreq α β n ^ 2 =
      -jacobiCoeffRatio α β (jacobiInvPhase α β n t) * jacobiNormCoeff α β n t ^ 2 := by
    rw [jacobiCoeffRatio, jacobiNormCoeff_def]; field_simp [hωn.ne', hHn_pos.ne']
  have hf'_eq : f' t = jacobiNormCoeff α β n t ^ 2 /
      (1 - jacobiNormCoeff α β n t * (Real.sin t * Real.cos t)) *
      (jacobiCoeffRatio α β (jacobiInvPhase α β n t) -
        jacobiCoeffRatio α β (jacobiInvPhase α β (n + 1) t)) := by
    dsimp only [f']; rw [hq_eq, ← div_div, ← div_div (deriv (jacobiAngularCoeff α β) _),
      hd1, hd0, hq_eq]; field_simp [hden_pos.ne']; ring
  rw [hf'_eq]; exact mul_pos (div_pos (sq_pos_of_pos hq_pos) hden_pos) (sub_pos.mpr hL_lt)

/-- Strict growth `q_n(s) < q_{n+1}(s)` of the frequency-normalized angular coefficient throughout
`(0, n π)` (`-1 / 2 < α, β`, `1 ≤ n`). -/
theorem jacobiNormCoeff_lt_succ {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo 0 ((n : ℝ) * Real.pi)) :
    jacobiNormCoeff α β n s < jacobiNormCoeff α β (n + 1) s := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hωn := jacobiFreq_pos hα hβ hn; have hωn1 := jacobiFreq_pos hα hβ hn1
  set θ₀ := jacobiCoeffZero α β; have hθ₀ := jacobiCoeffZero_mem_Ioo hα hβ
  set s₀ := jacobiPruferPhase α β n θ₀; set s₁ := jacobiPruferPhase α β (n + 1) θ₀
  have hs_succ := mem_Ioo_succ_mul_pi hs
  have hθn := jacobiInvPhase_mem_Ioo hα hβ hn hs
  have hθn1 := jacobiInvPhase_mem_Ioo hα hβ hn1 hs_succ
  have hs₁_Icc := (bijOn_jacobiPruferPhase hα hβ hn1).mapsTo (Ioo_subset_Icc_self hθ₀)
  rcases lt_trichotomy s s₀ with hlt_s₀ | rfl | hgt_s₀
  · exact jacobiNormCoeff_lt_succ_of_lt_phase_zero hα hβ hn hs hlt_s₀
  · have hqn_zero : jacobiNormCoeff α β n s₀ = 0 := by
      rw [jacobiNormCoeff_def, jacobiInvPhase_jacobiPruferPhase hα hβ hn (Ioo_subset_Icc_self hθ₀),
        jacobiAngularCoeff_jacobiCoeffZero hα hβ, zero_div]
    have hθn1_lt : jacobiInvPhase α β (n + 1) s₀ < θ₀ := by
      simpa [s₁, jacobiInvPhase_jacobiPruferPhase hα hβ hn1 (Ioo_subset_Icc_self hθ₀)] using
        strictMonoOn_jacobiInvPhase hα hβ hn1 (Ioo_subset_Icc_self hs_succ) hs₁_Icc
          (jacobiPruferPhase_lt_succ hα hβ hn hθ₀)
    rw [hqn_zero, jacobiNormCoeff_def]
    exact div_pos ((jacobiAngularCoeff_pos_iff hα hβ hθn1).mpr hθn1_lt) hωn1
  · have hs₀_Icc := (bijOn_jacobiPruferPhase hα hβ hn).mapsTo (Ioo_subset_Icc_self hθ₀)
    have hθ₀_lt_θn : θ₀ < jacobiInvPhase α β n s := by
      simpa [s₀, jacobiInvPhase_jacobiPruferPhase hα hβ hn (Ioo_subset_Icc_self hθ₀)] using
        strictMonoOn_jacobiInvPhase hα hβ hn hs₀_Icc (Ioo_subset_Icc_self hs) hgt_s₀
    have hqn_neg : jacobiNormCoeff α β n s < 0 := by
      rw [jacobiNormCoeff_def]
      exact div_neg_of_neg_of_pos ((jacobiAngularCoeff_neg_iff hα hβ hθn).mpr hθ₀_lt_θn) hωn
    rcases le_or_gt s s₁ with hle_s₁ | hgt_s₁
    · have hθn1_le : jacobiInvPhase α β (n + 1) s ≤ θ₀ := by
        simpa [s₁, jacobiInvPhase_jacobiPruferPhase hα hβ hn1 (Ioo_subset_Icc_self hθ₀)] using
          (strictMonoOn_jacobiInvPhase hα hβ hn1).monotoneOn (Ioo_subset_Icc_self hs_succ)
            hs₁_Icc hle_s₁
      have hanti_val := (strictAntiOn_jacobiAngularCoeff hα hβ).antitoneOn hθn1 hθ₀ hθn1_le
      rw [jacobiAngularCoeff_jacobiCoeffZero hα hβ] at hanti_val
      exact hqn_neg.trans_le (by rw [jacobiNormCoeff_def]; exact div_nonneg hanti_val hωn1.le)
    · have hθ₀_lt_θn1 : θ₀ < jacobiInvPhase α β (n + 1) s := by
        simpa [s₁, jacobiInvPhase_jacobiPruferPhase hα hβ hn1 (Ioo_subset_Icc_self hθ₀)] using
          strictMonoOn_jacobiInvPhase hα hβ hn1 hs₁_Icc (Ioo_subset_Icc_self hs_succ) hgt_s₁
      have hHn1_neg := (jacobiAngularCoeff_neg_iff hα hβ hθn1).mpr hθ₀_lt_θn1
      have hH_lt := strictAntiOn_jacobiAngularCoeff hα hβ hθn1 hθn
        (jacobiInvPhase_succ_lt hα hβ hn ⟨hs.1, hs.2.le⟩)
      rw [jacobiNormCoeff_def, jacobiNormCoeff_def]
      refine (div_lt_div_of_pos_right hH_lt hωn).trans ?_
      have hdiv := div_lt_div_of_pos_left (neg_pos.mpr hHn1_neg) hωn (jacobiFreq_lt_succ hα hβ n)
      rw [neg_div, neg_div] at hdiv; linarith

end NormalizedCoefficient

/-! ### 5. Equal-Phase Amplitude Comparison -/

section AmplitudeComparison

/-- Prüfer amplitude `R_j(s) = r_j(Θ_j(s))` parameterized by phase `s`. -/
noncomputable def jacobiPhaseAmp (α β : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  jacobiPruferAmp α β j (jacobiInvPhase α β j s)

theorem jacobiPhaseAmp_def (α β : ℝ) (j : ℕ) (s : ℝ) :
    jacobiPhaseAmp α β j s = jacobiPruferAmp α β j (jacobiInvPhase α β j s) := by rfl

@[simp, grind =]
theorem jacobiPhaseAmp_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {j : ℕ} (hj : 1 ≤ j) :
    jacobiPhaseAmp α β j 0 = 1 := by
  rw [jacobiPhaseAmp_def, jacobiInvPhase_zero hα hβ hj, jacobiPruferAmp_zero hα β j]

/-- Positivity `0 < jacobiPhaseAmp α β j s` (`-1 / 2 < α, β`, `1 ≤ j`). -/
theorem jacobiPhaseAmp_pos {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {j : ℕ} (hj : 1 ≤ j)
    (s : ℝ) : 0 < jacobiPhaseAmp α β j s := jacobiPruferAmp_pos hα hβ hj (jacobiInvPhase α β j s)

/-- Continuity of `jacobiPhaseAmp α β j` on `[0, j π]` (`-1 / 2 < α, β`, `1 ≤ j`). -/
theorem continuousOn_jacobiPhaseAmp {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {j : ℕ}
    (hj : 1 ≤ j) : ContinuousOn (jacobiPhaseAmp α β j) (Set.Icc 0 ((j : ℝ) * Real.pi)) :=
  (contDiff_jacobiPruferAmp hα hβ hj).continuous.comp_continuousOn
    (continuousOn_jacobiInvPhase hα hβ hj)

private lemma hasDerivAt_log_jacobiPhaseAmp {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : s ∈ Set.Ioo 0 ((j : ℝ) * Real.pi)) :
    HasDerivAt (fun t ↦ Real.log (jacobiPhaseAmp α β j t))
      (-jacobiNormCoeff α β j s * Real.sin s ^ 2 /
        (1 - jacobiNormCoeff α β j s * (Real.sin s * Real.cos s))) s := by
  have hθ := jacobiInvPhase_mem_Ioo hα hβ hj hs
  have hr_pos := (jacobiPhaseAmp_pos hα hβ hj s).ne'
  have hR : HasDerivAt (jacobiPhaseAmp α β j)
      ((-jacobiAngularCoeff α β (jacobiInvPhase α β j s) * jacobiPhaseAmp α β j s *
        Real.sin (jacobiPruferPhase α β j (jacobiInvPhase α β j s)) ^ 2) *
        (deriv (jacobiPruferPhase α β j) (jacobiInvPhase α β j s))⁻¹) s :=
    (hasDerivAt_jacobiPruferAmp_on_Ioo hα hβ hj hθ).comp s (hasDerivAt_jacobiInvPhase hα hβ hj hs)
  refine (hR.log hr_pos).congr_deriv ?_
  rw [jacobiPruferPhase_jacobiInvPhase hα hβ hj (Ioo_subset_Icc_self hs),
    one_sub_jacobiNormCoeff_mul_sin_mul_cos_eq hα hβ hj hs, jacobiNormCoeff_def]
  field_simp [hr_pos, (jacobiFreq_pos hα hβ hj).ne', (deriv_jacobiPruferPhase_pos hα hβ hj hθ).ne']

/-- Equal-phase amplitude inequality `R_{n+1}(s) < R_n(s)` on `(0, n π]` (`-1 / 2 < α, β`, `1 ≤ n`).
-/
theorem jacobiPhaseAmp_succ_lt {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Set.Ioc 0 ((n : ℝ) * Real.pi)) :
    jacobiPhaseAmp α β (n + 1) s < jacobiPhaseAmp α β n s := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hpi_le_npi : Real.pi ≤ (n : ℝ) * Real.pi := by
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (1 : ℝ) ≤ n) Real.pi_pos.le
  let F : ℝ → ℝ := fun t ↦ Real.log (jacobiPhaseAmp α β (n + 1) t) -
    Real.log (jacobiPhaseAmp α β n t)
  have hF0 : F 0 = 0 := by
    dsimp only [F]; rw [jacobiPhaseAmp_zero hα hβ hn1, jacobiPhaseAmp_zero hα hβ hn, sub_self]
  have hF_cont : ContinuousOn F (Set.Icc 0 ((n : ℝ) * Real.pi)) :=
    (((continuousOn_jacobiPhaseAmp hα hβ hn1).mono (Icc_subset_Icc_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast n.le_succ) Real.pi_pos.le))).log
      fun t _ ↦ (jacobiPhaseAmp_pos hα hβ hn1 t).ne').sub
      ((continuousOn_jacobiPhaseAmp hα hβ hn).log fun t _ ↦ (jacobiPhaseAmp_pos hα hβ hn t).ne')
  have hF_deriv : ∀ t ∈ Set.Ioo 0 ((n : ℝ) * Real.pi),
      HasDerivAt F (-(jacobiNormCoeff α β (n + 1) t - jacobiNormCoeff α β n t) * Real.sin t ^ 2 /
        ((1 - jacobiNormCoeff α β (n + 1) t * (Real.sin t * Real.cos t)) *
          (1 - jacobiNormCoeff α β n t * (Real.sin t * Real.cos t)))) t := fun t ht ↦ by
    have ht_n1 := mem_Ioo_succ_mul_pi ht
    refine ((hasDerivAt_log_jacobiPhaseAmp hα hβ hn1 ht_n1).sub
      (hasDerivAt_log_jacobiPhaseAmp hα hβ hn ht)).congr_deriv ?_
    rw [div_sub_div _ _ (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hα hβ hn1 ht_n1).ne'
      (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hα hβ hn ht).ne']; congr 1; ring
  have hF_anti : AntitoneOn F (Set.Icc 0 ((n : ℝ) * Real.pi)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 ((n : ℝ) * Real.pi)) hF_cont
      (fun t ht ↦
        (hF_deriv t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hF_deriv t ht).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_pos.mpr (jacobiNormCoeff_lt_succ hα hβ hn ht)).le) (sq_nonneg _))
          (mul_pos (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hα hβ hn1 (mem_Ioo_succ_mul_pi ht))
            (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hα hβ hn ht)).le
  have hF_strict : StrictAntiOn F (Set.Icc 0 Real.pi) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
      (hF_cont.mono (Icc_subset_Icc_right hpi_le_npi)) fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_n : t ∈ Set.Ioo 0 ((n : ℝ) * Real.pi) := ⟨ht.1, ht.2.trans_le hpi_le_npi⟩
        rw [(hF_deriv t ht_n).deriv]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
          (neg_neg_of_pos (sub_pos.mpr (jacobiNormCoeff_lt_succ hα hβ hn ht_n)))
          (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)))
          (mul_pos (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hα hβ hn1
            (mem_Ioo_succ_mul_pi ht_n))
            (one_sub_jacobiNormCoeff_mul_sin_mul_cos_pos hα hβ hn ht_n))
  have hFs_neg : F s < 0 := by
    rw [← hF0]; rcases le_or_gt s Real.pi with hle_pi | hgt_pi
    · exact hF_strict ⟨le_rfl, Real.pi_pos.le⟩ ⟨hs.1.le, hle_pi⟩ hs.1
    · exact (hF_anti ⟨Real.pi_pos.le, hpi_le_npi⟩ ⟨hs.1.le, hs.2⟩ hgt_pi.le).trans_lt
        (hF_strict ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos)
  exact (Real.log_lt_log_iff (jacobiPhaseAmp_pos hα hβ hn1 s)
    (jacobiPhaseAmp_pos hα hβ hn s)).mp (sub_neg.mp hFs_neg)

end AmplitudeComparison

/-! ### 6. Main Theorem on Jacobi Extrema and the Szegő Conjecture -/

section MainTheorem

/-- Strict decrease `|p_{n+1}^{(α, β)}(x_{k,n+1})| < |p_n^{(α, β)}(x_{k,n})|` (`-1 / 2 < α, β`,
`1 ≤ n`, `1 ≤ k ≤ n`). -/
theorem abs_eval_normalizedJacobiPoly_jacobiExtremum_succ_lt {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |(normalizedJacobiPoly α β (n + 1)).eval (jacobiExtremum α β (n + 1) k)| <
      |(normalizedJacobiPoly α β n).eval (jacobiExtremum α β n k)| := by
  rw [abs_eval_normalizedJacobiPoly_jacobiExtremum_eq_amp hα hβ (by omega) (by omega),
    abs_eval_normalizedJacobiPoly_jacobiExtremum_eq_amp hα hβ hn hkn,
    ← jacobiPhaseAmp_def, ← jacobiPhaseAmp_def]
  exact jacobiPhaseAmp_succ_lt hα hβ hn ⟨mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos,
    mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) Real.pi_pos.le⟩

/-- Strict decrease of `|P_n^{(α, β)}(x_{k,n})| / P_n^{(α, β)}(1)` (`-1 / 2 < α, β`, `1 ≤ n`,
`1 ≤ k ≤ n`). -/
theorem abs_eval_jacobiPoly_div_eval_one_succ_lt {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |(jacobiPoly ℝ α β (n + 1)).eval (jacobiExtremum α β (n + 1) k)| /
        (jacobiPoly ℝ α β (n + 1)).eval 1 <
      |(jacobiPoly ℝ α β n).eval (jacobiExtremum α β n k)| / (jacobiPoly ℝ α β n).eval 1 := by
  have hlt := abs_eval_normalizedJacobiPoly_jacobiExtremum_succ_lt hα hβ hn hk1 hkn
  rwa [eval_normalizedJacobiPoly, eval_normalizedJacobiPoly, abs_div, abs_div,
    abs_of_pos (eval_one_jacobiPoly_pos (α := α) (by linarith) β n),
    abs_of_pos (eval_one_jacobiPoly_pos (α := α) (by linarith) β (n + 1))] at hlt

/-- Formulation of the Jacobi extremum decrease for any strictly decreasing enumerations `x₀`, `x₁`
of `jacobiLocalMaxSet α β n` and `jacobiLocalMaxSet α β (n + 1)` (`-1 / 2 < α, β`, `1 ≤ k ≤ n`). -/
theorem abs_eval_jacobiPoly_div_eval_one_succ_lt_of_strictAntiOn {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) {x₀ x₁ : ℕ → ℝ}
    (hanti₀ : StrictAntiOn x₀ (Set.Iic n)) (him₀ : x₀ '' Set.Iic n = jacobiLocalMaxSet α β n)
    (hanti₁ : StrictAntiOn x₁ (Set.Iic (n + 1)))
    (him₁ : x₁ '' Set.Iic (n + 1) = jacobiLocalMaxSet α β (n + 1)) :
    |(jacobiPoly ℝ α β (n + 1)).eval (x₁ k)| / (jacobiPoly ℝ α β (n + 1)).eval 1 <
      |(jacobiPoly ℝ α β n).eval (x₀ k)| / (jacobiPoly ℝ α β n).eval 1 := by
  rw [eq_jacobiExtremum_of_strictAntiOn (by linarith) (by linarith) hn hanti₀ him₀ k hkn,
    eq_jacobiExtremum_of_strictAntiOn (by linarith) (by linarith) (by omega) hanti₁ him₁ k
      (by omega)]
  exact abs_eval_jacobiPoly_div_eval_one_succ_lt hα hβ hn hk1 hkn

/-- **Szegő's conjecture on Jacobi extrema** (1975) (`-1 / 2 < β < α`, `1 ≤ n`, `1 ≤ k ≤ n`). -/
theorem szego_conjecture_jacobi_extrema {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |(jacobiPoly ℝ α β (n + 1)).eval (jacobiExtremum α β (n + 1) k)| /
        (jacobiPoly ℝ α β (n + 1)).eval 1 <
      |(jacobiPoly ℝ α β n).eval (jacobiExtremum α β n k)| / (jacobiPoly ℝ α β n).eval 1 :=
  abs_eval_jacobiPoly_div_eval_one_succ_lt (hβ.trans hβα) hβ hn hk1 hkn

/-- Interior non-vacuity witness in the unordered regime `-1 / 2 < α < β` at `(-1 / 4, 1 / 2)`,
`n = 3`, `k = 2`. -/
theorem jacobiPoly_extremum_unordered_witness :
    jacobiExtremum (-1 / 4) (1 / 2) 3 2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      jacobiExtremum (-1 / 4) (1 / 2) 4 2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      IsStrictLocalMaxOn (fun t ↦ |(jacobiPoly ℝ (-1 / 4) (1 / 2) 3).eval t|) (Set.Icc (-1) 1)
        (jacobiExtremum (-1 / 4) (1 / 2) 3 2) ∧
      IsStrictLocalMaxOn (fun t ↦ |(jacobiPoly ℝ (-1 / 4) (1 / 2) 4).eval t|) (Set.Icc (-1) 1)
        (jacobiExtremum (-1 / 4) (1 / 2) 4 2) ∧
      |(jacobiPoly ℝ (-1 / 4) (1 / 2) 4).eval (jacobiExtremum (-1 / 4) (1 / 2) 4 2)| /
          (jacobiPoly ℝ (-1 / 4) (1 / 2) 4).eval 1 <
        |(jacobiPoly ℝ (-1 / 4) (1 / 2) 3).eval (jacobiExtremum (-1 / 4) (1 / 2) 3 2)| /
          (jacobiPoly ℝ (-1 / 4) (1 / 2) 3).eval 1 :=
  ⟨jacobiExtremum_mem_Ioo (by norm_num) (by norm_num) (by omega) (by omega),
    jacobiExtremum_mem_Ioo (by norm_num) (by norm_num) (by omega) (by omega),
    isStrictLocalMaxOn_of_mem_jacobiLocalMaxSet (by norm_num) (by norm_num) (by omega)
      (jacobiExtremum_mem_jacobiLocalMaxSet (by norm_num) (by norm_num) (by omega) (by omega)),
    isStrictLocalMaxOn_of_mem_jacobiLocalMaxSet (by norm_num) (by norm_num) (by omega)
      (jacobiExtremum_mem_jacobiLocalMaxSet (by norm_num) (by norm_num) (by omega) (by omega)),
    abs_eval_jacobiPoly_div_eval_one_succ_lt (by norm_num) (by norm_num) (by omega) (by omega)
      (by omega)⟩

end MainTheorem

end Polynomial

end Papers.arxiv_2608_01404

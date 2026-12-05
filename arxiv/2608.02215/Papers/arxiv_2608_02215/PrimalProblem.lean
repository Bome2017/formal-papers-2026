module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Larrain Silva, Amit Acharya,
   "Solving the Dissipation Inequality not as a constitutive restriction", arXiv:2608.02215
   (v1), https://arxiv.org/abs/2608.02215v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Primal Elastoplastic Bar Problem and Constrained Dissipation Minimization

This module formalizes the continuum-mechanical model problem and constrained minimization
analysis for a one-dimensional rate-dependent elastoplastic bar under prescribed axial traction.

## Main declarations

* `equilibrium_stress_eq`: Uniform axial stress along `[0, 1]` from spatial equilibrium.
* `dissipation_rate_eq_stress_mul_plastic_rate`: Equivalence of the Clausius–Duhem dissipation
  inequality with non-negativity of `σ * p_t`.
* `governingEquations_iff_reduced`: Equivalence between the augmented governing system and the
  reduced slack-parametrized equations for nonzero loading.
* `infinite_family_solution`: Existence of an infinite family of Second-Law-consistent solutions
  parametrized by an arbitrary continuous slack field `s`.
* `primal_pointwise_global_min` and `primal_integral_global_min`: Closed-form global minimizer
  of the quadratic dissipation-and-correction functional.
* `optimalSlackSq_tendsto` and `optimalPlasticRate_tendsto`: Asymptotic limit as the penalty
  ratio `(c_s * σ₀) / (c_a * γhat)` tends to zero.

## Source correspondence

Formalizes Section 2 (`\label{sec:sec2}`, equations `\eqref{eq:equil}` through
`\eqref{eq:s2_limit}`) of `main.tex` (`arXiv:2608.02215v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02215

open Filter MeasureTheory Set Topology

noncomputable section

/-- Spatial stress equilibrium along the reference bar `[0, 1]`: if `∂_x σ(x, t) = 0` on `[0, 1]`
and `σ(1, t) = l(t)`, then `σ(x, t) = l(t)` for every `x ∈ [0, 1]`. -/
theorem equilibrium_stress_eq {σ : ℝ → ℝ → ℝ} {l : ℝ → ℝ} {t : ℝ}
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun ξ => σ ξ t) 0 x)
    (hbc : σ 1 t = l t) :
    ∀ x ∈ Icc (0 : ℝ) 1, σ x t = l t := by
  have hcont : ContinuousOn (fun ξ => σ ξ t) (Icc 0 1) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hconst_open : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, σ x t = σ y t := by
    intro x hx y hy
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (hderiv z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (hderiv z (Ioo_subset_Icc_self hz)).deriv) hx hy
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have hhalf_eq_one : σ (1 / 2) t = σ 1 t := by
    have hne : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ right_mem_Icc.mpr zero_le_one)
    have hlim : Tendsto (fun ξ => σ ξ t) (𝓝[Ioo 0 1] 1) (𝓝 (σ 1 t)) :=
      (hcont 1 (right_mem_Icc.mpr zero_le_one)).mono_left
        (nhdsWithin_mono 1 Ioo_subset_Icc_self)
    have hconst_ev : ∀ᶠ ξ in 𝓝[Ioo (0 : ℝ) 1] 1, σ ξ t = σ (1 / 2) t := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact hconst_open ξ hξ (1 / 2) hhalf
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm)) hlim
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ left_mem_Icc.mpr zero_le_one)
    have hlim : Tendsto (fun ξ => σ ξ t) (𝓝[Ioo 0 1] 0) (𝓝 (σ 0 t)) :=
      (hcont 0 (left_mem_Icc.mpr zero_le_one)).mono_left
        (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have hconst_ev : ∀ᶠ ξ in 𝓝[Ioo (0 : ℝ) 1] 0, σ ξ t = σ (1 / 2) t := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact hconst_open ξ hξ (1 / 2) hhalf
    have h0 : σ 0 t = σ (1 / 2) t :=
      (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hconst_ev)).symm
    exact h0.trans (hhalf_eq_one.trans hbc)
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact hbc
    · exact (hconst_open x ⟨hx0, hx1⟩ (1 / 2) hhalf).trans (hhalf_eq_one.trans hbc)

/-- Reconstructing the displacement field `u(x, t) = (l(t) / E + p(t)) * x` from an
`x`-independent plastic strain `p(t)` satisfies the clamped left boundary condition `u(0, t) = 0`,
constitutive stress `E * (u_x - p) = l(t)`, and stored energy `(1 / 2) * E * (u_x - p)^2`. -/
theorem bar_strain_stress_energy_of_reconstructed_u {E l p x : ℝ} (hE : E ≠ 0) :
    let u : ℝ → ℝ := fun ξ => (l / E + p) * ξ
    u 0 = 0 ∧
      HasDerivAt u (l / E + p) x ∧
      E * ((l / E + p) - p) = l ∧
      (1 / 2) * E * ((l / E + p) - p) ^ 2 = l ^ 2 / (2 * E) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id x).const_mul (l / E + p)
  · field_simp [hE]
    ring
  · field_simp [hE]
    ring

/-- Reduction of the Second Law / Clausius–Duhem dissipation inequality on `[0, 1]`:
using uniform stress `σ(0, t) = 0` (at fixed left end `u_t(0, t) = 0`), `σ(1, t) = l(t)`,
`u_t(1, t) = l'(t) / E + p'(t)`, and stored energy rate `ψ'(t) = l(t) * l'(t) / E`,
the net dissipation rate equals `l(t) * p'(t)`, so non-negative dissipation holds if and only
if `0 ≤ l(t) * p'(t)`. -/
theorem dissipation_rate_eq_stress_mul_plastic_rate {E l l' p' σ₀ σ₁ u₀' u₁' ψ' : ℝ}
    (hE : E ≠ 0) (hσ₁ : σ₁ = l) (hu₀' : u₀' = 0)
    (hu₁' : u₁' = l' / E + p') (hψ' : ψ' = l * l' / E) :
    σ₁ * u₁' - σ₀ * u₀' - ψ' = l * p' ∧
      (0 ≤ σ₁ * u₁' - σ₀ * u₀' - ψ' ↔ 0 ≤ l * p') := by
  have hdiss : σ₁ * u₁' - σ₀ * u₀' - ψ' = l * p' := by
    rw [hσ₁, hu₀', hu₁', hψ']
    field_simp [hE]
    ring
  exact ⟨hdiss, hdiss ▸ Iff.rfl⟩

/-- Under positive tensile loading `l > 0`, any uncorrected constitutive plastic rate `fc < 0`
strictly violates the Second Law `l * fc ≥ 0`. -/
theorem constitutive_rate_violates_second_law {l fc : ℝ} (hl : 0 < l) (hfc : fc < 0) :
    l * fc < 0 :=
  mul_neg_of_pos_of_neg hl hfc

/-- Augmented governing equations for `(p', s, a)` at a time instant with loading `l` and
prescribed constitutive rate `fc`:
`l * (fc + a) - (1 / 2) * s^2 = 0` and `p' - fc - a = 0`. -/
@[expose] def SatisfiesGoverningEquations (l fc p' s a : ℝ) : Prop :=
  l * (fc + a) - (1 / 2) * s ^ 2 = 0 ∧ p' - fc - a = 0

@[simp]
theorem satisfiesGoverningEquations_iff (l fc p' s a : ℝ) :
    SatisfiesGoverningEquations l fc p' s a ↔
      l * (fc + a) - (1 / 2) * s ^ 2 = 0 ∧ p' - fc - a = 0 :=
  Iff.rfl

/-- For nonzero loading `l ≠ 0`, the augmented governing system is equivalent to expressing both
the corrective field `a` and plastic strain rate `p'` in terms of the slack field `s`. -/
theorem governingEquations_iff_reduced {l fc p' s a : ℝ} (hl : l ≠ 0) :
    SatisfiesGoverningEquations l fc p' s a ↔
      a = s ^ 2 / (2 * l) - fc ∧ p' = s ^ 2 / (2 * l) := by
  simp only [satisfiesGoverningEquations_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : a = s ^ 2 / (2 * l) - fc := by
      have h1' : l * (fc + a) = (1 / 2) * s ^ 2 := sub_eq_zero.mp h1
      calc
        a = (l * (fc + a)) / l - fc := by field_simp [hl]; ring
        _ = ((1 / 2) * s ^ 2) / l - fc := by rw [h1']
        _ = s ^ 2 / (2 * l) - fc := by ring
    refine ⟨ha, ?_⟩
    linarith
  · rintro ⟨ha, hp⟩
    constructor
    · rw [ha]
      field_simp [hl]
      ring
    · linarith

/-- Every solution of the augmented governing system automatically satisfies the Second Law
`l * p' = (1 / 2) * s^2 ≥ 0`. -/
theorem governingEquations_implies_second_law {l fc p' s a : ℝ}
    (h : SatisfiesGoverningEquations l fc p' s a) :
    l * p' = (1 / 2) * s ^ 2 ∧ 0 ≤ l * p' := by
  rcases h with ⟨h1, h2⟩
  have hp : p' = fc + a := by linarith
  have hlp : l * p' = (1 / 2) * s ^ 2 := by
    rw [hp]
    linarith
  exact ⟨hlp, hlp ▸ mul_nonneg (by norm_num) (sq_nonneg s)⟩

/-- Infinite family of solutions to the augmented governing system on `[0, T]`: for any
continuous slack function `s` and nonvanishing continuous loading `l`, integrating
`p'(t) = s(t)^2 / (2 * l(t))` from `p(0) = p₀` and setting `a(t) = s(t)^2 / (2 * l(t)) - fc(t)`
yields an exact solution satisfying the Second Law pointwise on `[0, T]`. -/
theorem infinite_family_solution {T p₀ : ℝ} (hT : 0 < T) {l fc s : ℝ → ℝ}
    (hl_cont : ContinuousOn l (Icc 0 T)) (hs_cont : ContinuousOn s (Icc 0 T))
    (hl_ne : ∀ t ∈ Icc 0 T, l t ≠ 0) :
    let r : ℝ → ℝ := fun t => s t ^ 2 / (2 * l t)
    let a : ℝ → ℝ := fun t => r t - fc t
    let p : ℝ → ℝ := fun t => p₀ + ∫ τ in (0 : ℝ)..t, r τ
    p 0 = p₀ ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt p (r t) t) ∧
      (∀ t ∈ Icc 0 T, SatisfiesGoverningEquations (l t) (fc t) (r t) (s t) (a t)) := by
  intro r a p
  have hr_cont : ContinuousOn r (Icc 0 T) := by
    refine ContinuousOn.div (hs_cont.pow 2) (continuousOn_const.mul hl_cont) ?_
    intro t ht
    exact mul_ne_zero two_ne_zero (hl_ne t ht)
  refine ⟨by simp [p], ?_, ?_⟩
  · intro t ht
    have hint_all : IntervalIntegrable r volume 0 T :=
      (uIcc_of_le hT.le ▸ hr_cont).intervalIntegrable
    have hint : IntervalIntegrable r volume 0 t :=
      hint_all.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht))
    have hcont_at : ContinuousAt r t :=
      hr_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hmeas : StronglyMeasurableAtFilter r (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun x hx => (hr_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hx))
        t ht
    have hderiv_int :=
      intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    simpa [p] using hderiv_int.const_add p₀
  · intro t ht
    exact (governingEquations_iff_reduced (hl_ne t ht)).mpr ⟨rfl, rfl⟩

/-- Pointwise quadratic objective `H(a, s) = (1 / 2) * ca * a^2 + (1 / 2) * cs * s^2` penalizing
both constitutive deviation `a` and dissipation slack `s`. -/
@[expose] def dissipationObjective (ca cs a s : ℝ) : ℝ :=
  (1 / 2) * ca * a ^ 2 + (1 / 2) * cs * s ^ 2

@[simp]
theorem dissipationObjective_apply (ca cs a s : ℝ) :
    dissipationObjective ca cs a s = (1 / 2) * ca * a ^ 2 + (1 / 2) * cs * s ^ 2 :=
  rfl

/-- Reduced pointwise objective `h(s) = H(s^2 / (2 * l) - fc, s)` obtained by eliminating the
corrective variable `a` via the governing constraint. -/
@[expose] def reducedPointwiseObjective (ca cs l fc s : ℝ) : ℝ :=
  dissipationObjective ca cs (s ^ 2 / (2 * l) - fc) s

@[simp]
theorem reducedPointwiseObjective_apply (ca cs l fc s : ℝ) :
    reducedPointwiseObjective ca cs l fc s =
      (1 / 2) * ca * (s ^ 2 / (2 * l) - fc) ^ 2 + (1 / 2) * cs * s ^ 2 :=
  rfl

/-- Analytical optimal squared slack variable `s^2(t) = max 0 (2 * l * (fc - (cs / ca) * l))`. -/
@[expose] def optimalSlackSq (l fc cs ca : ℝ) : ℝ :=
  max 0 (2 * l * (fc - (cs / ca) * l))

/-- Analytical optimal corrective control `a^*(t) = max (-fc) (-(cs / ca) * l)`. -/
@[expose] def optimalControl (l fc cs ca : ℝ) : ℝ :=
  max (-fc) (-(cs / ca) * l)

/-- Analytical optimal plastic strain rate `p_t^*(t) = max 0 (fc - (cs / ca) * l)`. -/
@[expose] def optimalPlasticRate (l fc cs ca : ℝ) : ℝ :=
  max 0 (fc - (cs / ca) * l)

theorem optimalSlackSq_nonneg (l fc cs ca : ℝ) : 0 ≤ optimalSlackSq l fc cs ca :=
  le_max_left 0 _

theorem optimalSlackSq_of_lt {l fc cs ca : ℝ} (h : fc - (cs / ca) * l < 0) (hl : 0 < l) :
    optimalSlackSq l fc cs ca = 0 :=
  max_eq_left (by nlinarith)

theorem optimalSlackSq_of_ge {l fc cs ca : ℝ} (h : 0 ≤ fc - (cs / ca) * l) (hl : 0 < l) :
    optimalSlackSq l fc cs ca = 2 * l * (fc - (cs / ca) * l) :=
  max_eq_right (by nlinarith)

theorem optimalControl_eq_div_sub {l fc cs ca : ℝ} (hl : 0 < l) :
    optimalControl l fc cs ca = optimalSlackSq l fc cs ca / (2 * l) - fc := by
  unfold optimalControl optimalSlackSq
  by_cases h : fc - (cs / ca) * l < 0
  · have h1 : max (-fc) (-(cs / ca) * l) = -fc := max_eq_left (by linarith)
    have h2 : max 0 (2 * l * (fc - (cs / ca) * l)) = 0 := max_eq_left (by nlinarith)
    rw [h1, h2]
    ring
  · push Not at h
    have h1 : max (-fc) (-(cs / ca) * l) = -(cs / ca) * l := max_eq_right (by linarith)
    have h2 : max 0 (2 * l * (fc - (cs / ca) * l)) = 2 * l * (fc - (cs / ca) * l) :=
      max_eq_right (by nlinarith)
    rw [h1, h2]
    have hlne : l ≠ 0 := hl.ne'
    field_simp [hlne]
    ring

theorem optimalPlasticRate_eq_div {l fc cs ca : ℝ} (hl : 0 < l) :
    optimalPlasticRate l fc cs ca = optimalSlackSq l fc cs ca / (2 * l) := by
  unfold optimalPlasticRate optimalSlackSq
  by_cases h : fc - (cs / ca) * l < 0
  · have h1 : max 0 (fc - (cs / ca) * l) = 0 := max_eq_left h.le
    have h2 : max 0 (2 * l * (fc - (cs / ca) * l)) = 0 := max_eq_left (by nlinarith)
    rw [h1, h2]
    ring
  · push Not at h
    have h1 : max 0 (fc - (cs / ca) * l) = fc - (cs / ca) * l := max_eq_right h
    have h2 : max 0 (2 * l * (fc - (cs / ca) * l)) = 2 * l * (fc - (cs / ca) * l) :=
      max_eq_right (by nlinarith)
    rw [h1, h2]
    have hlne : l ≠ 0 := hl.ne'
    field_simp [hlne]

theorem optimal_satisfiesGoverningEquations {l fc cs ca sOpt : ℝ} (hl : 0 < l)
    (hs : sOpt ^ 2 = optimalSlackSq l fc cs ca) :
    SatisfiesGoverningEquations l fc (optimalPlasticRate l fc cs ca) sOpt
      (optimalControl l fc cs ca) := by
  rw [governingEquations_iff_reduced hl.ne', optimalControl_eq_div_sub hl,
    optimalPlasticRate_eq_div hl, hs]
  exact ⟨rfl, rfl⟩

/-- Exact completion-of-squares expansion in the active regime `0 ≤ fc - (cs / ca) * l`:
`h(s) - h(sOpt) = (ca / (8 * l^2)) * (s^2 - sOpt^2)^2`. -/
theorem reducedPointwiseObjective_sub_of_ge {ca cs l fc s sOpt : ℝ}
    (hca : ca ≠ 0) (hl : 0 < l) (h : 0 ≤ fc - (cs / ca) * l)
    (hs : sOpt ^ 2 = optimalSlackSq l fc cs ca) :
    reducedPointwiseObjective ca cs l fc s - reducedPointwiseObjective ca cs l fc sOpt =
      (ca / (8 * l ^ 2)) * (s ^ 2 - sOpt ^ 2) ^ 2 := by
  have hw : sOpt ^ 2 = 2 * l * (fc - (cs / ca) * l) := hs.trans (optimalSlackSq_of_ge h hl)
  simp only [reducedPointwiseObjective_apply]
  rw [hw]
  have hlne : l ≠ 0 := hl.ne'
  field_simp [hca, hlne]
  ring

/-- Exact decomposition in the inactive (elastic-gap) regime `fc - (cs / ca) * l < 0`:
`h(s) - h(sOpt) = (ca / (8 * l^2)) * s^4 + (1 / 2) * (cs - (ca / l) * fc) * s^2`. -/
theorem reducedPointwiseObjective_sub_of_lt {ca cs l fc s sOpt : ℝ}
    (hl : 0 < l) (h : fc - (cs / ca) * l < 0)
    (hs : sOpt ^ 2 = optimalSlackSq l fc cs ca) :
    reducedPointwiseObjective ca cs l fc s - reducedPointwiseObjective ca cs l fc sOpt =
      (ca / (8 * l ^ 2)) * (s ^ 2) ^ 2 + ((1 / 2) * (cs - (ca / l) * fc)) * s ^ 2 := by
  have hw : sOpt ^ 2 = 0 := hs.trans (optimalSlackSq_of_lt h hl)
  simp only [reducedPointwiseObjective_apply]
  rw [hw]
  have hlne : l ≠ 0 := hl.ne'
  field_simp [hlne]
  ring

/-- Pointwise global optimality of the closed-form solution `(optimalControl, sOpt)`:
for `ca, l > 0` and any feasible `(a, s)` satisfying `l * (fc + a) - (1 / 2) * s^2 = 0`,
`H(aOpt, sOpt) ≤ H(a, s)`, with equality if and only if `s^2 = optimalSlackSq l fc cs ca` and
`a = optimalControl l fc cs ca`. -/
theorem primal_pointwise_global_min {ca cs l fc a s sOpt : ℝ}
    (hca : 0 < ca) (hl : 0 < l)
    (hfeas : l * (fc + a) - (1 / 2) * s ^ 2 = 0)
    (hs : sOpt ^ 2 = optimalSlackSq l fc cs ca) :
    dissipationObjective ca cs (optimalControl l fc cs ca) sOpt ≤
      dissipationObjective ca cs a s ∧
      (dissipationObjective ca cs (optimalControl l fc cs ca) sOpt =
        dissipationObjective ca cs a s ↔
          s ^ 2 = optimalSlackSq l fc cs ca ∧ a = optimalControl l fc cs ca) := by
  have ha : a = s ^ 2 / (2 * l) - fc := by
    have h1 : l * (fc + a) = (1 / 2) * s ^ 2 := sub_eq_zero.mp hfeas
    have hlne : l ≠ 0 := hl.ne'
    calc
      a = (l * (fc + a)) / l - fc := by field_simp [hlne]; ring
      _ = ((1 / 2) * s ^ 2) / l - fc := by rw [h1]
      _ = s ^ 2 / (2 * l) - fc := by ring
  have ha_opt : optimalControl l fc cs ca = sOpt ^ 2 / (2 * l) - fc := by
    rw [optimalControl_eq_div_sub hl, hs]
  have hobj_eq : dissipationObjective ca cs a s = reducedPointwiseObjective ca cs l fc s := by
    rw [ha]; rfl
  have hopt_eq : dissipationObjective ca cs (optimalControl l fc cs ca) sOpt =
      reducedPointwiseObjective ca cs l fc sOpt := by
    rw [ha_opt]; rfl
  rw [hobj_eq, hopt_eq]
  have hcoeff : 0 < ca / (8 * l ^ 2) := by positivity
  by_cases hreg : fc - (cs / ca) * l < 0
  · have hdiff := reducedPointwiseObjective_sub_of_lt (s := s) hl hreg hs
    have hlin_pos : 0 < (1 / 2) * (cs - (ca / l) * fc) := by
      have h1 : fc < (cs / ca) * l := sub_lt_zero.mp hreg
      have h2 : ca * fc < cs * l := by
        have := mul_lt_mul_of_pos_right h1 hca
        have hcane : ca ≠ 0 := hca.ne'
        field_simp [hcane] at this
        linarith
      have h3 : (ca / l) * fc < cs := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hl]
        linarith
      linarith
    have hnonneg : 0 ≤ (ca / (8 * l ^ 2)) * (s ^ 2) ^ 2 +
        ((1 / 2) * (cs - (ca / l) * fc)) * s ^ 2 := by
      positivity
    refine ⟨by linarith, ?_⟩
    rw [eq_comm, ← sub_eq_zero, hdiff]
    constructor
    · intro hzero
      have hterm1 : (ca / (8 * l ^ 2)) * (s ^ 2) ^ 2 ≤ 0 := by
        have : 0 ≤ ((1 / 2) * (cs - (ca / l) * fc)) * s ^ 2 := by positivity
        linarith
      have hs2_zero : s ^ 2 = 0 := by
        have hsq_le : (s ^ 2) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hterm1 hcoeff
        exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
      have hw : optimalSlackSq l fc cs ca = 0 := optimalSlackSq_of_lt hreg hl
      refine ⟨hs2_zero.trans hw.symm, ?_⟩
      rw [ha, ha_opt, hs, hw, hs2_zero]
    · rintro ⟨hs2, _⟩
      rw [hs2, optimalSlackSq_of_lt hreg hl]
      ring
  · push Not at hreg
    have hdiff := reducedPointwiseObjective_sub_of_ge (s := s) hca.ne' hl hreg hs
    have hnonneg : 0 ≤ (ca / (8 * l ^ 2)) * (s ^ 2 - sOpt ^ 2) ^ 2 := by positivity
    refine ⟨by linarith, ?_⟩
    rw [eq_comm, ← sub_eq_zero, hdiff, mul_eq_zero]
    constructor
    · intro hzero
      rcases hzero with hbad | hsq
      · exact absurd hbad hcoeff.ne'
      · have hs2 : s ^ 2 = sOpt ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        refine ⟨hs2.trans hs, ?_⟩
        rw [ha, ha_opt, hs2]
    · rintro ⟨hs2, _⟩
      right
      rw [hs2, ← hs, sub_self, sq, zero_mul]

/-- Integral global optimality on `[0, T]` (`\eqref{eq:min}`): among all feasible pairs `(a, s)`
satisfying the dissipation constraint `l(t) * (fc(t) + a(t)) - (1 / 2) * s(t)^2 = 0` on `[0, T]`,
any analytical optimal pair `(aOpt, sOpt)` minimizes `∫_0^T H(a(t), s(t)) dt`. -/
theorem primal_integral_global_min {T ca cs : ℝ} (hT : 0 ≤ T) (hca : 0 < ca)
    {l fc a s aOpt sOpt : ℝ → ℝ}
    (hl : ∀ t ∈ Icc 0 T, 0 < l t)
    (hfeas : ∀ t ∈ Icc 0 T, l t * (fc t + a t) - (1 / 2) * s t ^ 2 = 0)
    (hs_opt : ∀ t ∈ Icc 0 T, sOpt t ^ 2 = optimalSlackSq (l t) (fc t) cs ca)
    (ha_opt : ∀ t ∈ Icc 0 T, aOpt t = optimalControl (l t) (fc t) cs ca)
    (hint_opt : IntervalIntegrable (fun t => dissipationObjective ca cs (aOpt t) (sOpt t))
      volume 0 T)
    (hint_feas : IntervalIntegrable (fun t => dissipationObjective ca cs (a t) (s t))
      volume 0 T) :
    ∫ t in (0 : ℝ)..T, dissipationObjective ca cs (aOpt t) (sOpt t) ≤
      ∫ t in (0 : ℝ)..T, dissipationObjective ca cs (a t) (s t) := by
  refine intervalIntegral.integral_mono_on hT hint_opt hint_feas ?_
  intro t ht
  rw [ha_opt t ht]
  exact (primal_pointwise_global_min hca (hl t ht) (hfeas t ht) (hs_opt t ht)).1

/-- Asymptotic limit of the optimal squared slack variable as the dimensionless penalty ratio
`η = (c_s * σ₀) / (c_a * γhat)` tends to `0` (`\eqref{eq:s2_limit}`):
`s^2(t) → max 0 (2 * l * fc)`. -/
theorem optimalSlackSq_tendsto {l fc σ₀ γhat : ℝ} :
    Tendsto (fun η : ℝ => max 0 (2 * l * (fc - (η * γhat / σ₀) * l)))
      (𝓝 0) (𝓝 (max 0 (2 * l * fc))) := by
  have hlin : Tendsto (fun η : ℝ => 2 * l * (fc - (η * γhat / σ₀) * l))
      (𝓝 0) (𝓝 (2 * l * fc)) := by
    have hcont : Continuous (fun η : ℝ => 2 * l * (fc - (η * γhat / σ₀) * l)) := by fun_prop
    simpa using hcont.tendsto 0
  exact tendsto_const_nhds.max hlin

/-- Asymptotic limit of the optimal plastic strain rate as `η = (c_s * σ₀) / (c_a * γhat) → 0`
(`\eqref{eq:s2_limit}`): `p_t(t) → max 0 fc`. -/
theorem optimalPlasticRate_tendsto {l fc σ₀ γhat : ℝ} :
    Tendsto (fun η : ℝ => max 0 (fc - (η * γhat / σ₀) * l))
      (𝓝 0) (𝓝 (max 0 fc)) := by
  have hlin : Tendsto (fun η : ℝ => fc - (η * γhat / σ₀) * l) (𝓝 0) (𝓝 fc) := by
    have hcont : Continuous (fun η : ℝ => fc - (η * γhat / σ₀) * l) := by fun_prop
    simpa using hcont.tendsto 0
  exact tendsto_const_nhds.max hlin

end

end Papers.arxiv_2608_02215

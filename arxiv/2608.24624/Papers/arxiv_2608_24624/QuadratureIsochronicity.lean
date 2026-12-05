module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isonormal potentials in
   one degree of freedom", arXiv:2608.24624, https://arxiv.org/abs/2608.24624. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2608_24624.AreaInvariant
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Periodic Orbits, Quadrature Equations, and the Gorni–Zampieri Isochronicity Criterion

This module formalizes the dynamical foundations, Abel/Landau–Lifshitz quadrature formulas, and
the Gorni–Zampieri local isochronicity characterization in Section 1 of Treschev (*Isonormal
potentials in one degree of freedom*, `arXiv:2608.24624v1`) under standard Lean axioms:

1. **Elliptic equilibrium, energy conservation, periodic trajectories, and minimal period**
   (`potentialFromCoord_critical_min`, `hamiltonian_const_along_newton`, `periodOfEnergy`,
   `periodOfEnergy_eq_integral_sin`, `periodOfEnergy_eq_two_mul_integral_div_sqrt`,
   `exists_periodic_orbit_of_energy`): genuine periodic solutions of `\eqref{newton}` and
   `\eqref{ini}` on energy levels `E > 0` near `(0, 0)` with minimal positive period
   `periodOfEnergy v hv E`.
2. **Quadrature formulas `\eqref{quad}` and `χ`-form, and period-to-potential determination**
   (`quadrature_chi_form`, `quadrature_energy_form`, `isonormal_periodOfEnergy_eventuallyEq`,
   `oddInversePart_eq_of_periodOfEnergy_eventuallyEq`): recovery of the odd inverse part
   `w(u) - w(-u)` and turning-point width `x_+(V) - x_-(V)` from `periodOfEnergy`.
3. **Local isochronicity and the Gorni–Zampieri criterion** (`IsLocalIsochronous`,
   `tendsto_periodOfEnergy_nhdsGT_zero`, `isLocalIsochronous_iff_period_eq_two_pi`,
   `IsRealAnalyticInvolution`, `gorni_zampieri_isochronous_tfae`,
   `isLocalIsochronous_iff_exists_involution`): equivalence between local isochronicity
   (`T(E) = 2π` near `0`), `w(z) - w(-z) = 2z`, and `v(x) = (x - h(x)) / 2` for a real-analytic
   involution `h`.

## Source correspondence

* `isonormal_01.tex`, Section 1, L162–173 and L239–263
  (`\eqref{newton}`, `\eqref{ini}`, `\eqref{quad}`).

## Formalization Notes

None in the Section 1 quadrature and isochronicity claims formalized here.
-/

public section

open Filter MeasureTheory Metric PowerSeries Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24624

section PeriodicOrbitsAndPeriod

/-- For a normalized Morse coordinate `v` (`v(0) = 0`, `v'(0) = 1`), the potential
`V(x) = v(x)^2 / 2` has a nondegenerate critical minimum at `0`: `V(0) = 0`, `V'(0) = 0`, and
`V''(0) = 1 > 0` (`isonormal_01.tex:167-168, 199-200`). -/
theorem potentialFromCoord_critical_min {v : ℝ → ℝ} (hv : IsNormalizedCoord v) :
    potentialFromCoord v 0 = 0 ∧
      deriv (potentialFromCoord v) 0 = 0 ∧
      deriv (deriv (potentialFromCoord v)) 0 = 1 := by
  rcases (isNormalizedCoord_def v).mp hv with ⟨hvan, hv0, hvd0⟩
  have hp0 : potentialFromCoord v 0 = 0 := by simp [hv0]
  have hd_ev : (fun x : ℝ ↦ deriv (potentialFromCoord v) x) =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ ↦ v x * deriv v x := by
    filter_upwards [hvan.eventually_analyticAt] with x hx
    have hdx : HasDerivAt v (deriv v x) x := hx.differentiableAt.hasDerivAt
    have hp : HasDerivAt (potentialFromCoord v) (v x * deriv v x) x := by
      rw [potentialFromCoord_def]
      exact ((hdx.pow 2).div_const 2).congr_deriv (by ring)
    exact hp.deriv
  have hd0 : deriv (potentialFromCoord v) 0 = 0 := by
    have h0 : deriv (potentialFromCoord v) 0 = v 0 * deriv v 0 := hd_ev.self_of_nhds
    rw [h0, hv0, zero_mul]
  have hdd0 : deriv (deriv (potentialFromCoord v)) 0 = 1 := by
    change deriv (fun x : ℝ ↦ deriv (potentialFromCoord v) x) 0 = 1
    rw [hd_ev.deriv_eq]
    have h1 : HasDerivAt v (deriv v 0) 0 := hvan.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (deriv v) (deriv (deriv v) 0) 0 :=
      hvan.deriv.differentiableAt.hasDerivAt
    rw [(h1.fun_mul h2).deriv, hv0, hvd0]
    ring
  exact ⟨hp0, hd0, hdd0⟩

private lemma ite_of_true {α : Sort*} {c : Prop} [Decidable c] (hc : c) (a b : α) :
    (if c then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ (h hc).elim

private lemma ite_of_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬c) (a b : α) :
    (if c then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ (hc h).elim

/-- Energy `H(x, y) = y^2 / 2 + V(x)` is a first integral of Newton's equation `\eqref{newton}`
(`ẋ = y`, `ẏ = -V'(x)`; `isonormal_01.tex:169-170`). -/
theorem hamiltonian_const_along_newton {V : ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    (hV : ∀ t : ℝ, DifferentiableAt ℝ V (γ t).1)
    (hx : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t)
    (hy : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).2) (-deriv V (γ t).1) t) (t : ℝ) :
    hamiltonian V (γ t) = hamiltonian V (γ 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ hamiltonian V (γ r)) 0 s := fun s ↦ by
    have hVs : HasDerivAt V (deriv V (γ s).1) (γ s).1 := (hV s).hasDerivAt
    have h1 : HasDerivAt (fun r ↦ V (γ r).1) (deriv V (γ s).1 * (γ s).2) s :=
      hVs.comp s (hx s)
    have h2 : HasDerivAt (fun r ↦ (γ r).2 ^ 2 / 2) ((γ s).2 * (-deriv V (γ s).1)) s :=
      (((hy s).pow 2).div_const 2).congr_deriv (by ring)
    have hsum : (fun r ↦ hamiltonian V (γ r)) =
        fun r ↦ (γ r).2 ^ 2 / 2 + V (γ r).1 := by ext r; simp
    rw [hsum]
    exact (h2.add h1).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Minimal oscillation period `T(E)` of `ẍ = -V'(x)` (`V = v^2 / 2`) at energy `E > 0` near
`(0, 0)`, extended continuously by `2 * π` for `E ≤ 0`. -/
noncomputable def periodOfEnergy (v : ℝ → ℝ) (hv : IsNormalizedCoord v) (E : ℝ) : ℝ :=
  if 0 < E then
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv hv.exists_local_inverse.choose.symm (Real.sqrt (2 * E) * Real.sin θ)
  else
    2 * Real.pi

theorem periodOfEnergy_def (v : ℝ → ℝ) (hv : IsNormalizedCoord v) (E : ℝ) :
    periodOfEnergy v hv E =
      if 0 < E then
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv hv.exists_local_inverse.choose.symm (Real.sqrt (2 * E) * Real.sin θ)
      else
        2 * Real.pi := by
  rfl

theorem periodOfEnergy_of_nonpos {v : ℝ → ℝ} (hv : IsNormalizedCoord v) {E : ℝ} (hE : E ≤ 0) :
    periodOfEnergy v hv E = 2 * Real.pi := by
  rw [periodOfEnergy_def, ite_of_false (not_lt.mpr hE)]

@[simp]
theorem periodOfEnergy_zero (v : ℝ → ℝ) (hv : IsNormalizedCoord v) :
    periodOfEnergy v hv 0 = 2 * Real.pi :=
  periodOfEnergy_of_nonpos hv le_rfl

/-- Independence of `periodOfEnergy` from the choice of real-analytic local inverse `w` of `v` at
`0` on small non-negative energies `Icc 0 E₀`. -/
private lemma periodOfEnergy_eq_integral_sin_Icc {v w : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hwan : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) :
    ∃ E₀ > 0, ∀ E ∈ Icc (0 : ℝ) E₀,
      periodOfEnergy v hv E =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv w (Real.sqrt (2 * E) * Real.sin θ) := by
  set Θ := hv.exists_local_inverse.choose
  obtain ⟨hΘ_coe, -, h0_tgt, hsymm0, -, hΘ_symm_an, -, -, -⟩ :=
    hv.exists_local_inverse.choose_spec
  have hrt_ev : ∀ᶠ z in 𝓝 (0 : ℝ), v (Θ.symm z) = z := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with z hz
    have hr := Θ.right_inv hz
    change hv.exists_local_inverse.choose (Θ.symm z) = z at hr
    rwa [hΘ_coe] at hr
  have hw_eq : w =ᶠ[𝓝 (0 : ℝ)] Θ.symm :=
    hv.local_inverse_unique hwan.continuousAt hw0 hvw
      (hΘ_symm_an 0 h0_tgt).continuousAt hsymm0 hrt_ev
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hw_eq.deriv
  have hwd0 : deriv w 0 = 1 := (hv.left_inv_and_deriv_of_right_inv hwan hw0 hvw).2
  set r := δ / 2 with hr_def
  have hr_pos : 0 < r := by linarith
  refine ⟨r ^ 2 / 2, by positivity, fun E hE ↦ ?_⟩
  rcases eq_or_lt_of_le hE.1 with rfl | hE_pos
  · simp [hwd0]
  · rw [periodOfEnergy_def, ite_of_true hE_pos]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hR_le : Real.sqrt (2 * E) ≤ r := by
      rw [← Real.sqrt_sq hr_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [hE.2])
    have habs : |Real.sqrt (2 * E) * Real.sin θ| < δ := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : Real.sqrt (2 * E) * |Real.sin θ| ≤ Real.sqrt (2 * E) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (Real.sqrt_nonneg _)
      linarith
    exact (hδ_sub _ (by simpa [Real.dist_eq] using habs)).symm

/-- For any real-analytic local inverse `w` of `v` at `0`, `periodOfEnergy v hv E` agrees with
`∫_0^{2π} w'(√(2E) sin θ) dθ` on `Ioo 0 E₀`. -/
theorem periodOfEnergy_eq_integral_sin {v w : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hwan : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) :
    ∃ E₀ > 0, ∀ E ∈ Ioo (0 : ℝ) E₀,
      periodOfEnergy v hv E =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv w (Real.sqrt (2 * E) * Real.sin θ) := by
  obtain ⟨E₀, hE₀, h⟩ := periodOfEnergy_eq_integral_sin_Icc hv hwan hw0 hvw
  exact ⟨E₀, hE₀, fun E hE ↦ h E ⟨hE.1.le, hE.2.le⟩⟩

/-- Substitution `u = R sin θ` on `[0, π / 2]` for continuous `F`. -/
private lemma integral_sin_quarter_eq_div_sqrt {F : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (Icc 0 R)) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), F (R * Real.sin θ)) =
      ∫ u in (0 : ℝ)..R, F u / Real.sqrt (R ^ 2 - u ^ 2) ∧
      IntervalIntegrable (fun u : ℝ ↦ F u / Real.sqrt (R ^ 2 - u ^ 2)) volume 0 R := by
  let f : ℝ → ℝ := fun θ ↦ R * Real.sin θ
  let f' : ℝ → ℝ := fun θ ↦ R * Real.cos θ
  let g : ℝ → ℝ := fun u ↦ F u / Real.sqrt (R ^ 2 - u ^ 2)
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hf_cont : ContinuousOn f (uIcc 0 (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  have hff' : ∀ θ ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt f (f' θ) θ := fun θ _ ↦
    (Real.hasDerivAt_sin θ).const_mul R
  have hf'_nn : ∀ θ ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ f' θ := by
    intro θ hθ
    rw [min_eq_left hpi2, max_eq_right hpi2] at hθ
    exact mul_nonneg hR.le (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).le
  have hae_eq : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (Real.pi / 2) →
      (g ∘ f) θ * f' θ = F (R * Real.sin θ) := by
    have hnull : ({Real.pi / 2} : Set ℝ)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [hnull] with θ hθ_ne hθ_mem
    rw [uIoc_of_le hpi2] at hθ_mem
    have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ_mem.2 hθ_ne
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1], hθ_lt⟩
    have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination -R ^ 2 * hsc
    have hsqrt : Real.sqrt (R ^ 2 - (R * Real.sin θ) ^ 2) = R * Real.cos θ := by
      rw [hsq, Real.sqrt_sq (mul_pos hR hcos_pos).le]
    have hrc_ne : R * Real.cos θ ≠ 0 := (mul_pos hR hcos_pos).ne'
    dsimp [g, f, f']
    rw [hsqrt, div_mul_cancel₀ _ hrc_ne]
  have hcomp_eq := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := g) hf_cont hff' hf'_nn
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f (Real.pi / 2) = R := by simp [f]
  rw [hf0, hf1] at hcomp_eq
  have hF_sin_cont : ContinuousOn (fun θ : ℝ ↦ F (R * Real.sin θ)) (Icc 0 (Real.pi / 2)) := by
    refine hF.comp (continuous_const.mul Real.continuous_sin).continuousOn fun θ hθ ↦ ⟨?_, ?_⟩
    · exact mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2]))
    · simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hR.le
  have hF_sin_int : IntervalIntegrable (fun θ : ℝ ↦ F (R * Real.sin θ)) volume 0 (Real.pi / 2) :=
    hF_sin_cont.intervalIntegrable_of_Icc hpi2
  have hg_int : IntervalIntegrable g volume 0 R := by
    rw [← hf0, ← hf1, ← intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      hf_cont hff' hf'_nn]
    exact hF_sin_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (hae_eq.mono fun θ hθ hmem ↦ (hθ hmem).symm))
  refine ⟨?_, hg_int⟩
  rw [← hcomp_eq]
  exact intervalIntegral.integral_congr_ae (hae_eq.mono fun θ hθ hmem ↦ (hθ hmem).symm)

private lemma integral_two_pi_sin_eq_two_mul_quarter {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : ContinuousOn g (Icc (-R) R)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g (R * Real.sin θ)) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (g (R * Real.sin θ) + g (-(R * Real.sin θ))) := by
  have hmem : ∀ θ : ℝ, R * Real.sin θ ∈ Icc (-R) R := fun θ ↦ by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hR]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hR
  have hmem_neg : ∀ θ : ℝ, -(R * Real.sin θ) ∈ Icc (-R) R := fun θ ↦
    ⟨by linarith [(hmem θ).2], by linarith [(hmem θ).1]⟩
  have hcont_pos : Continuous (fun θ : ℝ ↦ g (R * Real.sin θ)) :=
    hg.comp_continuous (continuous_const.mul Real.continuous_sin) hmem
  have hcont_neg : Continuous (fun θ : ℝ ↦ g (-(R * Real.sin θ))) :=
    hg.comp_continuous (continuous_const.mul Real.continuous_sin).neg hmem_neg
  have hsplit_2pi := intervalIntegral.integral_add_adjacent_intervals
    (hcont_pos.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont_pos.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  rw [← hsplit_2pi]
  have hshift : (∫ θ in Real.pi..(2 * Real.pi), g (R * Real.sin θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, g (-(R * Real.sin θ)) := by
    have hadd := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ g (R * Real.sin θ)) Real.pi (a := 0) (b := Real.pi)
    have hp1 : (0 : ℝ) + Real.pi = Real.pi := by ring
    have hp2 : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [hp1, hp2] at hadd
    rw [← hadd]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.sin_add_pi, mul_neg]
  have hh1 : (∫ θ in (0 : ℝ)..Real.pi, g (R * Real.sin θ)) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g (R * Real.sin θ) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_pos.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont_pos.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
    rw [← hsplit]
    have href : (∫ θ in (Real.pi / 2)..Real.pi, g (R * Real.sin θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), g (R * Real.sin θ) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ g (R * Real.sin θ)) Real.pi (a := 0) (b := Real.pi / 2)
      have hp1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have hp0 : Real.pi - 0 = Real.pi := by ring
      rw [hp0, hp1] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_pi_sub]
    rw [href]
    ring
  have hh2 : (∫ θ in (0 : ℝ)..Real.pi, g (-(R * Real.sin θ))) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), g (-(R * Real.sin θ)) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_neg.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont_neg.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
    rw [← hsplit]
    have href : (∫ θ in (Real.pi / 2)..Real.pi, g (-(R * Real.sin θ))) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), g (-(R * Real.sin θ)) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ g (-(R * Real.sin θ))) Real.pi (a := 0) (b := Real.pi / 2)
      have hp1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have hp0 : Real.pi - 0 = Real.pi := by ring
      rw [hp0, hp1] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_pi_sub]
    rw [href]
    ring
  rw [hshift, hh1, hh2, intervalIntegral.integral_add
    (hcont_pos.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hcont_neg.intervalIntegrable (μ := volume) 0 (Real.pi / 2))]
  ring

/-- Representation of `periodOfEnergy v hv E` as the radial integral
`2 * ∫_0^{√(2E)} (w'(u) + w'(-u)) / √(√(2E)^2 - u^2) du` for any real-analytic local inverse `w`
of `v` at `0`. -/
theorem periodOfEnergy_eq_two_mul_integral_div_sqrt {v w : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hwan : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) :
    ∃ E₀ > 0, ∀ E ∈ Ioo (0 : ℝ) E₀,
      periodOfEnergy v hv E =
        2 * ∫ u in (0 : ℝ)..Real.sqrt (2 * E),
          (deriv w u + deriv w (-u)) / Real.sqrt (Real.sqrt (2 * E) ^ 2 - u ^ 2) := by
  obtain ⟨E₁, hE₁_pos, hsin⟩ := periodOfEnergy_eq_integral_sin hv hwan hw0 hvw
  obtain ⟨δ, hδ_pos, hδ_an⟩ := Metric.eventually_nhds_iff_ball.mp hwan.eventually_analyticAt
  set E₀ := min E₁ ((δ / 2) ^ 2 / 2)
  have hE₀_pos : 0 < E₀ := lt_min hE₁_pos (by positivity)
  refine ⟨E₀, hE₀_pos, fun E hE ↦ ?_⟩
  have hE_E₁ : E ∈ Ioo (0 : ℝ) E₁ := ⟨hE.1, lt_of_lt_of_le hE.2 (min_le_left _ _)⟩
  rw [hsin E hE_E₁]
  set R := Real.sqrt (2 * E)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [hE.1])
  have hR_lt : R < δ / 2 := by
    have hE_lt : E < (δ / 2) ^ 2 / 2 := lt_of_lt_of_le hE.2 (min_le_right _ _)
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 2)]
    exact Real.sqrt_lt_sqrt (by linarith [hE.1]) (by linarith)
  have hwd_cont : ContinuousOn (deriv w) (Icc (-R) R) := by
    intro u hu
    have hu_b : u ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (hδ_an u hu_b).deriv.continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (fun u : ℝ ↦ deriv w u + deriv w (-u)) (Icc 0 R) := by
    refine ContinuousOn.add (hwd_cont.mono (Icc_subset_Icc_left (by linarith))) ?_
    exact hwd_cont.comp continuous_neg.continuousOn
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [integral_two_pi_sin_eq_two_mul_quarter hR_pos.le hwd_cont,
    (integral_sin_quarter_eq_div_sqrt hR_pos hF_cont).1]

private lemma stdSymplecticForm_hamiltonianVectorField_hamiltonian {V : ℝ → ℝ} {p : ℝ × ℝ}
    (hV : DifferentiableAt ℝ V p.1) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField (hamiltonian V) p =
      (p.2, -deriv V p.1) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  have hd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2)
      (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2)
    have hfn : (fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2) = fun q : ℝ × ℝ ↦ (2⁻¹ : ℝ) • q.2 ^ 2 := by
      ext q; simp [div_eq_inv_mul]
    rw [hfn]
    refine (h.const_smul (2⁻¹ : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨u₁, u₂⟩ ↦ ?_
    simp
    ring
  have hd2 : HasFDerivAt (fun q : ℝ × ℝ ↦ V q.1)
      (deriv V p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hV.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have hH_fd : fderiv ℝ (hamiltonian V) p =
      p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + deriv V p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [hamiltonian_def]
    exact (hd1.add hd2).fderiv
  intro q
  rw [hH_fd, TauCeti.stdSymplecticForm_apply]
  simp [mul_comm]

/-- **Periodic trajectories and minimal positive period (`isonormal_01.tex:169-173, 190-202`)**:
for any normalized real-analytic coordinate `v`, there exist an open neighborhood `U` of `0` and
an energy threshold `E₀ > 0` such that for every energy `E ∈ Ioo 0 E₀`, `0 < periodOfEnergy v hv E`
and Newton's / Hamilton's equations `\eqref{newton}` and `\eqref{ini}` for `V = v^2 / 2` admit a
periodic solution `γ : ℝ → ℝ × ℝ` in `U × ℝ` on energy level `E` with minimal positive period
`periodOfEnergy v hv E`. -/
theorem exists_periodic_orbit_of_energy {v : ℝ → ℝ} (hv : IsNormalizedCoord v) :
    ∃ (U : Set ℝ) (E₀ : ℝ), IsOpen U ∧ 0 ∈ U ∧ 0 < E₀ ∧
      ∀ E ∈ Ioo (0 : ℝ) E₀,
        0 < periodOfEnergy v hv E ∧
        ∃ γ : ℝ → ℝ × ℝ,
          (∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t ∧
            HasDerivAt (fun s ↦ (γ s).2) (-deriv (potentialFromCoord v) (γ t).1) t) ∧
          (∀ t : ℝ, HasDerivAt γ
            (TauCeti.stdSymplecticForm.hamiltonianVectorField
              (hamiltonian (potentialFromCoord v)) (γ t)) t) ∧
          (∀ t : ℝ, (γ t).1 ∈ U ∧ hamiltonian (potentialFromCoord v) (γ t) = E) ∧
          Function.Periodic γ (periodOfEnergy v hv E) ∧
          (∀ s ∈ Ioo (0 : ℝ) (periodOfEnergy v hv E), γ s ≠ γ 0) := by
  set Θ := hv.exists_local_inverse.choose
  set w : ℝ → ℝ := ⇑Θ.symm
  obtain ⟨hΘ_coe, h0_src, h0_tgt, hw0, hv_an, hw_an, -, -, hwd_pos⟩ :=
    hv.exists_local_inverse.choose_spec
  obtain ⟨δ, hδ_pos, hδ_tgt⟩ := Metric.mem_nhds_iff.mp (Θ.open_target.mem_nhds h0_tgt)
  set r := δ / 2 with hr_def
  have hr_pos : 0 < r := by linarith
  have hr_tgt : Icc (-r) r ⊆ Θ.target := fun u hu ↦ hδ_tgt (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  refine ⟨Θ.source, r ^ 2 / 2, Θ.open_source, h0_src, by positivity, fun E hE ↦ ?_⟩
  set R := Real.sqrt (2 * E)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [hE.1])
  have hR_sq : R ^ 2 = 2 * E := Real.sq_sqrt (by linarith [hE.1])
  have hRr : R < r := by
    rw [← Real.sqrt_sq hr_pos.le]
    exact Real.sqrt_lt_sqrt (by linarith [hE.1]) (by linarith [hE.2])
  have hIcc_tgt : Icc (-R) R ⊆ Θ.target :=
    fun u hu ↦ hr_tgt ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsin_mem : ∀ θ : ℝ, R * Real.sin θ ∈ Icc (-R) R := fun θ ↦ by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hR_pos.le]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hR_pos.le
  have hwd_cont : ContinuousOn (deriv w) (Icc (-R) R) :=
    fun u hu ↦ (hw_an u (hIcc_tgt hu)).deriv.continuousAt.continuousWithinAt
  let φ : ℝ → ℝ := fun θ ↦ deriv w (R * Real.sin θ)
  have hφ_cont : Continuous φ :=
    hwd_cont.comp_continuous (continuous_const.mul Real.continuous_sin) hsin_mem
  have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by
    simp [φ, Real.sin_add_two_pi]
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, by linarith, by linarith⟩ hwd_cont
  set c := deriv w u_min
  have hc_pos : 0 < c := hwd_pos u_min (hIcc_tgt hu_min_mem)
  have hφ_ge : ∀ θ : ℝ, c ≤ φ θ := fun θ ↦ hu_min (hsin_mem θ)
  have hφ_pos : ∀ θ : ℝ, 0 < φ θ := fun θ ↦ lt_of_lt_of_le hc_pos (hφ_ge θ)
  set T := periodOfEnergy v hv E
  have hT_eq : T = ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
    rw [show T = periodOfEnergy v hv E from rfl, periodOfEnergy_def, ite_of_true hE.1]
  have hT_pos : 0 < T := by
    rw [hT_eq]
    have hle := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      intervalIntegrable_const (hφ_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (fun θ _ ↦ hφ_ge θ)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    have h2pi_c : 0 < 2 * Real.pi * c := by positivity
    linarith
  refine ⟨hT_pos, ?_⟩
  let τ : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, φ s
  have hτ_0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτ_deriv : ∀ θ : ℝ, HasDerivAt τ (φ θ) θ :=
    fun θ ↦ (hφ_cont.integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hτ_cont : Continuous τ := continuous_iff_continuousAt.mpr fun θ ↦ (hτ_deriv θ).continuousAt
  have hτ_sub_ge : ∀ {a b : ℝ}, a ≤ b → c * (b - a) ≤ τ b - τ a := by
    intro a b hab
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) 0 a)
      (hφ_cont.intervalIntegrable (μ := volume) a b)
    have hdiff : τ b - τ a = ∫ s in a..b, φ s := by linarith
    rw [hdiff]
    have hle := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hφ_cont.intervalIntegrable (μ := volume) a b) (fun s _ ↦ hφ_ge s)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hτ_mono : StrictMono τ := by
    intro a b hab
    have hge := hτ_sub_ge hab.le
    have hpos : 0 < c * (b - a) := mul_pos hc_pos (sub_pos.mpr hab)
    linarith
  have hτ_surj : Function.Surjective τ := by
    intro y
    refine mem_range_of_exists_le_of_exists_ge hτ_cont ?_ ?_
    · set A := -(|y| / c + 1)
      have hA_np : A ≤ 0 := by
        have : 0 ≤ |y| / c + 1 := by positivity
        linarith
      have hge := hτ_sub_ge hA_np
      rw [hτ_0, zero_sub, zero_sub] at hge
      have h1 : c * (-A) = |y| + c := by
        simp only [A, neg_neg]
        field_simp [hc_pos.ne']
      refine ⟨A, ?_⟩
      linarith [neg_abs_le y]
    · set B := |y| / c + 1
      have hB_nn : 0 ≤ B := by positivity
      have hge := hτ_sub_ge hB_nn
      rw [hτ_0, sub_zero, sub_zero] at hge
      have h1 : c * B = |y| + c := by
        simp only [B]
        field_simp [hc_pos.ne']
      refine ⟨B, ?_⟩
      linarith [le_abs_self y]
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ hτ_mono hτ_surj
  let θ_of_t : ℝ → ℝ := e.symm
  have hθ_left : ∀ θ : ℝ, θ_of_t (τ θ) = θ :=
    fun θ ↦ StrictMono.orderIsoOfSurjective_symm_apply_self τ hτ_mono hτ_surj θ
  have hθ_right : ∀ t : ℝ, τ (θ_of_t t) = t :=
    fun t ↦ StrictMono.orderIsoOfSurjective_self_symm_apply τ hτ_mono hτ_surj t
  have hθ_0 : θ_of_t 0 = 0 := by nth_rw 1 [← hτ_0]; exact hθ_left 0
  have hθ_cont : Continuous θ_of_t := e.symm.continuous
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ_of_t (φ (θ_of_t t))⁻¹ t := fun t ↦
    HasDerivAt.of_local_left_inverse hθ_cont.continuousAt (hτ_deriv (θ_of_t t))
      (hφ_pos (θ_of_t t)).ne' (Eventually.of_forall hθ_right)
  have hτ_shift : ∀ θ : ℝ, τ (θ + 2 * Real.pi) = τ θ + T := by
    intro θ
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hφ_cont.intervalIntegrable (μ := volume) (2 * Real.pi) (θ + 2 * Real.pi))
    have hper_int : (∫ s in (2 * Real.pi)..(θ + 2 * Real.pi), φ s) = τ θ := by
      have hadd := intervalIntegral.integral_comp_add_right φ (2 * Real.pi) (a := 0) (b := θ)
      rw [zero_add] at hadd
      rw [← hadd]
      exact intervalIntegral.integral_congr fun s _ ↦ hφ_per s
    dsimp [τ]
    rw [← hsplit, hT_eq, hper_int, add_comm]
  have hθ_shift : ∀ t : ℝ, θ_of_t (t + T) = θ_of_t t + 2 * Real.pi := by
    intro t
    have h1 : τ (θ_of_t t + 2 * Real.pi) = t + T := by rw [hτ_shift, hθ_right]
    rw [← h1, hθ_left]
  let γ : ℝ → ℝ × ℝ := fun t ↦ (w (R * Real.sin (θ_of_t t)), R * Real.cos (θ_of_t t))
  have hγ_src_and_ham : ∀ t : ℝ, (γ t).1 ∈ Θ.source ∧
      hamiltonian (potentialFromCoord v) (γ t) = E := by
    intro t
    have hu_tgt : R * Real.sin (θ_of_t t) ∈ Θ.target := hIcc_tgt (hsin_mem (θ_of_t t))
    refine ⟨Θ.map_target hu_tgt, ?_⟩
    have hvx : v (γ t).1 = R * Real.sin (θ_of_t t) := by
      have hr := Θ.right_inv hu_tgt
      change hv.exists_local_inverse.choose (γ t).1 = R * Real.sin (θ_of_t t) at hr
      rwa [hΘ_coe] at hr
    simp only [hamiltonian_apply, potentialFromCoord_apply, hvx, γ]
    have hsc := Real.sin_sq_add_cos_sq (θ_of_t t)
    linear_combination (R ^ 2 / 2) * hsc + (1 / 2) * hR_sq
  have hV_deriv_at : ∀ x ∈ Θ.source,
      DifferentiableAt ℝ (potentialFromCoord v) x ∧
        deriv (potentialFromCoord v) x = v x * deriv v x := by
    intro x hx
    have hdx : HasDerivAt v (deriv v x) x := (hv_an x hx).differentiableAt.hasDerivAt
    have hp : HasDerivAt (potentialFromCoord v) (v x * deriv v x) x := by
      rw [potentialFromCoord_def]
      exact ((hdx.pow 2).div_const 2).congr_deriv (by ring)
    exact ⟨hp.differentiableAt, hp.deriv⟩
  have hvw_deriv_prod : ∀ u ∈ Θ.target, deriv v (w u) * deriv w u = 1 := by
    intro u hu
    have hcomp : v ∘ w =ᶠ[𝓝 u] id := by
      filter_upwards [Θ.open_target.mem_nhds hu] with z hz
      have hr := Θ.right_inv hz
      change hv.exists_local_inverse.choose (w z) = z at hr
      simpa [hΘ_coe] using hr
    have hd1 : deriv (v ∘ w) u = 1 := by rw [hcomp.deriv_eq]; simp
    rwa [deriv_comp u (hv_an _ (Θ.map_target hu)).differentiableAt
      (hw_an u hu).differentiableAt] at hd1
  have hγ_ode : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t ∧
      HasDerivAt (fun s ↦ (γ s).2) (-deriv (potentialFromCoord v) (γ t).1) t := by
    intro t
    set θ := θ_of_t t
    have hu_tgt : R * Real.sin θ ∈ Θ.target := hIcc_tgt (hsin_mem θ)
    have hdw_ne : deriv w (R * Real.sin θ) ≠ 0 := (hwd_pos _ hu_tgt).ne'
    have hsin_d : HasDerivAt (fun s ↦ R * Real.sin (θ_of_t s))
        (R * Real.cos θ * (φ θ)⁻¹) t := by
      simpa [mul_assoc] using ((Real.hasDerivAt_sin θ).comp t (hθ_deriv t)).const_mul R
    have hx_d : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
      have hw_d : HasDerivAt w (deriv w (R * Real.sin θ)) (R * Real.sin θ) :=
        (hw_an _ hu_tgt).differentiableAt.hasDerivAt
      refine (hw_d.comp t hsin_d).congr_deriv ?_
      change deriv w (R * Real.sin θ) * (R * Real.cos θ * (deriv w (R * Real.sin θ))⁻¹) =
        R * Real.cos θ
      field_simp [hdw_ne]
    have hy_d : HasDerivAt (fun s ↦ (γ s).2) (-deriv (potentialFromCoord v) (γ t).1) t := by
      have hcos_d : HasDerivAt (fun s ↦ (γ s).2) (R * (-Real.sin θ) * (φ θ)⁻¹) t := by
        simpa [γ, mul_assoc] using ((Real.hasDerivAt_cos θ).comp t (hθ_deriv t)).const_mul R
      refine hcos_d.congr_deriv ?_
      have hx_src : (γ t).1 ∈ Θ.source := (hγ_src_and_ham t).1
      rw [(hV_deriv_at (γ t).1 hx_src).2]
      have hvx : v (γ t).1 = R * Real.sin θ := by
        have hr := Θ.right_inv hu_tgt
        change hv.exists_local_inverse.choose (γ t).1 = R * Real.sin θ at hr
        rwa [hΘ_coe] at hr
      have hprod := hvw_deriv_prod (R * Real.sin θ) hu_tgt
      dsimp [γ, φ] at hvx ⊢
      rw [hvx]
      have hdv : deriv v (w (R * Real.sin θ)) = (deriv w (R * Real.sin θ))⁻¹ :=
        eq_inv_of_mul_eq_one_left hprod
      rw [hdv]
      ring
    exact ⟨hx_d, hy_d⟩
  have hγ_symp : ∀ t : ℝ, HasDerivAt γ
      (TauCeti.stdSymplecticForm.hamiltonianVectorField
        (hamiltonian (potentialFromCoord v)) (γ t)) t := by
    intro t
    rw [stdSymplecticForm_hamiltonianVectorField_hamiltonian
      (hV_deriv_at (γ t).1 (hγ_src_and_ham t).1).1]
    exact (hγ_ode t).1.prodMk (hγ_ode t).2
  have hγ_per : Function.Periodic γ T := fun t ↦ by
    simp only [γ, hθ_shift t, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hγ_min : ∀ s ∈ Ioo (0 : ℝ) T, γ s ≠ γ 0 := by
    intro s hs heq
    set θ := θ_of_t s
    have hθ_pos : 0 < θ := by
      rw [← hθ_0]
      exact e.symm.strictMono hs.1
    have hθ_lt : θ < 2 * Real.pi := by
      have hθT : θ_of_t T = 2 * Real.pi := by
        have h := hθ_shift 0
        rwa [zero_add, hθ_0, zero_add] at h
      rw [← hθT]
      exact e.symm.strictMono hs.2
    have hγ0 : γ 0 = (0, R) :=
      Prod.ext (by dsimp [γ]; rw [hθ_0, Real.sin_zero, mul_zero]; exact hw0) (by simp [γ, hθ_0])
    rw [hγ0] at heq
    have hx0 : w (R * Real.sin θ) = 0 := congrArg Prod.fst heq
    have hyR : R * Real.cos θ = R := congrArg Prod.snd heq
    have hcos1 : Real.cos θ = 1 := by
      apply mul_left_cancel₀ hR_pos.ne'
      linarith
    have hsin0 : Real.sin θ = 0 := by
      have hu_tgt : R * Real.sin θ ∈ Θ.target := hIcc_tgt (hsin_mem θ)
      have h0 : R * Real.sin θ = 0 := Θ.symm.injOn hu_tgt h0_tgt (hx0.trans hw0.symm)
      exact (mul_eq_zero.mp h0).resolve_left hR_pos.ne'
    rcases lt_trichotomy θ Real.pi with hlt | heq_pi | hgt
    · linarith [Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt]
    · rw [heq_pi, Real.cos_pi] at hcos1
      norm_num at hcos1
    · have hsub_pos : 0 < θ - Real.pi := by linarith
      have hsub_lt : θ - Real.pi < Real.pi := by linarith
      have hsp : 0 < Real.sin (θ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt
      rw [Real.sin_sub_pi, hsin0, neg_zero] at hsp
      exact lt_irrefl 0 hsp
  exact ⟨γ, hγ_ode, hγ_symp, hγ_src_and_ham, hγ_per, hγ_min⟩

end PeriodicOrbitsAndPeriod

section QuadratureEquations

/-- Inner Beta/Abel kernel evaluation `∫_s^u χ / √((χ^2 - s^2)(u^2 - χ^2)) dχ = π / 2` for
`0 < s < u`. -/
private lemma integral_chi_div_sqrt_sq_sub_mul_sq_sub {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    IntervalIntegrable
      (fun χ : ℝ ↦ χ / Real.sqrt ((χ ^ 2 - s ^ 2) * (u ^ 2 - χ ^ 2))) volume s u ∧
    (∫ χ in s..u, χ / Real.sqrt ((χ ^ 2 - s ^ 2) * (u ^ 2 - χ ^ 2))) = Real.pi / 2 := by
  let f : ℝ → ℝ := fun χ ↦ χ ^ 2
  let f' : ℝ → ℝ := fun χ ↦ 2 * χ
  let g : ℝ → ℝ := fun ξ ↦ (1 / 2 : ℝ) * (1 / Real.sqrt ((ξ - s ^ 2) * (u ^ 2 - ξ)))
  have hf_cont : ContinuousOn f (uIcc s u) := (continuous_pow 2).continuousOn
  have hff' : ∀ χ ∈ Ioo (min s u) (max s u), HasDerivAt f (f' χ) χ := fun χ _ ↦
    (hasDerivAt_pow 2 χ).congr_deriv (by simp [f'])
  have hf'_nn : ∀ χ ∈ Ioo (min s u) (max s u), 0 ≤ f' χ := by
    intro χ hχ
    rw [min_eq_left hsu.le, max_eq_right hsu.le] at hχ
    dsimp [f']
    linarith [hχ.1]
  have hfn_eq : (fun χ : ℝ ↦ (g ∘ f) χ * f' χ) =
      fun χ : ℝ ↦ χ / Real.sqrt ((χ ^ 2 - s ^ 2) * (u ^ 2 - χ ^ 2)) := by
    ext χ
    dsimp [g, f, f']
    ring
  have hs2_lt : s ^ 2 < u ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hs, abs_of_pos (hs.trans hsu)])
  have hg_int : IntervalIntegrable g volume (f s) (f u) :=
    TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub.const_mul (1 / 2)
  have hchi_int : IntervalIntegrable
      (fun χ : ℝ ↦ χ / Real.sqrt ((χ ^ 2 - s ^ 2) * (u ^ 2 - χ ^ 2))) volume s u := by
    rw [← hfn_eq, intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      hf_cont hff' hf'_nn]
    exact hg_int
  refine ⟨hchi_int, ?_⟩
  rw [← hfn_eq,
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hf_cont hff' hf'_nn]
  dsimp [g, f]
  rw [intervalIntegral.integral_const_mul,
    TauCeti.integral_one_div_sqrt_mul_sub_mul_sub hs2_lt]
  ring

/-- **Quadrature `χ`-form (`isonormal_01.tex:254-257`)**:
for any normalized real-analytic coordinate `v` and any real-analytic local inverse `w` of `v` at
`0`, there exists `u₀ > 0` such that for all `u ∈ Ioo 0 u₀`,
`w u - w (-u) = (1 / π) * ∫ χ in 0..u, periodOfEnergy v hv (χ^2 / 2) * χ / √(u^2 - χ^2)`. -/
theorem quadrature_chi_form {v w : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hwan : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) :
    ∃ u₀ > 0, ∀ u ∈ Ioo (0 : ℝ) u₀,
      w u - w (-u) =
        (1 / Real.pi) *
          ∫ χ in (0 : ℝ)..u,
            periodOfEnergy v hv (χ ^ 2 / 2) * χ / Real.sqrt (u ^ 2 - χ ^ 2) := by
  obtain ⟨E₀, hE₀_pos, hT_rad⟩ := periodOfEnergy_eq_two_mul_integral_div_sqrt hv hwan hw0 hvw
  obtain ⟨Θ, hΘ_coe, -, h0_tgt, hsymm0, -, hΘ_symm_an, -, -, hsymm_dpos⟩ :=
    hv.exists_local_inverse
  have hrt_ev : ∀ᶠ z in 𝓝 (0 : ℝ), v (Θ.symm z) = z := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with z hz
    simpa [hΘ_coe] using Θ.right_inv hz
  have hw_eq : w =ᶠ[𝓝 (0 : ℝ)] Θ.symm :=
    hv.local_inverse_unique hwan.continuousAt hw0 hvw
      (hΘ_symm_an 0 h0_tgt).continuousAt hsymm0 hrt_ev
  have hmem_tgt : ∀ᶠ z in 𝓝 (0 : ℝ), z ∈ Θ.target :=
    eventually_mem_set.mpr (Θ.open_target.mem_nhds h0_tgt)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hwan.eventually_analyticAt.and (hmem_tgt.and hw_eq.deriv))
  set u₀ := min (δ / 2) (Real.sqrt (2 * E₀))
  have hu₀_pos : 0 < u₀ := lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨u₀, hu₀_pos, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := hu.1
  have hu_δ : u < δ / 2 := lt_of_lt_of_le hu.2 (min_le_left _ _)
  have hu_sqrt : u < Real.sqrt (2 * E₀) := lt_of_lt_of_le hu.2 (min_le_right _ _)
  have hu_ball : ∀ z ∈ Icc (-u) u, z ∈ ball (0 : ℝ) δ := fun z hz ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let F : ℝ → ℝ := fun s ↦ deriv w s + deriv w (-s)
  have hF_cont : ContinuousOn F (Icc 0 u) := by
    intro s hs
    have hs_b := hu_ball s ⟨by linarith [hs.1], hs.2⟩
    have hns_b := hu_ball (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hc1 : ContinuousAt (deriv w) s := (hδ_sub s hs_b).1.deriv.continuousAt
    have hc2 : ContinuousAt (fun z : ℝ ↦ deriv w (-z)) s :=
      (hδ_sub (-s) hns_b).1.deriv.continuousAt.comp continuous_neg.continuousAt
    exact (hc1.add hc2).continuousWithinAt
  have hF_pos : ∀ s ∈ Icc 0 u, 0 < F s := by
    intro s hs
    have hs_b := hu_ball s ⟨by linarith [hs.1], hs.2⟩
    have hns_b := hu_ball (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hp1 : 0 < deriv w s := by
      rw [(hδ_sub s hs_b).2.2]
      exact hsymm_dpos s (hδ_sub s hs_b).2.1
    have hp2 : 0 < deriv w (-s) := by
      rw [(hδ_sub (-s) hns_b).2.2]
      exact hsymm_dpos (-s) (hδ_sub (-s) hns_b).2.1
    linarith
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min u s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 u := fun s ↦
    ⟨le_max_left _ _, max_le hu_pos.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc 0 u, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let F₀ : ℝ → ℝ := fun s ↦ F (clamp s)
  have hF₀_cont : Continuous F₀ := hF_cont.comp_continuous hclamp_cont hclamp_mem
  have hF₀_pos : ∀ s : ℝ, 0 < F₀ s := fun s ↦ hF_pos _ (hclamp_mem s)
  have hF₀_eq : ∀ s ∈ Icc 0 u, F₀ s = F s := fun s hs ↦ congrArg F (hclamp_eq s hs)
  let K : ℝ → ℝ → ℝ := fun s χ ↦
    if s < χ then F₀ s * (χ / Real.sqrt ((χ ^ 2 - s ^ 2) * (u ^ 2 - χ ^ 2))) else 0
  have hK_meas : Measurable (Function.uncurry K) := by
    refine Measurable.ite
      (isOpen_lt continuous_fst continuous_snd).measurableSet ?_ measurable_const
    refine (hF₀_cont.comp continuous_fst).measurable.mul ?_
    exact continuous_snd.measurable.div (Continuous.measurable (by fun_prop))
  have hK_nn : ∀ s χ : ℝ, 0 ≤ χ → 0 ≤ K s χ := by
    intro s χ hχ
    dsimp [K]
    split_ifs with hlt
    · exact mul_nonneg (hF₀_pos s).le (div_nonneg hχ (Real.sqrt_nonneg _))
    · exact le_rfl
  have hinner_chi : ∀ s ∈ Ioo (0 : ℝ) u,
      IntervalIntegrable (fun χ : ℝ ↦ K s χ) volume 0 u ∧
      (∫ χ in (0 : ℝ)..u, K s χ) = F₀ s * (Real.pi / 2) := by
    intro s hs
    obtain ⟨hchi_int, hchi_val⟩ := integral_chi_div_sqrt_sq_sub_mul_sq_sub hs.1 hs.2
    have h0s_eq : ∀ χ ∈ uIoc (0 : ℝ) s, K s χ = 0 := by
      intro χ hχ
      rw [uIoc_of_le hs.1.le] at hχ
      exact ite_of_false (not_lt.mpr hχ.2) _ _
    have h0s_int : IntervalIntegrable (fun χ : ℝ ↦ K s χ) volume 0 s :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun χ hχ ↦ (h0s_eq χ hχ).symm
    have h0s_val : (∫ χ in (0 : ℝ)..s, K s χ) = 0 := by
      rw [intervalIntegral.integral_congr_ae
        (Eventually.of_forall fun χ hχ ↦ h0s_eq χ hχ)]
      simp
    have hsu_eq : ∀ χ ∈ uIoc s u,
        K s χ = F₀ s * (χ / Real.sqrt ((χ ^ 2 - s ^ 2) * (u ^ 2 - χ ^ 2))) := by
      intro χ hχ
      rw [uIoc_of_le hs.2.le] at hχ
      exact ite_of_true hχ.1 _ _
    have hsu_int : IntervalIntegrable (fun χ : ℝ ↦ K s χ) volume s u :=
      (hchi_int.const_mul (F₀ s)).congr fun χ hχ ↦ (hsu_eq χ hχ).symm
    have hsu_val : (∫ χ in s..u, K s χ) = F₀ s * (Real.pi / 2) := by
      rw [intervalIntegral.integral_congr_ae
        (Eventually.of_forall fun χ hχ ↦ hsu_eq χ hχ),
        intervalIntegral.integral_const_mul, hchi_val]
    refine ⟨h0s_int.trans hsu_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals h0s_int hsu_int,
      h0s_val, hsu_val, zero_add]
  have hK_prod_int : IntegrableOn (Function.uncurry K) (uIoc 0 u ×ˢ uIoc 0 u) volume := by
    let μ₁ : Measure ℝ := volume.restrict (uIoc 0 u)
    have hprod_meas : (volume : Measure (ℝ × ℝ)).restrict (uIoc 0 u ×ˢ uIoc 0 u) =
        μ₁.prod μ₁ := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [IntegrableOn, hprod_meas, integrable_prod_iff hK_meas.aestronglyMeasurable]
    have hae_s : ∀ᵐ s ∂μ₁, s ∈ Ioo (0 : ℝ) u := by
      dsimp [μ₁]
      rw [ae_restrict_iff' measurableSet_uIoc]
      have hnull : ({u} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [hnull] with s hs_ne hs_mem
      rw [uIoc_of_le hu_pos.le] at hs_mem
      exact ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
    refine ⟨hae_s.mono fun s hs ↦ ?_, ?_⟩
    · have hint := (hinner_chi s hs).1
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hu_pos.le, IntegrableOn,
        ← uIoc_of_le hu_pos.le] at hint
    · have hnorm_eq : (fun s : ℝ ↦ ∫ χ, ‖K s χ‖ ∂μ₁) =ᵐ[μ₁]
          fun s : ℝ ↦ F₀ s * (Real.pi / 2) := by
        refine hae_s.mono fun s hs ↦ ?_
        have hnn_int : (∫ χ, ‖K s χ‖ ∂μ₁) = ∫ χ, K s χ ∂μ₁ := by
          refine integral_congr_ae ?_
          dsimp [μ₁]
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          refine Eventually.of_forall fun χ hχ ↦ ?_
          rw [uIoc_of_le hu_pos.le] at hχ
          exact Real.norm_of_nonneg (hK_nn s χ hχ.1.le)
        dsimp only
        rw [hnn_int]
        change (∫ χ in uIoc 0 u, K s χ) = _
        rw [uIoc_of_le hu_pos.le, ← intervalIntegral.integral_of_le hu_pos.le]
        exact (hinner_chi s hs).2
      have hcont_int : Integrable (fun s : ℝ ↦ F₀ s * (Real.pi / 2)) μ₁ := by
        have hi : IntervalIntegrable (fun s : ℝ ↦ F₀ s * (Real.pi / 2)) volume 0 u :=
          (hF₀_cont.mul continuous_const).intervalIntegrable 0 u
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hu_pos.le, IntegrableOn,
          ← uIoc_of_le hu_pos.le] at hi
      exact hcont_int.congr hnorm_eq.symm
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (F := K)
    (a := 0) (b := u) (c := 0) (d := u) hK_prod_int
  have hlhs : (∫ s in (0 : ℝ)..u, ∫ χ in (0 : ℝ)..u, K s χ) =
      (Real.pi / 2) * (w u - w (-u)) := by
    have hae_lhs : ∀ᵐ s ∂volume, s ∈ uIoc 0 u →
        (∫ χ in (0 : ℝ)..u, K s χ) = (Real.pi / 2) * F s := by
      have hnull : ({u} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [hnull] with s hs_ne hs_mem
      rw [uIoc_of_le hu_pos.le] at hs_mem
      have hs_Ioo : s ∈ Ioo (0 : ℝ) u := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
      rw [(hinner_chi s hs_Ioo).2, hF₀_eq s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩, mul_comm]
    rw [intervalIntegral.integral_congr_ae hae_lhs, intervalIntegral.integral_const_mul]
    congr 1
    have hftc : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt (fun z : ℝ ↦ w z - w (-z)) (F s) s := by
      intro s hs
      rw [uIcc_of_le hu_pos.le] at hs
      have hs_b := hu_ball s ⟨by linarith [hs.1], hs.2⟩
      have hns_b := hu_ball (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hd1 : HasDerivAt w (deriv w s) s := (hδ_sub s hs_b).1.differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun z : ℝ ↦ w (-z)) (-deriv w (-s)) s :=
        ((hδ_sub (-s) hns_b).1.differentiableAt.hasDerivAt.comp s (hasDerivAt_neg s)).congr_deriv
          (by ring)
      exact (hd1.sub hd2).congr_deriv (by simp [F, sub_neg_eq_add])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      (hF_cont.intervalIntegrable_of_Icc hu_pos.le)]
    simp [hw0]
  have hrhs : (∫ χ in (0 : ℝ)..u, ∫ s in (0 : ℝ)..u, K s χ) =
      (1 / 2) * ∫ χ in (0 : ℝ)..u,
        periodOfEnergy v hv (χ ^ 2 / 2) * χ / Real.sqrt (u ^ 2 - χ ^ 2) := by
    have hae_rhs : ∀ᵐ χ ∂volume, χ ∈ uIoc 0 u →
        (∫ s in (0 : ℝ)..u, K s χ) =
          (1 / 2) * (periodOfEnergy v hv (χ ^ 2 / 2) * χ / Real.sqrt (u ^ 2 - χ ^ 2)) := by
      have hnull : ({u} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [hnull] with χ hχ_ne hχ_mem
      rw [uIoc_of_le hu_pos.le] at hχ_mem
      have hχ_pos : 0 < χ := hχ_mem.1
      have hχ_lt : χ < u := lt_of_le_of_ne hχ_mem.2 hχ_ne
      have hF_chi_cont : ContinuousOn F (Icc 0 χ) :=
        hF_cont.mono (Icc_subset_Icc_right hχ_lt.le)
      have hs_base_int : IntervalIntegrable (fun s : ℝ ↦ F s / Real.sqrt (χ ^ 2 - s ^ 2))
          volume 0 χ :=
        (integral_sin_quarter_eq_div_sqrt hχ_pos hF_chi_cont).2
      have h0χ_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 χ →
          K s χ = (F s / Real.sqrt (χ ^ 2 - s ^ 2)) * (χ / Real.sqrt (u ^ 2 - χ ^ 2)) := by
        have hnull_χ : ({χ} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton _)
        filter_upwards [hnull_χ] with s hs_ne hs_mem
        rw [uIoc_of_le hχ_pos.le] at hs_mem
        have hs_lt : s < χ := lt_of_le_of_ne hs_mem.2 hs_ne
        have hs_Icc : s ∈ Icc 0 u := ⟨hs_mem.1.le, (hs_lt.trans hχ_lt).le⟩
        have hχ2_nn : 0 ≤ χ ^ 2 - s ^ 2 := by
          have : s ^ 2 ≤ χ ^ 2 := by
            have hm := mul_self_le_mul_self hs_mem.1.le hs_lt.le
            linarith [sq s, sq χ]
          linarith
        dsimp [K]
        rw [ite_of_true hs_lt, hF₀_eq s hs_Icc, Real.sqrt_mul hχ2_nn]
        ring
      have h0χ_int : IntervalIntegrable (fun s : ℝ ↦ K s χ) volume 0 χ := by
        have hm := hs_base_int.mul_const (χ / Real.sqrt (u ^ 2 - χ ^ 2))
        exact hm.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (h0χ_ae.mono fun s hs hmem ↦ (hs hmem).symm))
      have hχu_eq : ∀ s ∈ uIoc χ u, K s χ = 0 := by
        intro s hs
        rw [uIoc_of_le hχ_lt.le] at hs
        exact ite_of_false (not_lt.mpr hs.1.le) _ _
      have hχu_int : IntervalIntegrable (fun s : ℝ ↦ K s χ) volume χ u :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ (hχu_eq s hs).symm
      have hχu_val : (∫ s in χ..u, K s χ) = 0 := by
        rw [intervalIntegral.integral_congr_ae
          (Eventually.of_forall fun s hs ↦ hχu_eq s hs)]
        simp
      rw [← intervalIntegral.integral_add_adjacent_intervals h0χ_int hχu_int, hχu_val, add_zero,
        intervalIntegral.integral_congr_ae h0χ_ae, intervalIntegral.integral_mul_const]
      have hE_chi_mem : χ ^ 2 / 2 ∈ Ioo (0 : ℝ) E₀ := by
        refine ⟨by positivity, ?_⟩
        have hlt_sq : χ ^ 2 < 2 * E₀ := by
          have h1 : χ < Real.sqrt (2 * E₀) := hχ_lt.trans hu_sqrt
          have h2 := mul_self_lt_mul_self hχ_pos.le h1
          have h3 : Real.sqrt (2 * E₀) * Real.sqrt (2 * E₀) = 2 * E₀ :=
            Real.mul_self_sqrt (by positivity)
          linarith [sq χ]
        linarith
      have hsqrt_chi : Real.sqrt (2 * (χ ^ 2 / 2)) = χ := by
        have : 2 * (χ ^ 2 / 2) = χ ^ 2 := by ring
        rw [this, Real.sqrt_sq hχ_pos.le]
      have hT_chi := hT_rad (χ ^ 2 / 2) hE_chi_mem
      rw [hsqrt_chi] at hT_chi
      rw [hT_chi]
      dsimp [F]
      ring
    rw [intervalIntegral.integral_congr_ae hae_rhs, intervalIntegral.integral_const_mul]
  rw [hlhs, hrhs] at hswap
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  apply mul_left_cancel₀ hpi_ne
  calc
    Real.pi * (w u - w (-u)) = 2 * ((Real.pi / 2) * (w u - w (-u))) := by ring
    _ = 2 * ((1 / 2) * ∫ χ in (0 : ℝ)..u,
          periodOfEnergy v hv (χ ^ 2 / 2) * χ / Real.sqrt (u ^ 2 - χ ^ 2)) := by rw [hswap]
    _ = Real.pi * ((1 / Real.pi) * ∫ χ in (0 : ℝ)..u,
          periodOfEnergy v hv (χ ^ 2 / 2) * χ / Real.sqrt (u ^ 2 - χ ^ 2)) := by
        field_simp [hpi_ne]

/-- **Landau–Lifshitz quadrature `\eqref{quad}` (`isonormal_01.tex:246-252`)**:
for any normalized real-analytic coordinate `v` and any real-analytic local inverse `w` of `v` at
`0`, there exists `V₀ > 0` such that for every potential level `V_val ∈ Ioo 0 V₀`, the turning
points `x_+(V_val) = w(√(2 V_val))` and `x_-(V_val) = w(-√(2 V_val))` satisfy
`x_-(V_val) < 0 < x_+(V_val)`, `(potentialFromCoord v) (x_±(V_val)) = V_val`, and
`x_+(V_val) - x_-(V_val) = (1 / (√2 * π)) * ∫ E in 0..V_val, periodOfEnergy v hv E / √(V_val - E)`.
-/
theorem quadrature_energy_form {v w : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hwan : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) :
    ∃ V₀ > 0, ∀ V_val ∈ Ioo (0 : ℝ) V₀,
      w (-Real.sqrt (2 * V_val)) < 0 ∧
      0 < w (Real.sqrt (2 * V_val)) ∧
      potentialFromCoord v (w (Real.sqrt (2 * V_val))) = V_val ∧
      potentialFromCoord v (w (-Real.sqrt (2 * V_val))) = V_val ∧
      w (Real.sqrt (2 * V_val)) - w (-Real.sqrt (2 * V_val)) =
        (1 / (Real.sqrt 2 * Real.pi)) *
          ∫ E in (0 : ℝ)..V_val, periodOfEnergy v hv E / Real.sqrt (V_val - E) := by
  obtain ⟨u₀, hu₀_pos, hchi⟩ := quadrature_chi_form hv hwan hw0 hvw
  obtain ⟨Θ, hΘ_coe, -, h0_tgt, hsymm0, -, hΘ_symm_an, -, -, hsymm_dpos⟩ :=
    hv.exists_local_inverse
  have hrt_ev : ∀ᶠ z in 𝓝 (0 : ℝ), v (Θ.symm z) = z := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with z hz
    simpa [hΘ_coe] using Θ.right_inv hz
  have hw_eq : w =ᶠ[𝓝 (0 : ℝ)] Θ.symm :=
    hv.local_inverse_unique hwan.continuousAt hw0 hvw
      (hΘ_symm_an 0 h0_tgt).continuousAt hsymm0 hrt_ev
  have hmem_tgt : ∀ᶠ z in 𝓝 (0 : ℝ), z ∈ Θ.target :=
    eventually_mem_set.mpr (Θ.open_target.mem_nhds h0_tgt)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hvw.and (hw_eq.and hmem_tgt))
  set u₁ := min u₀ (δ / 2)
  have hu₁_pos : 0 < u₁ := lt_min hu₀_pos (by linarith)
  refine ⟨u₁ ^ 2 / 2, by positivity, fun V_val hV ↦ ?_⟩
  set u := Real.sqrt (2 * V_val)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith [hV.1])
  have hu_sq : u ^ 2 = 2 * V_val := Real.sq_sqrt (by linarith [hV.1])
  have hu_lt_u₁ : u < u₁ := by
    rw [← Real.sqrt_sq hu₁_pos.le]
    exact Real.sqrt_lt_sqrt (by linarith [hV.1]) (by linarith [hV.2])
  have hu_lt_u₀ : u < u₀ := lt_of_lt_of_le hu_lt_u₁ (min_le_left _ _)
  have hu_lt_δ : u < δ / 2 := lt_of_lt_of_le hu_lt_u₁ (min_le_right _ _)
  have hball : ∀ z ∈ Icc (-u) u, z ∈ ball (0 : ℝ) δ := fun z hz ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hw_mono : StrictMonoOn Θ.symm (Icc (-u) u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-u) u) ?_ fun z hz ↦ ?_
    · exact fun z hz ↦
        (hΘ_symm_an z (hδ_sub z (hball z hz)).2.2).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hz
      exact hsymm_dpos z (hδ_sub z (hball z ⟨hz.1.le, hz.2.le⟩)).2.2
  have h0_Icc : (0 : ℝ) ∈ Icc (-u) u := ⟨by linarith, by linarith⟩
  have hu_Icc : u ∈ Icc (-u) u := ⟨by linarith, le_rfl⟩
  have hnu_Icc : -u ∈ Icc (-u) u := ⟨le_rfl, by linarith⟩
  have hxmin_lt : w (-u) < 0 := by
    rw [(hδ_sub (-u) (hball (-u) hnu_Icc)).2.1, ← hsymm0]
    exact hw_mono hnu_Icc h0_Icc (by linarith)
  have hxmax_gt : 0 < w u := by
    rw [(hδ_sub u (hball u hu_Icc)).2.1, ← hsymm0]
    exact hw_mono h0_Icc hu_Icc hu_pos
  have hp_pos : potentialFromCoord v (w u) = V_val := by
    rw [potentialFromCoord_apply, (hδ_sub u (hball u hu_Icc)).1, hu_sq]
    ring
  have hp_neg : potentialFromCoord v (w (-u)) = V_val := by
    rw [potentialFromCoord_apply, (hδ_sub (-u) (hball (-u) hnu_Icc)).1, neg_sq, hu_sq]
    ring
  refine ⟨hxmin_lt, hxmax_gt, hp_pos, hp_neg, ?_⟩
  rw [hchi u ⟨hu_pos, hu_lt_u₀⟩]
  let f : ℝ → ℝ := fun χ ↦ χ ^ 2 / 2
  let f' : ℝ → ℝ := fun χ ↦ χ
  let g : ℝ → ℝ := fun E ↦ periodOfEnergy v hv E / Real.sqrt (V_val - E)
  have hf_cont : ContinuousOn f (uIcc 0 u) := ((continuous_pow 2).div_const 2).continuousOn
  have hff' : ∀ χ ∈ Ioo (min (0 : ℝ) u) (max (0 : ℝ) u), HasDerivAt f (f' χ) χ := fun χ _ ↦
    (((hasDerivAt_pow 2 χ).div_const 2).congr_deriv (by simp [f']))
  have hf'_nn : ∀ χ ∈ Ioo (min (0 : ℝ) u) (max (0 : ℝ) u), 0 ≤ f' χ := by
    intro χ hχ
    rw [min_eq_left hu_pos.le, max_eq_right hu_pos.le] at hχ
    exact hχ.1.le
  have hcomp_eq := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := g) hf_cont hff' hf'_nn
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : f u = V_val := by simp [f, hu_sq]
  rw [hf0, hfu] at hcomp_eq
  rw [← hcomp_eq]
  have hae_chi : ∀ᵐ χ ∂volume, χ ∈ uIoc 0 u →
      (g ∘ f) χ * f' χ =
        Real.sqrt 2 * (periodOfEnergy v hv (χ ^ 2 / 2) * χ / Real.sqrt (u ^ 2 - χ ^ 2)) := by
    refine Eventually.of_forall fun χ hχ ↦ ?_
    rw [uIoc_of_le hu_pos.le] at hχ
    have hdiff_eq : V_val - χ ^ 2 / 2 = (u ^ 2 - χ ^ 2) / 2 := by linarith [hu_sq]
    have hsqrt_div : Real.sqrt (V_val - χ ^ 2 / 2) =
        Real.sqrt (u ^ 2 - χ ^ 2) / Real.sqrt 2 := by
      rw [hdiff_eq, Real.sqrt_div' _ (by positivity)]
    dsimp [g, f, f']
    rw [hsqrt_div]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs2_ne]
  rw [intervalIntegral.integral_congr_ae hae_chi, intervalIntegral.integral_const_mul]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hs2_ne, hpi_ne]

/-- **Period invariance under isonormality (`isonormal_01.tex:258-262`)**:
if `V₀ = v₀^2 / 2` and `V₁ = v₁^2 / 2` are isonormal, then their energy-period functions
`periodOfEnergy v₀ hv₀` and `periodOfEnergy v₁ hv₁` agree for all sufficiently small `E > 0`. -/
theorem isonormal_periodOfEnergy_eventuallyEq {v₀ v₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁)
    (hiso : IsIsonormal (potentialFromCoord v₀) (potentialFromCoord v₁)) :
    periodOfEnergy v₀ hv₀ =ᶠ[𝓝[>] (0 : ℝ)] periodOfEnergy v₁ hv₁ := by
  obtain ⟨Θ₀, hΘ₀_coe, -, h0_tgt₀, hsymm₀0, -, hΘ₀_symm_an, -, -, -⟩ :=
    hv₀.exists_local_inverse
  obtain ⟨Θ₁, hΘ₁_coe, -, h0_tgt₁, hsymm₁0, -, hΘ₁_symm_an, -, -, -⟩ :=
    hv₁.exists_local_inverse
  have hrt₀ : ∀ᶠ z in 𝓝 (0 : ℝ), v₀ (Θ₀.symm z) = z := by
    filter_upwards [Θ₀.open_target.mem_nhds h0_tgt₀] with z hz
    simpa [hΘ₀_coe] using Θ₀.right_inv hz
  have hrt₁ : ∀ᶠ z in 𝓝 (0 : ℝ), v₁ (Θ₁.symm z) = z := by
    filter_upwards [Θ₁.open_target.mem_nhds h0_tgt₁] with z hz
    simpa [hΘ₁_coe] using Θ₁.right_inv hz
  have hw₀_an : AnalyticAt ℝ Θ₀.symm 0 := hΘ₀_symm_an 0 h0_tgt₀
  have hw₁_an : AnalyticAt ℝ Θ₁.symm 0 := hΘ₁_symm_an 0 h0_tgt₁
  have hodd_eq : (fun z : ℝ ↦ Θ₀.symm z - Θ₀.symm (-z)) =ᶠ[𝓝 (0 : ℝ)]
      fun z : ℝ ↦ Θ₁.symm z - Θ₁.symm (-z) :=
    isonormal_implies_oddInversePart_eq hv₀ hv₁ hiso
      hw₀_an hsymm₀0 hrt₀ hw₁_an hsymm₁0 hrt₁
  have hderiv_odd : ∀ᶠ u in 𝓝 (0 : ℝ),
      deriv Θ₀.symm u + deriv Θ₀.symm (-u) = deriv Θ₁.symm u + deriv Θ₁.symm (-u) := by
    have hnt : Tendsto (fun u : ℝ ↦ -u) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).continuousAt.tendsto (x := (0 : ℝ))
    filter_upwards [hodd_eq.deriv, hw₀_an.eventually_analyticAt,
      hnt.eventually hw₀_an.eventually_analyticAt, hw₁_an.eventually_analyticAt,
      hnt.eventually hw₁_an.eventually_analyticAt] with u hd hu₀ hnu₀ hu₁ hnu₁
    have hd₀ : deriv (fun z : ℝ ↦ Θ₀.symm z - Θ₀.symm (-z)) u =
        deriv Θ₀.symm u + deriv Θ₀.symm (-u) :=
      ((hu₀.differentiableAt.hasDerivAt.sub
        (hnu₀.differentiableAt.hasDerivAt.comp u (hasDerivAt_neg u))).congr_deriv (by ring)).deriv
    have hd₁ : deriv (fun z : ℝ ↦ Θ₁.symm z - Θ₁.symm (-z)) u =
        deriv Θ₁.symm u + deriv Θ₁.symm (-u) :=
      ((hu₁.differentiableAt.hasDerivAt.sub
        (hnu₁.differentiableAt.hasDerivAt.comp u (hasDerivAt_neg u))).congr_deriv (by ring)).deriv
    rwa [hd₀, hd₁] at hd
  obtain ⟨E₀, hE₀_pos, hT₀⟩ :=
    periodOfEnergy_eq_two_mul_integral_div_sqrt hv₀ hw₀_an hsymm₀0 hrt₀
  obtain ⟨E₁, hE₁_pos, hT₁⟩ :=
    periodOfEnergy_eq_two_mul_integral_div_sqrt hv₁ hw₁_an hsymm₁0 hrt₁
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hderiv_odd
  set E_lim := min (min E₀ E₁) ((δ / 2) ^ 2 / 2)
  have hElim_pos : 0 < E_lim := lt_min (lt_min hE₀_pos hE₁_pos) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hElim_pos] with E hE
  have hE_0 : E ∈ Ioo (0 : ℝ) E₀ :=
    ⟨hE.1, lt_of_lt_of_le hE.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hE_1 : E ∈ Ioo (0 : ℝ) E₁ :=
    ⟨hE.1, lt_of_lt_of_le hE.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  rw [hT₀ E hE_0, hT₁ E hE_1]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hR_pos : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith [hE.1])
  rw [uIcc_of_le hR_pos.le] at hu
  have hR_lt : Real.sqrt (2 * E) < δ / 2 := by
    have hlt := lt_of_lt_of_le hE.2 (min_le_right _ _)
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 2)]
    exact Real.sqrt_lt_sqrt (by linarith [hE.1]) (by linarith)
  have hu_b : u ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [hδ_sub u hu_b]

/-- **Quadrature determination of `ψ_v(z) = w(z) - w(-z)` from `T(E)`**
(`isonormal_01.tex:258-262`): if `periodOfEnergy v₀ hv₀` and `periodOfEnergy v₁ hv₁` agree on
`𝓝[>] 0`, then for any real-analytic local inverses `w₀, w₁` at `0`,
`w₀(z) - w₀(-z) = w₁(z) - w₁(-z)` near `0`. -/
theorem oddInversePart_eq_of_periodOfEnergy_eventuallyEq {v₀ v₁ w₀ w₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁)
    (hT : periodOfEnergy v₀ hv₀ =ᶠ[𝓝[>] (0 : ℝ)] periodOfEnergy v₁ hv₁)
    (hw₀an : AnalyticAt ℝ w₀ 0) (hw₀0 : w₀ 0 = 0) (hvw₀ : ∀ᶠ z in 𝓝 (0 : ℝ), v₀ (w₀ z) = z)
    (hw₁an : AnalyticAt ℝ w₁ 0) (hw₁0 : w₁ 0 = 0) (hvw₁ : ∀ᶠ z in 𝓝 (0 : ℝ), v₁ (w₁ z) = z) :
    ∀ᶠ z in 𝓝 (0 : ℝ), w₀ z - w₀ (-z) = w₁ z - w₁ (-z) := by
  obtain ⟨u₀, hu₀_pos, hchi₀⟩ := quadrature_chi_form hv₀ hw₀an hw₀0 hvw₀
  obtain ⟨u₁, hu₁_pos, hchi₁⟩ := quadrature_chi_form hv₁ hw₁an hw₁0 hvw₁
  obtain ⟨ε, hε_pos, hε_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hT)
  set δ := min (min u₀ u₁) (Real.sqrt (2 * ε))
  have hδ_pos : 0 < δ := lt_min (lt_min hu₀_pos hu₁_pos) (Real.sqrt_pos.mpr (by positivity))
  have hpos_eq : ∀ u ∈ Ioo (0 : ℝ) δ, w₀ u - w₀ (-u) = w₁ u - w₁ (-u) := by
    intro u hu
    have hu_0 : u ∈ Ioo (0 : ℝ) u₀ :=
      ⟨hu.1, lt_of_lt_of_le hu.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hu_1 : u ∈ Ioo (0 : ℝ) u₁ :=
      ⟨hu.1, lt_of_lt_of_le hu.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
    rw [hchi₀ u hu_0, hchi₁ u hu_1]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun χ hχ ↦ ?_
    rw [uIoc_of_le hu.1.le] at hχ
    have hχ_pos : 0 < χ := hχ.1
    have hE_pos : 0 < χ ^ 2 / 2 := by positivity
    have hE_lt : χ ^ 2 / 2 < ε := by
      have hu_lt : u < Real.sqrt (2 * ε) := lt_of_lt_of_le hu.2 (min_le_right _ _)
      have hχ_lt : χ < Real.sqrt (2 * ε) := lt_of_le_of_lt hχ.2 hu_lt
      have hsq := mul_self_lt_mul_self hχ_pos.le hχ_lt
      have hs2 : Real.sqrt (2 * ε) * Real.sqrt (2 * ε) = 2 * ε :=
        Real.mul_self_sqrt (by positivity)
      linarith [sq χ]
    have hE_ball : χ ^ 2 / 2 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hE_pos]
      exact hE_lt
    have hTE : periodOfEnergy v₀ hv₀ (χ ^ 2 / 2) = periodOfEnergy v₁ hv₁ (χ ^ 2 / 2) :=
      hε_sub _ hE_ball hE_pos
    rw [hTE]
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ_pos] with z hz
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hz
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · have hnz : -z ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
    have heq := hpos_eq (-z) hnz
    simp only [neg_neg] at heq
    linarith
  · simp
  · exact hpos_eq z ⟨hgt, hz.2⟩

/-- Formal-series formulation of quadrature determination of `oddInversePart` from `periodOfEnergy`.
-/
theorem formal_oddInversePart_eq_of_periodOfEnergy_eventuallyEq {v₀ v₁ : ℝ → ℝ}
    (hv₀ : IsNormalizedCoord v₀) (hv₁ : IsNormalizedCoord v₁)
    (hT : periodOfEnergy v₀ hv₀ =ᶠ[𝓝[>] (0 : ℝ)] periodOfEnergy v₁ hv₁) :
    oddInversePart (complexCoordOfNormalized v₀ hv₀) =
      oddInversePart (complexCoordOfNormalized v₁ hv₁) := by
  obtain ⟨Θ₀, hΘ₀_coe, -, h0_tgt₀, hsymm₀0, -, hΘ₀_symm_an, -, -, -⟩ :=
    hv₀.exists_local_inverse
  obtain ⟨Θ₁, hΘ₁_coe, -, h0_tgt₁, hsymm₁0, -, hΘ₁_symm_an, -, -, -⟩ :=
    hv₁.exists_local_inverse
  have hrt₀ : ∀ᶠ z in 𝓝 (0 : ℝ), v₀ (Θ₀.symm z) = z := by
    filter_upwards [Θ₀.open_target.mem_nhds h0_tgt₀] with z hz
    simpa [hΘ₀_coe] using Θ₀.right_inv hz
  have hrt₁ : ∀ᶠ z in 𝓝 (0 : ℝ), v₁ (Θ₁.symm z) = z := by
    filter_upwards [Θ₁.open_target.mem_nhds h0_tgt₁] with z hz
    simpa [hΘ₁_coe] using Θ₁.right_inv hz
  rw [oddInversePart_complexCoord_eq_iff hv₀ hv₁
    (hΘ₀_symm_an 0 h0_tgt₀) hsymm₀0 hrt₀
    (hΘ₁_symm_an 0 h0_tgt₁) hsymm₁0 hrt₁]
  exact oddInversePart_eq_of_periodOfEnergy_eventuallyEq hv₀ hv₁ hT
    (hΘ₀_symm_an 0 h0_tgt₀) hsymm₀0 hrt₀
    (hΘ₁_symm_an 0 h0_tgt₁) hsymm₁0 hrt₁

end QuadratureEquations

section IsochronicityAndGorniZampieri

open TauCeti

/-- A normalized Morse coordinate `v` (and potential `V = v^2 / 2`) is locally isochronous if
`periodOfEnergy v hv` is constant for small positive energies `E > 0` (`isonormal_01.tex:172, 239`).
-/
def IsLocalIsochronous (v : ℝ → ℝ) (hv : IsNormalizedCoord v) : Prop :=
  ∃ T₀ : ℝ, ∀ᶠ E in 𝓝[>] (0 : ℝ), periodOfEnergy v hv E = T₀

theorem isLocalIsochronous_def (v : ℝ → ℝ) (hv : IsNormalizedCoord v) :
    IsLocalIsochronous v hv ↔
      ∃ T₀ : ℝ, ∀ᶠ E in 𝓝[>] (0 : ℝ), periodOfEnergy v hv E = T₀ :=
  Iff.rfl

/-- As `E → 0⁺`, `periodOfEnergy v hv E` converges to the harmonic limit `2 * π`. -/
theorem tendsto_periodOfEnergy_nhdsGT_zero (v : ℝ → ℝ) (hv : IsNormalizedCoord v) :
    Tendsto (periodOfEnergy v hv) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi)) := by
  set Θ := hv.exists_local_inverse.choose
  obtain ⟨-, -, h0_tgt, -, -, hΘ_symm_an, hsymm_d0, -, -⟩ :=
    hv.exists_local_inverse.choose_spec
  have hd_cont : ContinuousAt (deriv Θ.symm) 0 := (hΘ_symm_an 0 h0_tgt).deriv.continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη_pos : 0 < ε / (4 * Real.pi) := by positivity
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ),
      u ∈ Θ.target ∧ dist (deriv Θ.symm u) 1 < ε / (4 * Real.pi) := by
    refine (eventually_mem_set.mpr (Θ.open_target.mem_nhds h0_tgt)).and ?_
    have ht := hd_cont.tendsto
    rw [hsymm_d0] at ht
    exact ht.eventually (ball_mem_nhds 1 hη_pos)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (δ / 2) ^ 2 / 2)] with E hE
  rw [periodOfEnergy_def, ite_of_true hE.1, Real.dist_eq]
  set R := Real.sqrt (2 * E)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith [hE.1])
  have hR_lt : R < δ / 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 2)]
    exact Real.sqrt_lt_sqrt (by linarith [hE.1]) (by linarith [hE.2])
  have hsin_ball : ∀ θ : ℝ, R * Real.sin θ ∈ ball (0 : ℝ) δ := fun θ ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hR_pos.le]
    have h1 : R * |Real.sin θ| ≤ R * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hR_pos.le
    linarith
  have hcont_fn : Continuous (fun θ : ℝ ↦ deriv Θ.symm (R * Real.sin θ)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have htgt : R * Real.sin θ ∈ Θ.target := (hδ_sub _ (hsin_ball θ)).1
    exact ContinuousAt.comp (g := deriv Θ.symm) (f := fun s : ℝ ↦ R * Real.sin s)
      (hΘ_symm_an _ htgt).deriv.continuousAt (by fun_prop)
  have h2pi : 2 * Real.pi = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by simp
  have hdiff_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv Θ.symm (R * Real.sin θ)) - 2 * Real.pi =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv Θ.symm (R * Real.sin θ) - 1) := by
    conv_lhs => rhs; rw [h2pi]
    exact (intervalIntegral.integral_sub
      (hcont_fn.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const).symm
  rw [hdiff_int, ← Real.norm_eq_abs]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε / (4 * Real.pi)) (a := 0) (b := 2 * Real.pi) fun θ _ ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hδ_sub _ (hsin_ball θ)).2.le
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbound
  have hcalc : ε / (4 * Real.pi) * (2 * Real.pi) = ε / 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  linarith

/-- Any locally isochronous normalized potential necessarily has period `2 * π` near `0`. -/
@[simp]
theorem isLocalIsochronous_iff_period_eq_two_pi (v : ℝ → ℝ) (hv : IsNormalizedCoord v) :
    IsLocalIsochronous v hv ↔
      ∀ᶠ E in 𝓝[>] (0 : ℝ), periodOfEnergy v hv E = 2 * Real.pi := by
  refine ⟨fun ⟨T₀, hT₀⟩ ↦ ?_, fun h ↦ ⟨2 * Real.pi, h⟩⟩
  have ht1 := tendsto_periodOfEnergy_nhdsGT_zero v hv
  have ht2 : Tendsto (periodOfEnergy v hv) (𝓝[>] (0 : ℝ)) (𝓝 T₀) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm hT₀)
  have hT_eq : T₀ = 2 * Real.pi := tendsto_nhds_unique ht2 ht1
  rwa [hT_eq] at hT₀

/-- The harmonic oscillator coordinate `v(x) = x` (`V(x) = x^2 / 2`) has period `2 * π` near `0`
and is locally isochronous (`isonormal_01.tex:239`). -/
theorem periodOfEnergy_id_eventuallyEq :
    ∀ᶠ E in 𝓝[>] (0 : ℝ),
      periodOfEnergy (fun x : ℝ ↦ x) isNormalizedCoord_id E = 2 * Real.pi := by
  obtain ⟨E₀, hE₀_pos, hsin⟩ := periodOfEnergy_eq_integral_sin isNormalizedCoord_id
    analyticAt_id rfl (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Ioo_mem_nhdsGT hE₀_pos] with E hE
  rw [hsin E hE]
  simp

theorem isLocalIsochronous_id : IsLocalIsochronous (fun x : ℝ ↦ x) isNormalizedCoord_id :=
  (isLocalIsochronous_iff_period_eq_two_pi _ _).mpr periodOfEnergy_id_eventuallyEq

/-- Any normalized potential `V = v^2 / 2` isonormal to `x^2 / 2` is locally isochronous
(`isonormal_01.tex:239`). -/
theorem IsIsonormal.isLocalIsochronous {v : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hiso : IsIsonormal (potentialFromCoord (fun x : ℝ ↦ x)) (potentialFromCoord v)) :
    IsLocalIsochronous v hv := by
  rw [isLocalIsochronous_iff_period_eq_two_pi]
  have hT := isonormal_periodOfEnergy_eventuallyEq isNormalizedCoord_id hv hiso
  filter_upwards [hT, periodOfEnergy_id_eventuallyEq] with E h1 h2
  rw [← h1, h2]

/-- A real-analytic local involution at the origin (`h(0) = 0`, `h'(0) = -1`, `h(h(x)) = x` near
`0`; `isonormal_01.tex:240`). -/
def IsRealAnalyticInvolution (h : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ h 0 ∧ h 0 = 0 ∧ deriv h 0 = -1 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), h (h x) = x

theorem isRealAnalyticInvolution_def (h : ℝ → ℝ) :
    IsRealAnalyticInvolution h ↔
      AnalyticAt ℝ h 0 ∧ h 0 = 0 ∧ deriv h 0 = -1 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), h (h x) = x :=
  Iff.rfl

private lemma oddInversePart_complexCoord_id :
    oddInversePart (complexCoordOfNormalized (fun x : ℝ ↦ x) isNormalizedCoord_id) =
      (2 : ℂ) • (X : ℂ⟦X⟧) := by
  rw [oddInversePart_complexCoordOfNormalized isNormalizedCoord_id analyticAt_id rfl
    (Eventually.of_forall fun _ ↦ rfl)]
  have hfn : (fun z : ℝ ↦ id z - id (-z)) = (fun z : ℝ ↦ z) + (fun z : ℝ ↦ z) := by
    ext z; dsimp; ring
  have hX : taylorSeries (fun z : ℝ ↦ z) 0 = X := by
    simpa using (taylorSeries_sub_const (𝕜 := ℝ) (a := 0))
  rw [hfn, taylorSeries_add analyticAt_id analyticAt_id, hX]
  ext n
  simp [coeff_X, two_smul]

/-- **Gorni–Zampieri local isochronicity criterion (`isonormal_01.tex:239-243`)**:
for any normalized real-analytic coordinate `v` (`V = v^2 / 2`) and any real-analytic local inverse
`w` of `v` at `0`, the following four conditions are equivalent:
1. `IsLocalIsochronous v hv` (local energy-independence of the oscillation period `T(E)`).
2. `w(z) - w(-z) = 2 * z` for all `z` near `0`.
3. `oddInversePart (complexCoordOfNormalized v hv) = 2 • X` in `ℂ⟦X⟧`.
4. `v(x) = (x - h(x)) / 2` near `0` for a real-analytic involution `h` (`IsRealAnalyticInvolution`).
-/
theorem gorni_zampieri_isochronous_tfae {v w : ℝ → ℝ} (hv : IsNormalizedCoord v)
    (hwan : AnalyticAt ℝ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ z in 𝓝 (0 : ℝ), v (w z) = z) :
    List.TFAE
      [IsLocalIsochronous v hv,
       ∀ᶠ z in 𝓝 (0 : ℝ), w z - w (-z) = 2 * z,
       oddInversePart (complexCoordOfNormalized v hv) = (2 : ℂ) • (X : ℂ⟦X⟧),
       ∃ h : ℝ → ℝ, IsRealAnalyticInvolution h ∧ ∀ᶠ x in 𝓝 (0 : ℝ), v x = (x - h x) / 2] := by
  obtain ⟨hwv, hwd0⟩ := hv.left_inv_and_deriv_of_right_inv hwan hw0 hvw
  have h12 : IsLocalIsochronous v hv → ∀ᶠ z in 𝓝 (0 : ℝ), w z - w (-z) = 2 * z := by
    intro hiso
    have hT_v := (isLocalIsochronous_iff_period_eq_two_pi v hv).mp hiso
    have hT_eq : periodOfEnergy v hv =ᶠ[𝓝[>] (0 : ℝ)]
        periodOfEnergy (fun x : ℝ ↦ x) isNormalizedCoord_id := by
      filter_upwards [hT_v, periodOfEnergy_id_eventuallyEq] with E h1 h2
      rw [h1, h2]
    have hodd := oddInversePart_eq_of_periodOfEnergy_eventuallyEq hv isNormalizedCoord_id hT_eq
      hwan hw0 hvw analyticAt_id rfl (Eventually.of_forall fun _ ↦ rfl)
    refine hodd.mono fun z hz ↦ ?_
    dsimp at hz
    linarith
  have h23 : (∀ᶠ z in 𝓝 (0 : ℝ), w z - w (-z) = 2 * z) →
      oddInversePart (complexCoordOfNormalized v hv) = (2 : ℂ) • (X : ℂ⟦X⟧) := by
    intro h2z
    rw [← oddInversePart_complexCoord_id,
      oddInversePart_complexCoord_eq_iff hv isNormalizedCoord_id
        hwan hw0 hvw analyticAt_id rfl (Eventually.of_forall fun _ ↦ rfl)]
    refine h2z.mono fun z hz ↦ ?_
    dsimp
    linarith
  have h34 : (oddInversePart (complexCoordOfNormalized v hv) = (2 : ℂ) • (X : ℂ⟦X⟧)) →
      ∃ h : ℝ → ℝ, IsRealAnalyticInvolution h ∧ ∀ᶠ x in 𝓝 (0 : ℝ), v x = (x - h x) / 2 := by
    intro h3
    rw [← oddInversePart_complexCoord_id,
      oddInversePart_complexCoord_eq_iff hv isNormalizedCoord_id
        hwan hw0 hvw analyticAt_id rfl (Eventually.of_forall fun _ ↦ rfl)] at h3
    have h2z : ∀ᶠ z in 𝓝 (0 : ℝ), w z - w (-z) = 2 * z := h3.mono fun z hz ↦ by
      dsimp at hz; linarith
    rcases (isNormalizedCoord_def v).mp hv with ⟨hvan, hv0, hvd0⟩
    let h : ℝ → ℝ := fun x ↦ w (-v x)
    have h_an : AnalyticAt ℝ h 0 := hwan.comp_of_eq hvan.neg (by simp [hv0])
    have h_0 : h 0 = 0 := by simp [h, hv0, hw0]
    have h_d0 : deriv h 0 = -1 := by
      have hd_nv : HasDerivAt (fun x : ℝ ↦ -v x) (-1) 0 := by
        refine (HasDerivAt.fun_neg hvan.differentiableAt.hasDerivAt).congr_deriv ?_
        rw [hvd0]
      have hd_w : HasDerivAt w 1 (-v 0) := by
        rw [hv0, neg_zero]
        simpa [hwd0] using hwan.differentiableAt.hasDerivAt
      exact ((hd_w.comp 0 hd_nv).congr_deriv (by ring)).deriv
    have hnv_tend : Tendsto (-v) (𝓝 0) (𝓝 0) := by
      simpa [hv0] using hvan.neg.continuousAt.tendsto
    have hv_tend : Tendsto v (𝓝 0) (𝓝 0) := by
      simpa [hv0] using hvan.continuousAt.tendsto
    have hvh_ev : ∀ᶠ x in 𝓝 (0 : ℝ), v (h x) = -v x := hnv_tend.eventually hvw
    have h_inv : ∀ᶠ x in 𝓝 (0 : ℝ), h (h x) = x := by
      filter_upwards [hvh_ev, hwv] with x hvh hx
      dsimp [h]
      rw [hvh, neg_neg, hx]
    have hv_form : ∀ᶠ x in 𝓝 (0 : ℝ), v x = (x - h x) / 2 := by
      filter_upwards [hv_tend.eventually h2z, hwv] with x hz hx
      dsimp [h] at hz ⊢
      rw [hx] at hz
      linarith
    exact ⟨h, ⟨h_an, h_0, h_d0, h_inv⟩, hv_form⟩
  have h41 : (∃ h : ℝ → ℝ, IsRealAnalyticInvolution h ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), v x = (x - h x) / 2) → IsLocalIsochronous v hv := by
    rintro ⟨h, ⟨h_an, h_0, -, h_inv⟩, hv_form⟩
    have hh_tend : Tendsto h (𝓝 0) (𝓝 0) := by
      simpa [h_0] using h_an.continuousAt.tendsto
    have hvh : ∀ᶠ x in 𝓝 (0 : ℝ), v (h x) = -v x := by
      filter_upwards [hv_form, hh_tend.eventually hv_form, h_inv] with x hx1 hx2 hhh
      rw [hhh] at hx2
      linarith
    have hw_tend : Tendsto w (𝓝 0) (𝓝 0) := by
      simpa [hw0] using hwan.continuousAt.tendsto
    have hhw_tend : Tendsto (h ∘ w) (𝓝 0) (𝓝 0) := by
      simpa [hw0, h_0] using (h_an.continuousAt.comp_of_eq hwan.continuousAt hw0).tendsto
    have h2z : (fun z : ℝ ↦ w z - w (-z)) =ᶠ[𝓝 (0 : ℝ)] fun z : ℝ ↦ 2 * z := by
      filter_upwards [hvw, hw_tend.eventually hvh, hhw_tend.eventually hwv,
        hw_tend.eventually hv_form] with z hvz hvhw hwvhw hv_wz
      have hv_hw : v (h (w z)) = -z := hvhw.trans (congrArg Neg.neg hvz)
      have hhw_eq : h (w z) = w (-z) := by
        have h1 : w (v (h (w z))) = h (w z) := hwvhw
        rw [hv_hw] at h1
        exact h1.symm
      rw [hvz, hhw_eq] at hv_wz
      linarith
    have hderiv_two : ∀ᶠ u in 𝓝 (0 : ℝ), deriv w u + deriv w (-u) = 2 := by
      have hnt : Tendsto (fun u : ℝ ↦ -u) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg (G := ℝ)).continuousAt.tendsto (x := (0 : ℝ))
      filter_upwards [h2z.deriv, hwan.eventually_analyticAt,
        hnt.eventually hwan.eventually_analyticAt] with u hd hu hnu
      have hdw : deriv (fun z : ℝ ↦ w z - w (-z)) u = deriv w u + deriv w (-u) :=
        ((hu.differentiableAt.hasDerivAt.sub
          (hnu.differentiableAt.hasDerivAt.comp u (hasDerivAt_neg u))).congr_deriv (by ring)).deriv
      have hd2 : deriv (fun z : ℝ ↦ 2 * z) u = 2 :=
        ((hasDerivAt_id u).const_mul 2).congr_deriv (by ring) |>.deriv
      rwa [hdw, hd2] at hd
    obtain ⟨E₀, hE₀_pos, hT_v⟩ := periodOfEnergy_eq_two_mul_integral_div_sqrt hv hwan hw0 hvw
    obtain ⟨E₁, hE₁_pos, hT_id⟩ := periodOfEnergy_eq_two_mul_integral_div_sqrt isNormalizedCoord_id
      analyticAt_id rfl (Eventually.of_forall fun _ ↦ rfl)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hderiv_two
    rw [isLocalIsochronous_iff_period_eq_two_pi]
    set E_lim := min (min E₀ E₁) ((δ / 2) ^ 2 / 2)
    have hElim_pos : 0 < E_lim := lt_min (lt_min hE₀_pos hE₁_pos) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hElim_pos, periodOfEnergy_id_eventuallyEq] with E hE hid2pi
    have hE_0 : E ∈ Ioo (0 : ℝ) E₀ :=
      ⟨hE.1, lt_of_lt_of_le hE.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hE_1 : E ∈ Ioo (0 : ℝ) E₁ :=
      ⟨hE.1, lt_of_lt_of_le hE.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
    rw [← hid2pi, hT_v E hE_0, hT_id E hE_1]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hR_pos : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith [hE.1])
    rw [uIcc_of_le hR_pos.le] at hu
    have hR_lt : Real.sqrt (2 * E) < δ / 2 := by
      have hlt := lt_of_lt_of_le hE.2 (min_le_right _ _)
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 2)]
      exact Real.sqrt_lt_sqrt (by linarith [hE.1]) (by linarith)
    have hu_b : u ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hδ_sub u hu_b]
    simp [one_add_one_eq_two]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 1 := h41
  tfae_finish

/-- Local-inverse-free statement of the Gorni–Zampieri criterion (`isonormal_01.tex:242`). -/
theorem isLocalIsochronous_iff_exists_involution {v : ℝ → ℝ} (hv : IsNormalizedCoord v) :
    IsLocalIsochronous v hv ↔
      ∃ h : ℝ → ℝ, IsRealAnalyticInvolution h ∧ ∀ᶠ x in 𝓝 (0 : ℝ), v x = (x - h x) / 2 := by
  obtain ⟨Θ, hΘ_coe, -, h0_tgt, hsymm0, -, hΘ_symm_an, -, -, -⟩ := hv.exists_local_inverse
  have hrt : ∀ᶠ z in 𝓝 (0 : ℝ), v (Θ.symm z) = z := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with z hz
    simpa [hΘ_coe] using Θ.right_inv hz
  exact (gorni_zampieri_isochronous_tfae hv (hΘ_symm_an 0 h0_tgt) hsymm0 hrt).out 1 4

/-- Formal-series statement of local isochronicity (`ψ_v = 2 X`). -/
theorem isLocalIsochronous_iff_oddInversePart_eq_two_X {v : ℝ → ℝ} (hv : IsNormalizedCoord v) :
    IsLocalIsochronous v hv ↔
      oddInversePart (complexCoordOfNormalized v hv) = (2 : ℂ) • (X : ℂ⟦X⟧) := by
  obtain ⟨Θ, hΘ_coe, -, h0_tgt, hsymm0, -, hΘ_symm_an, -, -, -⟩ := hv.exists_local_inverse
  have hrt : ∀ᶠ z in 𝓝 (0 : ℝ), v (Θ.symm z) = z := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with z hz
    simpa [hΘ_coe] using Θ.right_inv hz
  exact (gorni_zampieri_isochronous_tfae hv (hΘ_symm_an 0 h0_tgt) hsymm0 hrt).out 1 3

end IsochronicityAndGorniZampieri

end Papers.arxiv_2608_24624

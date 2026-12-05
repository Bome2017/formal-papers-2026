module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. S. Hallyburton, I. Giorgio, C.
   Rodriguez, "One-dimensional second-gradient elasticity: pantograph-inspired energies and
   solitary waves", arXiv:2610.36198 (v1), https://arxiv.org/abs/2610.36198. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2610_36198.Kinematics

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# First Integral, Quadrature Construction, and Smooth Crest Reflection

Formalizes Section 4.1 (the universal first integral `Q_c` for matched pantograph-inspired
second-gradient energies) and Appendix A Part 1 (Taylor expansion at the reference state,
quadrature map `Z(s)`, smooth reflection across the crest via autonomous ODE uniqueness and
regularity, and existence of the centered smooth even homoclinic strain profile) of
R. S. Hallyburton, I. Giorgio, and C. Rodriguez, *One-dimensional second-gradient elasticity:
pantograph-inspired energies and solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `effectivePotential`: the first-integral potential
  `Q_c(\varepsilon) = \mathscr{U}(\varepsilon) - \frac{\rho_0 c^2}{2} (\eta^{-1}(\varepsilon)-1)^2`.
* `contDiffOn_effectivePotential`, `hasDerivAt_effectivePotential`, `deriv_effectivePotential`,
  `deriv_effectivePotential_eq_div`, `effectivePotential_deriv_zero`,
  `effectivePotential_second_deriv_zero`, `effectivePotential_taylor`: smoothness, derivatives,
  and reference-state Taylor expansion of `Q_c` and `q(s) = Q_c(\sigma s)`.
* `quadratureZ`: the quadrature map
  `Z(s) = \sqrt{\kappa/2} \int_s^A q(t)^{-1/2}\,dt`.
* `integrableOn_inv_sqrt_q`, `hasDerivAt_quadratureZ`, `contDiffOn_quadratureZ`,
  `strictAntiOn_quadratureZ`, `tendsto_quadratureZ_zero`, `tendsto_quadratureZ_atTop`,
  `bijOn_quadratureZ`: integrability, smoothness, monotonicity, endpoint limits, and bijectivity
  of `Z : (0, A) \to (0, \infty)`.
* `second_order_ode_unique_on_univ`: global uniqueness on `\mathbb{R}` for twice-differentiable
  solutions of `\kappa y'' = q'(y)` staying in an open domain `V`.
* `centeredHalfProfile`, `centeredStrainProfile`, `deriv_centeredHalfProfile_pos`,
  `centeredHalfProfile_spec`, `centeredStrainProfile_spec`: smooth even homoclinic profile
  constructed by inverting `Z` and reflecting smoothly across `z = 0`.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.1
(lines 1202–1309) and
Appendix A Part 1 (lines 2002–2064).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter MeasureTheory Set Topology Asymptotics

/-! ### Section 4.1: Effective Potential `Q_c` and Reference-State Expansion -/

/-- Effective potential for the universal traveling-wave first integral:
`Q_c(\varepsilon) = \mathscr{U}(\varepsilon) - \frac{\rho_0 c^2}{2} (\eta^{-1}(\varepsilon) - 1)^2`.
-/
noncomputable def effectivePotential (S : NormalizedStrain) (U : ℝ → ℝ)
    (ρ₀ c ε : ℝ) : ℝ :=
  U ε - ρ₀ * c ^ 2 / 2 * (S.inv ε - 1) ^ 2

lemma effectivePotential_def (S : NormalizedStrain) (U : ℝ → ℝ) (ρ₀ c ε : ℝ) :
    effectivePotential S U ρ₀ c ε =
      U ε - ρ₀ * c ^ 2 / 2 * (S.inv ε - 1) ^ 2 := by
  rfl

/-- If `\mathscr{U}(0) = 0`, then `Q_c(0) = 0`. -/
lemma effectivePotential_zero (S : NormalizedStrain) {U : ℝ → ℝ} (ρ₀ c : ℝ)
    (hU0 : U 0 = 0) : effectivePotential S U ρ₀ c 0 = 0 := by
  rw [effectivePotential_def, hU0, S.inv_zero]
  ring

/-- Smoothness (`C^\infty`) of the effective potential `Q_c` on the strain range `K = \eta(J)`. -/
theorem contDiffOn_effectivePotential (S : NormalizedStrain) {U : ℝ → ℝ} (ρ₀ c : ℝ)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) U S.range) :
    ContDiffOn ℝ (⊤ : ℕ∞) (effectivePotential S U ρ₀ c) S.range := by
  have hfun : effectivePotential S U ρ₀ c =
      fun ε ↦ U ε - ρ₀ * c ^ 2 / 2 * (S.inv ε - 1) ^ 2 :=
    funext (effectivePotential_def S U ρ₀ c)
  rw [hfun]
  exact hU.sub (contDiffOn_const.mul ((S.contDiffOn_inv.sub contDiffOn_const).pow 2))

/-- Derivative of the effective potential `Q_c` at any `\varepsilon \in K` where `\mathscr{U}` is
differentiable:
`Q_c'(\varepsilon) = \mathscr{U}'(\varepsilon) - \rho_0 c^2 (\eta^{-1}(\varepsilon) - 1)
 (\eta^{-1})'(\varepsilon)`. -/
theorem hasDerivAt_effectivePotential (S : NormalizedStrain) {U : ℝ → ℝ} (ρ₀ c : ℝ) {ε : ℝ}
    (hε : ε ∈ S.range) (hU : DifferentiableAt ℝ U ε) :
    HasDerivAt (effectivePotential S U ρ₀ c)
      (deriv U ε - ρ₀ * c ^ 2 * (S.inv ε - 1) * deriv S.inv ε) ε := by
  have hfun : effectivePotential S U ρ₀ c =
      fun x ↦ U x - ρ₀ * c ^ 2 / 2 * (S.inv x - 1) ^ 2 :=
    funext (effectivePotential_def S U ρ₀ c)
  rw [hfun]
  have hinv : HasDerivAt S.inv (deriv S.inv ε) ε := by
    rw [S.deriv_inv hε]
    exact S.hasDerivAt_inv hε
  have hsq : HasDerivAt (fun x ↦ (S.inv x - 1) ^ 2)
      (2 * (S.inv ε - 1) ^ (2 - 1) * deriv S.inv ε) ε :=
    (hinv.sub_const 1).pow 2
  have hterm : HasDerivAt (fun x ↦ ρ₀ * c ^ 2 / 2 * (S.inv x - 1) ^ 2)
      (ρ₀ * c ^ 2 * (S.inv ε - 1) * deriv S.inv ε) ε := by
    convert hsq.const_mul (ρ₀ * c ^ 2 / 2) using 1
    ring
  exact hU.hasDerivAt.sub hterm

/-- Pointwise derivative formula for `Q_c` on `K`. -/
lemma deriv_effectivePotential (S : NormalizedStrain) {U : ℝ → ℝ} (ρ₀ c : ℝ) {ε : ℝ}
    (hε : ε ∈ S.range) (hU : DifferentiableAt ℝ U ε) :
    deriv (effectivePotential S U ρ₀ c) ε =
      deriv U ε - ρ₀ * c ^ 2 * (S.inv ε - 1) * deriv S.inv ε :=
  (hasDerivAt_effectivePotential S ρ₀ c hε hU).deriv

/-- Pointwise derivative of `Q_c` expressed via `\eta'(\eta^{-1}(\varepsilon))`. -/
lemma deriv_effectivePotential_eq_div (S : NormalizedStrain) {U : ℝ → ℝ} (ρ₀ c : ℝ) {ε : ℝ}
    (hε : ε ∈ S.range) (hU : DifferentiableAt ℝ U ε) :
    deriv (effectivePotential S U ρ₀ c) ε =
      deriv U ε - ρ₀ * c ^ 2 * (S.inv ε - 1) / deriv S.η (S.inv ε) := by
  rw [deriv_effectivePotential S ρ₀ c hε hU, S.deriv_inv hε, div_eq_mul_inv]

/-- Reference-state stationarity: if `\mathscr{U}` is differentiable at `0` with
`\mathscr{U}'(0) = 0`, then `Q_c'(0) = 0`. -/
lemma effectivePotential_deriv_zero (S : NormalizedStrain) {U : ℝ → ℝ} (ρ₀ c : ℝ)
    (hU : DifferentiableAt ℝ U 0) (hU'0 : deriv U 0 = 0) :
    deriv (effectivePotential S U ρ₀ c) 0 = 0 := by
  rw [deriv_effectivePotential S ρ₀ c S.zero_mem_range hU, hU'0, S.inv_zero]
  ring

/-- Reference-state second derivative: if `\mathscr{U}` is `C^\infty` on `K` with
`\mathscr{U}''(0) = \mu`, then `Q_c''(0) = \mu - \rho_0 c^2`. -/
theorem effectivePotential_second_deriv_zero (S : NormalizedStrain) {U : ℝ → ℝ} {μ : ℝ}
    (ρ₀ c : ℝ) (hU : ContDiffOn ℝ (⊤ : ℕ∞) U S.range)
    (hU''0 : iteratedDeriv 2 U 0 = μ) :
    iteratedDeriv 2 (effectivePotential S U ρ₀ c) 0 = μ - ρ₀ * c ^ 2 := by
  have hderiv_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      deriv (effectivePotential S U ρ₀ c) ε =
        deriv U ε - ρ₀ * c ^ 2 * (S.inv ε - 1) * deriv S.inv ε := by
    filter_upwards [S.isOpen_range.mem_nhds S.zero_mem_range] with ε hε
    have hUdiff : DifferentiableAt ℝ U ε :=
      (hU.contDiffAt (S.isOpen_range.mem_nhds hε)).differentiableAt (by simp)
    exact deriv_effectivePotential S ρ₀ c hε hUdiff
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hderiv_ev]
  have hU'_diff : DifferentiableAt ℝ (deriv U) 0 := by
    have hcd : ContDiffAt ℝ 1 (deriv U) 0 :=
      ((hU.deriv_of_isOpen S.isOpen_range (by simp)).contDiffAt
        (S.isOpen_range.mem_nhds S.zero_mem_range)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact hcd.differentiableAt (by simp)
  have hinv_diff : HasDerivAt S.inv (deriv S.inv 0) 0 := by
    rw [S.deriv_inv S.zero_mem_range]
    exact S.hasDerivAt_inv S.zero_mem_range
  have hinv'_diff : DifferentiableAt ℝ (deriv S.inv) 0 := by
    have hcd : ContDiffAt ℝ 1 (deriv S.inv) 0 :=
      ((S.contDiffOn_inv.deriv_of_isOpen S.isOpen_range (by simp)).contDiffAt
        (S.isOpen_range.mem_nhds S.zero_mem_range)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact hcd.differentiableAt (by simp)
  have hprod : HasDerivAt (fun ε ↦ ρ₀ * c ^ 2 * (S.inv ε - 1) * deriv S.inv ε)
      (ρ₀ * c ^ 2 * deriv S.inv 0 * deriv S.inv 0 +
        ρ₀ * c ^ 2 * (S.inv 0 - 1) * deriv (deriv S.inv) 0) 0 :=
    ((hinv_diff.sub_const 1).const_mul (ρ₀ * c ^ 2)).fun_mul hinv'_diff.hasDerivAt
  have hsub := hU'_diff.hasDerivAt.fun_sub hprod
  rw [hsub.deriv, S.inv_zero, S.deriv_inv_zero]
  have hU'' : deriv (deriv U) 0 = μ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hU''0
    exact hU''0
  rw [hU'']
  ring

/-- Reference-state derivatives and Taylor expansion of the signed effective potential
`q(s) = Q_c(\sigma s)` for `\sigma \in \{-1, 1\}`:
`q(0) = q'(0) = 0`, `q''(0) = \mu - \rho_0 c^2`, and
`q(s) - \frac{\mu - \rho_0 c^2}{2} s^2 = O(s^3)` as `s \to 0`. -/
theorem effectivePotential_taylor (S : NormalizedStrain) {U : ℝ → ℝ} {ρ₀ c μ σ : ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) U S.range) (hU0 : U 0 = 0) (hU'0 : deriv U 0 = 0)
    (hU''0 : iteratedDeriv 2 U 0 = μ) (hσ : σ = 1 ∨ σ = -1) :
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    q 0 = 0 ∧
    deriv q 0 = 0 ∧
    iteratedDeriv 2 q 0 = μ - ρ₀ * c ^ 2 ∧
    (fun s ↦ q s - (μ - ρ₀ * c ^ 2) / 2 * s ^ 2) =O[𝓝 0] (fun s ↦ s ^ 3) := by
  intro q
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (effectivePotential S U ρ₀ c) S.range :=
    contDiffOn_effectivePotential S ρ₀ c hU
  have hQ_at0 : ContDiffAt ℝ (⊤ : ℕ∞) (effectivePotential S U ρ₀ c) 0 :=
    hQ_cd.contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)
  have hq0 : q 0 = 0 := by
    dsimp only [q]
    rw [mul_zero]
    exact effectivePotential_zero S ρ₀ c hU0
  have hlin_tend : Tendsto (fun s : ℝ ↦ σ * s) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := σ)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    simpa only [id_eq, mul_zero] using h
  have hq_deriv_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      deriv q s = deriv (effectivePotential S U ρ₀ c) (σ * s) * σ := by
    filter_upwards [hlin_tend (S.isOpen_range.mem_nhds S.zero_mem_range)] with s hs
    have hQd : DifferentiableAt ℝ (effectivePotential S U ρ₀ c) (σ * s) :=
      (hQ_cd.contDiffAt (S.isOpen_range.mem_nhds hs)).differentiableAt (by simp)
    have hmul : HasDerivAt (fun x : ℝ ↦ σ * x) σ s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul σ
    exact (hQd.hasDerivAt.comp s hmul).deriv
  have hU_diff0 : DifferentiableAt ℝ U 0 :=
    (hU.contDiffAt (S.isOpen_range.mem_nhds S.zero_mem_range)).differentiableAt (by simp)
  have hq'0 : deriv q 0 = 0 := by
    rw [hq_deriv_ev.self_of_nhds, mul_zero,
      effectivePotential_deriv_zero S ρ₀ c hU_diff0 hU'0, zero_mul]
  have hq''0 : iteratedDeriv 2 q 0 = μ - ρ₀ * c ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hq_deriv_ev]
    have hQ'_diff : DifferentiableAt ℝ (deriv (effectivePotential S U ρ₀ c)) (σ * 0) := by
      rw [mul_zero]
      have hcd : ContDiffAt ℝ 1 (deriv (effectivePotential S U ρ₀ c)) 0 :=
        ((hQ_cd.deriv_of_isOpen S.isOpen_range (by simp)).contDiffAt
          (S.isOpen_range.mem_nhds S.zero_mem_range)).of_le (WithTop.coe_le_coe.mpr le_top)
      exact hcd.differentiableAt (by simp)
    have hmul : HasDerivAt (fun x : ℝ ↦ σ * x) σ 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul σ
    have hc : HasDerivAt (fun x ↦ deriv (effectivePotential S U ρ₀ c) (σ * x) * σ)
        (deriv (deriv (effectivePotential S U ρ₀ c)) (σ * 0) * σ * σ) 0 :=
      (hQ'_diff.hasDerivAt.comp 0 hmul).mul_const σ
    rw [hc.deriv, mul_zero, mul_assoc, hσ_sq, mul_one]
    have hQ'' := effectivePotential_second_deriv_zero S ρ₀ c hU hU''0
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hQ''
    exact hQ''
  have hq_cd3 : ContDiffAt ℝ (3 : ℕ) q 0 := by
    have hQ3 : ContDiffAt ℝ (3 : ℕ) (effectivePotential S U ρ₀ c) (σ * 0) := by
      rw [mul_zero]
      exact hQ_at0.of_le (WithTop.coe_le_coe.mpr le_top)
    exact hQ3.comp 0 (contDiffAt_const.mul contDiffAt_id)
  have hT := isBigO_taylor_sub_of_contDiffAt (n := 2) hq_cd3
  refine ⟨hq0, hq'0, hq''0, ?_⟩
  refine hT.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ by simp)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, hq0, hq'0, hq''0, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, sub_zero]
  ring

/-! ### Appendix A Part 1: Quadrature Map `Z(s)` -/

/-- The quadrature map `Z(s) = \sqrt{\kappa / 2} \int_s^A q(t)^{-1/2}\,dt`. -/
noncomputable def quadratureZ (κ : ℝ) (q : ℝ → ℝ) (A s : ℝ) : ℝ :=
  Real.sqrt (κ / 2) * ∫ t in s..A, (Real.sqrt (q t))⁻¹

lemma quadratureZ_def (κ : ℝ) (q : ℝ → ℝ) (A s : ℝ) :
    quadratureZ κ q A s = Real.sqrt (κ / 2) * ∫ t in s..A, (Real.sqrt (q t))⁻¹ := by
  rfl

/-- Near a simple turning point `A > 0` with `q(A) = 0` and `q'(A) < 0`, `q(t)` admits the linear
lower bound `(-q'(A) / 2) * (A - t) ≤ q(t)` on a left neighborhood `(b, A) \subseteq (0, A)`. -/
private lemma exists_linear_lower_bound_near_turning {q : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hq_diffA : DifferentiableAt ℝ q A)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    ∃ b ∈ Ioo 0 A, ∀ t ∈ Ioo b A, (-deriv q A / 2) * (A - t) ≤ q t := by
  have hslope : Tendsto (fun t ↦ (q t - q A) / (t - A)) (𝓝[≠] A) (𝓝 (deriv q A)) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp hq_diffA.hasDerivAt
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hlt : deriv q A < deriv q A / 2 := by linarith
  have hev := eventually_nhdsWithin_iff.mp (hslope.eventually (gt_mem_nhds hlt))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hball⟩
  let b : ℝ := max (A / 2) (A - r / 2)
  have hb_pos : 0 < b := lt_of_lt_of_le (half_pos hA) (le_max_left _ _)
  have hb_lt : b < A := max_lt (half_lt_self hA) (by linarith)
  refine ⟨b, ⟨hb_pos, hb_lt⟩, fun t ht ↦ ?_⟩
  have ht_dist : dist t A < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    have : A - r / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    linarith
  have hquot : (q t - q A) / (t - A) < deriv q A / 2 := hball ht_dist ht.2.ne
  rw [hq_A, sub_zero] at hquot
  have hneg : t - A < 0 := sub_neg.mpr ht.2
  have hmul : (deriv q A / 2) * (t - A) < q t := by
    have h1 := mul_lt_mul_of_neg_right hquot hneg
    rwa [div_mul_cancel₀ _ hneg.ne] at h1
  linarith

private lemma intervalIntegrable_inv_sqrt_sub (A b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (A - t) ^ (-(1 / 2 : ℝ))) volume b A := by
  have hbase : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume (A - A) (A - b) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcomp := (hbase.comp_sub_left A).symm
  simpa only [sub_self, sub_sub_cancel, sub_zero] using hcomp

private lemma integral_inv_sqrt_sub {A b : ℝ} :
    ∫ t in b..A, (A - t) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt (A - b) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) A, sub_self,
    integral_rpow (Or.inl (by norm_num))]
  have hexp : -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
  ring

/-- Near a turning point `A`, `(q(t))^{-1/2}` is integrable on every subinterval `[s, A]` with
`s \in (0, A)`. -/
theorem integrableOn_inv_sqrt_q {q : ℝ → ℝ} {A : ℝ}
    (hq_cont : ContinuousOn q (Icc 0 A)) (hq_diffA : DifferentiableAt ℝ q A)
    (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t) (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    ∀ s ∈ Ioo 0 A, IntervalIntegrable (fun t ↦ (Real.sqrt (q t))⁻¹) volume s A := by
  intro s hs
  have hA : 0 < A := lt_trans hs.1 hs.2
  obtain ⟨b, hb, hlin⟩ := exists_linear_lower_bound_near_turning hA hq_diffA hq_A hq'_A
  have htail : ∀ u ∈ Ico b A, IntervalIntegrable (fun t ↦ (Real.sqrt (q t))⁻¹) volume u A := by
    intro u hu
    have hu_le : u ≤ A := hu.2.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu_le]
    let C : ℝ := (Real.sqrt (-deriv q A / 2))⁻¹
    have hdom_int : IntegrableOn (fun t ↦ C * (A - t) ^ (-(1 / 2 : ℝ))) (Ioc u A) volume := by
      have hint := (intervalIntegrable_inv_sqrt_sub A u).const_mul C
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu_le).mp hint
    have hcont_Ioo : ContinuousOn (fun t ↦ (Real.sqrt (q t))⁻¹) (Ioo u A) := by
      have hq_uA : ContinuousOn q (Ioo u A) :=
        hq_cont.mono fun t ht ↦ ⟨(lt_trans hb.1 (lt_of_le_of_lt hu.1 ht.1)).le, ht.2.le⟩
      exact hq_uA.sqrt.inv₀ fun t ht ↦
        (Real.sqrt_pos.mpr (hq_pos t ⟨lt_trans hb.1 (lt_of_le_of_lt hu.1 ht.1), ht.2⟩)).ne'
    have hmeas :
        AEStronglyMeasurable (fun t ↦ (Real.sqrt (q t))⁻¹) (volume.restrict (Ioc u A)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont_Ioo.aestronglyMeasurable measurableSet_Ioo
    refine hdom_int.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hneA : ∀ᵐ t ∂volume, t ≠ A := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hneA] with t ht_ne ht_Ioc
    have ht_Ioo : t ∈ Ioo u A := ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
    have ht_bA : t ∈ Ioo b A := ⟨lt_of_le_of_lt hu.1 ht_Ioo.1, ht_Ioo.2⟩
    have hD : 0 < -deriv q A / 2 := by linarith
    have hAt : 0 < A - t := sub_pos.mpr ht_Ioo.2
    have hsqrt_pos : 0 < Real.sqrt ((-deriv q A / 2) * (A - t)) :=
      Real.sqrt_pos.mpr (mul_pos hD hAt)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc (Real.sqrt (q t))⁻¹
        ≤ (Real.sqrt ((-deriv q A / 2) * (A - t)))⁻¹ :=
          inv_anti₀ hsqrt_pos (Real.sqrt_le_sqrt (hlin t ht_bA))
      _ = C * (Real.sqrt (A - t))⁻¹ := by rw [Real.sqrt_mul hD.le, mul_inv]
      _ = C * (A - t) ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hAt.le]
  by_cases hsb : b ≤ s
  · exact htail s ⟨hsb, hs.2⟩
  · push Not at hsb
    have hhead : IntervalIntegrable (fun t ↦ (Real.sqrt (q t))⁻¹) volume s b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hsb.le]
      have hq_sb : ContinuousOn q (Icc s b) :=
        hq_cont.mono fun t ht ↦ ⟨(lt_of_lt_of_le hs.1 ht.1).le, le_trans ht.2 hb.2.le⟩
      exact hq_sb.sqrt.inv₀ fun t ht ↦
        (Real.sqrt_pos.mpr (hq_pos t ⟨lt_of_lt_of_le hs.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩)).ne'
    exact hhead.trans (htail b ⟨le_rfl, hb.2⟩)

/-- Derivative of the quadrature map: `Z'(s) = -\sqrt{\kappa / (2 q(s))}` for `s \in (0, A)`. -/
theorem hasDerivAt_quadratureZ {κ : ℝ} {q : ℝ → ℝ} {A : ℝ} (hκ : 0 < κ)
    (hq_cont : ContinuousOn q (Icc 0 A)) (hq_diffA : DifferentiableAt ℝ q A)
    (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t) (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    ∀ s ∈ Ioo 0 A, HasDerivAt (quadratureZ κ q A) (-Real.sqrt (κ / (2 * q s))) s := by
  intro s hs
  have hint : IntervalIntegrable (fun t ↦ (Real.sqrt (q t))⁻¹) volume s A :=
    integrableOn_inv_sqrt_q hq_cont hq_diffA hq_pos hq_A hq'_A s hs
  have hcont_Ioo : ContinuousOn (fun t ↦ (Real.sqrt (q t))⁻¹) (Ioo 0 A) :=
    (hq_cont.mono Ioo_subset_Icc_self).sqrt.inv₀ fun t ht ↦ (Real.sqrt_pos.mpr (hq_pos t ht)).ne'
  have hcont_at : ContinuousAt (fun t ↦ (Real.sqrt (q t))⁻¹) s :=
    hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hs)
  have hmeas : StronglyMeasurableAtFilter (fun t ↦ (Real.sqrt (q t))⁻¹) (𝓝 s) volume :=
    hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hftc : HasDerivAt (fun x ↦ ∫ t in x..A, (Real.sqrt (q t))⁻¹) (-(Real.sqrt (q s))⁻¹) s :=
    intervalIntegral.integral_hasDerivAt_left hint hmeas hcont_at
  have hfun : quadratureZ κ q A = fun x ↦ Real.sqrt (κ / 2) * ∫ t in x..A, (Real.sqrt (q t))⁻¹ :=
    funext (quadratureZ_def κ q A)
  rw [hfun]
  convert hftc.const_mul (Real.sqrt (κ / 2)) using 1
  have hsq : Real.sqrt (κ / 2) * (Real.sqrt (q s))⁻¹ = Real.sqrt (κ / (2 * q s)) := by
    rw [← div_eq_mul_inv, ← Real.sqrt_div (by positivity), div_div]
  linarith

/-- Smoothness (`C^\infty`) of the quadrature map `Z` on `(0, A)`. -/
theorem contDiffOn_quadratureZ {V : Set ℝ} {κ : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hA : 0 < A) (hV_open : IsOpen V) (hIcc : Icc 0 A ⊆ V)
    (hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (quadratureZ κ q A) (Ioo 0 A) := by
  have hq_cont : ContinuousOn q (Icc 0 A) := hq_cd.continuousOn.mono hIcc
  have hq_diffA : DifferentiableAt ℝ q A :=
    (hq_cd.contDiffAt (hV_open.mem_nhds (hIcc ⟨hA.le, le_rfl⟩))).differentiableAt (by simp)
  have hderiv := hasDerivAt_quadratureZ hκ hq_cont hq_diffA hq_pos hq_A hq'_A
  have hderiv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun s ↦ -Real.sqrt (κ / (2 * q s))) (Ioo 0 A) := by
    have hq_Ioo : ContDiffOn ℝ (⊤ : ℕ∞) q (Ioo 0 A) :=
      hq_cd.mono (Ioo_subset_Icc_self.trans hIcc)
    have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun s ↦ κ / (2 * q s)) (Ioo 0 A) :=
      contDiffOn_const.div (contDiffOn_const.mul hq_Ioo) fun s hs ↦
        (mul_pos two_pos (hq_pos s hs)).ne'
    refine (harg.sqrt fun s hs ↦ ?_).neg
    exact (div_pos hκ (mul_pos two_pos (hq_pos s hs))).ne'
  rw [contDiffOn_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  | succ n =>
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
    rw [hsucc, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (hderiv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).congr fun s hs ↦ ?_
    exact (hderiv s hs).deriv

/-- Strict antitonicity of the quadrature map `Z` on `(0, A)`. -/
theorem strictAntiOn_quadratureZ {κ : ℝ} {q : ℝ → ℝ} {A : ℝ} (hκ : 0 < κ)
    (hq_cont : ContinuousOn q (Icc 0 A)) (hq_diffA : DifferentiableAt ℝ q A)
    (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t) (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    StrictAntiOn (quadratureZ κ q A) (Ioo 0 A) := by
  have hderiv := hasDerivAt_quadratureZ hκ hq_cont hq_diffA hq_pos hq_A hq'_A
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 A)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  rw [(hderiv s hs).deriv]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos hκ (mul_pos two_pos (hq_pos s hs))))

/-- Right-endpoint limit of the quadrature map: `Z(s) \to 0` as `s \to A^-`. -/
theorem tendsto_quadratureZ_zero {κ : ℝ} {q : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hq_cont : ContinuousOn q (Icc 0 A)) (hq_diffA : DifferentiableAt ℝ q A)
    (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t) (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    Tendsto (quadratureZ κ q A) (𝓝[<] A) (𝓝 0) := by
  obtain ⟨b, hb, hlin⟩ := exists_linear_lower_bound_near_turning hA hq_diffA hq_A hq'_A
  let C : ℝ := Real.sqrt (κ / 2) * (Real.sqrt (-deriv q A / 2))⁻¹
  have hupper : Tendsto (fun s : ℝ ↦ C * (2 * Real.sqrt (A - s))) (𝓝[<] A) (𝓝 0) := by
    have hsub : Tendsto (fun s : ℝ ↦ A - s) (𝓝[<] A) (𝓝 0) := by
      have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[<] A) (𝓝 A) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds (x := A)).sub hid
    have hsq : Tendsto (fun s : ℝ ↦ Real.sqrt (A - s)) (𝓝[<] A) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsub
    simpa only [mul_zero] using (hsq.const_mul 2).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hb.2] with s hs
    rw [quadratureZ_def]
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    exact intervalIntegral.integral_nonneg hs.2.le fun t _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  · filter_upwards [Ioo_mem_nhdsLT hb.2] with s hs
    have hs_Ioo : s ∈ Ioo 0 A := ⟨lt_trans hb.1 hs.1, hs.2⟩
    have hint_q := integrableOn_inv_sqrt_q hq_cont hq_diffA hq_pos hq_A hq'_A s hs_Ioo
    have hint_r := (intervalIntegrable_inv_sqrt_sub A s).const_mul (Real.sqrt (-deriv q A / 2))⁻¹
    have hD : 0 < -deriv q A / 2 := by linarith
    have hle_int : ∫ t in s..A, (Real.sqrt (q t))⁻¹ ≤
        ∫ t in s..A, (Real.sqrt (-deriv q A / 2))⁻¹ * (A - t) ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_of_le hs.2.le]
      refine setIntegral_mono_ae_restrict
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mp hint_q)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mp hint_r) ?_
      change ∀ᵐ t ∂volume.restrict (Ioc s A),
        (Real.sqrt (q t))⁻¹ ≤ (Real.sqrt (-deriv q A / 2))⁻¹ * (A - t) ^ (-(1 / 2 : ℝ))
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hneA : ∀ᵐ t ∂volume, t ≠ A := by
        rw [ae_iff]
        simp [measure_singleton]
      filter_upwards [hneA] with t ht_ne ht_Ioc
      have ht_Ioo : t ∈ Ioo s A := ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
      have ht_bA : t ∈ Ioo b A := ⟨lt_trans hs.1 ht_Ioo.1, ht_Ioo.2⟩
      have hAt : 0 < A - t := sub_pos.mpr ht_Ioo.2
      have hsqrt_pos : 0 < Real.sqrt ((-deriv q A / 2) * (A - t)) :=
        Real.sqrt_pos.mpr (mul_pos hD hAt)
      calc (Real.sqrt (q t))⁻¹
          ≤ (Real.sqrt ((-deriv q A / 2) * (A - t)))⁻¹ :=
            inv_anti₀ hsqrt_pos (Real.sqrt_le_sqrt (hlin t ht_bA))
        _ = (Real.sqrt (-deriv q A / 2))⁻¹ * (Real.sqrt (A - t))⁻¹ := by
            rw [Real.sqrt_mul hD.le, mul_inv]
        _ = (Real.sqrt (-deriv q A / 2))⁻¹ * (A - t) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow (A - t), ← Real.rpow_neg hAt.le]
    rw [quadratureZ_def]
    calc Real.sqrt (κ / 2) * ∫ t in s..A, (Real.sqrt (q t))⁻¹
        ≤ Real.sqrt (κ / 2) *
            ∫ t in s..A, (Real.sqrt (-deriv q A / 2))⁻¹ * (A - t) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_int (Real.sqrt_nonneg _)
      _ = C * ∫ t in s..A, (A - t) ^ (-(1 / 2 : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, ← mul_assoc]
      _ = C * (2 * Real.sqrt (A - s)) := by rw [integral_inv_sqrt_sub]

/-- Left-endpoint divergence of the quadrature map: `Z(s) \to +\infty` as `s \to 0^+`. -/
theorem tendsto_quadratureZ_atTop {κ μc : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hμc : 0 < μc) (hA : 0 < A)
    (hq_cont : ContinuousOn q (Icc 0 A)) (hq_cd0 : ContDiffAt ℝ (3 : ℕ) q 0)
    (hq_diffA : DifferentiableAt ℝ q A) (hq0 : q 0 = 0) (hq'0 : deriv q 0 = 0)
    (hq''0 : iteratedDeriv 2 q 0 = μc) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    Tendsto (quadratureZ κ q A) (𝓝[>] 0) atTop := by
  have hT := isBigO_taylor_sub_of_contDiffAt (n := 2) hq_cd0
  have hbig : (fun t : ℝ ↦ q t - μc / 2 * t ^ 2) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
    refine hT.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ by simp)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, hq0, hq'0, hq''0, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, sub_zero]
    ring
  rcases Asymptotics.isBigO_iff.mp hbig with ⟨C, hC⟩
  rcases Metric.eventually_nhds_iff.mp hC with ⟨r, hr, hball⟩
  have hC1_pos : 0 < |C| + 1 := by linarith [abs_nonneg C]
  let δ : ℝ := min (A / 2) (min (r / 2) (μc / (2 * (|C| + 1))))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hA) (lt_min (half_pos hr) (div_pos hμc (by linarith)))
  have hδ_lt_A : δ < A := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hA)
  have hδ_lt_r : δ < r :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr)
  have hδ_le_μc : δ ≤ μc / (2 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hquad_bound : ∀ t ∈ Ioo 0 δ, q t ≤ μc * t ^ 2 := by
    intro t ht
    have hdist : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_trans ht.2 hδ_lt_r
    have hbt := hball hdist
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos ht.1] at hbt
    have hle1 : q t - μc / 2 * t ^ 2 ≤ |C| * t ^ 3 := by
      have h1 := (le_abs_self _).trans hbt
      have h2 : C * t ^ 3 ≤ |C| * t ^ 3 :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht.1.le 3)
      linarith
    have hCt : |C| * t ≤ μc / 2 := by
      have hmul := mul_le_mul_of_nonneg_left (ht.2.le.trans hδ_le_μc) hC1_pos.le
      have hcancel : (|C| + 1) * (μc / (2 * (|C| + 1))) = μc / 2 := by
        field_simp [hC1_pos.ne']
      nlinarith [ht.1]
    have h3 : |C| * t ^ 3 ≤ μc / 2 * t ^ 2 := by
      calc |C| * t ^ 3 = (|C| * t) * t ^ 2 := by ring
        _ ≤ (μc / 2) * t ^ 2 := mul_le_mul_of_nonneg_right hCt (sq_nonneg t)
    linarith
  let c₀ : ℝ := Real.sqrt (κ / 2) * (Real.sqrt μc)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hlog_tend : Tendsto (fun s : ℝ ↦ c₀ * Real.log (δ / s)) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun s : ℝ ↦ δ / s) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using
        Tendsto.const_mul_atTop hδ_pos tendsto_inv_nhdsGT_zero
    exact Tendsto.const_mul_atTop hc₀_pos (Real.tendsto_log_atTop.comp hdiv)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog_tend
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s hs
  have hδ_Ioo : δ ∈ Ioo 0 A := ⟨hδ_pos, hδ_lt_A⟩
  have hint_sδ : IntervalIntegrable (fun t ↦ (Real.sqrt (q t))⁻¹) volume s δ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.2.le]
    have hq_sδ : ContinuousOn q (Icc s δ) :=
      hq_cont.mono fun t ht ↦ ⟨(lt_of_lt_of_le hs.1 ht.1).le, le_trans ht.2 hδ_lt_A.le⟩
    exact hq_sδ.sqrt.inv₀ fun t ht ↦
      (Real.sqrt_pos.mpr (hq_pos t ⟨lt_of_lt_of_le hs.1 ht.1, lt_of_le_of_lt ht.2 hδ_lt_A⟩)).ne'
  have hint_δA : IntervalIntegrable (fun t ↦ (Real.sqrt (q t))⁻¹) volume δ A :=
    integrableOn_inv_sqrt_q hq_cont hq_diffA hq_pos hq_A hq'_A δ hδ_Ioo
  have hsplit : ∫ t in s..A, (Real.sqrt (q t))⁻¹ =
      (∫ t in s..δ, (Real.sqrt (q t))⁻¹) + (∫ t in δ..A, (Real.sqrt (q t))⁻¹) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_sδ hint_δA).symm
  have htail_nonneg : 0 ≤ ∫ t in δ..A, (Real.sqrt (q t))⁻¹ :=
    intervalIntegral.integral_nonneg hδ_lt_A.le fun t _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt μc)⁻¹ * t⁻¹) volume s δ := by
    refine (ContinuousOn.intervalIntegrable ?_).const_mul _
    rw [uIcc_of_le hs.2.le]
    exact continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le hs.1 ht.1).ne'
  have hhead_ge : ∫ t in s..δ, (Real.sqrt μc)⁻¹ * t⁻¹ ≤ ∫ t in s..δ, (Real.sqrt (q t))⁻¹ := by
    rw [intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_of_le hs.2.le]
    refine setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mp hint_inv)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mp hint_sδ) ?_
    change ∀ᵐ t ∂volume.restrict (Ioc s δ), (Real.sqrt μc)⁻¹ * t⁻¹ ≤ (Real.sqrt (q t))⁻¹
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hneδ : ∀ᵐ t ∂volume, t ≠ δ := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [hneδ] with t ht_ne ht_Ioc
    have ht_Ioo : t ∈ Ioo 0 δ := ⟨lt_trans hs.1 ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 ht_ne⟩
    have hq_pos_t : 0 < q t := hq_pos t ⟨ht_Ioo.1, lt_trans ht_Ioo.2 hδ_lt_A⟩
    have hsq_le : Real.sqrt (q t) ≤ Real.sqrt μc * t := by
      calc Real.sqrt (q t)
          ≤ Real.sqrt (μc * t ^ 2) := Real.sqrt_le_sqrt (hquad_bound t ht_Ioo)
        _ = Real.sqrt μc * Real.sqrt (t ^ 2) := Real.sqrt_mul hμc.le _
        _ = Real.sqrt μc * t := by rw [Real.sqrt_sq ht_Ioo.1.le]
    have hinv := inv_anti₀ (Real.sqrt_pos.mpr hq_pos_t) hsq_le
    rwa [mul_inv] at hinv
  have hlog_eq : ∫ t in s..δ, (Real.sqrt μc)⁻¹ * t⁻¹ = (Real.sqrt μc)⁻¹ * Real.log (δ / s) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs.1 hδ_pos]
  rw [quadratureZ_def, hsplit]
  calc c₀ * Real.log (δ / s)
      = Real.sqrt (κ / 2) * ((Real.sqrt μc)⁻¹ * Real.log (δ / s)) := by dsimp only [c₀]; ring
    _ = Real.sqrt (κ / 2) * ∫ t in s..δ, (Real.sqrt μc)⁻¹ * t⁻¹ := by rw [hlog_eq]
    _ ≤ Real.sqrt (κ / 2) * ∫ t in s..δ, (Real.sqrt (q t))⁻¹ :=
          mul_le_mul_of_nonneg_left hhead_ge (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (κ / 2) *
          ((∫ t in s..δ, (Real.sqrt (q t))⁻¹) + (∫ t in δ..A, (Real.sqrt (q t))⁻¹)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

/-- The quadrature map `Z` is a bijection from `(0, A)` onto `(0, \infty)`. -/
theorem bijOn_quadratureZ {κ μc : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hμc : 0 < μc) (hA : 0 < A)
    (hq_cont : ContinuousOn q (Icc 0 A)) (hq_cd0 : ContDiffAt ℝ (3 : ℕ) q 0)
    (hq_diffA : DifferentiableAt ℝ q A) (hq0 : q 0 = 0) (hq'0 : deriv q 0 = 0)
    (hq''0 : iteratedDeriv 2 q 0 = μc) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    BijOn (quadratureZ κ q A) (Ioo 0 A) (Ioi 0) := by
  have hanti := strictAntiOn_quadratureZ hκ hq_cont hq_diffA hq_pos hq_A hq'_A
  have hcont : ContinuousOn (quadratureZ κ q A) (Ioo 0 A) := fun s hs ↦
    (hasDerivAt_quadratureZ hκ hq_cont hq_diffA hq_pos hq_A hq'_A s hs).continuousAt
      |>.continuousWithinAt
  have hzero := tendsto_quadratureZ_zero (κ := κ) hA hq_cont hq_diffA hq_pos hq_A hq'_A
  have htop := tendsto_quadratureZ_atTop hκ hμc hA hq_cont hq_cd0 hq_diffA hq0 hq'0 hq''0
    hq_pos hq_A hq'_A
  refine ⟨?_, hanti.injOn, ?_⟩
  · intro s hs
    rw [mem_Ioi]
    have hm : (s + A) / 2 ∈ Ioo 0 A := ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
    have hgt : quadratureZ κ q A ((s + A) / 2) < quadratureZ κ q A s :=
      hanti hs hm (by linarith [hs.2])
    have hm_nonneg : 0 ≤ quadratureZ κ q A ((s + A) / 2) := by
      rw [quadratureZ_def]
      refine mul_nonneg (Real.sqrt_nonneg _) ?_
      exact intervalIntegral.integral_nonneg hm.2.le fun t _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
    linarith
  · intro z hz
    rw [mem_Ioi] at hz
    have hev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 A ∧ z < quadratureZ κ q A s :=
      Filter.Eventually.and (Ioo_mem_nhdsGT hA) (htop.eventually (eventually_gt_atTop z))
    obtain ⟨s₁, hs₁_Ioo, hz_lt⟩ := hev1.exists
    have hev2 : ∀ᶠ s in 𝓝[<] A, s ∈ Ioo s₁ A ∧ quadratureZ κ q A s < z :=
      Filter.Eventually.and (Ioo_mem_nhdsLT hs₁_Ioo.2) (hzero.eventually (gt_mem_nhds hz))
    obtain ⟨s₂, hs₂_Ioo, hlt_z⟩ := hev2.exists
    have hIcc_sub : Icc s₁ s₂ ⊆ Ioo 0 A := fun t ht ↦
      ⟨lt_of_lt_of_le hs₁_Ioo.1 ht.1, lt_of_le_of_lt ht.2 hs₂_Ioo.2⟩
    have hivt := intermediate_value_Icc' hs₂_Ioo.1.le (hcont.mono hIcc_sub)
    obtain ⟨s, hs_Icc, hZs⟩ := hivt ⟨hlt_z.le, hz_lt.le⟩
    exact ⟨s, hIcc_sub hs_Icc, hZs⟩

/-! ### Global Autonomous Second-Order ODE Uniqueness -/

/-- Global uniqueness on `\mathbb{R}` for twice-differentiable solutions of `\kappa y'' = q'(y)`
staying in an open domain `V` where `q` is `C^2` and `\kappa \ne 0`. -/
theorem second_order_ode_unique_on_univ {V : Set ℝ} {κ : ℝ} {q : ℝ → ℝ}
    (hκ : κ ≠ 0) (hV_open : IsOpen V) (hq_cd : ContDiffOn ℝ 2 q V)
    {y₁ y₂ : ℝ → ℝ} {z₀ : ℝ}
    (hy₁_mem : ∀ z, y₁ z ∈ V) (hy₂_mem : ∀ z, y₂ z ∈ V)
    (hy₁_diff : Differentiable ℝ y₁) (hy₂_diff : Differentiable ℝ y₂)
    (hy₁'_diff : Differentiable ℝ (deriv y₁)) (hy₂'_diff : Differentiable ℝ (deriv y₂))
    (hy₁_ode : ∀ z, κ * iteratedDeriv 2 y₁ z = deriv q (y₁ z))
    (hy₂_ode : ∀ z, κ * iteratedDeriv 2 y₂ z = deriv q (y₂ z))
    (hval : y₁ z₀ = y₂ z₀) (hderiv : deriv y₁ z₀ = deriv y₂ z₀) :
    ∀ z, y₁ z = y₂ z := by
  let U : Set (ℝ × ℝ) := V ×ˢ univ
  have hU_open : IsOpen U := hV_open.prod isOpen_univ
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, deriv q p.1 / κ)
  have hv_cd : ContDiffOn ℝ 1 v U := by
    have hq'_cd : ContDiffOn ℝ 1 (deriv q) V := hq_cd.deriv_of_isOpen hV_open (by norm_num)
    have hcomp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv q p.1) U :=
      hq'_cd.comp contDiffOn_fst (fun _ hp ↦ hp.1)
    exact contDiffOn_snd.prodMk (hcomp.div_const κ)
  have hode_div : ∀ (y : ℝ → ℝ),
      (∀ z, κ * iteratedDeriv 2 y z = deriv q (y z)) →
      ∀ z, deriv (deriv y) z = deriv q (y z) / κ := by
    intro y hy z
    have h1 := hy z
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h1
    exact eq_div_of_mul_eq hκ (by linarith)
  have hfwd : ∀ t ∈ Ici (0 : ℝ), y₁ (z₀ + t) = y₂ (z₀ + t) := by
    have hsol : ∀ (y : ℝ → ℝ), (∀ z, y z ∈ V) → Differentiable ℝ y →
        Differentiable ℝ (deriv y) → (∀ z, κ * iteratedDeriv 2 y z = deriv q (y z)) →
        ∀ t ∈ Ici (0 : ℝ), (y (z₀ + t), deriv y (z₀ + t)) ∈ U ∧
          HasDerivWithinAt (fun s ↦ (y (z₀ + s), deriv y (z₀ + s)))
            (v (y (z₀ + t), deriv y (z₀ + t))) (Ici 0) t := by
      intro y hmem hd hd' hode t _
      refine ⟨⟨hmem (z₀ + t), trivial⟩, ?_⟩
      have hshift : HasDerivAt (fun s : ℝ ↦ z₀ + s) 1 t := (hasDerivAt_id' t).const_add z₀
      have h1 : HasDerivAt (fun s ↦ y (z₀ + s)) (deriv y (z₀ + t)) t := by
        simpa only [Function.comp_def, mul_one] using (hd (z₀ + t)).hasDerivAt.comp t hshift
      have h2 : HasDerivAt (fun s ↦ deriv y (z₀ + s)) (deriv q (y (z₀ + t)) / κ) t := by
        rw [← hode_div y hode (z₀ + t)]
        simpa only [Function.comp_def, mul_one] using (hd' (z₀ + t)).hasDerivAt.comp t hshift
      exact (HasDerivAt.prodMk h1 h2).hasDerivWithinAt
    have heq := ODE.eqOn_Ici_of_contDiffOn_open hU_open hv_cd
      (hsol y₁ hy₁_mem hy₁_diff hy₁'_diff hy₁_ode)
      (hsol y₂ hy₂_mem hy₂_diff hy₂'_diff hy₂_ode)
      (by simp only [add_zero, hval, hderiv])
    intro t ht
    exact congrArg Prod.fst (heq ht)
  have hbwd : ∀ t ∈ Ici (0 : ℝ), y₁ (z₀ - t) = y₂ (z₀ - t) := by
    have hsol : ∀ (y : ℝ → ℝ), (∀ z, y z ∈ V) → Differentiable ℝ y →
        Differentiable ℝ (deriv y) → (∀ z, κ * iteratedDeriv 2 y z = deriv q (y z)) →
        ∀ t ∈ Ici (0 : ℝ), (y (z₀ - t), -deriv y (z₀ - t)) ∈ U ∧
          HasDerivWithinAt (fun s ↦ (y (z₀ - s), -deriv y (z₀ - s)))
            (v (y (z₀ - t), -deriv y (z₀ - t))) (Ici 0) t := by
      intro y hmem hd hd' hode t _
      refine ⟨⟨hmem (z₀ - t), trivial⟩, ?_⟩
      have hshift : HasDerivAt (fun s : ℝ ↦ z₀ - s) (-1) t := by
        simpa only [zero_sub] using (hasDerivAt_const t z₀).fun_sub (hasDerivAt_id' t)
      have h1 : HasDerivAt (fun s ↦ y (z₀ - s)) (-deriv y (z₀ - t)) t := by
        simpa only [Function.comp_def, mul_neg_one] using (hd (z₀ - t)).hasDerivAt.comp t hshift
      have h2 : HasDerivAt (fun s ↦ -deriv y (z₀ - s)) (deriv q (y (z₀ - t)) / κ) t := by
        rw [← hode_div y hode (z₀ - t)]
        have hc := ((hd' (z₀ - t)).hasDerivAt.comp t hshift).fun_neg
        simpa only [Function.comp_def, mul_neg_one, neg_neg] using hc
      exact (HasDerivAt.prodMk h1 h2).hasDerivWithinAt
    have heq := ODE.eqOn_Ici_of_contDiffOn_open hU_open hv_cd
      (hsol y₁ hy₁_mem hy₁_diff hy₁'_diff hy₁_ode)
      (hsol y₂ hy₂_mem hy₂_diff hy₂'_diff hy₂_ode)
      (by simp only [sub_zero, hval, hderiv])
    intro t ht
    exact congrArg Prod.fst (heq ht)
  intro z
  rcases le_total z₀ z with hle | hle
  · have h := hfwd (z - z₀) (sub_nonneg.mpr hle)
    simpa only [add_sub_cancel] using h
  · have h := hbwd (z₀ - z) (sub_nonneg.mpr hle)
    simpa only [sub_sub_cancel] using h

/-! ### Smooth Even Homoclinic Profile and Crest Reflection -/

/-- Centered half-profile `s(z)` obtained by inverting the quadrature map `Z` on `(0, \infty)`,
setting `s(0) = A`, and reflecting evenly to `z < 0`. -/
noncomputable def centeredHalfProfile (κ : ℝ) (q : ℝ → ℝ) (A z : ℝ) : ℝ :=
  if z = 0 then A else Function.invFunOn (quadratureZ κ q A) (Ioo 0 A) |z|

lemma centeredHalfProfile_def (κ : ℝ) (q : ℝ → ℝ) (A z : ℝ) :
    centeredHalfProfile κ q A z =
      if z = 0 then A else Function.invFunOn (quadratureZ κ q A) (Ioo 0 A) |z| := by
  rfl

/-- Evaluation of `centeredHalfProfile` at the crest `z = 0`. -/
@[simp]
lemma centeredHalfProfile_zero (κ : ℝ) (q : ℝ → ℝ) (A : ℝ) :
    centeredHalfProfile κ q A 0 = A := by
  simp [centeredHalfProfile_def]

/-- Even symmetry `s(-z) = s(z)` of `centeredHalfProfile`. -/
lemma centeredHalfProfile_neg (κ : ℝ) (q : ℝ → ℝ) (A z : ℝ) :
    centeredHalfProfile κ q A (-z) = centeredHalfProfile κ q A z := by
  simp [centeredHalfProfile_def]

/-- Centered strain profile `\varepsilon(z) = \sigma s(z)` of sign `\sigma \in \{-1, 1\}`. -/
noncomputable def centeredStrainProfile (σ κ : ℝ) (q : ℝ → ℝ) (A z : ℝ) : ℝ :=
  σ * centeredHalfProfile κ q A z

lemma centeredStrainProfile_def (σ κ : ℝ) (q : ℝ → ℝ) (A z : ℝ) :
    centeredStrainProfile σ κ q A z = σ * centeredHalfProfile κ q A z := by
  rfl

/-- Evaluation of `centeredStrainProfile` at the crest `z = 0`. -/
@[simp]
lemma centeredStrainProfile_zero (σ κ : ℝ) (q : ℝ → ℝ) (A : ℝ) :
    centeredStrainProfile σ κ q A 0 = σ * A := by
  simp [centeredStrainProfile_def]

/-- Even symmetry `\varepsilon(-z) = \varepsilon(z)` of `centeredStrainProfile`. -/
lemma centeredStrainProfile_neg (σ κ : ℝ) (q : ℝ → ℝ) (A z : ℝ) :
    centeredStrainProfile σ κ q A (-z) = centeredStrainProfile σ κ q A z := by
  simp [centeredStrainProfile_def, centeredHalfProfile_neg]

/-- Basic range, inverse, monotonicity, continuity, and decay properties of
`centeredHalfProfile` on `(0, \infty)`. -/
private lemma centeredHalfProfile_basic_Ioi {κ μc : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hμc : 0 < μc) (hA : 0 < A)
    (hq_cont : ContinuousOn q (Icc 0 A)) (hq_cd0 : ContDiffAt ℝ (3 : ℕ) q 0)
    (hq_diffA : DifferentiableAt ℝ q A) (hq0 : q 0 = 0) (hq'0 : deriv q 0 = 0)
    (hq''0 : iteratedDeriv 2 q 0 = μc) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    let s := centeredHalfProfile κ q A
    (∀ z > 0, s z ∈ Ioo 0 A ∧ quadratureZ κ q A (s z) = z) ∧
    StrictAntiOn s (Ici 0) ∧
    ContinuousOn s (Ioi 0) ∧
    Tendsto s atTop (𝓝 0) := by
  intro s
  have hZ_bij := bijOn_quadratureZ hκ hμc hA hq_cont hq_cd0 hq_diffA hq0 hq'0 hq''0
    hq_pos hq_A hq'_A
  have hZ_anti := strictAntiOn_quadratureZ hκ hq_cont hq_diffA hq_pos hq_A hq'_A
  have hpos_mem : ∀ z > 0, s z ∈ Ioo 0 A ∧ quadratureZ κ q A (s z) = z := by
    intro z hz
    have hs_eq : s z = Function.invFunOn (quadratureZ κ q A) (Ioo 0 A) z := by
      simp [s, centeredHalfProfile_def, hz.ne', abs_of_pos hz]
    rw [hs_eq]
    have hmem_img : z ∈ quadratureZ κ q A '' Ioo 0 A := hZ_bij.surjOn hz
    exact ⟨Function.invFunOn_mem hmem_img, Function.invFunOn_eq hmem_img⟩
  have hs_left : ∀ u ∈ Ioo 0 A, s (quadratureZ κ q A u) = u := by
    intro u hu
    have ⟨hmem, heq⟩ := hpos_mem (quadratureZ κ q A u) (hZ_bij.mapsTo hu)
    exact hZ_bij.injOn hmem hu heq
  have hs_anti : StrictAntiOn s (Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simpa only [s, centeredHalfProfile_zero] using (hpos_mem y hxy).1.2
    · have ⟨hxm, hxe⟩ := hpos_mem x hx_pos
      have ⟨hym, hye⟩ := hpos_mem y (lt_trans hx_pos hxy)
      by_contra hle
      push Not at hle
      have hZle : quadratureZ κ q A (s y) ≤ quadratureZ κ q A (s x) :=
        hZ_anti.antitoneOn hxm hym hle
      rw [hxe, hye] at hZle
      linarith
  have hs_cont : ContinuousOn s (Ioi 0) := by
    intro z hz
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ⟨hsz_mem, hZsz⟩ := hpos_mem z hz
    let δ : ℝ := min (ε / 2) (min (s z / 2) ((A - s z) / 2))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hε) (lt_min (half_pos hsz_mem.1) (half_pos (sub_pos.mpr hsz_mem.2)))
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hlo : s z - δ ∈ Ioo 0 A := by
      have h1 : δ < s z :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hsz_mem.1)
      exact ⟨by linarith, by linarith [hsz_mem.2]⟩
    have hhi : s z + δ ∈ Ioo 0 A := by
      have h2 : δ < A - s z :=
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
          (half_lt_self (sub_pos.mpr hsz_mem.2))
      exact ⟨by linarith [hsz_mem.1], by linarith⟩
    have hZ_lt : quadratureZ κ q A (s z + δ) < z :=
      calc quadratureZ κ q A (s z + δ)
          < quadratureZ κ q A (s z) := hZ_anti hsz_mem hhi (by linarith)
        _ = z := hZsz
    have hZ_gt : z < quadratureZ κ q A (s z - δ) :=
      calc z = quadratureZ κ q A (s z) := hZsz.symm
        _ < quadratureZ κ q A (s z - δ) := hZ_anti hlo hsz_mem (by linarith)
    refine ⟨min (z - quadratureZ κ q A (s z + δ)) (quadratureZ κ q A (s z - δ) - z),
      lt_min (sub_pos.mpr hZ_lt) (sub_pos.mpr hZ_gt), fun w hw hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hw1 : quadratureZ κ q A (s z + δ) < w := by
      linarith [min_le_left (z - quadratureZ κ q A (s z + δ))
        (quadratureZ κ q A (s z - δ) - z)]
    have hw2 : w < quadratureZ κ q A (s z - δ) := by
      linarith [min_le_right (z - quadratureZ κ q A (s z + δ))
        (quadratureZ κ q A (s z - δ) - z)]
    have hsw1 : s w < s z + δ := by
      rw [← hs_left (s z + δ) hhi]
      exact hs_anti (hZ_bij.mapsTo hhi).le hw.le hw1
    have hsw2 : s z - δ < s w := by
      rw [← hs_left (s z - δ) hlo]
      exact hs_anti hw.le (hZ_bij.mapsTo hlo).le hw2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let u : ℝ := min (ε / 2) (A / 2)
    have hu_Ioo : u ∈ Ioo 0 A :=
      ⟨lt_min (half_pos hε) (half_pos hA),
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self hA)⟩
    have hu_lt_ε : u < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    refine ⟨quadratureZ κ q A u + 1, fun z hz ↦ ?_⟩
    have hZu_pos : 0 < quadratureZ κ q A u := hZ_bij.mapsTo hu_Ioo
    have hz_pos : 0 < z := by linarith
    have hsz_lt : s z < u := by
      rw [← hs_left u hu_Ioo]
      exact hs_anti hZu_pos.le hz_pos.le (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos_mem z hz_pos).1.1]
    exact lt_trans hsz_lt hu_lt_ε
  exact ⟨hpos_mem, hs_anti, hs_cont, hs_tend⟩

private lemma smooth_potential_endpoint_data {V : Set ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hV_open : IsOpen V) (hIcc : Icc 0 A ⊆ V)
    (hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V) :
    ContinuousOn q (Icc 0 A) ∧ ContDiffAt ℝ (3 : ℕ) q 0 ∧ DifferentiableAt ℝ q A :=
  ⟨hq_cd.continuousOn.mono hIcc,
    (hq_cd.contDiffAt (hV_open.mem_nhds (hIcc ⟨le_rfl, hA.le⟩))).of_le
      (WithTop.coe_le_coe.mpr le_top),
    (hq_cd.contDiffAt (hV_open.mem_nhds (hIcc ⟨hA.le, le_rfl⟩))).differentiableAt (by simp)⟩

/-- Smoothness and differential equations of `centeredHalfProfile` on `(0, \infty)`. -/
private lemma centeredHalfProfile_smooth_Ioi {V : Set ℝ} {κ μc : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hμc : 0 < μc) (hA : 0 < A) (hV_open : IsOpen V) (hIcc : Icc 0 A ⊆ V)
    (hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V) (hq0 : q 0 = 0) (hq'0 : deriv q 0 = 0)
    (hq''0 : iteratedDeriv 2 q 0 = μc) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    let s := centeredHalfProfile κ q A
    (∀ z > 0, HasDerivAt s (-Real.sqrt (2 * q (s z) / κ)) z) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) s (Ioi 0) ∧
    (∀ z > 0, κ / 2 * (deriv s z) ^ 2 = q (s z)) ∧
    (∀ z > 0, κ * iteratedDeriv 2 s z = deriv q (s z)) := by
  intro s
  obtain ⟨hq_cont, hq_cd0, hq_diffA⟩ := smooth_potential_endpoint_data hA hV_open hIcc hq_cd
  obtain ⟨hpos_mem, -, hs_cont, -⟩ :=
    centeredHalfProfile_basic_Ioi hκ hμc hA hq_cont hq_cd0 hq_diffA hq0 hq'0 hq''0
      hq_pos hq_A hq'_A
  have hZ_deriv := hasDerivAt_quadratureZ hκ hq_cont hq_diffA hq_pos hq_A hq'_A
  have hs_deriv : ∀ z > 0, HasDerivAt s (-Real.sqrt (2 * q (s z) / κ)) z := by
    intro z hz
    have ⟨hsz_mem, _⟩ := hpos_mem z hz
    have hne : -Real.sqrt (κ / (2 * q (s z))) ≠ 0 :=
      neg_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hκ (mul_pos two_pos (hq_pos (s z) hsz_mem)))).ne'
    have hleft : ∀ᶠ w in 𝓝 z, quadratureZ κ q A (s w) = w := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw
      exact (hpos_mem w hw).2
    have hd := HasDerivAt.of_local_left_inverse
      (hs_cont.continuousAt (isOpen_Ioi.mem_nhds hz)) (hZ_deriv (s z) hsz_mem) hne hleft
    convert hd using 1
    rw [inv_neg, ← Real.sqrt_inv, inv_div]
  have hs_cd : ContDiffOn ℝ (⊤ : ℕ∞) s (Ioi 0) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hs_cont
    | succ n ih =>
      have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
      rw [hsucc, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun z hz ↦ (hs_deriv z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hq_n : ContDiffOn ℝ (n : ℕ∞) q V := hq_cd.of_le (WithTop.coe_le_coe.mpr le_top)
      have harg : ContDiffOn ℝ (n : ℕ∞) (fun z ↦ 2 * q (s z) / κ) (Ioi 0) :=
        (contDiffOn_const.mul (hq_n.comp ih fun z hz ↦
          hIcc (Ioo_subset_Icc_self (hpos_mem z hz).1))).div_const κ
      have hsq_cd : ContDiffOn ℝ (n : ℕ∞) (fun z ↦ -Real.sqrt (2 * q (s z) / κ)) (Ioi 0) :=
        (harg.sqrt fun z hz ↦
          (div_pos (mul_pos two_pos (hq_pos (s z) (hpos_mem z hz).1)) hκ).ne').neg
      exact hsq_cd.congr fun z hz ↦ (hs_deriv z hz).deriv
  have hs_fi : ∀ z > 0, κ / 2 * (deriv s z) ^ 2 = q (s z) := by
    intro z hz
    have hq_pos_sz : 0 < q (s z) := hq_pos (s z) (hpos_mem z hz).1
    rw [(hs_deriv z hz).deriv, neg_sq, Real.sq_sqrt (by positivity)]
    field_simp [hκ.ne']
  have hs_ode : ∀ z > 0, κ * iteratedDeriv 2 s z = deriv q (s z) := by
    intro z hz
    have hsz_mem := (hpos_mem z hz).1
    have hq_pos_sz : 0 < q (s z) := hq_pos (s z) hsz_mem
    have hderiv_ev : deriv s =ᶠ[𝓝 z] fun w ↦ -Real.sqrt (2 * q (s w) / κ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw
      exact (hs_deriv w hw).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hderiv_ev]
    have hq_at : DifferentiableAt ℝ q (s z) :=
      (hq_cd.contDiffAt (hV_open.mem_nhds (hIcc (Ioo_subset_Icc_self hsz_mem)))).differentiableAt
        (by simp)
    have hcomp : HasDerivAt (fun w ↦ 2 * q (s w) / κ)
        (2 * (deriv q (s z) * (-Real.sqrt (2 * q (s z) / κ))) / κ) z :=
      ((hq_at.hasDerivAt.comp z (hs_deriv z hz)).const_mul 2).div_const κ
    have harg_ne : 2 * q (s z) / κ ≠ 0 := (div_pos (mul_pos two_pos hq_pos_sz) hκ).ne'
    have hsqrt_d := (hcomp.sqrt harg_ne).fun_neg
    rw [hsqrt_d.deriv]
    have hrt_ne : Real.sqrt (2 * q (s z) / κ) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hq_pos_sz) hκ)).ne'
    field_simp [hκ.ne', hrt_ne]
  exact ⟨hs_deriv, hs_cd, hs_fi, hs_ode⟩

/-- Pointwise derivative of `centeredHalfProfile` on `(0, \infty)`:
`s'(z) = -\sqrt{2 q(s(z)) / \kappa}`. -/
theorem deriv_centeredHalfProfile_pos {V : Set ℝ} {κ μc : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hμc : 0 < μc) (hA : 0 < A) (hV_open : IsOpen V) (hIcc : Icc 0 A ⊆ V)
    (hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V) (hq0 : q 0 = 0) (hq'0 : deriv q 0 = 0)
    (hq''0 : iteratedDeriv 2 q 0 = μc) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    ∀ z > 0, deriv (centeredHalfProfile κ q A) z =
      -Real.sqrt (2 * q (centeredHalfProfile κ q A z) / κ) := by
  have h := centeredHalfProfile_smooth_Ioi hκ hμc hA hV_open hIcc hq_cd hq0 hq'0 hq''0
    hq_pos hq_A hq'_A
  intro z hz
  exact (h.1 z hz).deriv

/-- Existence of a smooth, even, energy-conserving local solution `(y, w)` of
`\kappa y'' = q'(y)` with initial data `(y(0), y'(0)) = (A, 0)` on `(-\delta, \delta)`. -/
private lemma exists_smooth_even_crest_ode_solution {V : Set ℝ} {κ : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hV_open : IsOpen V) (hA_V : A ∈ V)
    (hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V) (hq_A : q A = 0) :
    ∃ (δ : ℝ) (y w : ℝ → ℝ), 0 < δ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) y (Ioo (-δ) δ) ∧
      y 0 = A ∧ w 0 = 0 ∧
      (∀ z ∈ Ioo (-δ) δ, y z ∈ V) ∧
      (∀ z ∈ Ioo (-δ) δ, HasDerivAt y (w z) z) ∧
      (∀ z ∈ Ioo (-δ) δ, HasDerivAt w (deriv q (y z) / κ) z) ∧
      (∀ z ∈ Ioo (-δ) δ, y (-z) = y z) ∧
      (∀ z ∈ Ioo (-δ) δ, κ / 2 * (w z) ^ 2 = q (y z)) := by
  let U : Set (ℝ × ℝ) := V ×ˢ univ
  have hU_open : IsOpen U := hV_open.prod isOpen_univ
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, deriv q p.1 / κ)
  have hv_cd : ContDiffOn ℝ (⊤ : ℕ∞) v U := by
    have hq'_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv q) V := hq_cd.deriv_of_isOpen hV_open (by simp)
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ deriv q p.1) U :=
      hq'_cd.comp contDiffOn_fst (fun _ hp ↦ hp.1)
    exact contDiffOn_snd.prodMk (hcomp.div_const κ)
  obtain ⟨J, γ, hJ_open, _, h0J, hγ0, hγ_sol, hγ_uniq, -, -⟩ :=
    ODE.exists_maximalSolutionOn_open hU_open (hv_cd.of_le (by simp))
      (x₀ := (A, (0 : ℝ))) ⟨hA_V, trivial⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  set δ : ℝ := r / 2 with hδ_def
  have hδ : 0 < δ := half_pos hr
  have hIcc_J : Icc (-δ) δ ⊆ J := fun z hz ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hz.1, hδ_def], by linarith [hz.2, hδ_def]⟩)
  have hγ_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ (Icc (-δ) δ) := by
    have hvf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun (_ : ℝ) (p : ℝ × ℝ) ↦ v p)
        (Icc (-δ) δ ×ˢ U) :=
      hv_cd.comp contDiffOn_snd fun _ hp ↦ hp.2
    exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hvf
      (fun z hz ↦ (hγ_sol z (hIcc_J hz)).2.hasDerivWithinAt)
      (fun z hz ↦ (hγ_sol z (hIcc_J hz)).1)
  let y : ℝ → ℝ := fun z ↦ (γ z).1
  let w : ℝ → ℝ := fun z ↦ (γ z).2
  have hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y (Ioo (-δ) δ) :=
    (contDiff_fst.comp_contDiffOn hγ_cd).mono Ioo_subset_Icc_self
  have hy0 : y 0 = A := congrArg Prod.fst hγ0
  have hw0 : w 0 = 0 := congrArg Prod.snd hγ0
  have hy_mem : ∀ z ∈ Ioo (-δ) δ, y z ∈ V :=
    fun z hz ↦ (hγ_sol z (hIcc_J (Ioo_subset_Icc_self hz))).1.1
  have hy_hasDeriv : ∀ z ∈ Ioo (-δ) δ, HasDerivAt y (w z) z := fun z hz ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z
      (hγ_sol z (hIcc_J (Ioo_subset_Icc_self hz))).2
  have hw_hasDeriv : ∀ z ∈ Ioo (-δ) δ, HasDerivAt w (deriv q (y z) / κ) z := fun z hz ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z
      (hγ_sol z (hIcc_J (Ioo_subset_Icc_self hz))).2
  have hy_even : ∀ z ∈ Ioo (-δ) δ, y (-z) = y z := by
    let γrev : ℝ → ℝ × ℝ := fun z ↦ (y (-z), -w (-z))
    have hrev_sol : ∀ z ∈ Ioo (-δ) δ, γrev z ∈ U ∧ HasDerivAt γrev (v (γrev z)) z := by
      intro z hz
      have hneg_mem : -z ∈ Ioo (-δ) δ := ⟨by linarith [hz.2], by linarith [hz.1]⟩
      refine ⟨⟨hy_mem (-z) hneg_mem, trivial⟩, ?_⟩
      have h1 : HasDerivAt (fun t ↦ y (-t)) (-w (-z)) z := by
        simpa only [Function.comp_def, mul_neg_one] using
          (hy_hasDeriv (-z) hneg_mem).comp z (hasDerivAt_neg z)
      have h2 : HasDerivAt (fun t ↦ -w (-t)) (deriv q (y (-z)) / κ) z := by
        have hc := ((hw_hasDeriv (-z) hneg_mem).comp z (hasDerivAt_neg z)).fun_neg
        simpa only [Function.comp_def, mul_neg_one, neg_neg] using hc
      exact HasDerivAt.prodMk h1 h2
    have heq := (hγ_uniq (Ioo (-δ) δ) γrev isOpen_Ioo ordConnected_Ioo
      ⟨neg_lt_zero.mpr hδ, hδ⟩ (by simp [γrev, hy0, hw0]) hrev_sol).2
    intro z hz
    simpa only [γrev] using congrArg Prod.fst (heq hz)
  have henergy : ∀ z ∈ Ioo (-δ) δ, κ / 2 * (w z) ^ 2 = q (y z) := by
    let E : ℝ → ℝ := fun z ↦ κ / 2 * (w z) ^ 2 - q (y z)
    have hEd : ∀ z ∈ Ioo (-δ) δ, HasDerivAt E 0 z := by
      intro z hz
      have hw_sq : HasDerivAt (fun t ↦ κ / 2 * (w t) ^ 2) (deriv q (y z) * w z) z := by
        have h1 := ((hw_hasDeriv z hz).pow 2).const_mul (κ / 2)
        convert h1 using 1
        field_simp [hκ.ne']
        norm_num
        ring
      have hq_y : HasDerivAt (fun t ↦ q (y t)) (deriv q (y z) * w z) z := by
        have hqd : DifferentiableAt ℝ q (y z) :=
          (hq_cd.contDiffAt (hV_open.mem_nhds (hy_mem z hz))).differentiableAt (by simp)
        exact hqd.hasDerivAt.comp z (hy_hasDeriv z hz)
      simpa only [sub_self] using hw_sq.fun_sub hq_y
    intro z hz
    have hEz := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hEd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hEd t ht).deriv) hz ⟨neg_lt_zero.mpr hδ, hδ⟩
    dsimp only [E] at hEz
    rw [hw0, hy0, hq_A] at hEz
    linarith
  exact ⟨δ, y, w, hδ, hy_cd, hy0, hw0, hy_mem, hy_hasDeriv, hw_hasDeriv, hy_even, henergy⟩

/-- Smooth crest reflection: on an open symmetric neighborhood `(-δ', δ')` of `0`,
`centeredHalfProfile κ q A` agrees with the smooth even local solution of `\kappa y'' = q'(y)`
with initial data `(y(0), y'(0)) = (A, 0)`. -/
private lemma centeredHalfProfile_eventuallyEq_smooth_at_zero {V : Set ℝ} {κ μc : ℝ} {q : ℝ → ℝ}
    {A : ℝ} (hκ : 0 < κ) (hμc : 0 < μc) (hA : 0 < A) (hV_open : IsOpen V) (hIcc : Icc 0 A ⊆ V)
    (hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V) (hq0 : q 0 = 0) (hq'0 : deriv q 0 = 0)
    (hq''0 : iteratedDeriv 2 q 0 = μc) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    ∃ (δ' : ℝ) (y : ℝ → ℝ), 0 < δ' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) y (Ioo (-δ') δ') ∧
      deriv y 0 = 0 ∧ iteratedDeriv 2 y 0 = deriv q A / κ ∧
      EqOn (centeredHalfProfile κ q A) y (Ioo (-δ') δ') := by
  obtain ⟨hq_cont, hq_cd0, hq_diffA⟩ := smooth_potential_endpoint_data hA hV_open hIcc hq_cd
  have hZ_bij := bijOn_quadratureZ hκ hμc hA hq_cont hq_cd0 hq_diffA hq0 hq'0 hq''0
    hq_pos hq_A hq'_A
  have hZ_deriv := hasDerivAt_quadratureZ hκ hq_cont hq_diffA hq_pos hq_A hq'_A
  have hZ_zero := tendsto_quadratureZ_zero (κ := κ) hA hq_cont hq_diffA hq_pos hq_A hq'_A
  obtain ⟨δ, y, w, hδ, hy_cd, hy0, hw0, _, hy_hasDeriv, hw_hasDeriv, hy_even, henergy⟩ :=
    exists_smooth_even_crest_ode_solution hκ hV_open (hIcc ⟨hA.le, le_rfl⟩) hq_cd hq_A
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hy_deriv0 : deriv y 0 = 0 := by rw [(hy_hasDeriv 0 h0_mem).deriv, hw0]
  have hy_deriv2_0 : iteratedDeriv 2 y 0 = deriv q A / κ := by
    have hev : deriv y =ᶠ[𝓝 (0 : ℝ)] w := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with z hz
      exact (hy_hasDeriv z hz).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hev,
      (hw_hasDeriv 0 h0_mem).deriv, hy0]
  have hw_slope : Tendsto (fun z ↦ (w z - w 0) / (z - 0)) (𝓝[≠] 0) (𝓝 (deriv q A / κ)) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp (by simpa only [hy0] using hw_hasDeriv 0 h0_mem)
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hneg_slope : deriv q A / κ < 0 := div_neg_of_neg_of_pos hq'_A hκ
  have hev_w := eventually_nhdsWithin_iff.mp (hw_slope.eventually (gt_mem_nhds hneg_slope))
  rcases Metric.eventually_nhds_iff.mp hev_w with ⟨r₁, hr₁, hball₁⟩
  have hy_cont0 : ContinuousAt y 0 := (hy_hasDeriv 0 h0_mem).continuousAt
  rcases Metric.eventually_nhds_iff.mp
    (hy_cont0.eventually (lt_mem_nhds (show 0 < y 0 by rwa [hy0]))) with ⟨r₂, hr₂, hball₂⟩
  let δ' : ℝ := min (δ / 2) (min (r₁ / 2) (r₂ / 2))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (lt_min (half_pos hr₁) (half_pos hr₂))
  have hδ'_lt_δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hIoo_sub : Ioo (-δ') δ' ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (by linarith) hδ'_lt_δ.le
  have hw_neg : ∀ z ∈ Ioo 0 δ', w z < 0 := by
    intro z hz
    have hdist : dist z 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]
      exact lt_trans hz.2 (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (half_lt_self hr₁))
    have hq_neg : (w z - w 0) / (z - 0) < 0 := hball₁ hdist hz.1.ne'
    rw [hw0, sub_zero, sub_zero] at hq_neg
    have := mul_lt_mul_of_pos_right hq_neg hz.1
    rwa [div_mul_cancel₀ _ hz.1.ne', zero_mul] at this
  have hy_Ioo : ∀ z ∈ Ioo 0 δ', y z ∈ Ioo 0 A := by
    intro z hz
    have hdist : dist z 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]
      exact lt_trans hz.2 (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (half_lt_self hr₂))
    have hsub_Icc : Icc 0 z ⊆ Ioo (-δ) δ := fun t ht ↦
      ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 (lt_trans hz.2 hδ'_lt_δ)⟩
    have hanti_y : StrictAntiOn y (Icc 0 z) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 z)
        (hy_cd.continuousOn.mono hsub_Icc) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hy_hasDeriv t (hsub_Icc (Ioo_subset_Icc_self ht))).deriv]
      exact hw_neg t ⟨ht.1, lt_trans ht.2 hz.2⟩
    exact ⟨hball₂ hdist, by rw [← hy0]; exact hanti_y ⟨le_rfl, hz.1.le⟩ ⟨hz.1.le, le_rfl⟩ hz.1⟩
  have hZy_eq : ∀ z ∈ Ioo 0 δ', quadratureZ κ q A (y z) = z := by
    let g : ℝ → ℝ := fun z ↦ quadratureZ κ q A (y z) - z
    have hgd : ∀ z ∈ Ioo 0 δ', HasDerivAt g 0 z := by
      intro z hz
      have hyz_Ioo := hy_Ioo z hz
      have hq_pos_yz : 0 < q (y z) := hq_pos (y z) hyz_Ioo
      have hwy_eq : w z = -Real.sqrt (2 * q (y z) / κ) := by
        have hsq : (-w z) ^ 2 = 2 * q (y z) / κ := by
          have he := henergy z (hIoo_sub ⟨by linarith [hz.1], hz.2⟩)
          rw [neg_sq]
          field_simp [hκ.ne']
          linarith
        have hrt : -w z = Real.sqrt (2 * q (y z) / κ) := by
          rw [← Real.sqrt_sq (neg_nonneg.mpr (hw_neg z hz).le), hsq]
        linarith
      have hc : HasDerivAt (fun t ↦ quadratureZ κ q A (y t))
          (-Real.sqrt (κ / (2 * q (y z))) * w z) z :=
        (hZ_deriv (y z) hyz_Ioo).comp z (hy_hasDeriv z (hIoo_sub ⟨by linarith [hz.1], hz.2⟩))
      have hmul_one : -Real.sqrt (κ / (2 * q (y z))) * w z = 1 := by
        rw [hwy_eq, neg_mul_neg, ← Real.sqrt_mul (by positivity)]
        have h1 : κ / (2 * q (y z)) * (2 * q (y z) / κ) = 1 := by
          field_simp [hκ.ne', hq_pos_yz.ne']
        rw [h1, Real.sqrt_one]
      rw [hmul_one] at hc
      simpa only [sub_self] using hc.fun_sub (hasDerivAt_id' z)
    obtain ⟨c₀, hc₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz ↦ (hgd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hgd z hz).deriv)
    have hy_tend_lt : Tendsto y (𝓝[>] 0) (𝓝[<] A) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hy_cont0.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hy0]), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hδ'_pos] with z hz
      exact (hy_Ioo z hz).2
    have hg_tend0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun z ↦ quadratureZ κ q A (y z)) (𝓝[>] 0) (𝓝 0) :=
        hZ_zero.comp hy_tend_lt
      have h2 : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using h1.sub h2
    have hg_tendc : Tendsto g (𝓝[>] 0) (𝓝 c₀) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ'_pos] with z hz
      exact (hc₀ z hz).symm
    have hc₀_zero : c₀ = 0 := tendsto_nhds_unique hg_tendc hg_tend0
    intro z hz
    have hgz := hc₀ z hz
    rw [hc₀_zero] at hgz
    exact sub_eq_zero.mp hgz
  have hs_pos_spec := (centeredHalfProfile_basic_Ioi hκ hμc hA hq_cont hq_cd0 hq_diffA hq0 hq'0
    hq''0 hq_pos hq_A hq'_A).1
  refine ⟨δ', y, hδ'_pos, hy_cd.mono hIoo_sub, hy_deriv0, hy_deriv2_0, fun z hz ↦ ?_⟩
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have hnz : -z ∈ Ioo 0 δ' := ⟨neg_pos.mpr hz_neg, by linarith [hz.1]⟩
    have ⟨hsm, hse⟩ := hs_pos_spec (-z) hnz.1
    have heq_pos : centeredHalfProfile κ q A (-z) = y (-z) :=
      hZ_bij.injOn hsm (hy_Ioo (-z) hnz) (hse.trans (hZy_eq (-z) hnz).symm)
    rw [← centeredHalfProfile_neg, heq_pos, hy_even z (hIoo_sub hz)]
  · rw [centeredHalfProfile_zero, hy0]
  · have ⟨hsm, hse⟩ := hs_pos_spec z hz_pos
    exact hZ_bij.injOn hsm (hy_Ioo z ⟨hz_pos, hz.2⟩) (hse.trans (hZy_eq z ⟨hz_pos, hz.2⟩).symm)

/-- Full specification of the centered smooth even half-profile `s = centeredHalfProfile κ q A`
for a smooth potential `q` with reference quadratic behavior and simple turning point `A > 0`. -/
theorem centeredHalfProfile_spec {V : Set ℝ} {κ μc : ℝ} {q : ℝ → ℝ} {A : ℝ}
    (hκ : 0 < κ) (hμc : 0 < μc) (hA : 0 < A) (hV_open : IsOpen V) (hIcc : Icc 0 A ⊆ V)
    (hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V) (hq0 : q 0 = 0) (hq'0 : deriv q 0 = 0)
    (hq''0 : iteratedDeriv 2 q 0 = μc) (hq_pos : ∀ t ∈ Ioo 0 A, 0 < q t)
    (hq_A : q A = 0) (hq'_A : deriv q A < 0) :
    let s := centeredHalfProfile κ q A
    ContDiff ℝ (⊤ : ℕ∞) s ∧
    (∀ z, s (-z) = s z) ∧
    s 0 = A ∧
    (∀ z, 0 < s z ∧ s z ≤ A) ∧
    StrictAntiOn s (Ici 0) ∧
    (∀ z, κ / 2 * (deriv s z) ^ 2 = q (s z)) ∧
    (∀ z, κ * iteratedDeriv 2 s z = deriv q (s z)) ∧
    (∀ z > 0, quadratureZ κ q A (s z) = z) ∧
    Tendsto s (cocompact ℝ) (𝓝 0) := by
  intro s
  obtain ⟨hq_cont, hq_cd0, hq_diffA⟩ := smooth_potential_endpoint_data hA hV_open hIcc hq_cd
  obtain ⟨hpos_mem, hs_anti, -, hs_tend_top⟩ :=
    centeredHalfProfile_basic_Ioi hκ hμc hA hq_cont hq_cd0 hq_diffA hq0 hq'0 hq''0
      hq_pos hq_A hq'_A
  obtain ⟨hs_deriv_pos, hs_cd_pos, hs_fi_pos, hs_ode_pos⟩ :=
    centeredHalfProfile_smooth_Ioi hκ hμc hA hV_open hIcc hq_cd hq0 hq'0 hq''0
      hq_pos hq_A hq'_A
  obtain ⟨δ', y, hδ'_pos, hy_cd, hy_deriv0, hy_deriv2_0, hsy_eq⟩ :=
    centeredHalfProfile_eventuallyEq_smooth_at_zero hκ hμc hA hV_open hIcc hq_cd hq0 hq'0 hq''0
      hq_pos hq_A hq'_A
  have hs_even : ∀ z, s (-z) = s z := centeredHalfProfile_neg κ q A
  have hs_cd_neg : ContDiffOn ℝ (⊤ : ℕ∞) s (Iio 0) := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ s (-z)) (Iio 0) :=
      hs_cd_pos.comp contDiff_neg.contDiffOn fun z hz ↦ neg_pos.mpr hz
    exact hcomp.congr fun z _ ↦ (hs_even z).symm
  have hs_ev0 : s =ᶠ[𝓝 (0 : ℝ)] y := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩] with z hz
    exact hsy_eq hz
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s := by
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · exact hs_cd_neg.contDiffAt (isOpen_Iio.mem_nhds hz_neg)
    · exact (hy_cd.contDiffAt
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ'_pos, hδ'_pos⟩)).congr_of_eventuallyEq hs_ev0
    · exact hs_cd_pos.contDiffAt (isOpen_Ioi.mem_nhds hz_pos)
  have hs_bounds : ∀ z, 0 < s z ∧ s z ≤ A := by
    intro z
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · rw [← hs_even z]
      have hm := (hpos_mem (-z) (neg_pos.mpr hz_neg)).1
      exact ⟨hm.1, hm.2.le⟩
    · simp [s, hA]
    · have hm := (hpos_mem z hz_pos).1
      exact ⟨hm.1, hm.2.le⟩
  have hs_deriv_neg : ∀ z < 0, deriv s z = -deriv s (-z) := by
    intro z hz
    have hd : DifferentiableAt ℝ s (-z) := (hs_deriv_pos (-z) (neg_pos.mpr hz)).differentiableAt
    have hc : HasDerivAt (fun x ↦ s (-x)) (-deriv s (-z)) z := by
      simpa only [Function.comp_def, mul_neg_one] using hd.hasDerivAt.comp z (hasDerivAt_neg z)
    have hfun : (fun x ↦ s (-x)) = s := funext hs_even
    rw [hfun] at hc
    exact hc.deriv
  have hs_fi : ∀ z, κ / 2 * (deriv s z) ^ 2 = q (s z) := by
    intro z
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · rw [hs_deriv_neg z hz_neg, neg_sq, ← hs_even z]
      exact hs_fi_pos (-z) (neg_pos.mpr hz_neg)
    · rw [Filter.EventuallyEq.deriv_eq hs_ev0, hy_deriv0]
      dsimp only [s]
      rw [centeredHalfProfile_zero, hq_A]
      ring
    · exact hs_fi_pos z hz_pos
  have hs_ode : ∀ z, κ * iteratedDeriv 2 s z = deriv q (s z) := by
    intro z
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · have hderiv_ev : deriv s =ᶠ[𝓝 z] fun x ↦ -deriv s (-x) := by
        filter_upwards [isOpen_Iio.mem_nhds hz_neg] with x hx
        exact hs_deriv_neg x hx
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hderiv_ev]
      have hd' : DifferentiableAt ℝ (deriv s) (-z) :=
        ((hs_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv' (n := 1)).differentiable
          (by simp) (-z)
      have hc : HasDerivAt (fun x ↦ -deriv s (-x)) (deriv (deriv s) (-z)) z := by
        have h1 := (hd'.hasDerivAt.comp z (hasDerivAt_neg z)).fun_neg
        simpa only [Function.comp_def, mul_neg_one, neg_neg] using h1
      rw [hc.deriv, ← hs_even z]
      have hode_pos := hs_ode_pos (-z) (neg_pos.mpr hz_neg)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hode_pos
      exact hode_pos
    · have h2 : iteratedDeriv 2 s 0 = iteratedDeriv 2 y 0 :=
        Filter.EventuallyEq.iteratedDeriv_eq 2 hs_ev0
      rw [h2, hy_deriv2_0]
      dsimp only [s]
      rw [centeredHalfProfile_zero]
      field_simp [hκ.ne']
    · exact hs_ode_pos z hz_pos
  have hs_tend_cocompact : Tendsto s (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    refine ⟨?_, hs_tend_top⟩
    have hcomp : Tendsto (fun z ↦ s (-z)) atBot (𝓝 0) :=
      hs_tend_top.comp tendsto_neg_atBot_atTop
    exact hcomp.congr hs_even
  exact ⟨hs_cd, hs_even, centeredHalfProfile_zero κ q A, hs_bounds, hs_anti, hs_fi, hs_ode,
    fun z hz ↦ (hpos_mem z hz).2, hs_tend_cocompact⟩

/-- Main homoclinic profile existence theorem for matched pantograph-inspired energies: given a
smooth normalized strain `S`, smooth potential `U` on `S.range` with natural-state normalization
`U(0) = U'(0) = 0`, `U''(0) = \mu`, subsonic speed `\mu - \rho_0 c^2 > 0`, sign
`\sigma \in \{-1, 1\}`, and simple turning point `A > 0` with `[0, \sigma A] \subseteq S.range`,
the centered strain profile `\varepsilon = centeredStrainProfile \sigma \kappa q A` is smooth,
even, monotone in magnitude on `[0, \infty)`, decays at `\pm \infty`, satisfies the universal
first integral, the second-order profile equation `\kappa \varepsilon'' = Q_c'(\varepsilon)`, and
the quadrature identity `Z(\sigma \varepsilon(z)) = z` for all `z > 0`. -/
theorem centeredStrainProfile_spec (S : NormalizedStrain) {U : ℝ → ℝ}
    {ρ₀ c μ κ σ A : ℝ}
    (hκ : 0 < κ) (hμc : 0 < μ - ρ₀ * c ^ 2)
    (hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U S.range)
    (hU0 : U 0 = 0) (hU'0 : deriv U 0 = 0) (hU''0 : iteratedDeriv 2 U 0 = μ)
    (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hseg : uIcc 0 (σ * A) ⊆ S.range)
    (hq_pos : ∀ s ∈ Ioo 0 A, 0 < effectivePotential S U ρ₀ c (σ * s))
    (hq_A : effectivePotential S U ρ₀ c (σ * A) = 0)
    (hq'_A : deriv (fun s ↦ effectivePotential S U ρ₀ c (σ * s)) A < 0) :
    let q : ℝ → ℝ := fun s ↦ effectivePotential S U ρ₀ c (σ * s)
    let ε : ℝ → ℝ := centeredStrainProfile σ κ q A
    ContDiff ℝ (⊤ : ℕ∞) ε ∧
    (∀ z, ε (-z) = ε z) ∧
    ε 0 = σ * A ∧
    (∀ z, 0 < σ * ε z ∧ σ * ε z ≤ A) ∧
    StrictAntiOn (fun z ↦ |ε z|) (Ici 0) ∧
    (∀ z, κ / 2 * (deriv ε z) ^ 2 = effectivePotential S U ρ₀ c (ε z)) ∧
    (∀ z, κ * iteratedDeriv 2 ε z = deriv (effectivePotential S U ρ₀ c) (ε z)) ∧
    (∀ z > 0, quadratureZ κ q A (σ * ε z) = z) ∧
    Tendsto ε (cocompact ℝ) (𝓝 0) := by
  intro q ε
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let V : Set ℝ := (fun s : ℝ ↦ σ * s) ⁻¹' S.range
  have hV_open : IsOpen V := S.isOpen_range.preimage (continuous_const.mul continuous_id)
  have hIcc_V : Icc 0 A ⊆ V := by
    intro s hs
    change σ * s ∈ S.range
    apply hseg
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul, uIcc_of_le hA.le]
      exact hs
    · rw [neg_one_mul, neg_one_mul, uIcc_of_ge (neg_nonpos.mpr hA.le)]
      exact ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (effectivePotential S U ρ₀ c) S.range :=
    contDiffOn_effectivePotential S ρ₀ c hU_cd
  have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V :=
    hQ_cd.comp (contDiffOn_const.mul contDiffOn_id) fun _ hs ↦ hs
  obtain ⟨hq0, hq'0, hq''0, _⟩ := effectivePotential_taylor S hU_cd hU0 hU'0 hU''0 hσ
  obtain ⟨hs_cd, _, _, hs_bounds, hs_anti, hs_fi, hs_ode, hs_quad, hs_tend⟩ :=
    centeredHalfProfile_spec hκ hμc hA hV_open hIcc_V hq_cd hq0 hq'0 hq''0 hq_pos hq_A hq'_A
  have hε_eq : ε = fun z ↦ σ * centeredHalfProfile κ q A z :=
    funext (centeredStrainProfile_def σ κ q A)
  have hσ_ε : ∀ z, σ * ε z = centeredHalfProfile κ q A z := fun z ↦ by
    dsimp only [ε]
    rw [centeredStrainProfile_def, ← mul_assoc, hσ_sq, one_mul]
  have hε_cd : ContDiff ℝ (⊤ : ℕ∞) ε := by
    rw [hε_eq]
    exact contDiff_const.mul hs_cd
  have hε_abs : ∀ z, |ε z| = centeredHalfProfile κ q A z := fun z ↦ by
    dsimp only [ε]
    rw [centeredStrainProfile_def, abs_mul, hσ_abs, one_mul, abs_of_pos (hs_bounds z).1]
  have hε_deriv : ∀ z, deriv ε z = σ * deriv (centeredHalfProfile κ q A) z := fun z ↦ by
    rw [hε_eq]
    exact deriv_const_mul σ (hs_cd.differentiable (by simp) z)
  have hε_deriv2 :
      ∀ z, iteratedDeriv 2 ε z = σ * iteratedDeriv 2 (centeredHalfProfile κ q A) z := by
    intro z
    have hfun : deriv ε = fun x ↦ σ * deriv (centeredHalfProfile κ q A) x := funext hε_deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hfun]
    have hd' : DifferentiableAt ℝ (deriv (centeredHalfProfile κ q A)) z :=
      ((hs_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv' (n := 1)).differentiable
        (by simp) z
    exact deriv_const_mul σ hd'
  refine ⟨hε_cd, centeredStrainProfile_neg σ κ q A, centeredStrainProfile_zero σ κ q A,
    fun z ↦ by rw [hσ_ε z]; exact hs_bounds z, ?_, ?_, ?_,
    fun z hz ↦ by rw [hσ_ε z]; exact hs_quad z hz, ?_⟩
  · intro x hx y hy hxy
    dsimp only
    rw [hε_abs x, hε_abs y]
    exact hs_anti hx hy hxy
  · intro z
    rw [hε_deriv z, mul_pow, show σ ^ 2 = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
      hs_fi z]
    dsimp only [q, ε]
    rw [centeredStrainProfile_def]
  · intro z
    rw [hε_deriv2 z, show κ * (σ * iteratedDeriv 2 (centeredHalfProfile κ q A) z) =
        σ * (κ * iteratedDeriv 2 (centeredHalfProfile κ q A) z) by ring, hs_ode z]
    have hmem : centeredHalfProfile κ q A z ∈ Icc 0 A :=
      ⟨(hs_bounds z).1.le, (hs_bounds z).2⟩
    have hQ_diff : DifferentiableAt ℝ (effectivePotential S U ρ₀ c) (ε z) := by
      have hε_mem : ε z ∈ S.range := by
        dsimp only [ε]
        rw [centeredStrainProfile_def]
        exact hIcc_V hmem
      exact (hQ_cd.contDiffAt (S.isOpen_range.mem_nhds hε_mem)).differentiableAt (by simp)
    have hmul : HasDerivAt (fun x : ℝ ↦ σ * x) σ (centeredHalfProfile κ q A z) := by
      simpa only [mul_one] using (hasDerivAt_id' (centeredHalfProfile κ q A z)).const_mul σ
    have hqd : deriv q (centeredHalfProfile κ q A z) =
        deriv (effectivePotential S U ρ₀ c) (ε z) * σ :=
      (hQ_diff.hasDerivAt.comp (centeredHalfProfile κ q A z) hmul).deriv
    rw [hqd, ← mul_assoc, mul_comm σ _, mul_assoc, hσ_sq, mul_one]
  · rw [hε_eq]
    simpa only [mul_zero] using hs_tend.const_mul σ

end Papers.arxiv_2610_36198

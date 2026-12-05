module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2606_02635.Defs
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Real Equilibrium Stability Regimes on `ℙ_{α, β}`

This module formalizes Section 2 of Anderson (`arXiv:2606.02635`), establishing the complete real
equilibrium stability classifications for both the Hilger delta dynamic equation `x^Δ(t) = λ x(t)`
and the nabla dynamic equation `x^∇(t) = λ x(t)` on the periodic dash-gap time scale `ℙ_{α, β}` via
the real branches `W_0` and `W_{-1}` of the Lambert `W` function.

## Main declarations

- `Papers.arxiv_2606_02635.realDeltaBase`, `Papers.arxiv_2606_02635.criticalGap`,
  `Papers.arxiv_2606_02635.deltaCritCritical`, `Papers.arxiv_2606_02635.deltaCritNeg`,
  `Papers.arxiv_2606_02635.deltaCritZero`, `Papers.arxiv_2606_02635.nablaCritCritical`,
  `Papers.arxiv_2606_02635.nablaCritNeg`, `Papers.arxiv_2606_02635.nablaCritZero`:
  real step-base function `(1 + β λ) exp(α λ)`, critical gap threshold `α / W_0(e^{-1})`, and
  critical eigenvalues where the step base equals `-1`.
- `Papers.arxiv_2606_02635.theorem_2_1_small_gap`,
  `Papers.arxiv_2606_02635.theorem_2_1_critical_gap`,
  `Papers.arxiv_2606_02635.theorem_2_1_large_gap`: real eigenvalue stability trichotomy for the
  delta equation across `0 < β < α / W_0(e^{-1})`, `β = α / W_0(e^{-1})`, and
  `β > α / W_0(e^{-1})`.
- `Papers.arxiv_2606_02635.lambertW_exp_neg_one_mem_Ioo`,
  `Papers.arxiv_2606_02635.example_2_2`: worked example `β = 2 α / W_0(e^{-1})` with verified
  rational enclosures for `W_0(e^{-1})`, `-1 / β`, `λ_{-1}`, and `λ_0`.
- `Papers.arxiv_2606_02635.tendsto_deltaCritZero_nhdsGT_zero`,
  `Papers.arxiv_2606_02635.tendsto_deltaCritNeg_nhdsGT_zero`,
  `Papers.arxiv_2606_02635.remark_2_3_discrete_trichotomy`: small-dash limit `α → 0^+` and
  discrete `α = 0` stability trichotomy for the delta equation.
- `Papers.arxiv_2606_02635.theorem_2_5_small_gap`,
  `Papers.arxiv_2606_02635.theorem_2_5_critical_gap`,
  `Papers.arxiv_2606_02635.theorem_2_5_large_gap`,
  `Papers.arxiv_2606_02635.tendsto_nablaCritZero_nhdsGT_zero`,
  `Papers.arxiv_2606_02635.tendsto_nablaCritNeg_nhdsGT_zero`,
  `Papers.arxiv_2606_02635.remark_2_6_discrete_trichotomy`: real eigenvalue stability trichotomy
  and `α → 0^+` / `α = 0` limit behavior for the nabla equation.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`, Section 2:
- Theorem 2.1: `theorem_2_1_small_gap`, `theorem_2_1_critical_gap`,
  `theorem_2_1_large_gap`.
- Example 2.2: `lambertW_exp_neg_one_mem_Ioo`, `example_2_2`.
- Remark 2.3: `tendsto_deltaCritZero_nhdsGT_zero`,
  `tendsto_deltaCritNeg_nhdsGT_zero`, `remark_2_3_discrete_trichotomy`.
- Remark 2.4 & Theorem 2.5: `theorem_2_5_small_gap`,
  `theorem_2_5_critical_gap`, `theorem_2_5_large_gap`.
- Remark 2.6: `tendsto_nablaCritZero_nhdsGT_zero`,
  `tendsto_nablaCritNeg_nhdsGT_zero`, `remark_2_6_discrete_trichotomy`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 1. Real Step-Base Function, Critical Gap, and Critical Eigenvalues -/

/-- Real period-step base `(1 + β λ) exp(α λ)` for real eigenvalues `λ ∈ ℝ`. -/
noncomputable def realDeltaBase (α β lam : ℝ) : ℝ :=
  (1 + β * lam) * Real.exp (α * lam)

theorem realDeltaBase_def (α β lam : ℝ) :
    realDeltaBase α β lam = (1 + β * lam) * Real.exp (α * lam) := by rfl

/-- Complexification of `realDeltaBase α β lam` agrees with `deltaBase α β (lam : ℂ)`. -/
theorem deltaBase_ofReal (α β lam : ℝ) :
    deltaBase α β (lam : ℂ) = (realDeltaBase α β lam : ℂ) := by
  rw [deltaBase_def, realDeltaBase]
  push_cast
  rfl

/-- Modulus of `deltaBase` at a real eigenvalue `lam : ℝ`. -/
theorem norm_deltaBase_ofReal (α β lam : ℝ) :
    ‖deltaBase α β (lam : ℂ)‖ = |realDeltaBase α β lam| := by
  rw [deltaBase_ofReal, Complex.norm_real, Real.norm_eq_abs]

/-- Modulus of `nablaBase` at a real eigenvalue `lam : ℝ`. -/
theorem norm_nablaBase_ofReal (α β lam : ℝ) :
    ‖nablaBase α β (lam : ℂ)‖ = |realDeltaBase α β (-lam)|⁻¹ := by
  rw [nablaBase_eq_inv_deltaBase_neg, norm_inv, ← Complex.ofReal_neg, norm_deltaBase_ofReal]

/-- Critical gap threshold `β_c = α / W_0(e^{-1})`. -/
noncomputable def criticalGap (α : ℝ) : ℝ :=
  α / Real.lambertW (Real.exp (-1))

theorem criticalGap_def (α : ℝ) :
    criticalGap α = α / Real.lambertW (Real.exp (-1)) := by rfl

/-- Unique real critical eigenvalue `-(1 / α)(1 + W_0(e^{-1}))` at `β = criticalGap α` for the
delta equation. -/
noncomputable def deltaCritCritical (α : ℝ) : ℝ :=
  -(1 / α) * (1 + Real.lambertW (Real.exp (-1)))

theorem deltaCritCritical_def (α : ℝ) :
    deltaCritCritical α = -(1 / α) * (1 + Real.lambertW (Real.exp (-1))) := by rfl

/-- Lower real critical eigenvalue `λ_{-1} = -1/β + (1/α) W_{-1}(-(α/β) exp(α/β))` in the large-gap
regime `β > criticalGap α` for the delta equation. -/
noncomputable def deltaCritNeg (α β : ℝ) : ℝ :=
  -1 / β + (1 / α) * Real.lambertWNeg (-(α / β) * Real.exp (α / β))

theorem deltaCritNeg_def (α β : ℝ) :
    deltaCritNeg α β = -1 / β + (1 / α) * Real.lambertWNeg (-(α / β) * Real.exp (α / β)) := by rfl

/-- Upper real critical eigenvalue `λ_0 = -1/β + (1/α) W_0(-(α/β) exp(α/β))` in the large-gap
regime `β > criticalGap α` for the delta equation. -/
noncomputable def deltaCritZero (α β : ℝ) : ℝ :=
  -1 / β + (1 / α) * Real.lambertW (-(α / β) * Real.exp (α / β))

theorem deltaCritZero_def (α β : ℝ) :
    deltaCritZero α β = -1 / β + (1 / α) * Real.lambertW (-(α / β) * Real.exp (α / β)) := by rfl

/-- Unique real critical eigenvalue `(1 / α)(1 + W_0(e^{-1}))` at `β = criticalGap α` for the
nabla equation. -/
noncomputable def nablaCritCritical (α : ℝ) : ℝ :=
  (1 / α) * (1 + Real.lambertW (Real.exp (-1)))

theorem nablaCritCritical_def (α : ℝ) :
    nablaCritCritical α = (1 / α) * (1 + Real.lambertW (Real.exp (-1))) := by rfl

/-- Upper real critical eigenvalue `λ̂_{-1} = 1/β - (1/α) W_{-1}(-(α/β) exp(α/β))` in the large-gap
regime `β > criticalGap α` for the nabla equation. -/
noncomputable def nablaCritNeg (α β : ℝ) : ℝ :=
  1 / β - (1 / α) * Real.lambertWNeg (-(α / β) * Real.exp (α / β))

theorem nablaCritNeg_def (α β : ℝ) :
    nablaCritNeg α β = 1 / β - (1 / α) * Real.lambertWNeg (-(α / β) * Real.exp (α / β)) := by rfl

/-- Lower real critical eigenvalue `λ̂_0 = 1/β - (1/α) W_0(-(α/β) exp(α/β))` in the large-gap
regime `β > criticalGap α` for the nabla equation. -/
noncomputable def nablaCritZero (α β : ℝ) : ℝ :=
  1 / β - (1 / α) * Real.lambertW (-(α / β) * Real.exp (α / β))

theorem nablaCritZero_def (α β : ℝ) :
    nablaCritZero α β = 1 / β - (1 / α) * Real.lambertW (-(α / β) * Real.exp (α / β)) := by rfl

theorem nablaCritCritical_eq_neg (α : ℝ) : nablaCritCritical α = -deltaCritCritical α := by
  rw [nablaCritCritical, deltaCritCritical]
  ring

theorem nablaCritNeg_eq_neg (α β : ℝ) : nablaCritNeg α β = -deltaCritNeg α β := by
  rw [nablaCritNeg, deltaCritNeg]
  ring

theorem nablaCritZero_eq_neg (α β : ℝ) : nablaCritZero α β = -deltaCritZero α β := by
  rw [nablaCritZero, deltaCritZero]
  ring

private lemma lambertW_exp_neg_one_pos : 0 < Real.lambertW (Real.exp (-1)) :=
  Real.lambertW_pos (Real.exp_pos (-1))

private lemma neg_exp_neg_one_lt_zero' : -Real.exp (-1) < 0 :=
  neg_lt_zero.mpr (Real.exp_pos (-1))

private lemma shifted_mul_exp_eq {α β lam : ℝ} (hβ : 0 < β) :
    (α * lam + α / β) * Real.exp (α * lam + α / β) =
      ((α / β) * Real.exp (α / β)) * realDeltaBase α β lam := by
  rw [realDeltaBase, Real.exp_add]
  have h1 : α * lam + α / β = (α / β) * (1 + β * lam) := by field_simp [hβ.ne']; ring
  rw [h1]; ring

private lemma realDeltaBase_neg_of_lt_neg_inv {α β lam : ℝ} (hβ : 0 < β) (hlam : lam < -1 / β) :
    realDeltaBase α β lam < 0 := by
  rw [realDeltaBase]
  have h1 : 1 + β * lam < 0 := by have := (lt_div_iff₀' hβ).mp hlam; linarith
  exact mul_neg_of_neg_of_pos h1 (Real.exp_pos _)

private lemma realDeltaBase_pos_of_gt_neg_inv {α β lam : ℝ} (hβ : 0 < β) (hlam : -1 / β < lam) :
    0 < realDeltaBase α β lam := by
  rw [realDeltaBase]
  have h1 : 0 < 1 + β * lam := by have := (div_lt_iff₀' hβ).mp hlam; linarith
  exact mul_pos h1 (Real.exp_pos _)

private lemma realDeltaBase_lt_one_of_mem_Ioo {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ∈ Set.Ioo (-1 / β) 0) :
    0 < realDeltaBase α β lam ∧ realDeltaBase α β lam < 1 := by
  refine ⟨realDeltaBase_pos_of_gt_neg_inv hβ hlam.1, ?_⟩
  rw [realDeltaBase]
  have h1_pos : 0 < 1 + β * lam := by have := (div_lt_iff₀' hβ).mp hlam.1; linarith
  have h1_lt : 1 + β * lam < 1 := by linarith [mul_neg_of_pos_of_neg hβ hlam.2]
  have hexp_lt : Real.exp (α * lam) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hα hlam.2)
  nlinarith [Real.exp_pos (α * lam)]

private lemma realDeltaBase_zero_right (α β : ℝ) : realDeltaBase α β 0 = 1 := by
  simp [realDeltaBase]

private lemma one_lt_realDeltaBase_of_pos {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) :
    1 < realDeltaBase α β lam := by
  rw [realDeltaBase]
  have h1_gt : 1 < 1 + β * lam := by linarith [mul_pos hβ hlam]
  have hexp_gt : 1 < Real.exp (α * lam) := Real.one_lt_exp_iff.mpr (mul_pos hα hlam)
  nlinarith

private lemma realDeltaBase_eq_neg_one_iff_shifted {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    realDeltaBase α β lam = -1 ↔
      (α * lam + α / β) * Real.exp (α * lam + α / β) = -((α / β) * Real.exp (α / β)) := by
  have hc : 0 < (α / β) * Real.exp (α / β) := mul_pos (div_pos hα hβ) (Real.exp_pos _)
  rw [shifted_mul_exp_eq hβ]
  refine ⟨fun h ↦ by rw [h]; ring, fun h ↦ ?_⟩
  have hmul : ((α / β) * Real.exp (α / β)) * (realDeltaBase α β lam + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hc0 | h1
  · exact absurd hc0 hc.ne'
  · linarith

private lemma neg_one_lt_realDeltaBase_iff_shifted {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    -1 < realDeltaBase α β lam ↔
      -((α / β) * Real.exp (α / β)) < (α * lam + α / β) * Real.exp (α * lam + α / β) := by
  have hc : 0 < (α / β) * Real.exp (α / β) := mul_pos (div_pos hα hβ) (Real.exp_pos _)
  rw [shifted_mul_exp_eq hβ]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma realDeltaBase_lt_neg_one_iff_shifted {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    realDeltaBase α β lam < -1 ↔
      (α * lam + α / β) * Real.exp (α * lam + α / β) < -((α / β) * Real.exp (α / β)) := by
  have hc : 0 < (α / β) * Real.exp (α / β) := mul_pos (div_pos hα hβ) (Real.exp_pos _)
  rw [shifted_mul_exp_eq hβ]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma neg_exp_neg_one_le_exp_neg_one : -Real.exp (-1) ≤ Real.exp (-1) := by
  linarith [Real.exp_pos (-1)]

private lemma exp_neg_one_lt_ratio_mul_exp {α β : ℝ} (hβ : 0 < β) (hgap : β < criticalGap α) :
    Real.exp (-1) < (α / β) * Real.exp (α / β) := by
  set w₀ := Real.lambertW (Real.exp (-1))
  have hw₀_pos : 0 < w₀ := lambertW_exp_neg_one_pos
  have hw₀_eq : w₀ * Real.exp w₀ = Real.exp (-1) :=
    Real.lambertW_mul_exp neg_exp_neg_one_le_exp_neg_one
  have hratio_gt : w₀ < α / β := by
    rw [criticalGap] at hgap
    exact (lt_div_iff₀' hβ).mpr ((lt_div_iff₀ hw₀_pos).mp hgap)
  calc Real.exp (-1) = w₀ * Real.exp w₀ := hw₀_eq.symm
    _ < (α / β) * Real.exp (α / β) :=
      mul_lt_mul'' hratio_gt (Real.exp_lt_exp.mpr hratio_gt) hw₀_pos.le (Real.exp_pos _).le

private lemma ratio_mul_exp_eq_exp_neg_one {α : ℝ} (hα : 0 < α) :
    (α / criticalGap α) * Real.exp (α / criticalGap α) = Real.exp (-1) := by
  have hw₀_pos : 0 < Real.lambertW (Real.exp (-1)) := lambertW_exp_neg_one_pos
  have hratio : α / criticalGap α = Real.lambertW (Real.exp (-1)) := by
    rw [criticalGap]; field_simp [hα.ne', hw₀_pos.ne']
  rw [hratio]; exact Real.lambertW_mul_exp neg_exp_neg_one_le_exp_neg_one

private lemma ratio_mul_exp_lt_exp_neg_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) :
    (α / β) * Real.exp (α / β) < Real.exp (-1) := by
  set w₀ := Real.lambertW (Real.exp (-1))
  have hw₀_pos : 0 < w₀ := lambertW_exp_neg_one_pos
  have hw₀_eq : w₀ * Real.exp w₀ = Real.exp (-1) :=
    Real.lambertW_mul_exp neg_exp_neg_one_le_exp_neg_one
  have hratio_lt : α / β < w₀ := by
    rw [criticalGap] at hgap
    exact (div_lt_iff₀' hβ).mpr ((div_lt_iff₀ hw₀_pos).mp hgap)
  calc (α / β) * Real.exp (α / β) < w₀ * Real.exp w₀ :=
        mul_lt_mul'' hratio_lt (Real.exp_lt_exp.mpr hratio_lt)
          (div_pos hα hβ).le (Real.exp_pos _).le
    _ = Real.exp (-1) := hw₀_eq

/-- In the small-gap regime `0 < β < criticalGap α`, `-1 < realDeltaBase α β lam < 0` holds for
every `lam < -1 / β`. -/
theorem neg_one_lt_realDeltaBase_of_lt_criticalGap {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : β < criticalGap α) (hlam : lam < -1 / β) :
    -1 < realDeltaBase α β lam ∧ realDeltaBase α β lam < 0 := by
  refine ⟨?_, realDeltaBase_neg_of_lt_neg_inv hβ hlam⟩
  rw [neg_one_lt_realDeltaBase_iff_shifted hα hβ]
  have h1 := exp_neg_one_lt_ratio_mul_exp hβ hgap
  have h2 := Real.neg_exp_neg_one_le_mul_exp (α * lam + α / β)
  linarith

/-- At the critical gap `β = criticalGap α`, `deltaCritCritical α < -1 / β`. -/
theorem deltaCritCritical_lt_neg_inv {α : ℝ} (hα : 0 < α) :
    deltaCritCritical α < -1 / criticalGap α := by
  have hw₀_pos : 0 < Real.lambertW (Real.exp (-1)) := lambertW_exp_neg_one_pos
  rw [deltaCritCritical, criticalGap]
  have h1 : -1 / (α / Real.lambertW (Real.exp (-1))) =
      -(1 / α) * Real.lambertW (Real.exp (-1)) := by field_simp [hα.ne', hw₀_pos.ne']
  rw [h1]
  have hinv : 0 < 1 / α := one_div_pos.mpr hα
  nlinarith

/-- At the critical gap `β = criticalGap α`, `realDeltaBase` equals `-1` at
`deltaCritCritical α`. -/
theorem realDeltaBase_deltaCritCritical {α : ℝ} (hα : 0 < α) :
    realDeltaBase α (criticalGap α) (deltaCritCritical α) = -1 := by
  have hw₀_pos : 0 < Real.lambertW (Real.exp (-1)) := lambertW_exp_neg_one_pos
  have hβ : 0 < criticalGap α := div_pos hα hw₀_pos
  rw [realDeltaBase_eq_neg_one_iff_shifted hα hβ, ratio_mul_exp_eq_exp_neg_one hα]
  have hshift : α * deltaCritCritical α + α / criticalGap α = -1 := by
    rw [deltaCritCritical, criticalGap]; field_simp [hα.ne', hw₀_pos.ne']; ring
  rw [hshift]; simp

/-- At the critical gap `β = criticalGap α`, `-1 < realDeltaBase` holds on `(-∞, -1/β)` away from
`deltaCritCritical α`. -/
theorem neg_one_lt_realDeltaBase_of_eq_criticalGap {α lam : ℝ} (hα : 0 < α)
    (hlam : lam < -1 / criticalGap α) (hne : lam ≠ deltaCritCritical α) :
    -1 < realDeltaBase α (criticalGap α) lam ∧ realDeltaBase α (criticalGap α) lam < 0 := by
  have hw₀_pos : 0 < Real.lambertW (Real.exp (-1)) := lambertW_exp_neg_one_pos
  have hβ : 0 < criticalGap α := div_pos hα hw₀_pos
  refine ⟨?_, realDeltaBase_neg_of_lt_neg_inv hβ hlam⟩
  rw [neg_one_lt_realDeltaBase_iff_shifted hα hβ, ratio_mul_exp_eq_exp_neg_one hα]
  refine lt_of_le_of_ne (Real.neg_exp_neg_one_le_mul_exp _) fun heq ↦ hne ?_
  have hw := (Real.mul_exp_eq_neg_exp_neg_one_iff _).mp heq.symm
  rw [deltaCritCritical]
  rw [criticalGap] at hw
  have hdiv : α / (α / Real.lambertW (Real.exp (-1))) = Real.lambertW (Real.exp (-1)) := by
    field_simp [hα.ne', hw₀_pos.ne']
  have h1 : α * lam = -(1 + Real.lambertW (Real.exp (-1))) := by linarith
  calc lam = (α * lam) / α := by field_simp [hα.ne']
    _ = -(1 + Real.lambertW (Real.exp (-1))) / α := by rw [h1]
    _ = -(1 / α) * (1 + Real.lambertW (Real.exp (-1))) := by ring

private lemma neg_ratio_mul_exp_mem_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) :
    -Real.exp (-1) < -((α / β) * Real.exp (α / β)) ∧ -((α / β) * Real.exp (α / β)) < 0 := by
  have hlt := ratio_mul_exp_lt_exp_neg_one hα hβ hgap
  have hpos : 0 < (α / β) * Real.exp (α / β) := mul_pos (div_pos hα hβ) (Real.exp_pos _)
  exact ⟨by linarith, by linarith⟩

/-- In the large-gap regime `criticalGap α < β`, `deltaCritNeg α β < deltaCritZero α β`. -/
theorem deltaCritNeg_lt_deltaCritZero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) :
    deltaCritNeg α β < deltaCritZero α β := by
  obtain ⟨hc1, hc2⟩ := neg_ratio_mul_exp_mem_Ioo hα hβ hgap
  rw [deltaCritNeg, deltaCritZero]
  have hW : Real.lambertWNeg (-((α / β) * Real.exp (α / β))) <
      Real.lambertW (-((α / β) * Real.exp (α / β))) := Real.lambertWNeg_lt_lambertW hc1 hc2
  have hrew : -(α / β) * Real.exp (α / β) = -((α / β) * Real.exp (α / β)) := by ring
  rw [hrew]
  have hinv : 0 < 1 / α := one_div_pos.mpr hα
  nlinarith

/-- In the large-gap regime `criticalGap α < β`, `deltaCritZero α β < -1 / β`. -/
theorem deltaCritZero_lt_neg_inv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) :
    deltaCritZero α β < -1 / β := by
  obtain ⟨hc1, hc2⟩ := neg_ratio_mul_exp_mem_Ioo hα hβ hgap
  rw [deltaCritZero]
  have hrew : -(α / β) * Real.exp (α / β) = -((α / β) * Real.exp (α / β)) := by ring
  rw [hrew]
  have hW_neg : Real.lambertW (-((α / β) * Real.exp (α / β))) < 0 := by
    by_contra hge; push Not at hge
    have := (Real.lambertW_nonneg_iff hc1.le).mp hge; linarith
  have hinv : 0 < 1 / α := one_div_pos.mpr hα
  nlinarith

/-- In the large-gap regime `criticalGap α < β`, `realDeltaBase α β (deltaCritNeg α β) = -1`. -/
theorem realDeltaBase_deltaCritNeg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) :
    realDeltaBase α β (deltaCritNeg α β) = -1 := by
  obtain ⟨hc1, hc2⟩ := neg_ratio_mul_exp_mem_Ioo hα hβ hgap
  rw [realDeltaBase_eq_neg_one_iff_shifted hα hβ]
  have hshift : α * deltaCritNeg α β + α / β =
      Real.lambertWNeg (-((α / β) * Real.exp (α / β))) := by
    rw [deltaCritNeg]
    have hrew : -(α / β) * Real.exp (α / β) = -((α / β) * Real.exp (α / β)) := by ring
    rw [hrew]; field_simp [hα.ne', hβ.ne']; ring
  rw [hshift]; exact Real.lambertWNeg_mul_exp hc1.le hc2

/-- In the large-gap regime `criticalGap α < β`, `realDeltaBase α β (deltaCritZero α β) = -1`. -/
theorem realDeltaBase_deltaCritZero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) :
    realDeltaBase α β (deltaCritZero α β) = -1 := by
  obtain ⟨hc1, _⟩ := neg_ratio_mul_exp_mem_Ioo hα hβ hgap
  rw [realDeltaBase_eq_neg_one_iff_shifted hα hβ]
  have hshift : α * deltaCritZero α β + α / β =
      Real.lambertW (-((α / β) * Real.exp (α / β))) := by
    rw [deltaCritZero]
    have hrew : -(α / β) * Real.exp (α / β) = -((α / β) * Real.exp (α / β)) := by ring
    rw [hrew]; field_simp [hα.ne', hβ.ne']; ring
  rw [hshift]; exact Real.lambertW_mul_exp hc1.le

private lemma shift_lt_iff_lt_crit {α β lam w : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    α * lam + α / β < w ↔ lam < -1 / β + (1 / α) * w := by
  have h1 : α * (-1 / β + (1 / α) * w) = -(α / β) + w := by field_simp [hα.ne', hβ.ne']
  constructor
  · intro h; refine lt_of_mul_lt_mul_left ?_ hα.le; linarith
  · intro h; have := mul_lt_mul_of_pos_left h hα; linarith

private lemma crit_lt_iff_lt_shift {α β lam w : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    w < α * lam + α / β ↔ -1 / β + (1 / α) * w < lam := by
  have h1 : α * (-1 / β + (1 / α) * w) = -(α / β) + w := by field_simp [hα.ne', hβ.ne']
  constructor
  · intro h; refine lt_of_mul_lt_mul_left ?_ hα.le; linarith
  · intro h; have := mul_lt_mul_of_pos_left h hα; linarith

/-- In the large-gap regime `criticalGap α < β`, `-1 < realDeltaBase α β lam < 0` on
`(-∞, deltaCritNeg α β)`. -/
theorem neg_one_lt_realDeltaBase_of_lt_deltaCritNeg {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) (hlam : lam < deltaCritNeg α β) :
    -1 < realDeltaBase α β lam ∧ realDeltaBase α β lam < 0 := by
  have hlt_inv : lam < -1 / β := hlam.trans
    ((deltaCritNeg_lt_deltaCritZero hα hβ hgap).trans (deltaCritZero_lt_neg_inv hα hβ hgap))
  refine ⟨?_, realDeltaBase_neg_of_lt_neg_inv hβ hlt_inv⟩
  rw [neg_one_lt_realDeltaBase_iff_shifted hα hβ]
  obtain ⟨hc1, hc2⟩ := neg_ratio_mul_exp_mem_Ioo hα hβ hgap
  set c := -((α / β) * Real.exp (α / β))
  have hw_lt : α * lam + α / β < Real.lambertWNeg c := by
    rw [deltaCritNeg] at hlam
    have hrew : -(α / β) * Real.exp (α / β) = c := by dsimp [c]; ring
    exact (shift_lt_iff_lt_crit hα hβ).mpr (hrew ▸ hlam)
  have hW_le : Real.lambertWNeg c ≤ -1 := Real.lambertWNeg_le_neg_one hc1.le hc2
  have hw_le : α * lam + α / β ≤ -1 := hw_lt.le.trans hW_le
  by_contra hle; push Not at hle
  have hm1 : (α * lam + α / β) * Real.exp (α * lam + α / β) ∈ Set.Ico (-Real.exp (-1)) 0 :=
    ⟨Real.neg_exp_neg_one_le_mul_exp _, mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)⟩
  have hanti := Real.lambertWNeg_antiOn hm1 ⟨hc1.le, hc2⟩ hle
  rw [Real.lambertWNeg_mul_exp_self hw_le] at hanti
  linarith

/-- In the large-gap regime `criticalGap α < β`, `-1 < realDeltaBase α β lam < 0` on
`(deltaCritZero α β, -1 / β)`. -/
theorem neg_one_lt_realDeltaBase_of_mem_Ioo_deltaCritZero {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) (hlam : lam ∈ Set.Ioo (deltaCritZero α β) (-1 / β)) :
    -1 < realDeltaBase α β lam ∧ realDeltaBase α β lam < 0 := by
  refine ⟨?_, realDeltaBase_neg_of_lt_neg_inv hβ hlam.2⟩
  rw [neg_one_lt_realDeltaBase_iff_shifted hα hβ]
  obtain ⟨hc1, _⟩ := neg_ratio_mul_exp_mem_Ioo hα hβ hgap
  set c := -((α / β) * Real.exp (α / β))
  have hw_gt : Real.lambertW c < α * lam + α / β := by
    have h0 := hlam.1; rw [deltaCritZero] at h0
    have hrew : -(α / β) * Real.exp (α / β) = c := by dsimp [c]; ring
    exact (crit_lt_iff_lt_shift hα hβ).mpr (hrew ▸ h0)
  have hW_ge : -1 ≤ Real.lambertW c := Real.lambertW_ge_neg_one hc1.le
  by_contra hle; push Not at hle
  have hle' := (Real.le_lambertW_iff hc1.le (hW_ge.trans hw_gt.le)).mpr hle
  linarith

/-- In the large-gap regime `criticalGap α < β`, `realDeltaBase α β lam < -1` on
`(deltaCritNeg α β, deltaCritZero α β)`. -/
theorem realDeltaBase_lt_neg_one_of_mem_Ioo {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) (hlam : lam ∈ Set.Ioo (deltaCritNeg α β) (deltaCritZero α β)) :
    realDeltaBase α β lam < -1 := by
  rw [realDeltaBase_lt_neg_one_iff_shifted hα hβ]
  obtain ⟨hc1, hc2⟩ := neg_ratio_mul_exp_mem_Ioo hα hβ hgap
  set c := -((α / β) * Real.exp (α / β))
  have hw_gt : Real.lambertWNeg c < α * lam + α / β := by
    have h0 := hlam.1; rw [deltaCritNeg] at h0
    have hrew : -(α / β) * Real.exp (α / β) = c := by dsimp [c]; ring
    exact (crit_lt_iff_lt_shift hα hβ).mpr (hrew ▸ h0)
  have hw_lt : α * lam + α / β < Real.lambertW c := by
    have h0 := hlam.2; rw [deltaCritZero] at h0
    have hrew : -(α / β) * Real.exp (α / β) = c := by dsimp [c]; ring
    exact (shift_lt_iff_lt_crit hα hβ).mpr (hrew ▸ h0)
  rcases le_or_gt (α * lam + α / β) (-1) with hw_le | hw_ge
  · have hW_le : Real.lambertWNeg c ≤ -1 := Real.lambertWNeg_le_neg_one hc1.le hc2
    by_contra hge; push Not at hge
    have hm1 : (α * lam + α / β) * Real.exp (α * lam + α / β) ∈ Set.Ico (-Real.exp (-1)) 0 :=
      ⟨Real.neg_exp_neg_one_le_mul_exp _, mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)⟩
    have hanti := Real.lambertWNeg_antiOn ⟨hc1.le, hc2⟩ hm1 hge
    rw [Real.lambertWNeg_mul_exp_self hw_le] at hanti
    linarith
  · by_contra hge; push Not at hge
    have hle_W := (Real.lambertW_le_iff hc1.le hw_ge.le).mpr hge
    linarith

/-! ### 2. Theorem 2.1, Example 2.2, and Remark 2.3 (Delta Equation) -/

private lemma isDeltaAsymptoticallyStable_ofReal_of_Ioo {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h1 : -1 < realDeltaBase α β lam) (h2 : realDeltaBase α β lam < 1) :
    IsDeltaAsymptoticallyStable α β (lam : ℂ) := by
  rw [isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one hα hβ, norm_deltaBase_ofReal, abs_lt]
  exact ⟨h1, h2⟩

private lemma isDeltaStable_ofReal_of_abs_eq_one {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : |realDeltaBase α β lam| = 1) :
    IsDeltaStable α β (lam : ℂ) := by
  rw [isDeltaStable_iff_norm_deltaBase_le_one hα hβ, norm_deltaBase_ofReal, h]

private lemma isDeltaUnstable_ofReal_of_one_lt_abs {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : 1 < |realDeltaBase α β lam|) :
    IsDeltaUnstable α β (lam : ℂ) := by
  rw [isDeltaUnstable_iff_one_lt_norm_deltaBase hα hβ, norm_deltaBase_ofReal]
  exact h

/-- Theorem 2.1(i): stability trichotomy for the delta equation
`x^Δ(t) = λ x(t)` in the small-gap regime `0 < β < α / W_0(e^{-1})`. -/
theorem theorem_2_1_small_gap {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : β < criticalGap α) :
    (lam ∈ Set.Iio (-1 / β) ∪ Set.Ioo (-1 / β) 0 →
      IsDeltaAsymptoticallyStable α β (lam : ℂ)) ∧
    (lam = 0 → IsDeltaStable α β (lam : ℂ)) ∧
    (0 < lam → IsDeltaUnstable α β (lam : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (hlt | hmem)
    · obtain ⟨h1, h2⟩ := neg_one_lt_realDeltaBase_of_lt_criticalGap hα hβ hgap hlt
      exact isDeltaAsymptoticallyStable_ofReal_of_Ioo hα hβ h1 (by linarith)
    · obtain ⟨h1, h2⟩ := realDeltaBase_lt_one_of_mem_Ioo hα hβ hmem
      exact isDeltaAsymptoticallyStable_ofReal_of_Ioo hα hβ (by linarith) h2
  · rintro rfl
    exact isDeltaStable_ofReal_of_abs_eq_one hα hβ (by rw [realDeltaBase_zero_right, abs_one])
  · intro hpos
    exact isDeltaUnstable_ofReal_of_one_lt_abs hα hβ
      ((one_lt_realDeltaBase_of_pos hα hβ hpos).trans_le (le_abs_self _))

/-- Theorem 2.1(ii): stability trichotomy for the delta equation
`x^Δ(t) = λ x(t)` at the critical gap `β = α / W_0(e^{-1})`. -/
theorem theorem_2_1_critical_gap {α β lam : ℝ} (hα : 0 < α) (hβ_eq : β = criticalGap α) :
    realDeltaBase α β (deltaCritCritical α) = -1 ∧
    (lam ∈ Set.Iio (deltaCritCritical α) ∪
        Set.Ioo (deltaCritCritical α) (-Real.lambertW (Real.exp (-1)) / α) ∪
        Set.Ioo (-Real.lambertW (Real.exp (-1)) / α) 0 →
      IsDeltaAsymptoticallyStable α β (lam : ℂ)) ∧
    (lam = deltaCritCritical α ∨ lam = 0 → IsDeltaStable α β (lam : ℂ)) ∧
    (0 < lam → IsDeltaUnstable α β (lam : ℂ)) := by
  subst hβ_eq
  have hw₀_pos : 0 < Real.lambertW (Real.exp (-1)) := lambertW_exp_neg_one_pos
  have hβ : 0 < criticalGap α := div_pos hα hw₀_pos
  have hinv_eq : -Real.lambertW (Real.exp (-1)) / α = -1 / criticalGap α := by
    rw [criticalGap]; field_simp [hα.ne', hw₀_pos.ne']
  refine ⟨realDeltaBase_deltaCritCritical hα, ?_, ?_, ?_⟩
  · rintro ((h1 | h2) | h3)
    · have hlt_inv : lam < -1 / criticalGap α := h1.trans (deltaCritCritical_lt_neg_inv hα)
      obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_eq_criticalGap hα hlt_inv h1.ne
      exact isDeltaAsymptoticallyStable_ofReal_of_Ioo hα hβ ha (by linarith)
    · have h2' : lam ∈ Set.Ioo (deltaCritCritical α) (-1 / criticalGap α) := hinv_eq ▸ h2
      obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_eq_criticalGap hα h2'.2 h2'.1.ne'
      exact isDeltaAsymptoticallyStable_ofReal_of_Ioo hα hβ ha (by linarith)
    · obtain ⟨ha, hb⟩ := realDeltaBase_lt_one_of_mem_Ioo hα hβ (hinv_eq ▸ h3)
      exact isDeltaAsymptoticallyStable_ofReal_of_Ioo hα hβ (by linarith) hb
  · rintro (rfl | rfl)
    · exact isDeltaStable_ofReal_of_abs_eq_one hα hβ
        (by rw [realDeltaBase_deltaCritCritical hα, abs_neg, abs_one])
    · exact isDeltaStable_ofReal_of_abs_eq_one hα hβ (by rw [realDeltaBase_zero_right, abs_one])
  · intro hpos
    exact isDeltaUnstable_ofReal_of_one_lt_abs hα hβ
      ((one_lt_realDeltaBase_of_pos hα hβ hpos).trans_le (le_abs_self _))

/-- Theorem 2.1(iii): stability trichotomy for the delta equation
`x^Δ(t) = λ x(t)` in the large-gap regime `β > α / W_0(e^{-1})`. -/
theorem theorem_2_1_large_gap {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) :
    (realDeltaBase α β (deltaCritNeg α β) = -1 ∧ realDeltaBase α β (deltaCritZero α β) = -1) ∧
    (lam ∈ Set.Iio (deltaCritNeg α β) ∪ Set.Ioo (deltaCritZero α β) (-1 / β) ∪
        Set.Ioo (-1 / β) 0 →
      IsDeltaAsymptoticallyStable α β (lam : ℂ)) ∧
    (lam = deltaCritNeg α β ∨ lam = deltaCritZero α β ∨ lam = 0 →
      IsDeltaStable α β (lam : ℂ)) ∧
    (lam ∈ Set.Ioo (deltaCritNeg α β) (deltaCritZero α β) ∪ Set.Ioi 0 →
      IsDeltaUnstable α β (lam : ℂ)) := by
  refine ⟨⟨realDeltaBase_deltaCritNeg hα hβ hgap, realDeltaBase_deltaCritZero hα hβ hgap⟩,
    ?_, ?_, ?_⟩
  · rintro ((h1 | h2) | h3)
    · obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_lt_deltaCritNeg hα hβ hgap h1
      exact isDeltaAsymptoticallyStable_ofReal_of_Ioo hα hβ ha (by linarith)
    · obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_mem_Ioo_deltaCritZero hα hβ hgap h2
      exact isDeltaAsymptoticallyStable_ofReal_of_Ioo hα hβ ha (by linarith)
    · obtain ⟨ha, hb⟩ := realDeltaBase_lt_one_of_mem_Ioo hα hβ h3
      exact isDeltaAsymptoticallyStable_ofReal_of_Ioo hα hβ (by linarith) hb
  · rintro (rfl | rfl | rfl)
    · exact isDeltaStable_ofReal_of_abs_eq_one hα hβ
        (by rw [realDeltaBase_deltaCritNeg hα hβ hgap, abs_neg, abs_one])
    · exact isDeltaStable_ofReal_of_abs_eq_one hα hβ
        (by rw [realDeltaBase_deltaCritZero hα hβ hgap, abs_neg, abs_one])
    · exact isDeltaStable_ofReal_of_abs_eq_one hα hβ (by rw [realDeltaBase_zero_right, abs_one])
  · rintro (hmem | hpos)
    · have hlt := realDeltaBase_lt_neg_one_of_mem_Ioo hα hβ hgap hmem
      refine isDeltaUnstable_ofReal_of_one_lt_abs hα hβ ?_
      rw [abs_of_neg (by linarith)]; linarith
    · exact isDeltaUnstable_ofReal_of_one_lt_abs hα hβ
        ((one_lt_realDeltaBase_of_pos hα hβ hpos).trans_le (le_abs_self _))

private lemma exp_lt_of_taylor (x B : ℝ) (n : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 0 < n)
    (hnum : (∑ m ∈ Finset.range n, x ^ m / m.factorial) +
      x ^ n * (n + 1) / (Nat.factorial n * n) < B) :
    Real.exp x < B :=
  (Real.exp_bound' hx0 hx1 hn).trans_lt hnum

private lemma lt_exp_of_taylor (x B : ℝ) (n : ℕ) (hx0 : 0 ≤ x)
    (hnum : B < ∑ m ∈ Finset.range n, x ^ m / m.factorial) :
    B < Real.exp x :=
  hnum.trans_le (Real.sum_le_exp_of_nonneg hx0 n)

private lemma lt_lambertW_of_mul_exp_lt {c a : ℝ} (hc : -Real.exp (-1) ≤ c) (ha : -1 ≤ a)
    (hlt : a * Real.exp a < c) : a < Real.lambertW c := by
  by_contra hle; push Not at hle
  have h := (Real.lambertW_le_iff hc ha).mp hle
  linarith

private lemma lambertW_lt_of_lt_mul_exp {c b : ℝ} (hc : -Real.exp (-1) ≤ c) (hb : -1 ≤ b)
    (hlt : c < b * Real.exp b) : Real.lambertW c < b := by
  by_contra hge; push Not at hge
  have h := (Real.le_lambertW_iff hc hb).mp hge
  linarith

private lemma lt_lambertWNeg_of_lt_mul_exp {c a : ℝ} (hc1 : -Real.exp (-1) ≤ c) (hc2 : c < 0)
    (ha : a ≤ -1) (hlt : c < a * Real.exp a) : a < Real.lambertWNeg c := by
  have hm1 : c ∈ Set.Ico (-Real.exp (-1)) 0 := ⟨hc1, hc2⟩
  have hm2 : a * Real.exp a ∈ Set.Ico (-Real.exp (-1)) 0 :=
    ⟨Real.neg_exp_neg_one_le_mul_exp _, mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos a)⟩
  have hle := Real.lambertWNeg_antiOn hm1 hm2 hlt.le
  rw [Real.lambertWNeg_mul_exp_self ha] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmul := Real.lambertWNeg_mul_exp hc1 hc2
  rw [← heq] at hmul; linarith

private lemma lambertWNeg_lt_of_mul_exp_lt {c b : ℝ} (hc1 : -Real.exp (-1) ≤ c) (hc2 : c < 0)
    (hb : b ≤ -1) (hlt : b * Real.exp b < c) : Real.lambertWNeg c < b := by
  have hm1 : b * Real.exp b ∈ Set.Ico (-Real.exp (-1)) 0 :=
    ⟨Real.neg_exp_neg_one_le_mul_exp _, mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos b)⟩
  have hm2 : c ∈ Set.Ico (-Real.exp (-1)) 0 := ⟨hc1, hc2⟩
  have hle := Real.lambertWNeg_antiOn hm1 hm2 hlt.le
  rw [Real.lambertWNeg_mul_exp_self hb] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmul := Real.lambertWNeg_mul_exp hc1 hc2
  rw [heq] at hmul; linarith

private lemma lambertW_exp_neg_one_tight_Ioo :
    Real.lambertW (Real.exp (-1)) ∈ Set.Ioo (0.278464 : ℝ) 0.278465 := by
  have hexp_ge : -Real.exp (-1) ≤ Real.exp (-1) := neg_exp_neg_one_le_exp_neg_one
  refine ⟨lt_lambertW_of_mul_exp_lt hexp_ge (by norm_num) ?_,
    lambertW_lt_of_lt_mul_exp hexp_ge (by norm_num) ?_⟩
  · have hexp : Real.exp (0.278464 : ℝ) < 1.3210992 :=
      exp_lt_of_taylor 0.278464 1.3210992 7 (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial_succ, Nat.factorial_zero]; norm_num)
    have h2 := Real.exp_neg_one_gt_d9
    nlinarith [Real.exp_pos (0.278464 : ℝ)]
  · have hexp : (1.3210996 : ℝ) < Real.exp (0.278465 : ℝ) :=
      lt_exp_of_taylor 0.278465 1.3210996 6 (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial_succ, Nat.factorial_zero]; norm_num)
    have h2 := Real.exp_neg_one_lt_d9
    nlinarith [Real.exp_pos (0.278465 : ℝ)]

/-- Verified numerical enclosure `W_0(e^{-1}) ∈ (0.27846, 0.27847)`. -/
theorem lambertW_exp_neg_one_mem_Ioo :
    Real.lambertW (Real.exp (-1)) ∈ Set.Ioo (0.27846 : ℝ) 0.27847 := by
  obtain ⟨h1, h2⟩ := lambertW_exp_neg_one_tight_Ioo
  exact ⟨by linarith, by linarith⟩

/-- Example 2.2: worked large-gap instantiation `β = 2 α / W_0(e^{-1})`, establishing
`criticalGap α < β`, verified rational enclosures for `-1 / β`, `λ_{-1}`, and `λ_0`, and the
resulting stability trichotomy from Theorem 2.1(iii). -/
theorem example_2_2 {α β lam : ℝ} (hα : 0 < α)
    (hβ_eq : β = 2 * α / Real.lambertW (Real.exp (-1))) :
    criticalGap α < β ∧
    (-1 / β ∈ Set.Ioo (-0.13924 / α) (-0.13923 / α)) ∧
    (deltaCritNeg α β ∈ Set.Ioo (-3.03480 / α) (-3.03478 / α)) ∧
    (deltaCritZero α β ∈ Set.Ioo (-0.33360 / α) (-0.33359 / α)) ∧
    (lam ∈ Set.Iio (deltaCritNeg α β) ∪ Set.Ioo (deltaCritZero α β) (-1 / β) ∪
        Set.Ioo (-1 / β) 0 →
      IsDeltaAsymptoticallyStable α β (lam : ℂ)) ∧
    (lam = deltaCritNeg α β ∨ lam = deltaCritZero α β ∨ lam = 0 →
      IsDeltaStable α β (lam : ℂ)) ∧
    (lam ∈ Set.Ioo (deltaCritNeg α β) (deltaCritZero α β) ∪ Set.Ioi 0 →
      IsDeltaUnstable α β (lam : ℂ)) := by
  have hw₀_pos : 0 < Real.lambertW (Real.exp (-1)) := lambertW_exp_neg_one_pos
  have hβ : 0 < β := by rw [hβ_eq]; positivity
  have hgap : criticalGap α < β := by
    rw [criticalGap, hβ_eq]
    have hpos : 0 < α / Real.lambertW (Real.exp (-1)) := div_pos hα hw₀_pos
    have : 2 * α / Real.lambertW (Real.exp (-1)) = 2 * (α / Real.lambertW (Real.exp (-1))) := by
      ring
    linarith
  obtain ⟨hw₀_lo, hw₀_hi⟩ := lambertW_exp_neg_one_tight_Ioo
  set u := α / β
  have hu_eq : u = Real.lambertW (Real.exp (-1)) / 2 := by
    dsimp [u]; rw [hβ_eq]; field_simp [hα.ne', hw₀_pos.ne']
  have hu_lo : (0.139232 : ℝ) < u := by linarith
  have hu_hi : u < 0.1392325 := by linarith
  have hinv_mem : -1 / β ∈ Set.Ioo (-0.13924 / α) (-0.13923 / α) := by
    have hinv_eq : -1 / β = -u / α := by dsimp [u]; field_simp [hα.ne', hβ.ne']
    rw [hinv_eq]
    exact ⟨div_lt_div_of_pos_right (by linarith) hα, div_lt_div_of_pos_right (by linarith) hα⟩
  set c := -(u * Real.exp u)
  have hc_lo : (-0.1600328 : ℝ) < c := by
    have hexp_u : Real.exp u ≤ Real.exp (0.1392325 : ℝ) := Real.exp_le_exp.mpr hu_hi.le
    have hexp_b : Real.exp (0.1392325 : ℝ) < 1.149392 :=
      exp_lt_of_taylor 0.1392325 1.149392 5 (by norm_num) (by norm_num) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial_succ, Nat.factorial_zero]; norm_num)
    dsimp [c]; nlinarith [Real.exp_pos u]
  have hc_hi : c < -0.1600318 := by
    have hexp_u : Real.exp (0.139232 : ℝ) ≤ Real.exp u := Real.exp_le_exp.mpr hu_lo.le
    have hexp_b : (1.149390 : ℝ) < Real.exp (0.139232 : ℝ) :=
      lt_exp_of_taylor 0.139232 1.149390 5 (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial_succ, Nat.factorial_zero]; norm_num)
    have hprod : (0.139232 : ℝ) * 1.149390 < u * Real.exp u :=
      mul_lt_mul'' hu_lo (hexp_b.trans_le hexp_u) (by norm_num) (by norm_num)
    dsimp [c]; linarith
  obtain ⟨hc_exp1, hc_exp2⟩ := neg_ratio_mul_exp_mem_Ioo hα hβ hgap
  have hc_def : c = -((α / β) * Real.exp (α / β)) := rfl
  have hW0_lo : (-0.194367 : ℝ) < Real.lambertW c := by
    refine lt_lambertW_of_mul_exp_lt (hc_def ▸ hc_exp1.le) (by norm_num) ?_
    have hexp_b : Real.exp (0.194367 : ℝ) < 1.214543 :=
      exp_lt_of_taylor 0.194367 1.214543 5 (by norm_num) (by norm_num) (by norm_num) (by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have hmul := mul_lt_mul'' (show -c < (0.1600328 : ℝ) by linarith) hexp_b
      (by linarith [hc_exp2]) (Real.exp_pos _).le
    rw [neg_mul] at hmul; linarith [show (0.1600328 : ℝ) * 1.214543 < 0.194367 by norm_num]
  have hW0_hi : Real.lambertW c < -0.194364 := by
    refine lambertW_lt_of_lt_mul_exp (hc_def ▸ hc_exp1.le) (by norm_num) ?_
    have hexp_b : (1.214538 : ℝ) < Real.exp (0.194364 : ℝ) :=
      lt_exp_of_taylor 0.194364 1.214538 6 (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial_succ, Nat.factorial_zero]; norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    have hmul := mul_lt_mul'' (show (0.1600318 : ℝ) < -c by linarith) hexp_b
      (by norm_num) (by norm_num)
    rw [neg_mul] at hmul; linarith [show (0.194364 : ℝ) < 0.1600318 * 1.214538 by norm_num]
  have hWm1_lo : (-2.895567 : ℝ) < Real.lambertWNeg c := by
    refine lt_lambertWNeg_of_lt_mul_exp (hc_def ▸ hc_exp1.le) (hc_def ▸ hc_exp2) (by norm_num) ?_
    have hexp_q : (2.0624441 : ℝ) < Real.exp (0.72389175 : ℝ) :=
      lt_exp_of_taylor 0.72389175 2.0624441 10 (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial_succ, Nat.factorial_zero]; norm_num)
    have hexp_lo : (18.09375 : ℝ) < Real.exp (2.895567 : ℝ) := by
      have hpow : Real.exp (2.895567 : ℝ) = ((Real.exp (0.72389175 : ℝ)) ^ 2) ^ 2 := by
        rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have hsq : (2.0624441 : ℝ) ^ 2 < (Real.exp (0.72389175 : ℝ)) ^ 2 := by
        nlinarith [Real.exp_pos (0.72389175 : ℝ)]
      rw [hpow]; nlinarith [sq_nonneg (2.0624441 : ℝ),
        show (18.09375 : ℝ) < ((2.0624441 : ℝ) ^ 2) ^ 2 by norm_num]
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    have hmul := mul_lt_mul'' (show (0.1600318 : ℝ) < -c by linarith) hexp_lo
      (by norm_num) (by norm_num)
    rw [neg_mul] at hmul; linarith [show (2.895567 : ℝ) < 0.1600318 * 18.09375 by norm_num]
  have hWm1_hi : Real.lambertWNeg c < -2.895549 := by
    refine lambertWNeg_lt_of_mul_exp_lt (hc_def ▸ hc_exp1.le) (hc_def ▸ hc_exp2) (by norm_num) ?_
    have hexp_q : Real.exp (0.72388725 : ℝ) < 2.0624350 :=
      exp_lt_of_taylor 0.72388725 2.0624350 9 (by norm_num) (by norm_num) (by norm_num) (by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
    have hexp_hi : Real.exp (2.895549 : ℝ) < 18.09344 := by
      have hpow : Real.exp (2.895549 : ℝ) = ((Real.exp (0.72388725 : ℝ)) ^ 2) ^ 2 := by
        rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have hsq : (Real.exp (0.72388725 : ℝ)) ^ 2 < (2.0624350 : ℝ) ^ 2 := by
        nlinarith [Real.exp_pos (0.72388725 : ℝ)]
      rw [hpow]; nlinarith [sq_nonneg (Real.exp (0.72388725 : ℝ))]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have hmul := mul_lt_mul'' (show -c < (0.1600328 : ℝ) by linarith) hexp_hi
      (by linarith [hc_exp2]) (Real.exp_pos _).le
    rw [neg_mul] at hmul; linarith [show (0.1600328 : ℝ) * 18.09344 < 2.895549 by norm_num]
  have hrew : -(α / β) * Real.exp (α / β) = c := by dsimp [c, u]; ring
  have hcritNeg_mem : deltaCritNeg α β ∈ Set.Ioo (-3.03480 / α) (-3.03478 / α) := by
    have heq : deltaCritNeg α β = (-u + Real.lambertWNeg c) / α := by
      rw [deltaCritNeg, hrew]; dsimp [u]; field_simp [hα.ne', hβ.ne']
    rw [heq]
    exact ⟨div_lt_div_of_pos_right (by linarith) hα, div_lt_div_of_pos_right (by linarith) hα⟩
  have hcritZero_mem : deltaCritZero α β ∈ Set.Ioo (-0.33360 / α) (-0.33359 / α) := by
    have heq : deltaCritZero α β = (-u + Real.lambertW c) / α := by
      rw [deltaCritZero, hrew]; dsimp [u]; field_simp [hα.ne', hβ.ne']
    rw [heq]
    exact ⟨div_lt_div_of_pos_right (by linarith) hα, div_lt_div_of_pos_right (by linarith) hα⟩
  obtain ⟨_, h1, h2, h3⟩ := theorem_2_1_large_gap (lam := lam) hα hβ hgap
  exact ⟨hgap, hinv_mem, hcritNeg_mem, hcritZero_mem, h1, h2, h3⟩

private lemma tendsto_neg_ratio_mul_exp_nhdsGT_zero (β : ℝ) :
    Tendsto (fun α ↦ -(α / β) * Real.exp (α / β)) (𝓝[>] 0) (𝓝 0) := by
  have hx_cont : Continuous (fun α : ℝ ↦ -(α / β) * Real.exp (α / β)) :=
    ((continuous_id.div_const β).neg).mul (Real.continuous_exp.comp (continuous_id.div_const β))
  have hx0 : -(0 / β) * Real.exp (0 / β) = 0 := by simp
  simpa [hx0] using (hx_cont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Remark 2.3: as `α → 0^+` for fixed `β > 0`, the upper critical delta
eigenvalue `λ_0(α)` converges to `-2 / β`. -/
theorem tendsto_deltaCritZero_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun α ↦ deltaCritZero α β) (𝓝[>] 0) (𝓝 (-2 / β)) := by
  let x : ℝ → ℝ := fun α ↦ -(α / β) * Real.exp (α / β)
  have hx_tendsto : Tendsto x (𝓝[>] 0) (𝓝 0) := tendsto_neg_ratio_mul_exp_nhdsGT_zero β
  have hW_cont : ContinuousAt Real.lambertW 0 :=
    Real.continuousAt_lambertW neg_exp_neg_one_lt_zero'
  have hW_tendsto : Tendsto (fun α ↦ Real.lambertW (x α)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.lambertW_zero] using hW_cont.tendsto.comp hx_tendsto
  have hexp_tendsto :
      Tendsto (fun α ↦ -(1 / β) * Real.exp (α / β - Real.lambertW (x α)))
        (𝓝[>] 0) (𝓝 (-1 / β)) := by
    have hdiv : Tendsto (fun α ↦ α / β) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const β).tendsto 0).mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun α ↦ α / β - Real.lambertW (x α)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hdiv.sub hW_tendsto
    have h := ((Real.continuous_exp.tendsto 0).comp hsub).const_mul (-(1 / β))
    simpa [Function.comp_def, div_eq_mul_inv] using h
  have hratio_tendsto :
      Tendsto (fun α ↦ (1 / α) * Real.lambertW (x α)) (𝓝[>] 0) (𝓝 (-1 / β)) := by
    refine hexp_tendsto.congr' ?_
    have hev_x : ∀ᶠ α in 𝓝[>] 0, -Real.exp (-1) < x α :=
      hx_tendsto.eventually (Ioi_mem_nhds neg_exp_neg_one_lt_zero')
    filter_upwards [self_mem_nhdsWithin, hev_x] with α hα hx_gt
    have hα_pos : 0 < α := Set.mem_Ioi.mp hα
    have hmul : Real.lambertW (x α) * Real.exp (Real.lambertW (x α)) =
        -(α / β) * Real.exp (α / β) := Real.lambertW_mul_exp hx_gt.le
    rw [Real.exp_sub]
    have hexp_ne : Real.exp (Real.lambertW (x α)) ≠ 0 := Real.exp_ne_zero _
    field_simp [hα_pos.ne', hβ.ne', hexp_ne]
    rw [mul_assoc, mul_comm (Real.exp _), hmul]
    field_simp [hβ.ne']
  have hsum : Tendsto (fun α ↦ -1 / β + (1 / α) * Real.lambertW (x α))
      (𝓝[>] 0) (𝓝 (-1 / β + -1 / β)) := tendsto_const_nhds.add hratio_tendsto
  have hlim : (-1 / β + -1 / β : ℝ) = -2 / β := by ring
  rw [hlim] at hsum
  refine hsum.congr fun α ↦ ?_
  rw [deltaCritZero]

/-- Remark 2.3: as `α → 0^+` for fixed `β > 0`, the lower critical delta
eigenvalue `λ_{-1}(α)` diverges to `-∞`. -/
theorem tendsto_deltaCritNeg_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun α ↦ deltaCritNeg α β) (𝓝[>] 0) atBot := by
  let x : ℝ → ℝ := fun α ↦ -(α / β) * Real.exp (α / β)
  have hx_tendsto : Tendsto x (𝓝[>] 0) (𝓝 0) := tendsto_neg_ratio_mul_exp_nhdsGT_zero β
  rw [tendsto_atBot]
  intro M
  set B : ℝ := max 1 (-M - 1 / β + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev_x : ∀ᶠ α in 𝓝[>] 0, -Real.exp (-1) < x α :=
    hx_tendsto.eventually (Ioi_mem_nhds neg_exp_neg_one_lt_zero')
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (one_div_pos.mpr hB_pos), hev_x] with
    α hα hαB hx_gt
  have hα_pos : 0 < α := Set.mem_Ioi.mp hα
  have hx_neg : x α < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hα_pos hβ)) (Real.exp_pos _)
  have hW_lt : Real.lambertWNeg (x α) < -1 := Real.lambertWNeg_lt_neg_one hx_gt hx_neg
  have hB_lt_inv : B < 1 / α := (lt_one_div hα_pos hB_pos).mp hαB.2
  rw [deltaCritNeg]
  change -1 / β + (1 / α) * Real.lambertWNeg (x α) ≤ M
  have h1 : (1 / α) * Real.lambertWNeg (x α) ≤ -(1 / α) := by
    have := mul_le_mul_of_nonneg_left hW_lt.le (one_div_nonneg.mpr hα_pos.le)
    linarith
  have h2 : -M - 1 / β + 1 ≤ B := le_max_right _ _
  have hdiv_eq : -1 / β = -(1 / β) := by ring
  linarith

/-- Remark 2.3: discrete `α = 0` step-base trichotomy for `|1 + β λ|`. -/
theorem remark_2_3_discrete_trichotomy {β lam : ℝ} (hβ : 0 < β) :
    (lam ∈ Set.Ioo (-2 / β) (-1 / β) ∪ Set.Ioo (-1 / β) 0 → |1 + β * lam| < 1) ∧
    (lam = -2 / β ∨ lam = 0 → |1 + β * lam| = 1) ∧
    (lam ∈ Set.Iio (-2 / β) ∪ Set.Ioi 0 → 1 < |1 + β * lam|) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h1 | h2)
    · have hlo : -2 < β * lam := by have := (div_lt_iff₀' hβ).mp h1.1; linarith
      have hhi : β * lam < -1 := by have := (lt_div_iff₀' hβ).mp h1.2; linarith
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    · have hlo : -1 < β * lam := by have := (div_lt_iff₀' hβ).mp h2.1; linarith
      have hhi : β * lam < 0 := mul_neg_of_pos_of_neg hβ h2.2
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  · rintro (rfl | rfl)
    · have : 1 + β * (-2 / β) = -1 := by field_simp [hβ.ne']; ring
      rw [this, abs_neg, abs_one]
    · simp
  · rintro (h1 | h2)
    · have hhi : β * lam < -2 := by have := (lt_div_iff₀' hβ).mp h1; linarith
      rw [abs_of_neg (by linarith)]; linarith
    · have hlo : 0 < β * lam := mul_pos hβ h2
      rw [abs_of_pos (by linarith)]; linarith

/-! ### 3. Theorem 2.5 and Remark 2.6 (Nabla Equation) -/

private lemma ofReal_ne_one_div_of_ne {β lam : ℝ} (hlam : lam ≠ 1 / β) :
    (lam : ℂ) ≠ 1 / (β : ℂ) := by
  intro heq
  apply hlam
  have hre := congrArg Complex.re heq
  simpa [one_div] using hre

private lemma isNablaAsymptoticallyStable_ofReal_of_one_lt_abs {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / β)
    (h : 1 < |realDeltaBase α β (-lam)|) :
    IsNablaAsymptoticallyStable α β (lam : ℂ) := by
  rw [isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one hα hβ (ofReal_ne_one_div_of_ne hlam),
    norm_nablaBase_ofReal, inv_lt_one_iff₀]
  exact Or.inr h

private lemma isNablaStable_ofReal_of_abs_eq_one {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / β)
    (h : |realDeltaBase α β (-lam)| = 1) :
    IsNablaStable α β (lam : ℂ) := by
  rw [isNablaStable_iff_norm_nablaBase_le_one hα hβ (ofReal_ne_one_div_of_ne hlam),
    norm_nablaBase_ofReal, h, inv_one]

private lemma isNablaUnstable_ofReal_of_abs_lt_one {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / β)
    (h0 : realDeltaBase α β (-lam) ≠ 0) (h : |realDeltaBase α β (-lam)| < 1) :
    IsNablaUnstable α β (lam : ℂ) := by
  rw [isNablaUnstable_iff_one_lt_norm_nablaBase hα hβ (ofReal_ne_one_div_of_ne hlam),
    norm_nablaBase_ofReal]
  exact (one_lt_inv₀ (abs_pos.mpr h0)).mpr h

private lemma nabla_crit_val_of_delta {α β lam : ℝ} (h : realDeltaBase α β (-lam) = -1) :
    (1 - β * lam)⁻¹ * Real.exp (α * lam) = -1 := by
  rw [realDeltaBase] at h
  have h1 : 1 + β * -lam = 1 - β * lam := by ring
  rw [h1, mul_neg, Real.exp_neg] at h
  have hinv := congrArg Inv.inv h
  simpa [mul_inv, inv_inv, mul_comm] using hinv

/-- Theorem 2.5(i): stability trichotomy for the nabla equation
`x^∇(t) = λ x(t)` in the small-gap regime `0 < β < α / W_0(e^{-1})`. -/
theorem theorem_2_5_small_gap {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : β < criticalGap α) :
    (lam < 0 → IsNablaAsymptoticallyStable α β (lam : ℂ)) ∧
    (lam = 0 → IsNablaStable α β (lam : ℂ)) ∧
    (lam ∈ Set.Ioo 0 (1 / β) ∪ Set.Ioi (1 / β) → IsNablaUnstable α β (lam : ℂ)) := by
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
  refine ⟨?_, ?_, ?_⟩
  · intro hneg
    refine isNablaAsymptoticallyStable_ofReal_of_one_lt_abs hα hβ (by linarith) ?_
    exact lt_of_lt_of_le (one_lt_realDeltaBase_of_pos hα hβ (neg_pos.mpr hneg)) (le_abs_self _)
  · rintro rfl
    exact isNablaStable_ofReal_of_abs_eq_one hα hβ (by linarith)
      (by rw [neg_zero, realDeltaBase_zero_right, abs_one])
  · rintro (hmem | hgt)
    · rw [Set.mem_Ioo] at hmem
      have hneg_mem : -lam ∈ Set.Ioo (-1 / β) 0 := ⟨by rw [neg_div]; linarith, by linarith⟩
      obtain ⟨ha, hb⟩ := realDeltaBase_lt_one_of_mem_Ioo hα hβ hneg_mem
      exact isNablaUnstable_ofReal_of_abs_lt_one hα hβ (by linarith) ha.ne'
        (abs_lt.mpr ⟨by linarith, hb⟩)
    · rw [Set.mem_Ioi] at hgt
      have hneg_lt : -lam < -1 / β := by rw [neg_div]; linarith
      obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_lt_criticalGap hα hβ hgap hneg_lt
      exact isNablaUnstable_ofReal_of_abs_lt_one hα hβ (by linarith) hb.ne
        (abs_lt.mpr ⟨ha, by linarith⟩)

/-- Theorem 2.5(ii): stability trichotomy for the nabla equation
`x^∇(t) = λ x(t)` at the critical gap `β = α / W_0(e^{-1})`. -/
theorem theorem_2_5_critical_gap {α β lam : ℝ} (hα : 0 < α) (hβ_eq : β = criticalGap α) :
    (1 - β * nablaCritCritical α)⁻¹ * Real.exp (α * nablaCritCritical α) = -1 ∧
    (lam < 0 → IsNablaAsymptoticallyStable α β (lam : ℂ)) ∧
    (lam = 0 ∨ lam = nablaCritCritical α → IsNablaStable α β (lam : ℂ)) ∧
    (lam ∈ Set.Ioo 0 (Real.lambertW (Real.exp (-1)) / α) ∪
        Set.Ioo (Real.lambertW (Real.exp (-1)) / α) (nablaCritCritical α) ∪
        Set.Ioi (nablaCritCritical α) →
      IsNablaUnstable α β (lam : ℂ)) := by
  subst hβ_eq
  have hw₀_pos : 0 < Real.lambertW (Real.exp (-1)) := lambertW_exp_neg_one_pos
  have hβ : 0 < criticalGap α := div_pos hα hw₀_pos
  have hinv_pos : 0 < 1 / criticalGap α := one_div_pos.mpr hβ
  have hinv_eq : Real.lambertW (Real.exp (-1)) / α = 1 / criticalGap α := by
    rw [criticalGap]; field_simp [hα.ne', hw₀_pos.ne']
  have hinv_lt_crit : 1 / criticalGap α < nablaCritCritical α := by
    have := deltaCritCritical_lt_neg_inv hα
    rw [neg_div] at this
    rw [nablaCritCritical_eq_neg]; linarith
  have hcrit_val :
      (1 - criticalGap α * nablaCritCritical α)⁻¹ * Real.exp (α * nablaCritCritical α) = -1 := by
    refine nabla_crit_val_of_delta ?_
    rw [nablaCritCritical_eq_neg, neg_neg]
    exact realDeltaBase_deltaCritCritical hα
  refine ⟨hcrit_val, ?_, ?_, ?_⟩
  · intro hneg
    refine isNablaAsymptoticallyStable_ofReal_of_one_lt_abs hα hβ (by linarith) ?_
    exact lt_of_lt_of_le (one_lt_realDeltaBase_of_pos hα hβ (neg_pos.mpr hneg)) (le_abs_self _)
  · rintro (rfl | rfl)
    · exact isNablaStable_ofReal_of_abs_eq_one hα hβ (by linarith)
        (by rw [neg_zero, realDeltaBase_zero_right, abs_one])
    · exact isNablaStable_ofReal_of_abs_eq_one hα hβ (by linarith)
        (by rw [nablaCritCritical_eq_neg, neg_neg, realDeltaBase_deltaCritCritical hα,
          abs_neg, abs_one])
  · rintro ((h1 | h2) | h3)
    · rw [hinv_eq, Set.mem_Ioo] at h1
      have hneg_mem : -lam ∈ Set.Ioo (-1 / criticalGap α) 0 :=
        ⟨by rw [neg_div]; linarith, by linarith⟩
      obtain ⟨ha, hb⟩ := realDeltaBase_lt_one_of_mem_Ioo hα hβ hneg_mem
      exact isNablaUnstable_ofReal_of_abs_lt_one hα hβ (by linarith) ha.ne'
        (abs_lt.mpr ⟨by linarith, hb⟩)
    · rw [hinv_eq, Set.mem_Ioo] at h2
      have hneg_lt : -lam < -1 / criticalGap α := by rw [neg_div]; linarith
      have hne : -lam ≠ deltaCritCritical α := by
        intro heq; have := h2.2; rw [nablaCritCritical_eq_neg] at this; linarith
      obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_eq_criticalGap hα hneg_lt hne
      exact isNablaUnstable_ofReal_of_abs_lt_one hα hβ (by linarith) hb.ne
        (abs_lt.mpr ⟨ha, by linarith⟩)
    · rw [Set.mem_Ioi] at h3
      have hneg_lt : -lam < -1 / criticalGap α := by rw [neg_div]; linarith
      have hne : -lam ≠ deltaCritCritical α := by
        intro heq; rw [nablaCritCritical_eq_neg] at h3; linarith
      obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_eq_criticalGap hα hneg_lt hne
      exact isNablaUnstable_ofReal_of_abs_lt_one hα hβ (by linarith) hb.ne
        (abs_lt.mpr ⟨ha, by linarith⟩)

/-- Theorem 2.5(iii): stability trichotomy for the nabla equation
`x^∇(t) = λ x(t)` in the large-gap regime `β > α / W_0(e^{-1})`. -/
theorem theorem_2_5_large_gap {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hgap : criticalGap α < β) :
    ((1 - β * nablaCritNeg α β)⁻¹ * Real.exp (α * nablaCritNeg α β) = -1 ∧
      (1 - β * nablaCritZero α β)⁻¹ * Real.exp (α * nablaCritZero α β) = -1) ∧
    (lam ∈ Set.Iio 0 ∪ Set.Ioo (nablaCritZero α β) (nablaCritNeg α β) →
      IsNablaAsymptoticallyStable α β (lam : ℂ)) ∧
    (lam = 0 ∨ lam = nablaCritZero α β ∨ lam = nablaCritNeg α β →
      IsNablaStable α β (lam : ℂ)) ∧
    (lam ∈ Set.Ioo 0 (1 / β) ∪ Set.Ioo (1 / β) (nablaCritZero α β) ∪
        Set.Ioi (nablaCritNeg α β) →
      IsNablaUnstable α β (lam : ℂ)) := by
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
  have hcrit_neg : (1 - β * nablaCritNeg α β)⁻¹ * Real.exp (α * nablaCritNeg α β) = -1 := by
    refine nabla_crit_val_of_delta ?_
    rw [nablaCritNeg_eq_neg, neg_neg]
    exact realDeltaBase_deltaCritNeg hα hβ hgap
  have hcrit_zero : (1 - β * nablaCritZero α β)⁻¹ * Real.exp (α * nablaCritZero α β) = -1 := by
    refine nabla_crit_val_of_delta ?_
    rw [nablaCritZero_eq_neg, neg_neg]
    exact realDeltaBase_deltaCritZero hα hβ hgap
  have hinv_lt_zero : 1 / β < nablaCritZero α β := by
    have := deltaCritZero_lt_neg_inv hα hβ hgap
    rw [neg_div] at this
    rw [nablaCritZero_eq_neg]; linarith
  have hzero_lt_neg : nablaCritZero α β < nablaCritNeg α β := by
    have := deltaCritNeg_lt_deltaCritZero hα hβ hgap
    rw [nablaCritZero_eq_neg, nablaCritNeg_eq_neg]; linarith
  refine ⟨⟨hcrit_neg, hcrit_zero⟩, ?_, ?_, ?_⟩
  · rintro (hneg | hmem)
    · rw [Set.mem_Iio] at hneg
      refine isNablaAsymptoticallyStable_ofReal_of_one_lt_abs hα hβ (by linarith) ?_
      exact lt_of_lt_of_le (one_lt_realDeltaBase_of_pos hα hβ (neg_pos.mpr hneg)) (le_abs_self _)
    · rw [Set.mem_Ioo] at hmem
      have hneg_mem : -lam ∈ Set.Ioo (deltaCritNeg α β) (deltaCritZero α β) := by
        have h1 := hmem.1; have h2 := hmem.2
        rw [nablaCritZero_eq_neg] at h1; rw [nablaCritNeg_eq_neg] at h2
        exact ⟨by linarith, by linarith⟩
      have hlt := realDeltaBase_lt_neg_one_of_mem_Ioo hα hβ hgap hneg_mem
      refine isNablaAsymptoticallyStable_ofReal_of_one_lt_abs hα hβ (by linarith) ?_
      rw [abs_of_neg (by linarith)]; linarith
  · rintro (rfl | rfl | rfl)
    · exact isNablaStable_ofReal_of_abs_eq_one hα hβ (by linarith)
        (by rw [neg_zero, realDeltaBase_zero_right, abs_one])
    · exact isNablaStable_ofReal_of_abs_eq_one hα hβ (by linarith)
        (by rw [nablaCritZero_eq_neg, neg_neg, realDeltaBase_deltaCritZero hα hβ hgap,
          abs_neg, abs_one])
    · exact isNablaStable_ofReal_of_abs_eq_one hα hβ (by linarith)
        (by rw [nablaCritNeg_eq_neg, neg_neg, realDeltaBase_deltaCritNeg hα hβ hgap,
          abs_neg, abs_one])
  · rintro ((h1 | h2) | h3)
    · rw [Set.mem_Ioo] at h1
      have hneg_mem : -lam ∈ Set.Ioo (-1 / β) 0 := ⟨by rw [neg_div]; linarith, by linarith⟩
      obtain ⟨ha, hb⟩ := realDeltaBase_lt_one_of_mem_Ioo hα hβ hneg_mem
      exact isNablaUnstable_ofReal_of_abs_lt_one hα hβ (by linarith) ha.ne'
        (abs_lt.mpr ⟨by linarith, hb⟩)
    · rw [Set.mem_Ioo] at h2
      have hneg_mem : -lam ∈ Set.Ioo (deltaCritZero α β) (-1 / β) := by
        have h2b := h2.2; rw [nablaCritZero_eq_neg] at h2b
        exact ⟨by linarith, by rw [neg_div]; linarith⟩
      obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_mem_Ioo_deltaCritZero hα hβ hgap hneg_mem
      exact isNablaUnstable_ofReal_of_abs_lt_one hα hβ (by linarith) hb.ne
        (abs_lt.mpr ⟨ha, by linarith⟩)
    · rw [Set.mem_Ioi] at h3
      have hneg_lt : -lam < deltaCritNeg α β := by rw [nablaCritNeg_eq_neg] at h3; linarith
      obtain ⟨ha, hb⟩ := neg_one_lt_realDeltaBase_of_lt_deltaCritNeg hα hβ hgap hneg_lt
      exact isNablaUnstable_ofReal_of_abs_lt_one hα hβ (by linarith) hb.ne
        (abs_lt.mpr ⟨ha, by linarith⟩)

/-- Remark 2.6: as `α → 0^+` for fixed `β > 0`, the lower critical nabla
eigenvalue `λ̂_0(α)` converges to `2 / β`. -/
theorem tendsto_nablaCritZero_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun α ↦ nablaCritZero α β) (𝓝[>] 0) (𝓝 (2 / β)) := by
  have h := (tendsto_deltaCritZero_nhdsGT_zero hβ).neg
  have hlim : -(-2 / β) = 2 / β := by ring
  rw [hlim] at h
  refine h.congr fun α ↦ ?_
  rw [nablaCritZero_eq_neg]

/-- Remark 2.6: as `α → 0^+` for fixed `β > 0`, the upper critical nabla
eigenvalue `λ̂_{-1}(α)` diverges to `+∞`. -/
theorem tendsto_nablaCritNeg_nhdsGT_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun α ↦ nablaCritNeg α β) (𝓝[>] 0) atTop := by
  have h := tendsto_neg_atBot_atTop.comp (tendsto_deltaCritNeg_nhdsGT_zero hβ)
  refine h.congr fun α ↦ ?_
  dsimp [Function.comp_def]
  rw [nablaCritNeg_eq_neg]

/-- Remark 2.6: discrete `α = 0` step-base trichotomy for
`|(1 - β λ)⁻¹|`. -/
theorem remark_2_6_discrete_trichotomy {β lam : ℝ} (hβ : 0 < β) :
    (lam ∈ Set.Iio 0 ∪ Set.Ioi (2 / β) → |(1 - β * lam)⁻¹| < 1) ∧
    (lam = 0 ∨ lam = 2 / β → |(1 - β * lam)⁻¹| = 1) ∧
    (lam ∈ Set.Ioo 0 (1 / β) ∪ Set.Ioo (1 / β) (2 / β) → 1 < |(1 - β * lam)⁻¹|) := by
  obtain ⟨h1, h2, h3⟩ := remark_2_3_discrete_trichotomy (lam := -lam) hβ
  have hid : |(1 - β * lam)⁻¹| = |1 + β * -lam|⁻¹ := by rw [abs_inv]; congr 1; ring_nf
  refine ⟨?_, ?_, ?_⟩
  · rintro (hneg | hgt)
    · rw [Set.mem_Iio] at hneg; rw [hid]
      exact inv_lt_one_of_one_lt₀ (h3 (Or.inr (neg_pos.mpr hneg)))
    · rw [Set.mem_Ioi] at hgt; rw [hid]
      have hlt : -lam < -2 / β := by rw [neg_div]; linarith
      exact inv_lt_one_of_one_lt₀ (h3 (Or.inl hlt))
  · rintro (rfl | rfl)
    · simp
    · rw [hid]; rw [h2 (Or.inl (by ring)), inv_one]
  · rintro (ha | hb)
    · rw [Set.mem_Ioo] at ha; rw [hid]
      have hlt1 := h1 (Or.inr ⟨by rw [neg_div]; linarith, by linarith⟩)
      have hpos : 0 < |1 + β * -lam| := abs_pos.mpr (by
        have : β * lam < 1 := by have := (lt_div_iff₀' hβ).mp ha.2; linarith
        linarith)
      exact (one_lt_inv₀ hpos).mpr hlt1
    · rw [Set.mem_Ioo] at hb; rw [hid]
      have hlt1 := h1 (Or.inl ⟨by rw [neg_div]; linarith, by rw [neg_div]; linarith⟩)
      have hpos : 0 < |1 + β * -lam| := abs_pos.mpr (by
        have : 1 < β * lam := by have := (div_lt_iff₀' hβ).mp hb.1; linarith
        linarith)
      exact (one_lt_inv₀ hpos).mpr hlt1


end Papers.arxiv_2606_02635

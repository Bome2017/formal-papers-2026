module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Sy Mai, Richard J. La, Abdella Battou,
   Abderrahim Amlou, Cory Nunn, "On the Swapping Capacity of a Quantum Repeater",
   arXiv:2608.11429 (v1), https://arxiv.org/abs/2608.11429v1. Original paper licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode); copyright (c) 2026 the author(s).
   Source notice: "Any mention of commercial products in this paper is for information only; it
   does not imply any recommendation or endorsement by NIST. U.S. Government work not protected
   by U.S. copyright." Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or NIST is implied.
   See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_11429.MultiMemoryCTMC
public import Papers.arxiv_2608_11429.TotalAgeAndFidelity
public import Papers.arxiv_2608_11429.UnitMemoryRenewal

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimal Maximum Holding Times and Theorem 3

Formalization of Section V-C ("Optimal Entanglement Maximum Holding Times", Theorem 3,
eqs. `eq_max_cutoff_bounds` and `eq_max_rate_strict_fidelity`) of Van Sy Mai, Richard J. La,
Abdella Battou, Abderrahim Amlou, and Cory Nunn, *"On the Swapping Capacity of a Quantum
Repeater"* (arXiv:2608.11429v1, `Final.tex`, lines 973–1053),
proved under standard Lean axioms.

## Main declarations

* **Unified linear-fractional objective**: `unifiedSwapRate`, `hasDerivAt_unifiedSwapRate_left`,
  `hasDerivAt_unifiedSwapRate_right`, `unifiedSwapRate_sub_left`, `unifiedSwapRate_sub_right`,
  `unifiedSwapRate_le_of_corner_cond`, `unifiedSwapRate_lt_of_corner_cond`,
  `isMaxOn_unifiedSwapRate_box`.
* **Unit-memory embedding and Theorem 3**: `unitOptX0`, `unitOptX1`, `unitOptC0`, `unitOptC1`,
  `unitMemoryRate_eq_mul_unifiedSwapRate`, `unitOptX0_strictMono`, `unitOptX1_strictMono`,
  `unitOptC0_strictMonoOn`, `unitOptC1_strictMonoOn`, `theorem3_unitMemory_x_optimal`,
  `theorem3_unitMemory_mht_optimal`.
* **Multiple-memory (fast-reset BDP) embedding and Theorem 3**:
  `bdpThroughput_eq_mul_unifiedSwapRate`, `bdpE0_strictMonoOn`, `bdpE1_strictMonoOn`,
  `div_sub_eq_tsum_pow_succ`, `sum_Icc_pow_lt_div_sub`, `bdpE0_le_geom_sum`, `bdpE0_lt_div_sub`,
  `bdpE1_lt_div_sub`, `theorem3_multiMemory_x_optimal`, `theorem3_multiMemory_mht_optimal`.
* **Fidelity-constrained optimal MHTs and symmetry**: `optMHT0`, `optMHT1`,
  `totalAgeMax_le_iff_le_optMHT`, `optMHT0_eq_optMHT1_of_eq_endDephasing`,
  `optMHT0_ne_optMHT1_of_ne_endDephasing`, `theorem3_unitMemory_fidelity_constrained`,
  `theorem3_multiMemory_fidelity_constrained`, `theorem3_multiplexing_fidelity_constrained`,
  and `exists_optimalHoldingTimes_witness`.

## Source correspondence

Corresponds to `Final.tex` (arXiv:2608.11429v1), Section V-C
(lines 973–1053), including eq. (20), eq. (21), and Theorem 3.

## Formalization Notes

None in Section V-C; the Markovian fidelity-constrained specializations inherit the repaired
threshold lower bound `(1 + v₀₂) / 4 < F_req` from Section V-B (`TotalAgeAndFidelity`).
-/

@[expose] public section

noncomputable section

open Filter Finset ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2608_11429

/-! ### 1. Unified linear-fractional swapping objective and corner-point optimality -/

section UnifiedObjective

/-- Unified swapping-attempt rate `R_m(x₀, x₁) = (c₀ * x₀ + c₁ * x₁) / (1 + x₀ + x₁)`. -/
def unifiedSwapRate (c₀ c₁ x₀ x₁ : ℝ) : ℝ :=
  (c₀ * x₀ + c₁ * x₁) / (1 + x₀ + x₁)

/-- Definitional expansion of `unifiedSwapRate`. -/
theorem unifiedSwapRate_def (c₀ c₁ x₀ x₁ : ℝ) :
    unifiedSwapRate c₀ c₁ x₀ x₁ = (c₀ * x₀ + c₁ * x₁) / (1 + x₀ + x₁) := rfl

/-- Exact finite-difference identity in `x₀` for `unifiedSwapRate`. -/
theorem unifiedSwapRate_sub_left (c₀ c₁ x₀ x₀' x₁ : ℝ)
    (h1 : 1 + x₀' + x₁ ≠ 0) (h2 : 1 + x₀ + x₁ ≠ 0) :
    unifiedSwapRate c₀ c₁ x₀' x₁ - unifiedSwapRate c₀ c₁ x₀ x₁ =
      (x₀' - x₀) * (c₀ + (c₀ - c₁) * x₁) / ((1 + x₀' + x₁) * (1 + x₀ + x₁)) := by
  rw [unifiedSwapRate_def, unifiedSwapRate_def]; field_simp [h1, h2]; ring

/-- Exact finite-difference identity in `x₁` for `unifiedSwapRate`. -/
theorem unifiedSwapRate_sub_right (c₀ c₁ x₀ x₁ x₁' : ℝ)
    (h1 : 1 + x₀ + x₁' ≠ 0) (h2 : 1 + x₀ + x₁ ≠ 0) :
    unifiedSwapRate c₀ c₁ x₀ x₁' - unifiedSwapRate c₀ c₁ x₀ x₁ =
      (x₁' - x₁) * (c₁ + (c₁ - c₀) * x₀) / ((1 + x₀ + x₁') * (1 + x₀ + x₁)) := by
  rw [unifiedSwapRate_def, unifiedSwapRate_def]; field_simp [h1, h2]; ring

/-- Partial derivative of `unifiedSwapRate` with respect to `x₀`. -/
theorem hasDerivAt_unifiedSwapRate_left (c₀ c₁ x₀ x₁ : ℝ) (hden : 1 + x₀ + x₁ ≠ 0) :
    HasDerivAt (fun t ↦ unifiedSwapRate c₀ c₁ t x₁)
      ((c₀ + (c₀ - c₁) * x₁) / (1 + x₀ + x₁) ^ 2) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt
      (fun t : ℝ ↦ (c₀ + (c₀ - c₁) * x₁) / ((1 + (x₀ + t) + x₁) * (1 + x₀ + x₁))) 0 := by
    have hden0 : (1 + (x₀ + (0 : ℝ)) + x₁) * (1 + x₀ + x₁) ≠ 0 := by
      simpa using mul_ne_zero hden hden
    exact continuousAt_const.div
      (((continuousAt_const.add (continuousAt_const.add continuousAt_id)).add
        continuousAt_const).mul continuousAt_const) hden0
  have hlim : Tendsto
      (fun t : ℝ ↦ (c₀ + (c₀ - c₁) * x₁) / ((1 + (x₀ + t) + x₁) * (1 + x₀ + x₁)))
      (𝓝[≠] 0) (𝓝 ((c₀ + (c₀ - c₁) * x₁) / (1 + x₀ + x₁) ^ 2)) := by
    have heq : (c₀ + (c₀ - c₁) * x₁) / ((1 + (x₀ + (0 : ℝ)) + x₁) * (1 + x₀ + x₁)) =
        (c₀ + (c₀ - c₁) * x₁) / (1 + x₀ + x₁) ^ 2 := by ring
    exact heq ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_ne : ∀ᶠ t : ℝ in 𝓝[≠] 0, 1 + (x₀ + t) + x₁ ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ ↦ 1 + (x₀ + t) + x₁) 0 :=
      (continuousAt_const.add (continuousAt_const.add continuousAt_id)).add continuousAt_const
    exact (hc.eventually_ne (by simpa using hden)).filter_mono nhdsWithin_le_nhds
  refine hlim.congr' ((hev_ne.and self_mem_nhdsWithin).mono fun t ⟨htden, ht0⟩ ↦ ?_)
  dsimp only
  have ht0' : t ≠ 0 := ht0
  rw [smul_eq_mul, unifiedSwapRate_sub_left c₀ c₁ x₀ (x₀ + t) x₁ htden hden]
  field_simp [ht0', htden, hden]
  ring

/-- Partial derivative of `unifiedSwapRate` with respect to `x₁`. -/
theorem hasDerivAt_unifiedSwapRate_right (c₀ c₁ x₀ x₁ : ℝ) (hden : 1 + x₀ + x₁ ≠ 0) :
    HasDerivAt (fun t ↦ unifiedSwapRate c₀ c₁ x₀ t)
      ((c₁ + (c₁ - c₀) * x₀) / (1 + x₀ + x₁) ^ 2) x₁ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt
      (fun t : ℝ ↦ (c₁ + (c₁ - c₀) * x₀) / ((1 + x₀ + (x₁ + t)) * (1 + x₀ + x₁))) 0 := by
    have hden0 : (1 + x₀ + (x₁ + (0 : ℝ))) * (1 + x₀ + x₁) ≠ 0 := by
      simpa using mul_ne_zero hden hden
    exact continuousAt_const.div
      ((continuousAt_const.add (continuousAt_const.add continuousAt_id)).mul continuousAt_const)
      hden0
  have hlim : Tendsto
      (fun t : ℝ ↦ (c₁ + (c₁ - c₀) * x₀) / ((1 + x₀ + (x₁ + t)) * (1 + x₀ + x₁)))
      (𝓝[≠] 0) (𝓝 ((c₁ + (c₁ - c₀) * x₀) / (1 + x₀ + x₁) ^ 2)) := by
    have heq : (c₁ + (c₁ - c₀) * x₀) / ((1 + x₀ + (x₁ + (0 : ℝ))) * (1 + x₀ + x₁)) =
        (c₁ + (c₁ - c₀) * x₀) / (1 + x₀ + x₁) ^ 2 := by ring
    exact heq ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_ne : ∀ᶠ t : ℝ in 𝓝[≠] 0, 1 + x₀ + (x₁ + t) ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ ↦ 1 + x₀ + (x₁ + t)) 0 :=
      continuousAt_const.add (continuousAt_const.add continuousAt_id)
    exact (hc.eventually_ne (by simpa using hden)).filter_mono nhdsWithin_le_nhds
  refine hlim.congr' ((hev_ne.and self_mem_nhdsWithin).mono fun t ⟨htden, ht0⟩ ↦ ?_)
  dsimp only
  have ht0' : t ≠ 0 := ht0
  rw [smul_eq_mul, unifiedSwapRate_sub_right c₀ c₁ x₀ x₁ (x₁ + t) htden hden]
  field_simp [ht0', htden, hden]
  ring

/-- Monotonicity of `unifiedSwapRate` in `x₀` when `c₀ + (c₀ - c₁) * x₁ ≥ 0`. -/
theorem unifiedSwapRate_le_left {c₀ c₁ x₀ x₀' x₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hle : x₀ ≤ x₀') (hgrad : 0 ≤ c₀ + (c₀ - c₁) * x₁) :
    unifiedSwapRate c₀ c₁ x₀ x₁ ≤ unifiedSwapRate c₀ c₁ x₀' x₁ := by
  have h1 : 0 < 1 + x₀' + x₁ := by linarith
  have h2 : 0 < 1 + x₀ + x₁ := by linarith
  rw [← sub_nonneg, unifiedSwapRate_sub_left c₀ c₁ x₀ x₀' x₁ h1.ne' h2.ne']
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle) hgrad) (mul_pos h1 h2).le

/-- Strict monotonicity of `unifiedSwapRate` in `x₀` when `c₀ + (c₀ - c₁) * x₁ > 0`. -/
theorem unifiedSwapRate_lt_left {c₀ c₁ x₀ x₀' x₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hlt : x₀ < x₀') (hgrad : 0 < c₀ + (c₀ - c₁) * x₁) :
    unifiedSwapRate c₀ c₁ x₀ x₁ < unifiedSwapRate c₀ c₁ x₀' x₁ := by
  have h1 : 0 < 1 + x₀' + x₁ := by linarith
  have h2 : 0 < 1 + x₀ + x₁ := by linarith
  rw [← sub_pos, unifiedSwapRate_sub_left c₀ c₁ x₀ x₀' x₁ h1.ne' h2.ne']
  exact div_pos (mul_pos (sub_pos.mpr hlt) hgrad) (mul_pos h1 h2)

/-- Monotonicity of `unifiedSwapRate` in `x₁` when `c₁ + (c₁ - c₀) * x₀ ≥ 0`. -/
theorem unifiedSwapRate_le_right {c₀ c₁ x₀ x₁ x₁' : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₁') (hgrad : 0 ≤ c₁ + (c₁ - c₀) * x₀) :
    unifiedSwapRate c₀ c₁ x₀ x₁ ≤ unifiedSwapRate c₀ c₁ x₀ x₁' := by
  have h1 : 0 < 1 + x₀ + x₁' := by linarith
  have h2 : 0 < 1 + x₀ + x₁ := by linarith
  rw [← sub_nonneg, unifiedSwapRate_sub_right c₀ c₁ x₀ x₁ x₁' h1.ne' h2.ne']
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle) hgrad) (mul_pos h1 h2).le

/-- Strict monotonicity of `unifiedSwapRate` in `x₁` when `c₁ + (c₁ - c₀) * x₀ > 0`. -/
theorem unifiedSwapRate_lt_right {c₀ c₁ x₀ x₁ x₁' : ℝ}
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hlt : x₁ < x₁') (hgrad : 0 < c₁ + (c₁ - c₀) * x₀) :
    unifiedSwapRate c₀ c₁ x₀ x₁ < unifiedSwapRate c₀ c₁ x₀ x₁' := by
  have h1 : 0 < 1 + x₀ + x₁' := by linarith
  have h2 : 0 < 1 + x₀ + x₁ := by linarith
  rw [← sub_pos, unifiedSwapRate_sub_right c₀ c₁ x₀ x₁ x₁' h1.ne' h2.ne']
  exact div_pos (mul_pos (sub_pos.mpr hlt) hgrad) (mul_pos h1 h2)

/-- Abstract corner-point optimality for `unifiedSwapRate`: when both boundary partial-derivative
numerators are nonnegative at `(xbar₀, xbar₁)`, `R_m(x₀, x₁) ≤ R_m(xbar₀, xbar₁)` on
`[0, xbar₀] × [0, xbar₁]`. -/
theorem unifiedSwapRate_le_of_corner_cond {c₀ c₁ xbar₀ xbar₁ x₀ x₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hx₀0 : 0 ≤ x₀) (hx₀ : x₀ ≤ xbar₀) (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ xbar₁)
    (hb0 : 0 ≤ c₁ + (c₁ - c₀) * xbar₀) (hb1 : 0 ≤ c₀ + (c₀ - c₁) * xbar₁) :
    unifiedSwapRate c₀ c₁ x₀ x₁ ≤ unifiedSwapRate c₀ c₁ xbar₀ xbar₁ := by
  rcases le_total c₁ c₀ with hle | hle
  · have hgrad0 : 0 ≤ c₀ + (c₀ - c₁) * x₁ := by nlinarith
    exact (unifiedSwapRate_le_left hx₀0 hx₁0 hx₀ hgrad0).trans
      (unifiedSwapRate_le_right (hx₀0.trans hx₀) hx₁0 hx₁ hb0)
  · have hgrad1 : 0 ≤ c₁ + (c₁ - c₀) * x₀ := by nlinarith
    exact (unifiedSwapRate_le_right hx₀0 hx₁0 hx₁ hgrad1).trans
      (unifiedSwapRate_le_left hx₀0 (hx₁0.trans hx₁) hx₀ hb1)

/-- Strict corner-point uniqueness for `unifiedSwapRate`: when `c₀, c₁ > 0` and both boundary
partial-derivative numerators are strictly positive at `(xbar₀, xbar₁)`, every other point in
`[0, xbar₀] × [0, xbar₁]` achieves strictly smaller objective value. -/
theorem unifiedSwapRate_lt_of_corner_cond {c₀ c₁ xbar₀ xbar₁ x₀ x₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hx₀0 : 0 ≤ x₀) (hx₀ : x₀ ≤ xbar₀) (hx₁0 : 0 ≤ x₁) (hx₁ : x₁ ≤ xbar₁)
    (hb0 : 0 < c₁ + (c₁ - c₀) * xbar₀) (hb1 : 0 < c₀ + (c₀ - c₁) * xbar₁)
    (hne : (x₀, x₁) ≠ (xbar₀, xbar₁)) :
    unifiedSwapRate c₀ c₁ x₀ x₁ < unifiedSwapRate c₀ c₁ xbar₀ xbar₁ := by
  rcases le_total c₁ c₀ with hle | hle
  · have hgrad0 : 0 < c₀ + (c₀ - c₁) * x₁ := by nlinarith
    rcases lt_or_eq_of_le hx₀ with hlt0 | rfl
    · exact (unifiedSwapRate_lt_left hx₀0 hx₁0 hlt0 hgrad0).trans_le
        (unifiedSwapRate_le_right (hx₀0.trans hx₀) hx₁0 hx₁ hb0.le)
    · have hlt1 : x₁ < xbar₁ := lt_of_le_of_ne hx₁ fun h ↦ hne (Prod.ext rfl h)
      exact unifiedSwapRate_lt_right hx₀0 hx₁0 hlt1 hb0
  · have hgrad1 : 0 < c₁ + (c₁ - c₀) * x₀ := by nlinarith
    rcases lt_or_eq_of_le hx₁ with hlt1 | rfl
    · exact (unifiedSwapRate_lt_right hx₀0 hx₁0 hlt1 hgrad1).trans_le
        (unifiedSwapRate_le_left hx₀0 (hx₁0.trans hx₁) hx₀ hb1.le)
    · have hlt0 : x₀ < xbar₀ := lt_of_le_of_ne hx₀ fun h ↦ hne (Prod.ext h rfl)
      exact unifiedSwapRate_lt_left hx₀0 hx₁0 hlt0 hb1

/-- `IsMaxOn` characterization of `(xbar₀, xbar₁)` for `unifiedSwapRate` on
`[0, xbar₀] × [0, xbar₁]`. -/
theorem isMaxOn_unifiedSwapRate_box {c₀ c₁ xbar₀ xbar₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hb0 : 0 ≤ c₁ + (c₁ - c₀) * xbar₀) (hb1 : 0 ≤ c₀ + (c₀ - c₁) * xbar₁) :
    IsMaxOn (fun x : ℝ × ℝ ↦ unifiedSwapRate c₀ c₁ x.1 x.2)
      (Icc 0 xbar₀ ×ˢ Icc 0 xbar₁) (xbar₀, xbar₁) :=
  fun _ hx ↦ unifiedSwapRate_le_of_corner_cond hc₀ hc₁ hx.1.1 hx.1.2 hx.2.1 hx.2.2 hb0 hb1

end UnifiedObjective

/-! ### 2. Unit-memory embedding and Theorem 3 -/

section UnitMemoryOptimal

/-- Unit-memory optimization variable `x₀(W₀)` in the unified representation of `unitMemoryRate`. -/
def unitOptX0 (lam₀ lam₁ W₀ T₀ T₁ T_swp : ℝ) : ℝ :=
  unitMatchProbConditional lam₁ W₀ * lam₀ * (unitSwapResetDelay T_swp T₀ T₁ - T₀ + lam₁⁻¹) /
    (1 + lam₀ * T₀ + lam₁ * T₁)

/-- Definitional expansion of `unitOptX0`. -/
theorem unitOptX0_def (lam₀ lam₁ W₀ T₀ T₁ T_swp : ℝ) :
    unitOptX0 lam₀ lam₁ W₀ T₀ T₁ T_swp =
      unitMatchProbConditional lam₁ W₀ * lam₀ * (unitSwapResetDelay T_swp T₀ T₁ - T₀ + lam₁⁻¹) /
        (1 + lam₀ * T₀ + lam₁ * T₁) := rfl

/-- Unit-memory optimization variable `x₁(W₁)` in the unified representation of `unitMemoryRate`. -/
def unitOptX1 (lam₀ lam₁ W₁ T₀ T₁ T_swp : ℝ) : ℝ :=
  unitMatchProbConditional lam₀ W₁ * lam₁ * (unitSwapResetDelay T_swp T₀ T₁ - T₁ + lam₀⁻¹) /
    (1 + lam₀ * T₀ + lam₁ * T₁)

/-- Definitional expansion of `unitOptX1`. -/
theorem unitOptX1_def (lam₀ lam₁ W₁ T₀ T₁ T_swp : ℝ) :
    unitOptX1 lam₀ lam₁ W₁ T₀ T₁ T_swp =
      unitMatchProbConditional lam₀ W₁ * lam₁ * (unitSwapResetDelay T_swp T₀ T₁ - T₁ + lam₀⁻¹) /
        (1 + lam₀ * T₀ + lam₁ * T₁) := rfl

/-- Unit-memory coefficient `c₀ = (T_p - T₀ + lam₁⁻¹)⁻¹`. -/
def unitOptC0 (lam₁ T₀ T₁ T_swp : ℝ) : ℝ :=
  (unitSwapResetDelay T_swp T₀ T₁ - T₀ + lam₁⁻¹)⁻¹

/-- Definitional expansion of `unitOptC0`. -/
theorem unitOptC0_def (lam₁ T₀ T₁ T_swp : ℝ) :
    unitOptC0 lam₁ T₀ T₁ T_swp = (unitSwapResetDelay T_swp T₀ T₁ - T₀ + lam₁⁻¹)⁻¹ := rfl

/-- Unit-memory coefficient `c₁ = (T_p - T₁ + lam₀⁻¹)⁻¹`. -/
def unitOptC1 (lam₀ T₀ T₁ T_swp : ℝ) : ℝ :=
  (unitSwapResetDelay T_swp T₀ T₁ - T₁ + lam₀⁻¹)⁻¹

/-- Definitional expansion of `unitOptC1`. -/
theorem unitOptC1_def (lam₀ T₀ T₁ T_swp : ℝ) :
    unitOptC1 lam₀ T₀ T₁ T_swp = (unitSwapResetDelay T_swp T₀ T₁ - T₁ + lam₀⁻¹)⁻¹ := rfl

private lemma unit_D0_pos {lam₁ T₀ T₁ T_swp : ℝ} (hlam₁ : 0 < lam₁) (hT_swp : 0 ≤ T_swp) :
    0 < unitSwapResetDelay T_swp T₀ T₁ - T₀ + lam₁⁻¹ := by
  rw [unitSwapResetDelay_def]
  have : T₀ ≤ max T₀ T₁ := le_max_left _ _
  have : 0 < lam₁⁻¹ := inv_pos.mpr hlam₁
  linarith

private lemma unit_D1_pos {lam₀ T₀ T₁ T_swp : ℝ} (hlam₀ : 0 < lam₀) (hT_swp : 0 ≤ T_swp) :
    0 < unitSwapResetDelay T_swp T₀ T₁ - T₁ + lam₀⁻¹ := by
  rw [unitSwapResetDelay_def]
  have : T₁ ≤ max T₀ T₁ := le_max_right _ _
  have : 0 < lam₀⁻¹ := inv_pos.mpr hlam₀
  linarith

/-- Positivity of `unitOptC0`. -/
theorem unitOptC0_pos {lam₁ T₀ T₁ T_swp : ℝ} (hlam₁ : 0 < lam₁) (hT_swp : 0 ≤ T_swp) :
    0 < unitOptC0 lam₁ T₀ T₁ T_swp :=
  inv_pos.mpr (unit_D0_pos hlam₁ hT_swp)

/-- Positivity of `unitOptC1`. -/
theorem unitOptC1_pos {lam₀ T₀ T₁ T_swp : ℝ} (hlam₀ : 0 < lam₀) (hT_swp : 0 ≤ T_swp) :
    0 < unitOptC1 lam₀ T₀ T₁ T_swp :=
  inv_pos.mpr (unit_D1_pos hlam₀ hT_swp)

/-- Nonnegativity of `unitOptX0` for `W₀ ≥ 0`. -/
theorem unitOptX0_nonneg {lam₀ lam₁ W₀ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    0 ≤ unitOptX0 lam₀ lam₁ W₀ T₀ T₁ T_swp := by
  rw [unitOptX0_def]
  have := unitMatchProbConditional_nonneg hlam₁ hW₀
  have := unit_D0_pos (T₀ := T₀) (T₁ := T₁) hlam₁ hT_swp
  positivity

/-- Nonnegativity of `unitOptX1` for `W₁ ≥ 0`. -/
theorem unitOptX1_nonneg {lam₀ lam₁ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    0 ≤ unitOptX1 lam₀ lam₁ W₁ T₀ T₁ T_swp := by
  rw [unitOptX1_def]
  have := unitMatchProbConditional_nonneg hlam₀ hW₁
  have := unit_D1_pos (T₀ := T₀) (T₁ := T₁) hlam₀ hT_swp
  positivity

/-- Positivity of `unitOptX0` for `W₀ > 0`. -/
theorem unitOptX0_pos {lam₀ lam₁ W₀ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 < W₀)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    0 < unitOptX0 lam₀ lam₁ W₀ T₀ T₁ T_swp := by
  rw [unitOptX0_def]
  have := unitMatchProbConditional_pos hlam₁ hW₀
  have := unit_D0_pos (T₀ := T₀) (T₁ := T₁) hlam₁ hT_swp
  positivity

/-- Positivity of `unitOptX1` for `W₁ > 0`. -/
theorem unitOptX1_pos {lam₀ lam₁ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₁ : 0 < W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    0 < unitOptX1 lam₀ lam₁ W₁ T₀ T₁ T_swp := by
  rw [unitOptX1_def]
  have := unitMatchProbConditional_pos hlam₀ hW₁
  have := unit_D1_pos (T₀ := T₀) (T₁ := T₁) hlam₀ hT_swp
  positivity

/-- Strict monotonicity of `unitOptX0` in `W₀` (decoupled from `W₁`). -/
theorem unitOptX0_strictMono {lam₀ lam₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    StrictMono (fun W₀ ↦ unitOptX0 lam₀ lam₁ W₀ T₀ T₁ T_swp) := by
  intro W W' hlt
  dsimp only
  rw [unitOptX0_def, unitOptX0_def]
  have hα : unitMatchProbConditional lam₁ W < unitMatchProbConditional lam₁ W' := by
    rw [unitMatchProbConditional_def, unitMatchProbConditional_def]
    linarith [Real.exp_lt_exp.mpr (show -lam₁ * W' < -lam₁ * W by nlinarith)]
  have hD0 := unit_D0_pos (T₀ := T₀) (T₁ := T₁) hlam₁ hT_swp
  have hc : 0 < 1 + lam₀ * T₀ + lam₁ * T₁ := by positivity
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hα hlam₀) hD0) hc

/-- Strict monotonicity of `unitOptX1` in `W₁` (decoupled from `W₀`). -/
theorem unitOptX1_strictMono {lam₀ lam₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    StrictMono (fun W₁ ↦ unitOptX1 lam₀ lam₁ W₁ T₀ T₁ T_swp) := by
  intro W W' hlt
  dsimp only
  rw [unitOptX1_def, unitOptX1_def]
  have hα : unitMatchProbConditional lam₀ W < unitMatchProbConditional lam₀ W' := by
    rw [unitMatchProbConditional_def, unitMatchProbConditional_def]
    linarith [Real.exp_lt_exp.mpr (show -lam₀ * W' < -lam₀ * W by nlinarith)]
  have hD1 := unit_D1_pos (T₀ := T₀) (T₁ := T₁) hlam₀ hT_swp
  have hc : 0 < 1 + lam₀ * T₀ + lam₁ * T₁ := by positivity
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hα hlam₁) hD1) hc

/-- Strict monotonicity of `unitOptC0` in `lam₁ > 0` (decoupled from `lam₀`). -/
theorem unitOptC0_strictMonoOn {T₀ T₁ T_swp : ℝ} (hT_swp : 0 ≤ T_swp) :
    StrictMonoOn (fun lam₁ ↦ unitOptC0 lam₁ T₀ T₁ T_swp) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [unitOptC0_def, unitOptC0_def]
  have hDb := unit_D0_pos (T₀ := T₀) (T₁ := T₁) (mem_Ioi.mp hb) hT_swp
  have hinv : b⁻¹ < a⁻¹ := (inv_lt_inv₀ (mem_Ioi.mp hb) (mem_Ioi.mp ha)).mpr hab
  exact (inv_lt_inv₀ (unit_D0_pos (mem_Ioi.mp ha) hT_swp) hDb).mpr (by linarith)

/-- Strict monotonicity of `unitOptC1` in `lam₀ > 0` (decoupled from `lam₁`). -/
theorem unitOptC1_strictMonoOn {T₀ T₁ T_swp : ℝ} (hT_swp : 0 ≤ T_swp) :
    StrictMonoOn (fun lam₀ ↦ unitOptC1 lam₀ T₀ T₁ T_swp) (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [unitOptC1_def, unitOptC1_def]
  have hDb := unit_D1_pos (T₀ := T₀) (T₁ := T₁) (mem_Ioi.mp hb) hT_swp
  have hinv : b⁻¹ < a⁻¹ := (inv_lt_inv₀ (mem_Ioi.mp hb) (mem_Ioi.mp ha)).mpr hab
  exact (inv_lt_inv₀ (unit_D1_pos (mem_Ioi.mp ha) hT_swp) hDb).mpr (by linarith)

/-- Exact embedding identity: `unitMemoryRate = q * unifiedSwapRate c₀ c₁ x₀ x₁`. -/
theorem unitMemoryRate_eq_mul_unifiedSwapRate {q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    unitMemoryRate q lam₀ lam₁ W₀ W₁ T₀ T₁ T_swp =
      q * unifiedSwapRate (unitOptC0 lam₁ T₀ T₁ T_swp) (unitOptC1 lam₀ T₀ T₁ T_swp)
        (unitOptX0 lam₀ lam₁ W₀ T₀ T₁ T_swp) (unitOptX1 lam₀ lam₁ W₁ T₀ T₁ T_swp) := by
  set D₀ := unitSwapResetDelay T_swp T₀ T₁ - T₀ + lam₁⁻¹
  set D₁ := unitSwapResetDelay T_swp T₀ T₁ - T₁ + lam₀⁻¹
  set K := 1 + lam₀ * T₀ + lam₁ * T₁
  set α₀ := unitMatchProbConditional lam₁ W₀
  set α₁ := unitMatchProbConditional lam₀ W₁
  have hD0 : D₀ ≠ 0 := (unit_D0_pos hlam₁ hT_swp).ne'
  have hD1 : D₁ ≠ 0 := (unit_D1_pos hlam₀ hT_swp).ne'
  have hK : K ≠ 0 := by positivity
  have hnum : D₀⁻¹ * (α₀ * lam₀ * D₀ / K) + D₁⁻¹ * (α₁ * lam₁ * D₁ / K) =
      (α₀ * lam₀ + α₁ * lam₁) / K := by
    field_simp [hD0, hD1, hK]
  have hden : 1 + α₀ * lam₀ * D₀ / K + α₁ * lam₁ * D₁ / K =
      (K + α₀ * lam₀ * D₀ + α₁ * lam₁ * D₁) / K := by
    field_simp [hK]
  have hden_eq : 1 + (α₀ * lam₀ * (unitSwapResetDelay T_swp T₀ T₁ + lam₁⁻¹) +
        (1 - α₀) * lam₀ * T₀) +
      (α₁ * lam₁ * (unitSwapResetDelay T_swp T₀ T₁ + lam₀⁻¹) + (1 - α₁) * lam₁ * T₁) =
      K + α₀ * lam₀ * D₀ + α₁ * lam₁ * D₁ := by
    dsimp only [K, D₀, D₁]; ring
  rw [unitMemoryRate_def, unifiedSwapRate_def, unitOptC0_def, unitOptC1_def,
    unitOptX0_def, unitOptX1_def]
  change q * (α₀ * lam₀ + α₁ * lam₁) /
      (1 + (α₀ * lam₀ * (unitSwapResetDelay T_swp T₀ T₁ + lam₁⁻¹) + (1 - α₀) * lam₀ * T₀) +
        (α₁ * lam₁ * (unitSwapResetDelay T_swp T₀ T₁ + lam₀⁻¹) + (1 - α₁) * lam₁ * T₁)) =
    q * ((D₀⁻¹ * (α₀ * lam₀ * D₀ / K) + D₁⁻¹ * (α₁ * lam₁ * D₁ / K)) /
      (1 + α₀ * lam₀ * D₀ / K + α₁ * lam₁ * D₁ / K))
  rw [hnum, hden, div_div_div_cancel_right₀ hK, hden_eq, mul_div_assoc]

/-- Unit-memory boundary gradient positivity on the `x₀ = xbar₀` face. -/
theorem unitOpt_corner_cond0 {lam₀ lam₁ W₀ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₀ : 0 ≤ W₀)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    0 < unitOptC1 lam₀ T₀ T₁ T_swp +
      (unitOptC1 lam₀ T₀ T₁ T_swp - unitOptC0 lam₁ T₀ T₁ T_swp) *
        unitOptX0 lam₀ lam₁ W₀ T₀ T₁ T_swp := by
  set D₀ := unitSwapResetDelay T_swp T₀ T₁ - T₀ + lam₁⁻¹
  set D₁ := unitSwapResetDelay T_swp T₀ T₁ - T₁ + lam₀⁻¹
  set K := 1 + lam₀ * T₀ + lam₁ * T₁
  set α₀ := unitMatchProbConditional lam₁ W₀
  have hD0 : 0 < D₀ := unit_D0_pos hlam₁ hT_swp
  have hD1 : 0 < D₁ := unit_D1_pos hlam₀ hT_swp
  have hK : 0 < K := by positivity
  have hα_nn : 0 ≤ α₀ := unitMatchProbConditional_nonneg hlam₁ hW₀
  have hα_lt : α₀ < 1 := unitMatchProbConditional_lt_one lam₁ W₀
  have hrewrite : D₁⁻¹ + (D₁⁻¹ - D₀⁻¹) * (α₀ * lam₀ * D₀ / K) =
      (K - α₀ * lam₀ * (D₁ - D₀)) / (D₁ * K) := by
    field_simp [hD0.ne', hD1.ne', hK.ne']; ring
  rw [unitOptC0_def, unitOptC1_def, unitOptX0_def]
  change 0 < D₁⁻¹ + (D₁⁻¹ - D₀⁻¹) * (α₀ * lam₀ * D₀ / K)
  rw [hrewrite]
  refine div_pos ?_ (mul_pos hD1 hK)
  rcases le_total D₁ D₀ with hle | hle
  · have hnonpos : α₀ * lam₀ * (D₁ - D₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα_nn hlam₀.le) (by linarith)
    linarith
  · have hdiff : lam₀ * (D₁ - D₀) = lam₀ * T₀ - lam₀ * T₁ + 1 - lam₀ * lam₁⁻¹ := by
      dsimp only [D₀, D₁]; field_simp [hlam₀.ne']; ring
    have hstrict : lam₀ * (D₁ - D₀) < K := by
      have : 0 < lam₀ * lam₁⁻¹ := mul_pos hlam₀ (inv_pos.mpr hlam₁)
      dsimp only [K]; nlinarith
    have hstep : α₀ * (lam₀ * (D₁ - D₀)) ≤ lam₀ * (D₁ - D₀) :=
      mul_le_of_le_one_left (mul_nonneg hlam₀.le (by linarith)) hα_lt.le
    linarith

/-- Unit-memory boundary gradient positivity on the `x₁ = xbar₁` face. -/
theorem unitOpt_corner_cond1 {lam₀ lam₁ W₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hW₁ : 0 ≤ W₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    0 < unitOptC0 lam₁ T₀ T₁ T_swp +
      (unitOptC0 lam₁ T₀ T₁ T_swp - unitOptC1 lam₀ T₀ T₁ T_swp) *
        unitOptX1 lam₀ lam₁ W₁ T₀ T₁ T_swp := by
  have hsym := unitOpt_corner_cond0 (lam₀ := lam₁) (lam₁ := lam₀) (W₀ := W₁)
    (T₀ := T₁) (T₁ := T₀) (T_swp := T_swp) hlam₁ hlam₀ hW₁ hT₁ hT₀ hT_swp
  have hTp : unitSwapResetDelay T_swp T₁ T₀ = unitSwapResetDelay T_swp T₀ T₁ := by
    rw [unitSwapResetDelay_def, unitSwapResetDelay_def, max_comm]
  have hC0 : unitOptC0 lam₀ T₁ T₀ T_swp = unitOptC1 lam₀ T₀ T₁ T_swp := by
    rw [unitOptC0_def, unitOptC1_def, hTp]
  have hC1 : unitOptC1 lam₁ T₁ T₀ T_swp = unitOptC0 lam₁ T₀ T₁ T_swp := by
    rw [unitOptC1_def, unitOptC0_def, hTp]
  have hX : unitOptX0 lam₁ lam₀ W₁ T₁ T₀ T_swp = unitOptX1 lam₀ lam₁ W₁ T₀ T₁ T_swp := by
    rw [unitOptX0_def, unitOptX1_def, hTp]; ring
  rwa [hC0, hC1, hX] at hsym

/-- Corner optimality for unit-memory queues in `x`-coordinates: `(xbar₀, xbar₁)` is the unique
global maximizer of `unifiedSwapRate` over `[0, xbar₀] × [0, xbar₁]`. -/
theorem theorem3_unitMemory_x_optimal {lam₀ lam₁ Wbar₀ Wbar₁ T₀ T₁ T_swp : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hWbar₀ : 0 ≤ Wbar₀) (hWbar₁ : 0 ≤ Wbar₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    let c₀ := unitOptC0 lam₁ T₀ T₁ T_swp
    let c₁ := unitOptC1 lam₀ T₀ T₁ T_swp
    let xbar₀ := unitOptX0 lam₀ lam₁ Wbar₀ T₀ T₁ T_swp
    let xbar₁ := unitOptX1 lam₀ lam₁ Wbar₁ T₀ T₁ T_swp
    IsMaxOn (fun x : ℝ × ℝ ↦ unifiedSwapRate c₀ c₁ x.1 x.2)
        (Icc 0 xbar₀ ×ˢ Icc 0 xbar₁) (xbar₀, xbar₁) ∧
      ∀ x ∈ Icc 0 xbar₀ ×ˢ Icc 0 xbar₁, x ≠ (xbar₀, xbar₁) →
        unifiedSwapRate c₀ c₁ x.1 x.2 < unifiedSwapRate c₀ c₁ xbar₀ xbar₁ := by
  intro c₀ c₁ xbar₀ xbar₁
  have hc₀ := unitOptC0_pos (T₀ := T₀) (T₁ := T₁) hlam₁ hT_swp
  have hc₁ := unitOptC1_pos (T₀ := T₀) (T₁ := T₁) hlam₀ hT_swp
  have hb0 := unitOpt_corner_cond0 (W₀ := Wbar₀) hlam₀ hlam₁ hWbar₀ hT₀ hT₁ hT_swp
  have hb1 := unitOpt_corner_cond1 (W₁ := Wbar₁) hlam₀ hlam₁ hWbar₁ hT₀ hT₁ hT_swp
  refine ⟨isMaxOn_unifiedSwapRate_box hc₀.le hc₁.le hb0.le hb1.le,
    fun x hx hne ↦ unifiedSwapRate_lt_of_corner_cond hc₀ hc₁
      hx.1.1 hx.1.2 hx.2.1 hx.2.2 hb0 hb1 hne⟩

/-- Corner optimality for unit-memory queues in maximum-holding-time space: `(Wbar₀, Wbar₁)`
uniquely maximizes `unitMemoryRate` over `[0, Wbar₀] × [0, Wbar₁]`. -/
theorem theorem3_unitMemory_mht_optimal {q lam₀ lam₁ Wbar₀ Wbar₁ T₀ T₁ T_swp : ℝ}
    (hq : 0 < q) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hWbar₀ : 0 ≤ Wbar₀) (hWbar₁ : 0 ≤ Wbar₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp) :
    IsMaxOn (fun W : ℝ × ℝ ↦ unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp)
      (Icc 0 Wbar₀ ×ˢ Icc 0 Wbar₁) (Wbar₀, Wbar₁) ∧
      ∀ W ∈ Icc 0 Wbar₀ ×ˢ Icc 0 Wbar₁, W ≠ (Wbar₀, Wbar₁) →
        unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp <
          unitMemoryRate q lam₀ lam₁ Wbar₀ Wbar₁ T₀ T₁ T_swp := by
  have hxopt := theorem3_unitMemory_x_optimal (Wbar₀ := Wbar₀) (Wbar₁ := Wbar₁)
    hlam₀ hlam₁ hWbar₀ hWbar₁ hT₀ hT₁ hT_swp
  have hm0 := unitOptX0_strictMono hlam₀ hlam₁ hT₀ hT₁ hT_swp
  have hm1 := unitOptX1_strictMono hlam₀ hlam₁ hT₀ hT₁ hT_swp
  refine ⟨fun W hW ↦ ?_, fun W hW hne ↦ ?_⟩
  · change unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp ≤
      unitMemoryRate q lam₀ lam₁ Wbar₀ Wbar₁ T₀ T₁ T_swp
    rw [unitMemoryRate_eq_mul_unifiedSwapRate hlam₀ hlam₁ hT₀ hT₁ hT_swp,
      unitMemoryRate_eq_mul_unifiedSwapRate hlam₀ hlam₁ hT₀ hT₁ hT_swp]
    have hle : unifiedSwapRate (unitOptC0 lam₁ T₀ T₁ T_swp) (unitOptC1 lam₀ T₀ T₁ T_swp)
          (unitOptX0 lam₀ lam₁ W.1 T₀ T₁ T_swp) (unitOptX1 lam₀ lam₁ W.2 T₀ T₁ T_swp) ≤
        unifiedSwapRate (unitOptC0 lam₁ T₀ T₁ T_swp) (unitOptC1 lam₀ T₀ T₁ T_swp)
          (unitOptX0 lam₀ lam₁ Wbar₀ T₀ T₁ T_swp) (unitOptX1 lam₀ lam₁ Wbar₁ T₀ T₁ T_swp) :=
      isMaxOn_iff.mp hxopt.1
        (unitOptX0 lam₀ lam₁ W.1 T₀ T₁ T_swp, unitOptX1 lam₀ lam₁ W.2 T₀ T₁ T_swp)
        ⟨⟨unitOptX0_nonneg hlam₀ hlam₁ hW.1.1 hT₀ hT₁ hT_swp, hm0.monotone hW.1.2⟩,
          ⟨unitOptX1_nonneg hlam₀ hlam₁ hW.2.1 hT₀ hT₁ hT_swp, hm1.monotone hW.2.2⟩⟩
    exact mul_le_mul_of_nonneg_left hle hq.le
  · rw [unitMemoryRate_eq_mul_unifiedSwapRate hlam₀ hlam₁ hT₀ hT₁ hT_swp,
      unitMemoryRate_eq_mul_unifiedSwapRate hlam₀ hlam₁ hT₀ hT₁ hT_swp]
    have hneX : (unitOptX0 lam₀ lam₁ W.1 T₀ T₁ T_swp, unitOptX1 lam₀ lam₁ W.2 T₀ T₁ T_swp) ≠
        (unitOptX0 lam₀ lam₁ Wbar₀ T₀ T₁ T_swp, unitOptX1 lam₀ lam₁ Wbar₁ T₀ T₁ T_swp) := fun h ↦
      hne (Prod.ext (hm0.injective (congrArg Prod.fst h)) (hm1.injective (congrArg Prod.snd h)))
    exact mul_lt_mul_of_pos_left
      (hxopt.2 _ ⟨⟨unitOptX0_nonneg hlam₀ hlam₁ hW.1.1 hT₀ hT₁ hT_swp, hm0.monotone hW.1.2⟩,
        ⟨unitOptX1_nonneg hlam₀ hlam₁ hW.2.1 hT₀ hT₁ hT_swp, hm1.monotone hW.2.2⟩⟩ hneX) hq

end UnitMemoryOptimal

/-! ### 3. Multiple-memory (fast-reset BDP) embedding and Theorem 3 -/

section MultiMemoryOptimal

/-- Exact embedding identity: `bdpThroughput = q * unifiedSwapRate (lam₁ 0) (lam₀ 0) E₀ E₁`. -/
theorem bdpThroughput_eq_mul_unifiedSwapRate (q : ℝ) (K₀ K₁ : ℕ) (lam₀ lam₁ : ℕ → ℝ)
    (W₀ W₁ : ℝ) :
    bdpThroughput q K₀ K₁ lam₀ lam₁ W₀ W₁ =
      q * unifiedSwapRate (lam₁ 0) (lam₀ 0)
        (bdpE0 K₀ lam₀ (lam₁ 0) W₀) (bdpE1 K₁ lam₁ (lam₀ 0) W₁) := by
  rw [bdpThroughput_def, unifiedSwapRate_def, mul_div_assoc]

/-- Nonnegativity of `bdpE0` under nonnegative active rates and positive `lam₁0`, `W₀`. -/
theorem bdpE0_nonneg {K₀ : ℕ} {lam₀ : ℕ → ℝ} {lam₁0 W₀ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁0 : 0 ≤ lam₁0) (hW₀ : 0 < W₀) :
    0 ≤ bdpE0 K₀ lam₀ lam₁0 W₀ := by
  rw [bdpE0_def, doubleEndedBDPNegMass_def]
  refine Finset.sum_nonneg fun n hn ↦ Finset.prod_nonneg fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hnK : n ≤ K₀ := (Finset.mem_Icc.mp hn).2
  have hnum : 0 ≤ lam₀ (k - 1) := hlam₀ (k - 1) (by omega)
  have hden : 0 < lam₁0 + (k : ℝ) * W₀⁻¹ := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have : 0 < W₀⁻¹ := inv_pos.mpr hW₀
    positivity
  exact div_nonneg hnum hden.le

/-- Nonnegativity of `bdpE1` under nonnegative active rates and positive `lam₀0`, `W₁`. -/
theorem bdpE1_nonneg {K₁ : ℕ} {lam₁ : ℕ → ℝ} {lam₀0 W₁ : ℝ}
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k) (hlam₀0 : 0 ≤ lam₀0) (hW₁ : 0 < W₁) :
    0 ≤ bdpE1 K₁ lam₁ lam₀0 W₁ := by
  rw [bdpE1_def, doubleEndedBDPPosMass_def]
  exact bdpE0_nonneg hlam₁ hlam₀0 hW₁

/-- Strict monotonicity of `bdpE0` in `W₀ > 0` when `0 < K₀`, `0 < lam₀ 0`, and rates are
nonnegative. -/
theorem bdpE0_strictMonoOn {K₀ : ℕ} {lam₀ : ℕ → ℝ} {lam₁0 : ℝ}
    (hK₀ : 0 < K₀) (hlam₀0 : 0 < lam₀ 0) (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k) (hlam₁0 : 0 ≤ lam₁0) :
    StrictMonoOn (fun W₀ ↦ bdpE0 K₀ lam₀ lam₁0 W₀) (Ioi 0) := by
  intro W₁ hW₁ W₂ hW₂ hlt
  dsimp only
  have hW1 : 0 < W₁ := mem_Ioi.mp hW₁
  have hW2 : 0 < W₂ := mem_Ioi.mp hW₂
  have hinv : W₂⁻¹ < W₁⁻¹ := (inv_lt_inv₀ hW2 hW1).mpr hlt
  rw [bdpE0_def, bdpE0_def, doubleEndedBDPNegMass_def, doubleEndedBDPNegMass_def]
  refine Finset.sum_lt_sum (fun n hn ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK₀⟩, ?_⟩
  · refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · have hk1 := (Finset.mem_Icc.mp hk).1
      have hkn := (Finset.mem_Icc.mp hk).2
      have hnK := (Finset.mem_Icc.mp hn).2
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have := inv_pos.mpr hW1
      exact div_nonneg (hlam₀ (k - 1) (by omega)) (by positivity)
    · have hk1 := (Finset.mem_Icc.mp hk).1
      have hkn := (Finset.mem_Icc.mp hk).2
      have hnK := (Finset.mem_Icc.mp hn).2
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden2 : 0 < lam₁0 + (k : ℝ) * W₂⁻¹ := by have := inv_pos.mpr hW2; positivity
      exact div_le_div_of_nonneg_left (hlam₀ (k - 1) (by omega)) hden2 (by nlinarith)
  · simp only [Finset.Icc_self, Finset.prod_singleton, Nat.sub_self, Nat.cast_one, one_mul]
    have hden2 : 0 < lam₁0 + W₂⁻¹ := by have := inv_pos.mpr hW2; positivity
    exact div_lt_div_of_pos_left hlam₀0 hden2 (by linarith)

/-- Strict monotonicity of `bdpE1` in `W₁ > 0` when `0 < K₁`, `0 < lam₁ 0`, and rates are
nonnegative. -/
theorem bdpE1_strictMonoOn {K₁ : ℕ} {lam₁ : ℕ → ℝ} {lam₀0 : ℝ}
    (hK₁ : 0 < K₁) (hlam₁0 : 0 < lam₁ 0) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k) (hlam₀0 : 0 ≤ lam₀0) :
    StrictMonoOn (fun W₁ ↦ bdpE1 K₁ lam₁ lam₀0 W₁) (Ioi 0) :=
  bdpE0_strictMonoOn hK₁ hlam₁0 hlam₁ hlam₀0

/-- Geometric series identity `c₁ / (c₀ - c₁) = ∑' n : ℕ, (c₁ / c₀) ^ (n + 1)` for `0 ≤ c₁ < c₀`. -/
theorem div_sub_eq_tsum_pow_succ {c₀ c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₀) :
    c₁ / (c₀ - c₁) = ∑' n : ℕ, (c₁ / c₀) ^ (n + 1) := by
  have hc₀ : 0 < c₀ := hc₁.trans_lt hlt
  have hr0 : 0 ≤ c₁ / c₀ := div_nonneg hc₁ hc₀.le
  have hr1 : c₁ / c₀ < 1 := (div_lt_one hc₀).mpr hlt
  have hsum : HasSum (fun n : ℕ ↦ (c₁ / c₀) * (c₁ / c₀) ^ n) ((c₁ / c₀) * (1 - c₁ / c₀)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (c₁ / c₀)
  have htsum : (∑' n : ℕ, (c₁ / c₀) ^ (n + 1)) = (c₁ / c₀) * (1 - c₁ / c₀)⁻¹ := by
    simpa only [pow_succ'] using hsum.tsum_eq
  rw [htsum]
  have hsub : c₀ - c₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h1sub : 1 - c₁ / c₀ ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [hc₀.ne', hsub, h1sub]

/-- Strict geometric-series truncation bound `∑ n ∈ Icc 1 K, (c₁ / c₀) ^ n < c₁ / (c₀ - c₁)` for
`0 < c₁ < c₀`. -/
theorem sum_Icc_pow_lt_div_sub (K : ℕ) {c₀ c₁ : ℝ} (hc₁ : 0 < c₁) (hlt : c₁ < c₀) :
    ∑ n ∈ Finset.Icc 1 K, (c₁ / c₀) ^ n < c₁ / (c₀ - c₁) := by
  have hc₀ : 0 < c₀ := hc₁.trans hlt
  have hr0 : 0 < c₁ / c₀ := div_pos hc₁ hc₀
  have hr1 : c₁ / c₀ < 1 := (div_lt_one hc₀).mpr hlt
  have hsum : Summable (fun n : ℕ ↦ (c₁ / c₀) ^ (n + 1)) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_lt_one hr0.le hr1).summable.mul_left (c₁ / c₀)
  have hreidx : ∑ n ∈ Finset.Icc 1 K, (c₁ / c₀) ^ n =
      ∑ n ∈ Finset.range K, (c₁ / c₀) ^ (n + 1) := by
    refine Finset.sum_nbij' (fun n ↦ n - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; omega
    · intro m _; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; congr 1; omega
  rw [hreidx, div_sub_eq_tsum_pow_succ hc₁.le hlt]
  have hsplit := hsum.sum_add_tsum_nat_add K
  have htail : 0 < ∑' n : ℕ, (c₁ / c₀) ^ (n + K + 1) := by
    have hsumK : Summable (fun n : ℕ ↦ (c₁ / c₀) ^ (n + K + 1)) :=
      (summable_nat_add_iff K).mpr hsum
    have h0 : (c₁ / c₀) ^ (0 + K + 1) ≤ ∑' n : ℕ, (c₁ / c₀) ^ (n + K + 1) :=
      hsumK.le_tsum 0 (fun m _ ↦ pow_nonneg hr0.le _)
    exact lt_of_lt_of_le (pow_pos hr0 _) h0
  linarith

/-- Termwise upper bound `bdpE0 K₀ lam₀ (lam₁ 0) W₀ ≤ ∑ n ∈ Icc 1 K₀, (lam₀ 0 / lam₁ 0) ^ n` when
`0 ≤ lam₀ k ≤ lam₀ 0` for all `k < K₀` and `0 < lam₁ 0`, `0 < W₀`. -/
theorem bdpE0_le_geom_sum {K₀ : ℕ} {lam₀ : ℕ → ℝ} {lam₁0 W₀ : ℝ}
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0) (hlam₁0 : 0 < lam₁0) (hW₀ : 0 < W₀) :
    bdpE0 K₀ lam₀ lam₁0 W₀ ≤ ∑ n ∈ Finset.Icc 1 K₀, (lam₀ 0 / lam₁0) ^ n := by
  rw [bdpE0_def, doubleEndedBDPNegMass_def]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hnK : n ≤ K₀ := (Finset.mem_Icc.mp hn).2
  have hprod_const : (lam₀ 0 / lam₁0) ^ n = ∏ _k ∈ Finset.Icc 1 n, (lam₀ 0 / lam₁0) := by
    rw [Finset.prod_const, Nat.card_Icc]; simp
  rw [hprod_const]
  refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hk1 := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    have hden : 0 < lam₁0 + (k : ℝ) * W₀⁻¹ := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have := inv_pos.mpr hW₀
      positivity
    exact div_nonneg (hlam₀ (k - 1) (by omega)).1 hden.le
  · have hk1 := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    have hden_le : lam₁0 ≤ lam₁0 + (k : ℝ) * W₀⁻¹ := by
      have : 0 ≤ (k : ℝ) * W₀⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hW₀).le
      linarith
    exact (div_le_div_of_nonneg_left (hlam₀ (k - 1) (by omega)).1 hlam₁0 hden_le).trans
      (div_le_div_of_nonneg_right (hlam₀ (k - 1) (by omega)).2 hlam₁0.le)

/-- Strict geometric-series bound `bdpE0 < lam₀ 0 / (lam₁ 0 - lam₀ 0)` when
`0 < lam₀ 0 < lam₁ 0`. -/
theorem bdpE0_lt_div_sub {K₀ : ℕ} {lam₀ : ℕ → ℝ} {lam₁0 W₀ : ℝ}
    (hlam₀0 : 0 < lam₀ 0) (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0)
    (hlt : lam₀ 0 < lam₁0) (hW₀ : 0 < W₀) :
    bdpE0 K₀ lam₀ lam₁0 W₀ < lam₀ 0 / (lam₁0 - lam₀ 0) :=
  (bdpE0_le_geom_sum hlam₀ (hlam₀0.trans hlt) hW₀).trans_lt (sum_Icc_pow_lt_div_sub K₀ hlam₀0 hlt)

/-- Strict geometric-series bound `bdpE1 < lam₁ 0 / (lam₀ 0 - lam₁ 0)` when
`0 < lam₁ 0 < lam₀ 0`. -/
theorem bdpE1_lt_div_sub {K₁ : ℕ} {lam₁ : ℕ → ℝ} {lam₀0 W₁ : ℝ}
    (hlam₁0 : 0 < lam₁ 0) (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0)
    (hlt : lam₁ 0 < lam₀0) (hW₁ : 0 < W₁) :
    bdpE1 K₁ lam₁ lam₀0 W₁ < lam₁ 0 / (lam₀0 - lam₁ 0) :=
  bdpE0_lt_div_sub hlam₁0 hlam₁ hlt hW₁

/-- Multi-memory boundary gradient positivity on the `x₀ = E₀(Wbar₀)` face. -/
theorem multiOpt_corner_cond0 {K₀ : ℕ} {lam₀ : ℕ → ℝ} {lam₁0 Wbar₀ : ℝ}
    (hlam₀0 : 0 < lam₀ 0) (hlam₁0 : 0 < lam₁0)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0) (hWbar₀ : 0 < Wbar₀) :
    0 < lam₀ 0 + (lam₀ 0 - lam₁0) * bdpE0 K₀ lam₀ lam₁0 Wbar₀ := by
  rcases lt_or_ge (lam₀ 0) lam₁0 with hlt | hge
  · have hbound := bdpE0_lt_div_sub hlam₀0 hlam₀ hlt hWbar₀
    have hsub : 0 < lam₁0 - lam₀ 0 := sub_pos.mpr hlt
    have hmul : bdpE0 K₀ lam₀ lam₁0 Wbar₀ * (lam₁0 - lam₀ 0) < lam₀ 0 :=
      (lt_div_iff₀ hsub).mp hbound
    linarith
  · have hE0 : 0 ≤ bdpE0 K₀ lam₀ lam₁0 Wbar₀ :=
      bdpE0_nonneg (fun k hk ↦ (hlam₀ k hk).1) hlam₁0.le hWbar₀
    nlinarith

/-- Multi-memory boundary gradient positivity on the `x₁ = E₁(Wbar₁)` face. -/
theorem multiOpt_corner_cond1 {K₁ : ℕ} {lam₁ : ℕ → ℝ} {lam₀0 Wbar₁ : ℝ}
    (hlam₀0 : 0 < lam₀0) (hlam₁0 : 0 < lam₁ 0)
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0) (hWbar₁ : 0 < Wbar₁) :
    0 < lam₁ 0 + (lam₁ 0 - lam₀0) * bdpE1 K₁ lam₁ lam₀0 Wbar₁ :=
  multiOpt_corner_cond0 hlam₁0 hlam₀0 hlam₁ hWbar₁

/-- Corner optimality for fast-reset multiple-memory queues in `x`-coordinates:
`(E₀(Wbar₀), E₁(Wbar₁))` is the unique global maximizer of `unifiedSwapRate (lam₁ 0) (lam₀ 0)`
over `[0, E₀(Wbar₀)] × [0, E₁(Wbar₁)]`. -/
theorem theorem3_multiMemory_x_optimal {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ} {Wbar₀ Wbar₁ : ℝ}
    (hlam₀0 : 0 < lam₀ 0) (hlam₁0 : 0 < lam₁ 0)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0)
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0)
    (hWbar₀ : 0 < Wbar₀) (hWbar₁ : 0 < Wbar₁) :
    let xbar₀ := bdpE0 K₀ lam₀ (lam₁ 0) Wbar₀
    let xbar₁ := bdpE1 K₁ lam₁ (lam₀ 0) Wbar₁
    IsMaxOn (fun x : ℝ × ℝ ↦ unifiedSwapRate (lam₁ 0) (lam₀ 0) x.1 x.2)
        (Icc 0 xbar₀ ×ˢ Icc 0 xbar₁) (xbar₀, xbar₁) ∧
      ∀ x ∈ Icc 0 xbar₀ ×ˢ Icc 0 xbar₁, x ≠ (xbar₀, xbar₁) →
        unifiedSwapRate (lam₁ 0) (lam₀ 0) x.1 x.2 <
          unifiedSwapRate (lam₁ 0) (lam₀ 0) xbar₀ xbar₁ := by
  intro xbar₀ xbar₁
  have hb0 := multiOpt_corner_cond0 hlam₀0 hlam₁0 hlam₀ hWbar₀
  have hb1 := multiOpt_corner_cond1 hlam₀0 hlam₁0 hlam₁ hWbar₁
  refine ⟨isMaxOn_unifiedSwapRate_box hlam₁0.le hlam₀0.le hb0.le hb1.le,
    fun x hx hne ↦ unifiedSwapRate_lt_of_corner_cond hlam₁0 hlam₀0
      hx.1.1 hx.1.2 hx.2.1 hx.2.2 hb0 hb1 hne⟩

/-- Corner optimality for fast-reset multiple-memory queues in maximum-holding-time space:
`(Wbar₀, Wbar₁)` uniquely maximizes `bdpThroughput` over `(0, Wbar₀] × (0, Wbar₁]` when both links
have positive capacity (`0 < K₀`, `0 < K₁`). -/
theorem theorem3_multiMemory_mht_optimal {q : ℝ} {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    {Wbar₀ Wbar₁ : ℝ} (hq : 0 < q) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hlam₀0 : 0 < lam₀ 0) (hlam₁0 : 0 < lam₁ 0)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0)
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0)
    (hWbar₀ : 0 < Wbar₀) (hWbar₁ : 0 < Wbar₁) :
    IsMaxOn (fun W : ℝ × ℝ ↦ bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2)
      (Ioc 0 Wbar₀ ×ˢ Ioc 0 Wbar₁) (Wbar₀, Wbar₁) ∧
      ∀ W ∈ Ioc 0 Wbar₀ ×ˢ Ioc 0 Wbar₁, W ≠ (Wbar₀, Wbar₁) →
        bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2 <
          bdpThroughput q K₀ K₁ lam₀ lam₁ Wbar₀ Wbar₁ := by
  have hxopt := theorem3_multiMemory_x_optimal hlam₀0 hlam₁0 hlam₀ hlam₁ hWbar₀ hWbar₁
  have hm0 := bdpE0_strictMonoOn hK₀ hlam₀0 (fun k hk ↦ (hlam₀ k hk).1) hlam₁0.le
  have hm1 := bdpE1_strictMonoOn hK₁ hlam₁0 (fun k hk ↦ (hlam₁ k hk).1) hlam₀0.le
  refine ⟨fun W hW ↦ ?_, fun W hW hne ↦ ?_⟩
  · change bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2 ≤ bdpThroughput q K₀ K₁ lam₀ lam₁ Wbar₀ Wbar₁
    rw [bdpThroughput_eq_mul_unifiedSwapRate, bdpThroughput_eq_mul_unifiedSwapRate]
    have hle : unifiedSwapRate (lam₁ 0) (lam₀ 0)
          (bdpE0 K₀ lam₀ (lam₁ 0) W.1) (bdpE1 K₁ lam₁ (lam₀ 0) W.2) ≤
        unifiedSwapRate (lam₁ 0) (lam₀ 0)
          (bdpE0 K₀ lam₀ (lam₁ 0) Wbar₀) (bdpE1 K₁ lam₁ (lam₀ 0) Wbar₁) :=
      isMaxOn_iff.mp hxopt.1 (bdpE0 K₀ lam₀ (lam₁ 0) W.1, bdpE1 K₁ lam₁ (lam₀ 0) W.2)
        ⟨⟨bdpE0_nonneg (fun k hk ↦ (hlam₀ k hk).1) hlam₁0.le hW.1.1,
            hm0.monotoneOn hW.1.1 hWbar₀ hW.1.2⟩,
          ⟨bdpE1_nonneg (fun k hk ↦ (hlam₁ k hk).1) hlam₀0.le hW.2.1,
            hm1.monotoneOn hW.2.1 hWbar₁ hW.2.2⟩⟩
    exact mul_le_mul_of_nonneg_left hle hq.le
  · rw [bdpThroughput_eq_mul_unifiedSwapRate, bdpThroughput_eq_mul_unifiedSwapRate]
    have hneX : (bdpE0 K₀ lam₀ (lam₁ 0) W.1, bdpE1 K₁ lam₁ (lam₀ 0) W.2) ≠
        (bdpE0 K₀ lam₀ (lam₁ 0) Wbar₀, bdpE1 K₁ lam₁ (lam₀ 0) Wbar₁) := fun h ↦
      hne (Prod.ext (hm0.injOn hW.1.1 hWbar₀ (congrArg Prod.fst h))
        (hm1.injOn hW.2.1 hWbar₁ (congrArg Prod.snd h)))
    exact mul_lt_mul_of_pos_left
      (hxopt.2 _ ⟨⟨bdpE0_nonneg (fun k hk ↦ (hlam₀ k hk).1) hlam₁0.le hW.1.1,
          hm0.monotoneOn hW.1.1 hWbar₀ hW.1.2⟩,
        ⟨bdpE1_nonneg (fun k hk ↦ (hlam₁ k hk).1) hlam₀0.le hW.2.1,
          hm1.monotoneOn hW.2.1 hWbar₁ hW.2.2⟩⟩ hneX) hq

end MultiMemoryOptimal

/-! ### 4. Markovian fidelity-constrained optimal MHTs and symmetry -/

section FidelityConstrainedMarkovian

/-- Maximum holding time bound `Wbar₀ = (A_thr - A₀) / γ₀₁` for link `0`. -/
def optMHT0 (A_thr A₀ γ₀₁ : ℝ) : ℝ := (A_thr - A₀) / γ₀₁

/-- Definitional expansion of `optMHT0`. -/
theorem optMHT0_def (A_thr A₀ γ₀₁ : ℝ) : optMHT0 A_thr A₀ γ₀₁ = (A_thr - A₀) / γ₀₁ := rfl

/-- Maximum holding time bound `Wbar₁ = (A_thr - A₀) / γ₁₂` for link `1`. -/
def optMHT1 (A_thr A₀ γ₁₂ : ℝ) : ℝ := (A_thr - A₀) / γ₁₂

/-- Definitional expansion of `optMHT1`. -/
theorem optMHT1_def (A_thr A₀ γ₁₂ : ℝ) : optMHT1 A_thr A₀ γ₁₂ = (A_thr - A₀) / γ₁₂ := rfl

/-- Exact equivalence between `totalAgeMax ≤ A_thr` and `W₀ ≤ optMHT0 ∧ W₁ ≤ optMHT1`. -/
theorem totalAgeMax_le_iff_le_optMHT {A₀ γ₀₁ γ₁₂ W₀ W₁ A_thr : ℝ}
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂) :
    totalAgeMax A₀ γ₀₁ γ₁₂ W₀ W₁ ≤ A_thr ↔
      W₀ ≤ optMHT0 A_thr A₀ γ₀₁ ∧ W₁ ≤ optMHT1 A_thr A₀ γ₁₂ :=
  totalAgeMax_le_iff hγ₀₁ hγ₁₂

/-- Symmetry: when the end-node dephasing rates coincide (`γ₀ = γ₂`), the optimal MHT bounds are
equal (`Wbar₀ = Wbar₁`). -/
theorem optMHT0_eq_optMHT1_of_eq_endDephasing {A_thr A₀ γ₀ γ₁ γ₂ : ℝ} (hγ : γ₀ = γ₂) :
    optMHT0 A_thr A₀ (γ₀ + γ₁) = optMHT1 A_thr A₀ (γ₁ + γ₂) := by
  rw [optMHT0_def, optMHT1_def, hγ, add_comm]

/-- Heterogeneity: when `A₀ < A_thr`, `0 < γ₀ + γ₁`, `0 < γ₁ + γ₂`, and `γ₀ ≠ γ₂`, the optimal
MHT bounds differ (`Wbar₀ ≠ Wbar₁`). -/
theorem optMHT0_ne_optMHT1_of_ne_endDephasing {A_thr A₀ γ₀ γ₁ γ₂ : ℝ}
    (hA : A₀ < A_thr) (hγ₀₁ : 0 < γ₀ + γ₁) (hγ₁₂ : 0 < γ₁ + γ₂) (hne : γ₀ ≠ γ₂) :
    optMHT0 A_thr A₀ (γ₀ + γ₁) ≠ optMHT1 A_thr A₀ (γ₁ + γ₂) := by
  rw [optMHT0_def, optMHT1_def, ne_eq, div_eq_div_iff hγ₀₁.ne' hγ₁₂.ne']
  intro h
  have hsub : A_thr - A₀ ≠ 0 := (sub_pos.mpr hA).ne'
  have heq := mul_left_cancel₀ hsub h
  exact hne (by linarith)

/-- Fidelity-constrained optimal maximum holding times for unit-memory queues: under
`(1 + v₀₂) / 4 < F_req < F_max`, `(optMHT0, optMHT1)` is strictly positive, saturates the strict
fidelity constraint, and uniquely maximizes `unitMemoryRate` over all nonnegative MHT pairs
satisfying `A_max ≤ A_thr`. -/
theorem theorem3_unitMemory_fidelity_constrained
    {q lam₀ lam₁ T₀ T₁ T_swp v₀₂ w01B w12B F_req A₀ γ₀₁ γ₁₂ : ℝ}
    (hq : 0 < q) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT_swp : 0 ≤ T_swp)
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B)
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂)
    (hF_lo : (1 + v₀₂) / 4 < F_req) (hF_hi : F_req < maxE2EFidelity v₀₂ w01B w12B A₀) :
    let A_thr := ageThreshold v₀₂ w01B w12B F_req
    let Wbar₀ := optMHT0 A_thr A₀ γ₀₁
    let Wbar₁ := optMHT1 A_thr A₀ γ₁₂
    let S := {W : ℝ × ℝ | 0 ≤ W.1 ∧ 0 ≤ W.2 ∧ totalAgeMax A₀ γ₀₁ γ₁₂ W.1 W.2 ≤ A_thr}
    0 < Wbar₀ ∧ 0 < Wbar₁ ∧ (Wbar₀, Wbar₁) ∈ S ∧
      markovianE2EFidelity v₀₂ w01B w12B (totalAgeMax A₀ γ₀₁ γ₁₂ Wbar₀ Wbar₁) = F_req ∧
      IsMaxOn (fun W : ℝ × ℝ ↦ unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp)
        S (Wbar₀, Wbar₁) ∧
      ∀ W ∈ S, W ≠ (Wbar₀, Wbar₁) →
        unitMemoryRate q lam₀ lam₁ W.1 W.2 T₀ T₁ T_swp <
          unitMemoryRate q lam₀ lam₁ Wbar₀ Wbar₁ T₀ T₁ T_swp := by
  intro A_thr Wbar₀ Wbar₁ S
  have hA : A₀ < A_thr := (lt_maxE2EFidelity_iff_lt_ageThreshold hv hw01 hw12 hF_lo).mp hF_hi
  have hWbar₀ : 0 < Wbar₀ := div_pos (sub_pos.mpr hA) hγ₀₁
  have hWbar₁ : 0 < Wbar₁ := div_pos (sub_pos.mpr hA) hγ₁₂
  have hS_eq : S = Icc 0 Wbar₀ ×ˢ Icc 0 Wbar₁ := by
    ext ⟨W₀, W₁⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc,
      totalAgeMax_le_iff_le_optMHT hγ₀₁ hγ₁₂]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
      fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hmax_eq : totalAgeMax A₀ γ₀₁ γ₁₂ Wbar₀ Wbar₁ = A_thr := by
    dsimp only [Wbar₀, Wbar₁]
    rw [totalAgeMax_def, optMHT0_def, optMHT1_def,
      mul_div_cancel₀ _ hγ₀₁.ne', mul_div_cancel₀ _ hγ₁₂.ne', max_self]; ring
  have hopt := theorem3_unitMemory_mht_optimal hq hlam₀ hlam₁ hWbar₀.le hWbar₁.le hT₀ hT₁ hT_swp
  refine ⟨hWbar₀, hWbar₁, hS_eq.symm ▸ ⟨⟨hWbar₀.le, le_rfl⟩, ⟨hWbar₁.le, le_rfl⟩⟩, ?_,
    hS_eq.symm ▸ hopt.1, hS_eq.symm ▸ hopt.2⟩
  rw [hmax_eq]
  exact markovianE2EFidelity_ageThreshold hv hw01 hw12 hF_lo

/-- Fidelity-constrained optimal maximum holding times for fast-reset multiple-memory queues: under
`(1 + v₀₂) / 4 < F_req < F_max` and `0 ≤ lam_i k ≤ lam_i 0`, `(optMHT0, optMHT1)` uniquely
maximizes `bdpThroughput` over all positive MHT pairs satisfying `A_max ≤ A_thr`. -/
theorem theorem3_multiMemory_fidelity_constrained
    {q v₀₂ w01B w12B F_req A₀ γ₀₁ γ₁₂ : ℝ} {K₀ K₁ : ℕ} {lam₀ lam₁ : ℕ → ℝ}
    (hq : 0 < q) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hlam₀0 : 0 < lam₀ 0) (hlam₁0 : 0 < lam₁ 0)
    (hlam₀ : ∀ k < K₀, 0 ≤ lam₀ k ∧ lam₀ k ≤ lam₀ 0)
    (hlam₁ : ∀ k < K₁, 0 ≤ lam₁ k ∧ lam₁ k ≤ lam₁ 0)
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B)
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂)
    (hF_lo : (1 + v₀₂) / 4 < F_req) (hF_hi : F_req < maxE2EFidelity v₀₂ w01B w12B A₀) :
    let A_thr := ageThreshold v₀₂ w01B w12B F_req
    let Wbar₀ := optMHT0 A_thr A₀ γ₀₁
    let Wbar₁ := optMHT1 A_thr A₀ γ₁₂
    let S := {W : ℝ × ℝ | 0 < W.1 ∧ 0 < W.2 ∧ totalAgeMax A₀ γ₀₁ γ₁₂ W.1 W.2 ≤ A_thr}
    0 < Wbar₀ ∧ 0 < Wbar₁ ∧ (Wbar₀, Wbar₁) ∈ S ∧
      markovianE2EFidelity v₀₂ w01B w12B (totalAgeMax A₀ γ₀₁ γ₁₂ Wbar₀ Wbar₁) = F_req ∧
      IsMaxOn (fun W : ℝ × ℝ ↦ bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2) S (Wbar₀, Wbar₁) ∧
      ∀ W ∈ S, W ≠ (Wbar₀, Wbar₁) →
        bdpThroughput q K₀ K₁ lam₀ lam₁ W.1 W.2 <
          bdpThroughput q K₀ K₁ lam₀ lam₁ Wbar₀ Wbar₁ := by
  intro A_thr Wbar₀ Wbar₁ S
  have hA : A₀ < A_thr := (lt_maxE2EFidelity_iff_lt_ageThreshold hv hw01 hw12 hF_lo).mp hF_hi
  have hWbar₀ : 0 < Wbar₀ := div_pos (sub_pos.mpr hA) hγ₀₁
  have hWbar₁ : 0 < Wbar₁ := div_pos (sub_pos.mpr hA) hγ₁₂
  have hS_eq : S = Ioc 0 Wbar₀ ×ˢ Ioc 0 Wbar₁ := by
    ext ⟨W₀, W₁⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc,
      totalAgeMax_le_iff_le_optMHT hγ₀₁ hγ₁₂]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
      fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hmax_eq : totalAgeMax A₀ γ₀₁ γ₁₂ Wbar₀ Wbar₁ = A_thr := by
    dsimp only [Wbar₀, Wbar₁]
    rw [totalAgeMax_def, optMHT0_def, optMHT1_def,
      mul_div_cancel₀ _ hγ₀₁.ne', mul_div_cancel₀ _ hγ₁₂.ne', max_self]; ring
  have hopt := theorem3_multiMemory_mht_optimal hq hK₀ hK₁ hlam₀0 hlam₁0 hlam₀ hlam₁ hWbar₀ hWbar₁
  refine ⟨hWbar₀, hWbar₁, hS_eq.symm ▸ ⟨⟨hWbar₀, le_rfl⟩, ⟨hWbar₁, le_rfl⟩⟩, ?_,
    hS_eq.symm ▸ hopt.1, hS_eq.symm ▸ hopt.2⟩
  rw [hmax_eq]
  exact markovianE2EFidelity_ageThreshold hv hw01 hw12 hF_lo

/-- Specialization of `theorem3_multiMemory_fidelity_constrained` to memory multiplexing
`λ_{i|n} = (K_i - n) λ_i*`. -/
theorem theorem3_multiplexing_fidelity_constrained
    {q lam₀Star lam₁Star v₀₂ w01B w12B F_req A₀ γ₀₁ γ₁₂ : ℝ} {K₀ K₁ : ℕ}
    (hq : 0 < q) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (hlam₀ : 0 < lam₀Star) (hlam₁ : 0 < lam₁Star)
    (hv : 0 < v₀₂) (hw01 : 0 < w01B) (hw12 : 0 < w12B)
    (hγ₀₁ : 0 < γ₀₁) (hγ₁₂ : 0 < γ₁₂)
    (hF_lo : (1 + v₀₂) / 4 < F_req) (hF_hi : F_req < maxE2EFidelity v₀₂ w01B w12B A₀) :
    let A_thr := ageThreshold v₀₂ w01B w12B F_req
    let Wbar₀ := optMHT0 A_thr A₀ γ₀₁
    let Wbar₁ := optMHT1 A_thr A₀ γ₁₂
    let S := {W : ℝ × ℝ | 0 < W.1 ∧ 0 < W.2 ∧ totalAgeMax A₀ γ₀₁ γ₁₂ W.1 W.2 ≤ A_thr}
    0 < Wbar₀ ∧ 0 < Wbar₁ ∧ (Wbar₀, Wbar₁) ∈ S ∧
      markovianE2EFidelity v₀₂ w01B w12B (totalAgeMax A₀ γ₀₁ γ₁₂ Wbar₀ Wbar₁) = F_req ∧
      IsMaxOn (fun W : ℝ × ℝ ↦ bdpThroughput q K₀ K₁
          (muxArrivalRate K₀ lam₀Star) (muxArrivalRate K₁ lam₁Star) W.1 W.2)
        S (Wbar₀, Wbar₁) ∧
      ∀ W ∈ S, W ≠ (Wbar₀, Wbar₁) →
        bdpThroughput q K₀ K₁ (muxArrivalRate K₀ lam₀Star) (muxArrivalRate K₁ lam₁Star) W.1 W.2 <
          bdpThroughput q K₀ K₁ (muxArrivalRate K₀ lam₀Star) (muxArrivalRate K₁ lam₁Star)
            Wbar₀ Wbar₁ :=
  theorem3_multiMemory_fidelity_constrained hq hK₀ hK₁
    (muxArrivalRate_pos hK₀ hlam₀) (muxArrivalRate_pos hK₁ hlam₁)
    (fun k hk ↦ ⟨(muxArrivalRate_pos hk hlam₀).le, muxArrivalRate_le_zero K₀ k hlam₀.le⟩)
    (fun k hk ↦ ⟨(muxArrivalRate_pos hk hlam₁).le, muxArrivalRate_le_zero K₁ k hlam₁.le⟩)
    hv hw01 hw12 hγ₀₁ hγ₁₂ hF_lo hF_hi

end FidelityConstrainedMarkovian

/-! ### 5. Intended-domain non-vacuity witness -/

section Witnesses

/-- Concrete physical non-vacuity witness on the asymmetric three-node path (`32 km / 18 km`,
`γ = (5, 10, 10)`, `λ₀* = 76.3`, `λ₁* = 244.5`, `(K₀, K₁) = (4, 2)` multiplexed, `q = 1/2`,
`F_req = 22 / 25`), verifying heterogeneous positive optimal MHTs `Wbar₀ ≠ Wbar₁` and strict
corner optimality for both unit-memory and multiplexed fast-reset multiple-memory queues. -/
theorem exists_optimalHoldingTimes_witness :
    let A₀ : ℝ := totalAgeBase 5 10 10 (17 / 100000) (1 / 10000) (34 / 100000)
      (17 / 100000) (1 / 10000)
    let w01B : ℝ := Real.exp (-32 / 500)
    let w12B : ℝ := Real.exp (-18 / 500)
    let v₀₂ : ℝ := (97 / 100) * (98 / 100)
    let F_req : ℝ := 22 / 25
    let A_thr : ℝ := ageThreshold v₀₂ w01B w12B F_req
    let Wbar₀ : ℝ := optMHT0 A_thr A₀ (5 + 10)
    let Wbar₁ : ℝ := optMHT1 A_thr A₀ (10 + 10)
    0 < Wbar₀ ∧ 0 < Wbar₁ ∧ Wbar₀ ≠ Wbar₁ ∧
      totalAgeMax A₀ (5 + 10) (10 + 10) Wbar₀ Wbar₁ = A_thr ∧
      unitMemoryRate (1 / 2) (763 / 10) (2445 / 10) (Wbar₀ / 2) Wbar₁
          (17 / 100000) (1 / 10000) (34 / 100000) <
        unitMemoryRate (1 / 2) (763 / 10) (2445 / 10) Wbar₀ Wbar₁
          (17 / 100000) (1 / 10000) (34 / 100000) ∧
      bdpThroughput (1 / 2) 4 2 (muxArrivalRate 4 (763 / 10)) (muxArrivalRate 2 (2445 / 10))
          (Wbar₀ / 2) Wbar₁ <
        bdpThroughput (1 / 2) 4 2 (muxArrivalRate 4 (763 / 10)) (muxArrivalRate 2 (2445 / 10))
          Wbar₀ Wbar₁ := by
  intro A₀ w01B w12B v₀₂ F_req A_thr Wbar₀ Wbar₁
  have hw := exists_totalAgeAndFidelity_witness
  have hA_lt : A₀ < A_thr := hw.2.2.1
  have hWbar₀ : 0 < Wbar₀ := div_pos (sub_pos.mpr hA_lt) (by norm_num)
  have hWbar₁ : 0 < Wbar₁ := div_pos (sub_pos.mpr hA_lt) (by norm_num)
  have hneW : Wbar₀ ≠ Wbar₁ :=
    optMHT0_ne_optMHT1_of_ne_endDephasing hA_lt (by norm_num) (by norm_num) (by norm_num)
  have hmax : totalAgeMax A₀ (5 + 10) (10 + 10) Wbar₀ Wbar₁ = A_thr := by
    dsimp only [Wbar₀, Wbar₁]
    rw [totalAgeMax_def, optMHT0_def, optMHT1_def,
      mul_div_cancel₀ _ (by norm_num), mul_div_cancel₀ _ (by norm_num), max_self]; ring
  have hhalf_ne : (Wbar₀ / 2, Wbar₁) ≠ (Wbar₀, Wbar₁) := fun h ↦ by
    have := congrArg Prod.fst h; linarith
  have hunit := (theorem3_unitMemory_mht_optimal (q := 1 / 2)
    (lam₀ := 763 / 10) (lam₁ := 2445 / 10) (Wbar₀ := Wbar₀) (Wbar₁ := Wbar₁)
    (T₀ := 17 / 100000) (T₁ := 1 / 10000) (T_swp := 34 / 100000)
    (by norm_num) (by norm_num) (by norm_num) hWbar₀.le hWbar₁.le
    (by norm_num) (by norm_num) (by norm_num)).2
    (Wbar₀ / 2, Wbar₁) ⟨⟨by linarith, by linarith⟩, ⟨hWbar₁.le, le_rfl⟩⟩ hhalf_ne
  have hmux := (theorem3_multiMemory_mht_optimal (q := 1 / 2) (K₀ := 4) (K₁ := 2)
    (lam₀ := muxArrivalRate 4 (763 / 10)) (lam₁ := muxArrivalRate 2 (2445 / 10))
    (Wbar₀ := Wbar₀) (Wbar₁ := Wbar₁)
    (by norm_num) (by decide) (by decide)
    (muxArrivalRate_pos (by decide) (by norm_num))
    (muxArrivalRate_pos (by decide) (by norm_num))
    (fun k hk ↦ ⟨(muxArrivalRate_pos hk (by norm_num)).le,
      muxArrivalRate_le_zero 4 k (by norm_num)⟩)
    (fun k hk ↦ ⟨(muxArrivalRate_pos hk (by norm_num)).le,
      muxArrivalRate_le_zero 2 k (by norm_num)⟩)
    hWbar₀ hWbar₁).2
    (Wbar₀ / 2, Wbar₁) ⟨⟨by linarith, by linarith⟩, ⟨hWbar₁, le_rfl⟩⟩ hhalf_ne
  exact ⟨hWbar₀, hWbar₁, hneW, hmax, hunit, hmux⟩

end Witnesses

end Papers.arxiv_2608_11429

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, "Analytical
   characterisation of the Mi- and To-phases in HeMiTo dynamics: exponential growth and logistic
   saturation of toxic prion-like proteins", arXiv:2604.00871 (v1),
   https://arxiv.org/abs/2604.00871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00871.HeterodimerModel
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner Mi-Phase Solutions and Asymptotic Matching

Analytical characterisation of the mixed (Mi) phase in Borgqvist (`arXiv:2604.00871v1`,
Sections 3.1 and 3.2):

1. **Perturbation expansion and $\mathcal{O}(\varepsilon)$ ODE extraction
   (`innerHealthyField`, `innerToxicField`, `perturbation_ansatz_gronwall_bound`)**:
   expansion of the heterodimer vector field around `(outerHealthy, outerToxic)` at order
   $\mathcal{O}(\varepsilon)$ and a Grönwall error bound of order $\mathcal{O}(\varepsilon^2 \tau)$
   on `[0, T]` for `C¹` conversion functions `f`.
2. **General integration-constant family and exact inner solutions (`innerHealthyWithConst`,
   `innerToxicWithConst`, `innerHealthy`, `innerToxic`, `innerToxicAlt`,
   `inner_unique_on_Icc`)**:
   closed-form expressions for the inner solutions satisfying the matching initial conditions
   `u_Mi(0) = c₁ / c₂` and `v_Mi(0) = v₀`, together with uniqueness on `[0, T]`.
3. **Asymptotic matching and healthy steady-state maximum (`strictMono_outerHealthy`,
   `strictConcaveOn_outerHealthy`, `hasDerivAt_innerHealthy_explicit`,
   `strictAntiOn_innerHealthy_Ici`, `asymptotic_matching_healthy_max`)**:
   monotonicity and strict concavity of `u_He`, strict decrease of `u_Mi` on `[0, ∞)`, and
   attainment of the healthy steady-state maximum `c₁ / c₂` at the matching interface.

## Main declarations

- `Papers.«arxiv-2604.00871».innerHealthyField`, `Papers.«arxiv-2604.00871».innerToxicField`,
  `Papers.«arxiv-2604.00871».hasDerivAt_healthyField_perturbation_zero`,
  `Papers.«arxiv-2604.00871».hasDerivAt_toxicField_perturbation_zero`,
  `Papers.«arxiv-2604.00871».perturbation_ansatz_gronwall_bound`.
- `Papers.«arxiv-2604.00871».innerHealthyWithConst`,
  `Papers.«arxiv-2604.00871».innerToxicWithConst`,
  `Papers.«arxiv-2604.00871».innerHealthy`, `Papers.«arxiv-2604.00871».innerToxic`,
  `Papers.«arxiv-2604.00871».innerToxicAlt`,
  `Papers.«arxiv-2604.00871».innerToxic_eq_innerToxicAlt`,
  `Papers.«arxiv-2604.00871».IsInnerSolOn`, `Papers.«arxiv-2604.00871».IsInnerSol`,
  `Papers.«arxiv-2604.00871».isInnerSol_inner`, `Papers.«arxiv-2604.00871».inner_unique_on_Icc`,
  `Papers.«arxiv-2604.00871».inner_theorem_one`.
- `Papers.«arxiv-2604.00871».hasDerivAt_outerHealthy_explicit`,
  `Papers.«arxiv-2604.00871».strictMono_outerHealthy`,
  `Papers.«arxiv-2604.00871».outerHealthy_lt_steadyState`,
  `Papers.«arxiv-2604.00871».strictConcaveOn_outerHealthy`,
  `Papers.«arxiv-2604.00871».hasDerivAt_innerHealthy_explicit`,
  `Papers.«arxiv-2604.00871».deriv_innerHealthy_neg_of_nonneg`,
  `Papers.«arxiv-2604.00871».strictAntiOn_innerHealthy_Ici`,
  `Papers.«arxiv-2604.00871».innerHealthy_le_steadyState`,
  `Papers.«arxiv-2604.00871».asymptotic_matching_healthy_max`.

## Source correspondence

- `2026_Borgqvist_HeMiTo_exponential_logistic_arxiv.tex`
  (`arXiv:2604.00871v1`):
  - Eqs. `\eqref{eq:u_approx}`–`\eqref{eq:f_ana}` and `\eqref{eq:u_Mi_ODE}`–`\eqref{eq:v_Mi_ODE}`:
    `innerHealthyField`, `innerToxicField`, `hasDerivAt_healthyField_perturbation_zero`,
    `hasDerivAt_toxicField_perturbation_zero`, `perturbation_ansatz_gronwall_bound`.
  - Eqs. `\eqref{eq:u_Mi_IC}`–`\eqref{eq:v_Mi_first}` and Theorem `\ref{thm:inner_sol}`:
    `innerHealthyWithConst`, `innerToxicWithConst`, `innerHealthy`, `innerToxic`,
    `inner_unique_on_Icc`, `inner_theorem_one`.
  - Eq. `\eqref{eq:v_Mi_thm_2}`: `innerToxicAlt`, `innerToxic_eq_innerToxicAlt`.
  - Eqs. `\eqref{eq:u_He_increasing}`–`(22)` (Section 3.2):
    `hasDerivAt_outerHealthy_explicit`, `strictMono_outerHealthy`,
    `strictConcaveOn_outerHealthy`, `hasDerivAt_innerHealthy_explicit`,
    `deriv_innerHealthy_neg_of_nonneg`, `strictAntiOn_innerHealthy_Ici`,
    `innerHealthy_le_steadyState`, `asymptotic_matching_healthy_max`.

## Formalization notes

See `README.md#formalization-notes` (§1) regarding the omitted factor `c₂` in Eq.
`\eqref{eq:u_He_increasing}` (line 293), repaired in `hasDerivAt_outerHealthy_explicit` and
illustrated by `erratum_eq21_missing_c2_counterexample` in `ExamplesAndErrata.lean`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2604_00871

/-! ### 1. Perturbation Expansion and $\mathcal{O}(\varepsilon)$ ODE Extraction -/

section PerturbationExpansion

/-- Right-hand side of the $\mathcal{O}(\varepsilon)$ inner healthy ODE
`du_Mi/dτ = -c₂ * u_Mi - v₀ * f(v₀) * u_He(τ)`. -/
noncomputable def innerHealthyField (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ uMi : ℝ) : ℝ :=
  -c₂ * uMi - v₀ * f v₀ * outerHealthy c₁ c₂ u₀ τ

theorem innerHealthyField_def (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerHealthyField c₁ c₂ f u₀ v₀ τ =
      fun uMi ↦ -c₂ * uMi - v₀ * f v₀ * outerHealthy c₁ c₂ u₀ τ := by
  unfold innerHealthyField; rfl

@[simp, grind =] theorem innerHealthyField_apply (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ uMi : ℝ) :
    innerHealthyField c₁ c₂ f u₀ v₀ τ uMi =
      -c₂ * uMi - v₀ * f v₀ * outerHealthy c₁ c₂ u₀ τ := by
  unfold innerHealthyField; rfl

/-- Right-hand side of the $\mathcal{O}(\varepsilon)$ inner toxic ODE
`dv_Mi/dτ = v₀ * (f(v₀) * u_He(τ) - 1)`. -/
noncomputable def innerToxicField (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) : ℝ :=
  v₀ * (f v₀ * outerHealthy c₁ c₂ u₀ τ - 1)

theorem innerToxicField_def (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerToxicField c₁ c₂ f u₀ v₀ =
      fun τ ↦ v₀ * (f v₀ * outerHealthy c₁ c₂ u₀ τ - 1) := by
  unfold innerToxicField; rfl

@[simp, grind =] theorem innerToxicField_apply (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerToxicField c₁ c₂ f u₀ v₀ τ =
      v₀ * (f v₀ * outerHealthy c₁ c₂ u₀ τ - 1) := by
  unfold innerToxicField; rfl

private lemma hasDerivAt_mul_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun ε ↦ ε * g ε) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have heq : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * g (0 + t) - 0 * g 0)) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, smul_eq_mul, zero_mul, sub_zero]
    rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  exact (hg.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- Extracting the $\mathcal{O}(\varepsilon)$ coefficient of `healthyField` along the perturbation
ansatz `(u_He(τ) + ε * u_Mi, v_He(τ) + ε * v_Mi)` at `ε = 0`. -/
theorem hasDerivAt_healthyField_perturbation_zero (c₁ c₂ : ℝ) {f : ℝ → ℝ} {v₀ : ℝ}
    (hf : ContinuousAt f v₀) (u₀ τ uMi vMi : ℝ) :
    HasDerivAt
      (fun ε ↦ healthyField c₁ c₂ ε f
        (outerHealthy c₁ c₂ u₀ τ + ε * uMi) (outerToxic v₀ τ + ε * vMi))
      (innerHealthyField c₁ c₂ f u₀ v₀ τ uMi) 0 := by
  let g : ℝ → ℝ := fun ε ↦
    (outerHealthy c₁ c₂ u₀ τ + ε * uMi) * (v₀ + ε * vMi) * f (v₀ + ε * vMi)
  have hg_cont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun ε ↦ outerHealthy c₁ c₂ u₀ τ + ε * uMi) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have h2 : ContinuousAt (fun ε ↦ v₀ + ε * vMi) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hf0 : ContinuousAt f ((fun ε ↦ v₀ + ε * vMi) 0) := by simpa using hf
    have h3 : ContinuousAt (fun ε ↦ f (v₀ + ε * vMi)) 0 :=
      ContinuousAt.comp (g := f) (f := fun ε ↦ v₀ + ε * vMi) hf0 h2
    exact (h1.mul h2).mul h3
  have hlin : HasDerivAt (fun ε ↦ c₁ - c₂ * (outerHealthy c₁ c₂ u₀ τ + ε * uMi))
      (-c₂ * uMi) 0 := by
    have h1 : HasDerivAt (fun ε ↦ outerHealthy c₁ c₂ u₀ τ + ε * uMi) uMi 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const uMi).const_add (outerHealthy c₁ c₂ u₀ τ)
    have h2 := (hasDerivAt_const (0 : ℝ) c₁).fun_sub (h1.const_mul c₂)
    refine h2.congr_deriv ?_
    ring
  have hsub := hlin.fun_sub (hasDerivAt_mul_zero hg_cont)
  have heq : (fun ε ↦ healthyField c₁ c₂ ε f
      (outerHealthy c₁ c₂ u₀ τ + ε * uMi) (outerToxic v₀ τ + ε * vMi)) =
      (fun ε ↦ (c₁ - c₂ * (outerHealthy c₁ c₂ u₀ τ + ε * uMi)) - ε * g ε) := by
    ext ε
    simp only [healthyField_apply, outerToxic_apply, g]
    ring
  rw [heq]
  refine hsub.congr_deriv ?_
  simp only [innerHealthyField_apply, g, zero_mul, add_zero]
  ring

/-- Extracting the $\mathcal{O}(\varepsilon)$ coefficient of `toxicField` along the perturbation
ansatz `(u_He(τ) + ε * u_Mi, v_He(τ) + ε * vMi)` at `ε = 0`. -/
theorem hasDerivAt_toxicField_perturbation_zero (c₁ c₂ : ℝ) {f : ℝ → ℝ} {v₀ : ℝ}
    (hf : ContinuousAt f v₀) (u₀ τ uMi vMi : ℝ) :
    HasDerivAt
      (fun ε ↦ toxicField ε f
        (outerHealthy c₁ c₂ u₀ τ + ε * uMi) (outerToxic v₀ τ + ε * vMi))
      (innerToxicField c₁ c₂ f u₀ v₀ τ) 0 := by
  let g : ℝ → ℝ := fun ε ↦
    (v₀ + ε * vMi) * ((outerHealthy c₁ c₂ u₀ τ + ε * uMi) * f (v₀ + ε * vMi) - 1)
  have hg_cont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun ε ↦ outerHealthy c₁ c₂ u₀ τ + ε * uMi) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have h2 : ContinuousAt (fun ε ↦ v₀ + ε * vMi) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hf0 : ContinuousAt f ((fun ε ↦ v₀ + ε * vMi) 0) := by simpa using hf
    have h3 : ContinuousAt (fun ε ↦ f (v₀ + ε * vMi)) 0 :=
      ContinuousAt.comp (g := f) (f := fun ε ↦ v₀ + ε * vMi) hf0 h2
    exact h2.mul ((h1.mul h3).sub continuousAt_const)
  have heq : (fun ε ↦ toxicField ε f
      (outerHealthy c₁ c₂ u₀ τ + ε * uMi) (outerToxic v₀ τ + ε * vMi)) =
      (fun ε ↦ ε * g ε) := by
    ext ε
    simp only [toxicField_apply, outerToxic_apply, g]
    ring
  rw [heq]
  refine (hasDerivAt_mul_zero hg_cont).congr_deriv ?_
  simp only [innerToxicField_apply, g, zero_mul, add_zero]
  ring

end PerturbationExpansion

/-! ### 2. General Integration-Constant Family and Theorem 1 -/

section InnerSolutions

/-- General solution family for `u_Mi(τ)` with integration constant `K₁` (Eq. 19). -/
noncomputable def innerHealthyWithConst (c₁ c₂ K₁ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) : ℝ :=
  K₁ * Real.exp (-c₂ * τ) + v₀ * f v₀ * (c₁ / c₂ - u₀) * τ * Real.exp (-c₂ * τ) -
    c₁ * v₀ * f v₀ / c₂ ^ 2

theorem innerHealthyWithConst_def (c₁ c₂ K₁ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerHealthyWithConst c₁ c₂ K₁ f u₀ v₀ =
      fun τ ↦ K₁ * Real.exp (-c₂ * τ) + v₀ * f v₀ * (c₁ / c₂ - u₀) * τ * Real.exp (-c₂ * τ) -
        c₁ * v₀ * f v₀ / c₂ ^ 2 := by
  unfold innerHealthyWithConst; rfl

@[simp, grind =] theorem innerHealthyWithConst_apply (c₁ c₂ K₁ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerHealthyWithConst c₁ c₂ K₁ f u₀ v₀ τ =
      K₁ * Real.exp (-c₂ * τ) + v₀ * f v₀ * (c₁ / c₂ - u₀) * τ * Real.exp (-c₂ * τ) -
        c₁ * v₀ * f v₀ / c₂ ^ 2 := by
  unfold innerHealthyWithConst; rfl

/-- General solution family for `v_Mi(τ)` with integration constant `K₂` (Eq. 20). -/
noncomputable def innerToxicWithConst (c₁ c₂ K₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) : ℝ :=
  K₂ + v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
    (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ)

theorem innerToxicWithConst_def (c₁ c₂ K₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerToxicWithConst c₁ c₂ K₂ f u₀ v₀ =
      fun τ ↦ K₂ + v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
        (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ) := by
  unfold innerToxicWithConst; rfl

@[simp, grind =] theorem innerToxicWithConst_apply (c₁ c₂ K₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerToxicWithConst c₁ c₂ K₂ f u₀ v₀ τ =
      K₂ + v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
        (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ) := by
  unfold innerToxicWithConst; rfl

/-- Exact inner solution `u_Mi(τ)` satisfying the matching initial condition
`u_Mi(0) = c₁ / c₂` (Eq. 16). -/
noncomputable def innerHealthy (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) : ℝ :=
  (c₁ / c₂ + c₁ * v₀ * f v₀ / c₂ ^ 2) * Real.exp (-c₂ * τ) +
    v₀ * f v₀ * (c₁ / c₂ - u₀) * τ * Real.exp (-c₂ * τ) -
    c₁ * v₀ * f v₀ / c₂ ^ 2

theorem innerHealthy_def (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerHealthy c₁ c₂ f u₀ v₀ =
      fun τ ↦ (c₁ / c₂ + c₁ * v₀ * f v₀ / c₂ ^ 2) * Real.exp (-c₂ * τ) +
        v₀ * f v₀ * (c₁ / c₂ - u₀) * τ * Real.exp (-c₂ * τ) -
        c₁ * v₀ * f v₀ / c₂ ^ 2 := by
  unfold innerHealthy; rfl

@[simp, grind =] theorem innerHealthy_apply (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerHealthy c₁ c₂ f u₀ v₀ τ =
      (c₁ / c₂ + c₁ * v₀ * f v₀ / c₂ ^ 2) * Real.exp (-c₂ * τ) +
        v₀ * f v₀ * (c₁ / c₂ - u₀) * τ * Real.exp (-c₂ * τ) -
        c₁ * v₀ * f v₀ / c₂ ^ 2 := by
  unfold innerHealthy; rfl

/-- Exact inner solution `v_Mi(τ)` satisfying the matching initial condition
`v_Mi(0) = v₀` (Eq. 17). -/
noncomputable def innerToxic (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) : ℝ :=
  v₀ - (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) +
    v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
    (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ)

theorem innerToxic_def (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerToxic c₁ c₂ f u₀ v₀ =
      fun τ ↦ v₀ - (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) +
        v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
        (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ) := by
  unfold innerToxic; rfl

@[simp, grind =] theorem innerToxic_apply (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerToxic c₁ c₂ f u₀ v₀ τ =
      v₀ - (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) +
        v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
        (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ) := by
  unfold innerToxic; rfl

/-- Factored form of `v_Mi(τ)` grouping `(exp(-c₂ * τ) - 1)` (Eq. 23). -/
noncomputable def innerToxicAlt (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) : ℝ :=
  v₀ + v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
    (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * (Real.exp (-c₂ * τ) - 1)

theorem innerToxicAlt_def (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerToxicAlt c₁ c₂ f u₀ v₀ =
      fun τ ↦ v₀ + v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
        (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * (Real.exp (-c₂ * τ) - 1) := by
  unfold innerToxicAlt; rfl

@[simp, grind =] theorem innerToxicAlt_apply (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerToxicAlt c₁ c₂ f u₀ v₀ τ =
      v₀ + v₀ * (f v₀ * (c₁ / c₂) - 1) * τ +
        (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀) * (Real.exp (-c₂ * τ) - 1) := by
  unfold innerToxicAlt; rfl

/-- Equivalence between `innerToxic` (Eq. 17) and `innerToxicAlt` (Eq. 23). -/
theorem innerToxic_eq_innerToxicAlt (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerToxic c₁ c₂ f u₀ v₀ τ = innerToxicAlt c₁ c₂ f u₀ v₀ τ := by
  simp only [innerToxic_apply, innerToxicAlt_apply]
  ring

/-- `innerHealthy` is the `K₁ = c₁ / c₂ + c₁ * v₀ * f(v₀) / c₂ ^ 2` instance of
`innerHealthyWithConst`. -/
theorem innerHealthy_eq_withConst (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerHealthy c₁ c₂ f u₀ v₀ τ =
      innerHealthyWithConst c₁ c₂ (c₁ / c₂ + c₁ * v₀ * f v₀ / c₂ ^ 2) f u₀ v₀ τ := by
  unfold innerHealthy innerHealthyWithConst; rfl

/-- `innerToxic` is the `K₂ = v₀ - (v₀ * f(v₀) / c₂) * (c₁ / c₂ - u₀)` instance of
`innerToxicWithConst`. -/
theorem innerToxic_eq_withConst (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    innerToxic c₁ c₂ f u₀ v₀ τ =
      innerToxicWithConst c₁ c₂ (v₀ - (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀)) f u₀ v₀ τ := by
  unfold innerToxic innerToxicWithConst; rfl

/-- Matching initial condition `u_Mi(0) = c₁ / c₂` (Eq. 14). -/
theorem innerHealthy_zero (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerHealthy c₁ c₂ f u₀ v₀ 0 = c₁ / c₂ := by
  simp only [innerHealthy_apply, mul_zero, Real.exp_zero, mul_one, add_zero]
  ring

/-- Matching initial condition `v_Mi(0) = v₀` (Eq. 15). -/
theorem innerToxic_zero (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    innerToxic c₁ c₂ f u₀ v₀ 0 = v₀ := by
  simp only [innerToxic_apply, mul_zero, add_zero, Real.exp_zero, mul_one]
  ring

/-- Every `innerHealthyWithConst` solves the $\mathcal{O}(\varepsilon)$ healthy ODE when
`c₂ ≠ 0`. -/
theorem hasDerivAt_innerHealthyWithConst {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (K₁ : ℝ)
    (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    HasDerivAt (innerHealthyWithConst c₁ c₂ K₁ f u₀ v₀)
      (innerHealthyField c₁ c₂ f u₀ v₀ τ (innerHealthyWithConst c₁ c₂ K₁ f u₀ v₀ τ)) τ := by
  set A := v₀ * f v₀ * (c₁ / c₂ - u₀)
  have hexp : HasDerivAt (fun t ↦ Real.exp (-c₂ * t)) (Real.exp (-c₂ * τ) * (-c₂)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-c₂)).exp
  have h1 : HasDerivAt (fun t ↦ K₁ * Real.exp (-c₂ * t))
      (K₁ * (Real.exp (-c₂ * τ) * (-c₂))) τ := hexp.const_mul K₁
  have h2 : HasDerivAt (fun t ↦ (A * t) * Real.exp (-c₂ * t))
      ((A * 1) * Real.exp (-c₂ * τ) + (A * τ) * (Real.exp (-c₂ * τ) * (-c₂))) τ :=
    ((hasDerivAt_id τ).const_mul A).fun_mul hexp
  have hfull : HasDerivAt
      (fun t ↦ K₁ * Real.exp (-c₂ * t) + A * t * Real.exp (-c₂ * t) - c₁ * v₀ * f v₀ / c₂ ^ 2)
      (K₁ * (Real.exp (-c₂ * τ) * (-c₂)) +
        ((A * 1) * Real.exp (-c₂ * τ) + (A * τ) * (Real.exp (-c₂ * τ) * (-c₂))) - 0) τ :=
    (h1.fun_add h2).fun_sub (hasDerivAt_const τ (c₁ * v₀ * f v₀ / c₂ ^ 2))
  refine hfull.congr_deriv ?_
  simp only [innerHealthyField_apply, innerHealthyWithConst_apply, outerHealthy_apply, A]
  field_simp [hc₂]
  ring

/-- Every `innerToxicWithConst` solves the $\mathcal{O}(\varepsilon)$ toxic ODE when `c₂ ≠ 0`. -/
theorem hasDerivAt_innerToxicWithConst {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (K₂ : ℝ)
    (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    HasDerivAt (innerToxicWithConst c₁ c₂ K₂ f u₀ v₀)
      (innerToxicField c₁ c₂ f u₀ v₀ τ) τ := by
  set B := v₀ * (f v₀ * (c₁ / c₂) - 1)
  set C := (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀)
  have hexp : HasDerivAt (fun t ↦ Real.exp (-c₂ * t)) (Real.exp (-c₂ * τ) * (-c₂)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-c₂)).exp
  have h1 : HasDerivAt (fun t ↦ K₂ + B * t) (0 + B * 1) τ :=
    (hasDerivAt_const τ K₂).fun_add ((hasDerivAt_id τ).const_mul B)
  have hfull : HasDerivAt
      (fun t ↦ K₂ + B * t + C * Real.exp (-c₂ * t))
      ((0 + B * 1) + C * (Real.exp (-c₂ * τ) * (-c₂))) τ :=
    h1.fun_add (hexp.const_mul C)
  refine hfull.congr_deriv ?_
  simp only [innerToxicField_apply, outerHealthy_apply, B, C]
  field_simp [hc₂]
  ring

/-- Pointwise derivative of `innerHealthy` (Eq. 18). -/
theorem hasDerivAt_innerHealthy {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    HasDerivAt (innerHealthy c₁ c₂ f u₀ v₀)
      (innerHealthyField c₁ c₂ f u₀ v₀ τ (innerHealthy c₁ c₂ f u₀ v₀ τ)) τ :=
  hasDerivAt_innerHealthyWithConst hc₂ (c₁ / c₂ + c₁ * v₀ * f v₀ / c₂ ^ 2) f u₀ v₀ τ

/-- Pointwise derivative of `innerToxic` (Eq. 19). -/
theorem hasDerivAt_innerToxic {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    HasDerivAt (innerToxic c₁ c₂ f u₀ v₀) (innerToxicField c₁ c₂ f u₀ v₀ τ) τ :=
  hasDerivAt_innerToxicWithConst hc₂ (v₀ - (v₀ * f v₀ / c₂) * (c₁ / c₂ - u₀)) f u₀ v₀ τ

/-- A pair `(u_Mi, v_Mi)` solves the $\mathcal{O}(\varepsilon)$ inner ODE system within `s ⊆ ℝ`. -/
def IsInnerSolOn (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) (uMi vMi : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ τ ∈ s,
    HasDerivWithinAt uMi (innerHealthyField c₁ c₂ f u₀ v₀ τ (uMi τ)) s τ ∧
      HasDerivWithinAt vMi (innerToxicField c₁ c₂ f u₀ v₀ τ) s τ

theorem isInnerSolOn_def (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) (uMi vMi : ℝ → ℝ) (s : Set ℝ) :
    IsInnerSolOn c₁ c₂ f u₀ v₀ uMi vMi s =
      (∀ τ ∈ s,
        HasDerivWithinAt uMi (innerHealthyField c₁ c₂ f u₀ v₀ τ (uMi τ)) s τ ∧
          HasDerivWithinAt vMi (innerToxicField c₁ c₂ f u₀ v₀ τ) s τ) := by
  unfold IsInnerSolOn; rfl

@[simp, grind =] theorem isInnerSolOn_iff (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ)
    (uMi vMi : ℝ → ℝ) (s : Set ℝ) :
    IsInnerSolOn c₁ c₂ f u₀ v₀ uMi vMi s ↔
      ∀ τ ∈ s,
        HasDerivWithinAt uMi (innerHealthyField c₁ c₂ f u₀ v₀ τ (uMi τ)) s τ ∧
          HasDerivWithinAt vMi (innerToxicField c₁ c₂ f u₀ v₀ τ) s τ := by
  unfold IsInnerSolOn; exact Iff.rfl

/-- Continuity of an inner solution on `s`. -/
theorem IsInnerSolOn.continuousOn {c₁ c₂ u₀ v₀ : ℝ} {f uMi vMi : ℝ → ℝ} {s : Set ℝ}
    (h : IsInnerSolOn c₁ c₂ f u₀ v₀ uMi vMi s) :
    ContinuousOn uMi s ∧ ContinuousOn vMi s :=
  ⟨fun τ hτ ↦ (h τ hτ).1.continuousWithinAt, fun τ hτ ↦ (h τ hτ).2.continuousWithinAt⟩

/-- A pair `(u_Mi, v_Mi)` solves the $\mathcal{O}(\varepsilon)$ inner ODE system globally on `ℝ`. -/
def IsInnerSol (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) (uMi vMi : ℝ → ℝ) : Prop :=
  ∀ τ,
    HasDerivAt uMi (innerHealthyField c₁ c₂ f u₀ v₀ τ (uMi τ)) τ ∧
      HasDerivAt vMi (innerToxicField c₁ c₂ f u₀ v₀ τ) τ

theorem isInnerSol_def (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ) (uMi vMi : ℝ → ℝ) :
    IsInnerSol c₁ c₂ f u₀ v₀ uMi vMi =
      (∀ τ,
        HasDerivAt uMi (innerHealthyField c₁ c₂ f u₀ v₀ τ (uMi τ)) τ ∧
          HasDerivAt vMi (innerToxicField c₁ c₂ f u₀ v₀ τ) τ) := by
  unfold IsInnerSol; rfl

@[simp, grind =] theorem isInnerSol_iff (c₁ c₂ : ℝ) (f : ℝ → ℝ) (u₀ v₀ : ℝ)
    (uMi vMi : ℝ → ℝ) :
    IsInnerSol c₁ c₂ f u₀ v₀ uMi vMi ↔
      ∀ τ,
        HasDerivAt uMi (innerHealthyField c₁ c₂ f u₀ v₀ τ (uMi τ)) τ ∧
          HasDerivAt vMi (innerToxicField c₁ c₂ f u₀ v₀ τ) τ := by
  unfold IsInnerSol; exact Iff.rfl

/-- `(innerHealthy, innerToxic)` solves the global inner ODE system on `ℝ` when `c₂ ≠ 0`. -/
theorem isInnerSol_inner {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    IsInnerSol c₁ c₂ f u₀ v₀ (innerHealthy c₁ c₂ f u₀ v₀) (innerToxic c₁ c₂ f u₀ v₀) :=
  fun τ ↦ ⟨hasDerivAt_innerHealthy hc₂ f u₀ v₀ τ, hasDerivAt_innerToxic hc₂ f u₀ v₀ τ⟩

/-- Uniqueness of the inner solution on `[0, T]` with matching initial values `(c₁ / c₂, v₀)`. -/
theorem inner_unique_on_Icc {c₁ c₂ T u₀ v₀ : ℝ} {f uMi vMi : ℝ → ℝ}
    (hc₂ : c₂ ≠ 0)
    (hsol : IsInnerSolOn c₁ c₂ f u₀ v₀ uMi vMi (Icc 0 T))
    (hu0 : uMi 0 = c₁ / c₂) (hv0 : vMi 0 = v₀) :
    EqOn uMi (innerHealthy c₁ c₂ f u₀ v₀) (Icc 0 T) ∧
      EqOn vMi (innerToxic c₁ c₂ f u₀ v₀) (Icc 0 T) := by
  have hu_cont : ContinuousOn uMi (Icc 0 T) := hsol.continuousOn.1
  have hv_cont : ContinuousOn vMi (Icc 0 T) := hsol.continuousOn.2
  have hu_eq : EqOn uMi (innerHealthy c₁ c₂ f u₀ v₀) (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (K := ‖c₂‖₊)
      (v := fun τ x ↦ innerHealthyField c₁ c₂ f u₀ v₀ τ x) (s := fun _ ↦ univ)
      (fun τ _ ↦ ?_) hu_cont (fun τ hτ ↦ ?_) (fun _ _ ↦ mem_univ _)
      (continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_innerHealthy hc₂ f u₀ v₀ τ).continuousAt).continuousOn
      (fun τ _ ↦ (hasDerivAt_innerHealthy hc₂ f u₀ v₀ τ).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) (by simp [hu0])
    · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have hsub : innerHealthyField c₁ c₂ f u₀ v₀ τ x - innerHealthyField c₁ c₂ f u₀ v₀ τ y =
          -c₂ * (x - y) := by
        simp only [innerHealthyField_apply]
        ring
      rw [hsub, abs_mul, abs_neg, coe_nnNorm, Real.norm_eq_abs]
    · exact (hsol τ (Ico_subset_Icc_self hτ)).1.mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc hτ.1 le_rfl))
  have hv_eq : EqOn vMi (innerToxic c₁ c₂ f u₀ v₀) (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (K := 0)
      (v := fun τ _ ↦ innerToxicField c₁ c₂ f u₀ v₀ τ) (s := fun _ ↦ univ)
      (fun _ _ ↦ (LipschitzWith.const _).lipschitzOnWith) hv_cont
      (fun τ hτ ↦ ?_) (fun _ _ ↦ mem_univ _)
      (continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_innerToxic hc₂ f u₀ v₀ τ).continuousAt).continuousOn
      (fun τ _ ↦ (hasDerivAt_innerToxic hc₂ f u₀ v₀ τ).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) (by simp [hv0])
    exact (hsol τ (Ico_subset_Icc_self hτ)).2.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc hτ.1 le_rfl))
  exact ⟨hu_eq, hv_eq⟩

/-- Theorem 1 (`\label{thm:inner_sol}`): `(innerHealthy, innerToxic)` is the exact solution to the
inner Mi-phase ODE system satisfying the matching initial conditions `(c₁ / c₂, v₀)`. -/
theorem inner_theorem_one {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) (u₀ v₀ : ℝ) :
    IsInnerSol c₁ c₂ f u₀ v₀ (innerHealthy c₁ c₂ f u₀ v₀) (innerToxic c₁ c₂ f u₀ v₀) ∧
      innerHealthy c₁ c₂ f u₀ v₀ 0 = c₁ / c₂ ∧
      innerToxic c₁ c₂ f u₀ v₀ 0 = v₀ :=
  ⟨isInnerSol_inner hc₂ f u₀ v₀, innerHealthy_zero c₁ c₂ f u₀ v₀, innerToxic_zero c₁ c₂ f u₀ v₀⟩

end InnerSolutions

/-! ### 3. Grönwall $\mathcal{O}(\varepsilon^2 \tau)$ Error Bound for the Perturbation Ansatz -/

section GronwallEstimate

private lemma exists_abs_bound_on_Icc {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) :
    ∃ B ≥ (0 : ℝ), ∀ x ∈ Icc a b, |g x| ≤ B := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨max |R| 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have h := hR x hx
  rw [Real.norm_eq_abs] at h
  exact le_trans h (le_trans (le_abs_self R) (le_max_left _ _))

/-- Grönwall $\mathcal{O}(\varepsilon^2 \tau)$ error bound: for any `C¹` conversion function `f`,
`c₂ ≠ 0`, and any heterodimer solution `(u, v)` on `[0, T]` with initial values
`u 0 = u₀ + ε * (c₁ / c₂)` and `v 0 = v₀ + ε * v₀` (with `|ε| ≤ 1`), the two-term perturbation
ansatz `(u_He + ε u_Mi, v_He + ε v_Mi)` satisfies
`‖(u τ - (u_He τ + ε u_Mi τ), v τ - (v_He τ + ε v_Mi τ))‖ ≤ C * ε ^ 2 * τ` on `[0, T]`. -/
theorem perturbation_ansatz_gronwall_bound {c₁ c₂ T u₀ v₀ ε : ℝ} {f u v : ℝ → ℝ}
    (hc₂ : c₂ ≠ 0) (hf : ContDiff ℝ 1 f)
    (hε : |ε| ≤ 1)
    (hsol : IsHeterodimerSolOn c₁ c₂ ε f u v (Icc 0 T))
    (hu0 : u 0 = u₀ + ε * (c₁ / c₂)) (hv0 : v 0 = v₀ + ε * v₀) :
    ∃ C ≥ (0 : ℝ), ∀ τ ∈ Icc 0 T,
      ‖(u τ - (outerHealthy c₁ c₂ u₀ τ + ε * innerHealthy c₁ c₂ f u₀ v₀ τ),
        v τ - (outerToxic v₀ τ + ε * innerToxic c₁ c₂ f u₀ v₀ τ))‖ ≤ C * ε ^ 2 * τ := by
  have huHe_cont : Continuous (outerHealthy c₁ c₂ u₀) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_outerHealthy hc₂ u₀ τ).continuousAt
  have huMi_cont : Continuous (innerHealthy c₁ c₂ f u₀ v₀) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_innerHealthy hc₂ f u₀ v₀ τ).continuousAt
  have hvMi_cont : Continuous (innerToxic c₁ c₂ f u₀ v₀) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_innerToxic hc₂ f u₀ v₀ τ).continuousAt
  obtain ⟨Bv, hBv_nonneg, hBv⟩ := exists_abs_bound_on_Icc hsol.continuousOn.2
  obtain ⟨BRHe, hBRHe_nonneg, hBRHe⟩ := exists_abs_bound_on_Icc huHe_cont.continuousOn
  obtain ⟨BRuMi, hBRuMi_nonneg, hBRuMi⟩ := exists_abs_bound_on_Icc huMi_cont.continuousOn
  obtain ⟨BRvMi, hBRvMi_nonneg, hBRvMi⟩ := exists_abs_bound_on_Icc hvMi_cont.continuousOn
  set B := max Bv |v₀|
  obtain ⟨BMf, hBMf_nonneg, hBMf⟩ := exists_abs_bound_on_Icc
    (hf.continuous.continuousOn : ContinuousOn f (Icc (-B) B))
  obtain ⟨BLf, hBLf_nonneg, hBLf⟩ := exists_abs_bound_on_Icc
    ((hf.continuous_deriv le_rfl).continuousOn : ContinuousOn (deriv f) (Icc (-B) B))
  set K := max (|c₂| + Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf + 1) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M := (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf + BRHe * |v₀| * (BLf * BRvMi)) + BRvMi
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M * Real.exp (K * T), by positivity, fun τ hτ ↦ ?_⟩
  let e : ℝ → ℝ × ℝ := fun t ↦
    (u t - (outerHealthy c₁ c₂ u₀ t + ε * innerHealthy c₁ c₂ f u₀ v₀ t),
     v t - (outerToxic v₀ t + ε * innerToxic c₁ c₂ f u₀ v₀ t))
  let e' : ℝ → ℝ × ℝ := fun t ↦
    (healthyField c₁ c₂ ε f (u t) (v t) -
        ((c₁ - c₂ * outerHealthy c₁ c₂ u₀ t) +
          ε * innerHealthyField c₁ c₂ f u₀ v₀ t (innerHealthy c₁ c₂ f u₀ v₀ t)),
     toxicField ε f (u t) (v t) - ε * innerToxicField c₁ c₂ f u₀ v₀ t)
  have he_cont : ContinuousOn e (Icc 0 T) :=
    (hsol.continuousOn.1.sub
      (huHe_cont.continuousOn.add (continuousOn_const.mul huMi_cont.continuousOn))).prodMk
      (hsol.continuousOn.2.sub
        (continuousOn_const.add (continuousOn_const.mul hvMi_cont.continuousOn)))
  have he0 : ‖e 0‖ ≤ 0 := by
    simp only [e, outerHealthy_zero, innerHealthy_zero, outerToxic_zero, innerToxic_zero,
      hu0, hv0, sub_self, Prod.norm_def, norm_zero, max_self, le_rfl]
  have he_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt e (e' t) (Ici t) t := by
    intro t ht
    have hmem : Icc 0 T ∈ 𝓝[≥] t :=
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)
    have hsolt := hsol t (Ico_subset_Icc_self ht)
    have hu_t : HasDerivWithinAt u (healthyField c₁ c₂ ε f (u t) (v t)) (Ici t) t :=
      hsolt.1.mono_of_mem_nhdsWithin hmem
    have hv_t : HasDerivWithinAt v (toxicField ε f (u t) (v t)) (Ici t) t :=
      hsolt.2.mono_of_mem_nhdsWithin hmem
    have hu_ans : HasDerivWithinAt
        (fun s ↦ outerHealthy c₁ c₂ u₀ s + ε * innerHealthy c₁ c₂ f u₀ v₀ s)
        ((c₁ - c₂ * outerHealthy c₁ c₂ u₀ t) +
          ε * innerHealthyField c₁ c₂ f u₀ v₀ t (innerHealthy c₁ c₂ f u₀ v₀ t)) (Ici t) t :=
      ((hasDerivAt_outerHealthy hc₂ u₀ t).fun_add
        ((hasDerivAt_innerHealthy hc₂ f u₀ v₀ t).const_mul ε)).hasDerivWithinAt
    have hv_ans : HasDerivWithinAt
        (fun s ↦ outerToxic v₀ s + ε * innerToxic c₁ c₂ f u₀ v₀ s)
        (0 + ε * innerToxicField c₁ c₂ f u₀ v₀ t) (Ici t) t :=
      ((hasDerivAt_outerToxic v₀ t).fun_add
        ((hasDerivAt_innerToxic hc₂ f u₀ v₀ t).const_mul ε)).hasDerivWithinAt
    have hv_sub : HasDerivWithinAt
        (fun s ↦ v s - (outerToxic v₀ s + ε * innerToxic c₁ c₂ f u₀ v₀ s))
        (toxicField ε f (u t) (v t) - ε * innerToxicField c₁ c₂ f u₀ v₀ t) (Ici t) t := by
      simpa only [zero_add] using hv_t.fun_sub hv_ans
    exact (hu_t.fun_sub hu_ans).prodMk hv_sub
  have he_bound : ∀ t ∈ Ico 0 T, ‖e' t‖ ≤ K * ‖e t‖ + M * ε ^ 2 := by
    intro t ht
    have ht_mem : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have hvt_norm : |v t| ≤ Bv := hBv t ht_mem
    have hvt_B : v t ∈ Icc (-B) B := by
      rw [mem_Icc, ← abs_le]
      exact le_trans hvt_norm (le_max_left Bv |v₀|)
    have hv0_B : v₀ ∈ Icc (-B) B := by
      rw [mem_Icc, ← abs_le]
      exact le_max_right Bv |v₀|
    have hfvt : |f (v t)| ≤ BMf := hBMf (v t) hvt_B
    have hHe_t : |outerHealthy c₁ c₂ u₀ t| ≤ BRHe := hBRHe t ht_mem
    have huMi_t : |innerHealthy c₁ c₂ f u₀ v₀ t| ≤ BRuMi := hBRuMi t ht_mem
    have hvMi_t : |innerToxic c₁ c₂ f u₀ v₀ t| ≤ BRvMi := hBRvMi t ht_mem
    have hfv_diff : |f (v t) - f v₀| ≤ BLf * |v t - v₀| := by
      have hmvt := (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
        (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hBLf x hx)
        hv0_B hvt_B
      simpa only [Real.norm_eq_abs] using hmvt
    have he1_le : |(e t).1| ≤ ‖e t‖ := by
      simpa only [Real.norm_eq_abs] using norm_fst_le (e t)
    have he2_le : |(e t).2| ≤ ‖e t‖ := by
      simpa only [Real.norm_eq_abs] using norm_snd_le (e t)
    have hu_diff : |u t - outerHealthy c₁ c₂ u₀ t| ≤ ‖e t‖ + |ε| * BRuMi := by
      have hdecomp : u t - outerHealthy c₁ c₂ u₀ t =
          (e t).1 + ε * innerHealthy c₁ c₂ f u₀ v₀ t := by
        simp only [e]; ring
      rw [hdecomp]
      calc |(e t).1 + ε * innerHealthy c₁ c₂ f u₀ v₀ t|
        _ ≤ |(e t).1| + |ε * innerHealthy c₁ c₂ f u₀ v₀ t| := abs_add_le _ _
        _ = |(e t).1| + |ε| * |innerHealthy c₁ c₂ f u₀ v₀ t| := by rw [abs_mul]
        _ ≤ ‖e t‖ + |ε| * BRuMi := by gcongr
    have hv_diff : |v t - v₀| ≤ ‖e t‖ + |ε| * BRvMi := by
      have hdecomp : v t - v₀ = (e t).2 + ε * innerToxic c₁ c₂ f u₀ v₀ t := by
        simp only [e, outerToxic_apply]; ring
      rw [hdecomp]
      calc |(e t).2 + ε * innerToxic c₁ c₂ f u₀ v₀ t|
        _ ≤ |(e t).2| + |ε * innerToxic c₁ c₂ f u₀ v₀ t| := abs_add_le _ _
        _ = |(e t).2| + |ε| * |innerToxic c₁ c₂ f u₀ v₀ t| := by rw [abs_mul]
        _ ≤ ‖e t‖ + |ε| * BRvMi := by gcongr
    set N := u t * v t * f (v t) - outerHealthy c₁ c₂ u₀ t * v₀ * f v₀
    have hN_decomp : N =
        (u t - outerHealthy c₁ c₂ u₀ t) * (v t * f (v t)) +
          outerHealthy c₁ c₂ u₀ t * (v t - v₀) * f (v t) +
          outerHealthy c₁ c₂ u₀ t * v₀ * (f (v t) - f v₀) := by
      simp only [N]; ring
    have hN_bound : |N| ≤
        (Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖ +
          (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf + BRHe * |v₀| * (BLf * BRvMi)) * |ε| := by
      rw [hN_decomp]
      have hterm1 : |(u t - outerHealthy c₁ c₂ u₀ t) * (v t * f (v t))| ≤
          (‖e t‖ + |ε| * BRuMi) * (Bv * BMf) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul hu_diff (mul_le_mul hvt_norm hfvt (abs_nonneg _) hBv_nonneg)
          (by positivity) (by positivity)
      have hterm2 : |outerHealthy c₁ c₂ u₀ t * (v t - v₀) * f (v t)| ≤
          BRHe * (‖e t‖ + |ε| * BRvMi) * BMf := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul hHe_t hv_diff (abs_nonneg _) hBRHe_nonneg)
          hfvt (abs_nonneg _) (by positivity)
      have hterm3 : |outerHealthy c₁ c₂ u₀ t * v₀ * (f (v t) - f v₀)| ≤
          BRHe * |v₀| * (BLf * (‖e t‖ + |ε| * BRvMi)) := by
        rw [abs_mul, abs_mul]
        have hnonneg3 : 0 ≤ BRHe * |v₀| := mul_nonneg hBRHe_nonneg (abs_nonneg v₀)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hHe_t (abs_nonneg v₀))
          (le_trans hfv_diff (mul_le_mul_of_nonneg_left hv_diff hBLf_nonneg))
          (abs_nonneg _) hnonneg3
      calc |(u t - outerHealthy c₁ c₂ u₀ t) * (v t * f (v t)) +
            outerHealthy c₁ c₂ u₀ t * (v t - v₀) * f (v t) +
            outerHealthy c₁ c₂ u₀ t * v₀ * (f (v t) - f v₀)|
        _ ≤ |(u t - outerHealthy c₁ c₂ u₀ t) * (v t * f (v t)) +
              outerHealthy c₁ c₂ u₀ t * (v t - v₀) * f (v t)| +
            |outerHealthy c₁ c₂ u₀ t * v₀ * (f (v t) - f v₀)| := abs_add_le _ _
        _ ≤ |(u t - outerHealthy c₁ c₂ u₀ t) * (v t * f (v t))| +
              |outerHealthy c₁ c₂ u₀ t * (v t - v₀) * f (v t)| +
              |outerHealthy c₁ c₂ u₀ t * v₀ * (f (v t) - f v₀)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ (‖e t‖ + |ε| * BRuMi) * (Bv * BMf) +
              BRHe * (‖e t‖ + |ε| * BRvMi) * BMf +
              BRHe * |v₀| * (BLf * (‖e t‖ + |ε| * BRvMi)) := by gcongr
        _ = (Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖ +
              (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf + BRHe * |v₀| * (BLf * BRvMi)) * |ε| := by
            ring
    have he1'_eq : (e' t).1 = -c₂ * (e t).1 - ε * N := by
      simp only [e', e, healthyField_apply, innerHealthyField_apply, N]
      ring
    have he2'_eq : (e' t).2 = ε * N - ε * (v t - v₀) := by
      simp only [e', toxicField_apply, innerToxicField_apply, N]
      ring
    have hε_N : |ε| * |N| ≤
        (Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖ +
          (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf + BRHe * |v₀| * (BLf * BRvMi)) * ε ^ 2 := by
      calc |ε| * |N|
        _ ≤ |ε| * ((Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖ +
              (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf + BRHe * |v₀| * (BLf * BRvMi)) * |ε|) :=
            mul_le_mul_of_nonneg_left hN_bound (abs_nonneg _)
        _ = |ε| * ((Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖) +
              (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf + BRHe * |v₀| * (BLf * BRvMi)) *
                (|ε| * |ε|) := by ring
        _ ≤ 1 * ((Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖) +
              (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf + BRHe * |v₀| * (BLf * BRvMi)) * ε ^ 2 := by
            rw [← sq, sq_abs]
            gcongr
        _ = (Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖ +
              (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf + BRHe * |v₀| * (BLf * BRvMi)) * ε ^ 2 := by
            ring
    have hK_bound : |c₂| + Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf + 1 ≤ K := le_max_left _ _
    have hnorm1 : |(e' t).1| ≤ K * ‖e t‖ + M * ε ^ 2 := by
      rw [he1'_eq]
      calc |-c₂ * (e t).1 - ε * N|
        _ ≤ |-c₂ * (e t).1| + |ε * N| := abs_sub _ _
        _ = |c₂| * |(e t).1| + |ε| * |N| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ |c₂| * ‖e t‖ + ((Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖ +
              (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf +
                BRHe * |v₀| * (BLf * BRvMi)) * ε ^ 2) := by
            gcongr
        _ = (|c₂| + Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖ +
              (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf +
                BRHe * |v₀| * (BLf * BRvMi)) * ε ^ 2 := by ring
        _ ≤ K * ‖e t‖ + M * ε ^ 2 := by
            have hK1 : |c₂| + Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf ≤ K := by linarith
            have hM1 : BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf +
                BRHe * |v₀| * (BLf * BRvMi) ≤ M := by
              simp only [M]; linarith
            gcongr
    have hnorm2 : |(e' t).2| ≤ K * ‖e t‖ + M * ε ^ 2 := by
      rw [he2'_eq]
      have hε_v : |ε| * |v t - v₀| ≤ 1 * ‖e t‖ + BRvMi * ε ^ 2 := by
        calc |ε| * |v t - v₀|
          _ ≤ |ε| * (‖e t‖ + |ε| * BRvMi) := mul_le_mul_of_nonneg_left hv_diff (abs_nonneg _)
          _ = |ε| * ‖e t‖ + BRvMi * (|ε| * |ε|) := by ring
          _ ≤ 1 * ‖e t‖ + BRvMi * ε ^ 2 := by
              rw [← sq, sq_abs]; gcongr
      calc |ε * N - ε * (v t - v₀)|
        _ ≤ |ε * N| + |ε * (v t - v₀)| := abs_sub _ _
        _ = |ε| * |N| + |ε| * |v t - v₀| := by rw [abs_mul, abs_mul]
        _ ≤ ((Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf) * ‖e t‖ +
              (BRuMi * (Bv * BMf) + BRHe * BRvMi * BMf +
                BRHe * |v₀| * (BLf * BRvMi)) * ε ^ 2) +
              (1 * ‖e t‖ + BRvMi * ε ^ 2) := add_le_add hε_N hε_v
        _ = (Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf + 1) * ‖e t‖ + M * ε ^ 2 := by
            simp only [M]; ring
        _ ≤ K * ‖e t‖ + M * ε ^ 2 := by
            have hK2 : Bv * BMf + BRHe * BMf + BRHe * |v₀| * BLf + 1 ≤ K := by
              have : 0 ≤ |c₂| := abs_nonneg _
              linarith
            gcongr
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hnorm1 hnorm2
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le he_cont he_deriv he0 he_bound τ hτ
  rw [sub_zero, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgron
  dsimp only at hgron
  rw [zero_mul, zero_add] at hgron
  have hexp_sub : Real.exp (K * τ) - 1 ≤ (K * τ) * Real.exp (K * T) := by
    have h1 : 1 - K * τ ≤ Real.exp (-(K * τ)) := by
      linarith [Real.add_one_le_exp (-(K * τ))]
    have h2 : (1 - K * τ) * Real.exp (K * τ) ≤ 1 := by
      calc (1 - K * τ) * Real.exp (K * τ)
        _ ≤ Real.exp (-(K * τ)) * Real.exp (K * τ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : Real.exp (K * τ) - 1 ≤ (K * τ) * Real.exp (K * τ) := by linarith
    have hKT : Real.exp (K * τ) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hK_pos.le)
    exact le_trans h3 (mul_le_mul_of_nonneg_left hKT (mul_nonneg hK_pos.le hτ.1))
  have hmul_le : (M * ε ^ 2 / K) * (Real.exp (K * τ) - 1) ≤
      (M * Real.exp (K * T)) * ε ^ 2 * τ := by
    have hnonneg : 0 ≤ M * ε ^ 2 / K := by positivity
    calc (M * ε ^ 2 / K) * (Real.exp (K * τ) - 1)
      _ ≤ (M * ε ^ 2 / K) * ((K * τ) * Real.exp (K * T)) :=
          mul_le_mul_of_nonneg_left hexp_sub hnonneg
      _ = (M * Real.exp (K * T)) * ε ^ 2 * τ := by
          field_simp [hK_pos.ne']
  exact le_trans hgron hmul_le

end GronwallEstimate

/-! ### 4. Asymptotic Matching and Healthy Steady-State Maximum (Section 3.2) -/

section AsymptoticMatching

/-- Explicit derivative `u_He'(τ) = c₂ * (c₁ / c₂ - u₀) * exp(-c₂ * τ)` (Eq. 21). -/
theorem hasDerivAt_outerHealthy_explicit {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (u₀ τ : ℝ) :
    HasDerivAt (outerHealthy c₁ c₂ u₀) (c₂ * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ)) τ := by
  refine (hasDerivAt_outerHealthy hc₂ u₀ τ).congr_deriv ?_
  rw [outerHealthy_apply]
  field_simp [hc₂]
  ring

/-- For `0 < c₂` and `u₀ < c₁ / c₂`, the outer healthy trajectory `u_He` is strictly increasing. -/
theorem strictMono_outerHealthy {c₁ c₂ u₀ : ℝ} (hc₂ : 0 < c₂) (hu₀ : u₀ < c₁ / c₂) :
    StrictMono (outerHealthy c₁ c₂ u₀) := by
  refine strictMono_of_deriv_pos fun τ ↦ ?_
  rw [(hasDerivAt_outerHealthy_explicit hc₂.ne' u₀ τ).deriv]
  have hdiff : 0 < c₁ / c₂ - u₀ := sub_pos.mpr hu₀
  positivity

/-- For `u₀ < c₁ / c₂`, the outer healthy trajectory remains strictly below `c₁ / c₂`. -/
theorem outerHealthy_lt_steadyState {c₁ c₂ u₀ : ℝ} (hu₀ : u₀ < c₁ / c₂) (τ : ℝ) :
    outerHealthy c₁ c₂ u₀ τ < c₁ / c₂ := by
  rw [outerHealthy_apply]
  have hdiff : 0 < c₁ / c₂ - u₀ := sub_pos.mpr hu₀
  have hpos : 0 < (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ) := by positivity
  linarith

/-- For `0 < c₂` and `u₀ < c₁ / c₂`, the outer healthy trajectory `u_He` is strictly concave on
`ℝ`. -/
theorem strictConcaveOn_outerHealthy {c₁ c₂ u₀ : ℝ} (hc₂ : 0 < c₂) (hu₀ : u₀ < c₁ / c₂) :
    StrictConcaveOn ℝ univ (outerHealthy c₁ c₂ u₀) := by
  refine strictConcaveOn_of_deriv2_neg' convex_univ ?_ fun τ _ ↦ ?_
  · exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_outerHealthy_explicit hc₂.ne' u₀ t).continuousAt).continuousOn
  · have hd1 : deriv (outerHealthy c₁ c₂ u₀) =
        fun t ↦ c₂ * (c₁ / c₂ - u₀) * Real.exp (-c₂ * t) := by
      ext t
      exact (hasDerivAt_outerHealthy_explicit hc₂.ne' u₀ t).deriv
    have hd2 : HasDerivAt (deriv (outerHealthy c₁ c₂ u₀))
        (-c₂ ^ 2 * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ)) τ := by
      rw [hd1]
      have hexp : HasDerivAt (fun t ↦ Real.exp (-c₂ * t)) (Real.exp (-c₂ * τ) * (-c₂)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-c₂)).exp
      refine (hexp.const_mul (c₂ * (c₁ / c₂ - u₀))).congr_deriv ?_
      ring
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
    have hdiff : 0 < c₁ / c₂ - u₀ := sub_pos.mpr hu₀
    have hpos : 0 < c₂ ^ 2 * (c₁ / c₂ - u₀) * Real.exp (-c₂ * τ) := by positivity
    linarith

/-- Explicit derivative of the inner healthy solution `u_Mi'(τ)` (Eq. 22). -/
theorem hasDerivAt_innerHealthy_explicit {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (f : ℝ → ℝ) (u₀ v₀ τ : ℝ) :
    HasDerivAt (innerHealthy c₁ c₂ f u₀ v₀)
      (-Real.exp (-c₂ * τ) *
        ((c₁ + v₀ * f v₀ * u₀) + c₂ * v₀ * f v₀ * (c₁ / c₂ - u₀) * τ)) τ := by
  refine (hasDerivAt_innerHealthy hc₂ f u₀ v₀ τ).congr_deriv ?_
  simp only [innerHealthyField_apply, innerHealthy_apply, outerHealthy_apply]
  field_simp [hc₂]
  ring

/-- Under positive biological parameters and `u₀ ∈ [0, c₁ / c₂]`, `u_Mi'(τ) < 0` for all `τ ≥ 0`. -/
theorem deriv_innerHealthy_neg_of_nonneg {c₁ c₂ u₀ v₀ τ : ℝ} {f : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hv₀ : 0 < v₀) (hf₀ : 0 < f v₀)
    (hu₀ : u₀ ∈ Icc 0 (c₁ / c₂)) (hτ : 0 ≤ τ) :
    deriv (innerHealthy c₁ c₂ f u₀ v₀) τ < 0 := by
  rw [(hasDerivAt_innerHealthy_explicit hc₂.ne' f u₀ v₀ τ).deriv]
  have hu₀_nonneg : 0 ≤ u₀ := hu₀.1
  have hdiff_nonneg : 0 ≤ c₁ / c₂ - u₀ := sub_nonneg.mpr hu₀.2
  have h1 : 0 < c₁ + v₀ * f v₀ * u₀ := by positivity
  have h2 : 0 ≤ c₂ * v₀ * f v₀ * (c₁ / c₂ - u₀) * τ := by positivity
  have hpos : 0 < Real.exp (-c₂ * τ) *
      ((c₁ + v₀ * f v₀ * u₀) + c₂ * v₀ * f v₀ * (c₁ / c₂ - u₀) * τ) := by
    have hsum : 0 < (c₁ + v₀ * f v₀ * u₀) + c₂ * v₀ * f v₀ * (c₁ / c₂ - u₀) * τ := by linarith
    positivity
  linarith

/-- Consequently, `u_Mi` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_innerHealthy_Ici {c₁ c₂ u₀ v₀ : ℝ} {f : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hv₀ : 0 < v₀) (hf₀ : 0 < f v₀)
    (hu₀ : u₀ ∈ Icc 0 (c₁ / c₂)) :
    StrictAntiOn (innerHealthy c₁ c₂ f u₀ v₀) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ fun τ hτ ↦ ?_
  · exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_innerHealthy_explicit hc₂.ne' f u₀ v₀ t).continuousAt).continuousOn
  · rw [interior_Ici] at hτ
    exact deriv_innerHealthy_neg_of_nonneg hc₁ hc₂ hv₀ hf₀ hu₀ hτ.le

/-- On `[0, ∞)`, `u_Mi(τ) ≤ c₁ / c₂` with equality if and only if `τ = 0`. -/
theorem innerHealthy_le_steadyState {c₁ c₂ u₀ v₀ τ : ℝ} {f : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hv₀ : 0 < v₀) (hf₀ : 0 < f v₀)
    (hu₀ : u₀ ∈ Icc 0 (c₁ / c₂)) (hτ : 0 ≤ τ) :
    innerHealthy c₁ c₂ f u₀ v₀ τ ≤ c₁ / c₂ ∧
      (innerHealthy c₁ c₂ f u₀ v₀ τ = c₁ / c₂ ↔ τ = 0) := by
  have hanti := strictAntiOn_innerHealthy_Ici (f := f) hc₁ hc₂ hv₀ hf₀ hu₀
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp
  · have hlt : innerHealthy c₁ c₂ f u₀ v₀ τ < c₁ / c₂ := by
      simpa [innerHealthy_zero] using hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hτ) hpos
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h0 ↦ absurd h0 hpos.ne'⟩⟩

/-- Asymptotic matching and healthy steady-state maximum (Section 3.2): `u_He(τ) → c₁ / c₂` from
strictly below as `τ → ∞`, matching `u_Mi(0) = c₁ / c₂`, and `u_Mi(τ) ≤ c₁ / c₂` for all
`τ ≥ 0`. -/
theorem asymptotic_matching_healthy_max {c₁ c₂ u₀ v₀ : ℝ} {f : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hv₀ : 0 < v₀) (hf₀ : 0 < f v₀)
    (hu₀ : u₀ ∈ Ioo 0 (c₁ / c₂)) :
    Tendsto (outerHealthy c₁ c₂ u₀) atTop (𝓝 (c₁ / c₂)) ∧
      (∀ τ, outerHealthy c₁ c₂ u₀ τ < c₁ / c₂) ∧
      innerHealthy c₁ c₂ f u₀ v₀ 0 = c₁ / c₂ ∧
      ∀ τ ≥ (0 : ℝ), innerHealthy c₁ c₂ f u₀ v₀ τ ≤ c₁ / c₂ :=
  ⟨tendsto_outerHealthy_atTop hc₂ u₀,
    fun _ ↦ outerHealthy_lt_steadyState hu₀.2 _,
    innerHealthy_zero c₁ c₂ f u₀ v₀,
    fun _ hτ ↦ (innerHealthy_le_steadyState hc₁ hc₂ hv₀ hf₀ (Ioo_subset_Icc_self hu₀) hτ).1⟩

end AsymptoticMatching

end Papers.arxiv_2604_00871

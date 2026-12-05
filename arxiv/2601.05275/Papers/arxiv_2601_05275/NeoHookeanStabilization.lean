module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier A. Almonacid, Nilima Nigam, James M.
   Wakeling, "On the dynamical stability of skeletal muscle", arXiv:2601.05275 (v1),
   https://arxiv.org/abs/2601.05275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2601_05275.MultiBodyModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Neo-Hookean Base-Material Stabilization of the Descending Limb

Formalizes Section 3 (`Stabilization`) of Almonacid, Nigam, and Wakeling (`arXiv:2601.05275v1`):

- **Nondimensional Lamé parameters (`nondimLameLambda`, `nondimLameMu`)**: equation `(3.2)`,
  positivity for Poisson ratio `ν ∈ (0, 1/2)`, asymptotic blow-up `L̂_λ(ν) → +∞` as `ν → (1/2)⁻`,
  and exact numerical bounds at the physiological value `ν = 0.499`.
- **Neo-Hookean base-material force (`neoHookeanForce`, `neoHookeanForceDeriv`)**: equation
  `(3.1)`, continuity across `λ = 1`, nonnegativity, exact derivative formula for `λ > 1`, strict
  positive stiffness on `(1, exp 1]`, and uniform positive stiffness lower bounds on `(1, λ_max]`.
- **Combined Hill + Neo-Hookean force and dip-region convexification (`stabilizedForce`,
  `stabilizedIsometricStiffness`, `stabilizedIsometricStiffness_pos_of_fraction_gt`,
  `benchmarkStabilizedStiffness_pos_on_dip`, `stabilizedHillMuscleParams`)**: equations
  `(3.3)`–`(3.5)`, proving that a sufficiently large base-material fraction `χ_{BM} ∈ (0, 1)`
  eliminates the negative-slope dip region of the total force-length curve and verifying the
  physiological benchmark parameters (`κ = 10⁶` Pa, `σ₀ = 200` kPa, `ν = 0.499`, `χ_{BM} = 0.0015`).

## Main declarations

- `Papers.arxiv_2601_05275.nondimLameLambda`, `Papers.arxiv_2601_05275.nondimLameMu`,
  `Papers.arxiv_2601_05275.nondimLameLambda_pos`, `Papers.arxiv_2601_05275.nondimLameMu_pos`,
  `Papers.arxiv_2601_05275.nondimLameLambda_unbounded`: dimensionless Lamé parameters `(3.2)`.
- `Papers.arxiv_2601_05275.neoHookeanForce`, `Papers.arxiv_2601_05275.neoHookeanForce_one`,
  `Papers.arxiv_2601_05275.continuous_neoHookeanForce`,
  `Papers.arxiv_2601_05275.neoHookeanForce_nonneg`,
  `Papers.arxiv_2601_05275.neoHookeanForceDeriv`,
  `Papers.arxiv_2601_05275.hasDerivAt_neoHookeanForce_of_one_lt`,
  `Papers.arxiv_2601_05275.neoHookeanForceDeriv_pos`: Neo-Hookean base-material force `(3.1)` and
  its exact derivative and positivity on `(1, exp 1]`.
- `Papers.arxiv_2601_05275.stabilizedForce`,
  `Papers.arxiv_2601_05275.stabilizedForce_eq_scaled_hillForce_of_lt_one`,
  `Papers.arxiv_2601_05275.hasDerivAt_stabilizedForce_of_one_lt`,
  `Papers.arxiv_2601_05275.stabilizedIsometricStiffness_pos_of_fraction_gt`,
  `Papers.arxiv_2601_05275.benchmarkStabilizedStiffness_pos_on_dip`,
  `Papers.arxiv_2601_05275.stabilizedHillMuscleParams`,
  `Papers.arxiv_2601_05275.stabilizedIsometricAcc`,
  `Papers.arxiv_2601_05275.benchmarkHillMuscleParams_ascending_stiffness_pos`,
  `Papers.arxiv_2601_05275.benchmarkHillMuscleParams_dip_stiffness_neg`,
  `Papers.arxiv_2601_05275.benchmarkHillMuscleParams_stabilized_stiffness_pos`: combined
  Hill + Neo-Hookean model `(3.3)`–`(3.5)`, exact derivative linkage, dip-elimination theorem, and
  concrete physiological witnesses.

## Source correspondence

Corresponds to `stability-paper.tex`, Section 3 (`Stabilization`),
equations `(3.1)`–`(3.5)`.

## Formalization notes

In equation `(3.4)` (`stability-paper.tex:359`, ), the second term
writes `χ_{BM} (κ / σ₀) ∂_{x̂} F̂_{NH}(λ)` whereas `F̂_{NH} = F_{NH} / F₀` already incorporates
`κ / σ₀` from equation `(3.1)` (`stability-paper.tex:342`). In `stabilizedForce` and
`stabilizedIsometricAcc`, we follow equations `(3.1)`, `(3.3)`, and `(3.5)` consistently with a
single `κ / σ₀` factor.
-/

@[expose] public section

namespace Papers.arxiv_2601_05275

/-! ### 1. Nondimensional Lamé Parameters -/

/-- First dimensionless Lamé parameter `L̂_λ(ν) = ν / ((1 - ν)(1 - 2ν))` (equation `(3.2)`). -/
noncomputable def nondimLameLambda (nu : ℝ) : ℝ :=
  nu / ((1 - nu) * (1 - 2 * nu))

/-- Second dimensionless Lamé parameter `L̂_μ(ν) = 1 / (2 (1 + ν))` (equation `(3.2)`). -/
noncomputable def nondimLameMu (nu : ℝ) : ℝ :=
  1 / (2 * (1 + nu))

theorem nondimLameLambda_def (nu : ℝ) :
    nondimLameLambda nu = nu / ((1 - nu) * (1 - 2 * nu)) := rfl

theorem nondimLameMu_def (nu : ℝ) :
    nondimLameMu nu = 1 / (2 * (1 + nu)) := rfl

theorem nondimLameLambda_pos {nu : ℝ} (hnu0 : 0 < nu) (hnu1 : nu < 1 / 2) :
    0 < nondimLameLambda nu := by
  rw [nondimLameLambda_def]
  have h1 : 0 < 1 - nu := by linarith
  have h2 : 0 < 1 - 2 * nu := by linarith
  exact div_pos hnu0 (mul_pos h1 h2)

theorem nondimLameMu_pos {nu : ℝ} (hnu : -1 < nu) :
    0 < nondimLameMu nu := by
  rw [nondimLameMu_def]
  have h1 : 0 < 2 * (1 + nu) := by linarith
  exact div_pos one_pos h1

/-- Physiological lower bound `498 < L̂_λ(0.499)` at Poisson's ratio `ν = 0.499`. -/
theorem four_hundred_ninety_eight_lt_nondimLameLambda_physiological :
    (498 : ℝ) < nondimLameLambda 0.499 := by
  rw [nondimLameLambda_def]
  norm_num

/-- Physiological value `L̂_μ(0.499) = 500 / 1499 > 0` at Poisson's ratio `ν = 0.499`. -/
theorem nondimLameMu_physiological_pos :
    0 < nondimLameMu 0.499 := by
  rw [nondimLameMu_def]
  norm_num

/-- As `ν → (1/2)⁻`, `L̂_λ(ν)` becomes arbitrarily large. -/
theorem nondimLameLambda_unbounded (M : ℝ) :
    ∃ nu : ℝ, 0 < nu ∧ nu < 1 / 2 ∧ M < nondimLameLambda nu := by
  let B : ℝ := max 1 (M + 1)
  let nu : ℝ := 1 / 2 - 1 / (8 * B)
  have hB_ge : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  have hnu_pos : 0 < nu := by
    dsimp [nu]
    have h8B : (4 : ℝ) < 8 * B := by linarith
    have hinv : 1 / (8 * B) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) h8B
    linarith
  have hnu_lt : nu < 1 / 2 := by
    dsimp [nu]
    have hpos : 0 < 1 / (8 * B) := by positivity
    linarith
  refine ⟨nu, hnu_pos, hnu_lt, ?_⟩
  have h1 : 1 - nu < 1 := by linarith
  have h1_pos : 0 < 1 - nu := by linarith
  have h2_eq : 1 - 2 * nu = 1 / (4 * B) := by
    dsimp [nu]
    field_simp
    ring
  have h2_pos : 0 < 1 - 2 * nu := by rw [h2_eq]; positivity
  have hnu_ge : (1 / 4 : ℝ) ≤ nu := by
    dsimp [nu]
    have h8B : (4 : ℝ) ≤ 8 * B := by linarith
    have hinv : 1 / (8 * B) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h8B
    linarith
  have hden_lt : (1 - nu) * (1 - 2 * nu) < 1 / (4 * B) := by
    calc (1 - nu) * (1 - 2 * nu) < 1 * (1 - 2 * nu) := mul_lt_mul_of_pos_right h1 h2_pos
      _ = 1 / (4 * B) := by rw [one_mul, h2_eq]
  have hdiv_gt : (1 / 4 : ℝ) / (1 / (4 * B)) < nu / ((1 - nu) * (1 - 2 * nu)) := by
    calc (1 / 4 : ℝ) / (1 / (4 * B))
        < (1 / 4 : ℝ) / ((1 - nu) * (1 - 2 * nu)) :=
          div_lt_div_of_pos_left (by norm_num) (mul_pos h1_pos h2_pos) hden_lt
      _ ≤ nu / ((1 - nu) * (1 - 2 * nu)) :=
          div_le_div_of_nonneg_right hnu_ge (le_of_lt (mul_pos h1_pos h2_pos))
  have hsimp : (1 / 4 : ℝ) / (1 / (4 * B)) = B := by
    field_simp
  have hM_lt_B : M < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  rw [nondimLameLambda_def]
  linarith

/-! ### 2. Neo-Hookean Base-Material Force and Derivative -/

/-- Passive Neo-Hookean base-material force `F_{NH}(λ)` active under tension `λ ≥ 1` and zero
under compression `λ < 1` (equation `(3.1)`). -/
noncomputable def neoHookeanForce (maxIsometricForce bulkModulus maxStress nu stretch : ℝ) : ℝ :=
  if 1 ≤ stretch then
    maxIsometricForce * (bulkModulus / maxStress) *
      (nondimLameMu nu * stretch +
        (nondimLameLambda nu * Real.log stretch - nondimLameMu nu) / stretch)
  else 0

theorem neoHookeanForce_of_lt_one (maxIsometricForce bulkModulus maxStress nu : ℝ)
    {stretch : ℝ} (h : stretch < 1) :
    neoHookeanForce maxIsometricForce bulkModulus maxStress nu stretch = 0 := by
  simp [neoHookeanForce, not_le.mpr h]

theorem neoHookeanForce_of_one_le (maxIsometricForce bulkModulus maxStress nu : ℝ)
    {stretch : ℝ} (h : 1 ≤ stretch) :
    neoHookeanForce maxIsometricForce bulkModulus maxStress nu stretch =
      maxIsometricForce * (bulkModulus / maxStress) *
        (nondimLameMu nu * stretch +
          (nondimLameLambda nu * Real.log stretch - nondimLameMu nu) / stretch) := by
  simp [neoHookeanForce, h]

/-- At `λ = 1`, the tensile Neo-Hookean force vanishes continuously (`F_{NH}(1) = 0`). -/
@[simp]
theorem neoHookeanForce_one (maxIsometricForce bulkModulus maxStress nu : ℝ) :
    neoHookeanForce maxIsometricForce bulkModulus maxStress nu 1 = 0 := by
  rw [neoHookeanForce_of_one_le _ _ _ _ le_rfl]
  simp

/-- `neoHookeanForce` is continuous on all of `ℝ` (including across the `λ = 1` transition). -/
theorem continuous_neoHookeanForce (maxIsometricForce bulkModulus maxStress nu : ℝ) :
    Continuous (neoHookeanForce maxIsometricForce bulkModulus maxStress nu) := by
  have hcont_pos : ContinuousOn
      (fun stretch : ℝ ↦ maxIsometricForce * (bulkModulus / maxStress) *
        (nondimLameMu nu * stretch +
          (nondimLameLambda nu * Real.log stretch - nondimLameMu nu) / stretch))
      (Set.Ici 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.mul continuousOn_id
    · refine ContinuousOn.div ?_ continuousOn_id
        (fun x hx ↦ by linarith [show (1 : ℝ) ≤ x from hx])
      refine ContinuousOn.sub (continuousOn_const.mul ?_) continuousOn_const
      exact Real.continuousOn_log.mono (fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
  have hcont_iic : ContinuousOn (neoHookeanForce maxIsometricForce bulkModulus maxStress nu)
      (Set.Iic 1) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    rcases lt_or_eq_of_le hx with hlt | rfl
    · exact neoHookeanForce_of_lt_one _ _ _ _ hlt
    · exact neoHookeanForce_one _ _ _ _
  have hcont_ici : ContinuousOn (neoHookeanForce maxIsometricForce bulkModulus maxStress nu)
      (Set.Ici 1) :=
    hcont_pos.congr fun _ hx ↦ neoHookeanForce_of_one_le _ _ _ _ hx
  have huniv : (Set.Iic (1 : ℝ) ∪ Set.Ici 1) = Set.univ := by
    ext x
    simp
  rw [← continuousOn_univ, ← huniv]
  exact hcont_iic.union_of_isClosed hcont_ici isClosed_Iic isClosed_Ici

/-- For `F₀ ≥ 0`, `κ ≥ 0`, `σ₀ > 0`, and `ν ∈ (0, 1/2)`, the Neo-Hookean base-material force is
nonnegative for every stretch `λ ∈ ℝ`. -/
theorem neoHookeanForce_nonneg {maxIsometricForce bulkModulus maxStress nu : ℝ}
    (hF : 0 ≤ maxIsometricForce) (hκ : 0 ≤ bulkModulus) (hσ : 0 < maxStress)
    (hnu0 : 0 < nu) (hnu1 : nu < 1 / 2) (stretch : ℝ) :
    0 ≤ neoHookeanForce maxIsometricForce bulkModulus maxStress nu stretch := by
  by_cases h1 : 1 ≤ stretch
  · rw [neoHookeanForce_of_one_le _ _ _ _ h1]
    have hcoeff : 0 ≤ maxIsometricForce * (bulkModulus / maxStress) :=
      mul_nonneg hF (div_nonneg hκ (le_of_lt hσ))
    have hμ : 0 < nondimLameMu nu := nondimLameMu_pos (by linarith)
    have hlam : 0 < nondimLameLambda nu := nondimLameLambda_pos hnu0 hnu1
    have hlog : 0 ≤ Real.log stretch := Real.log_nonneg h1
    have hstr_pos : 0 < stretch := lt_of_lt_of_le zero_lt_one h1
    have hsq : 1 ≤ stretch ^ 2 := by nlinarith
    have hbracket : 0 ≤ nondimLameMu nu * stretch +
        (nondimLameLambda nu * Real.log stretch - nondimLameMu nu) / stretch := by
      have hid : nondimLameMu nu * stretch +
          (nondimLameLambda nu * Real.log stretch - nondimLameMu nu) / stretch =
          (nondimLameMu nu * (stretch ^ 2 - 1) + nondimLameLambda nu * Real.log stretch) /
            stretch := by
        field_simp
        ring
      rw [hid]
      have hnum : 0 ≤
          nondimLameMu nu * (stretch ^ 2 - 1) + nondimLameLambda nu * Real.log stretch :=
        add_nonneg (mul_nonneg (le_of_lt hμ) (by linarith)) (mul_nonneg (le_of_lt hlam) hlog)
      exact div_nonneg hnum (le_of_lt hstr_pos)
    exact mul_nonneg hcoeff hbracket
  · rw [neoHookeanForce_of_lt_one _ _ _ _ (not_le.mp h1)]

/-- Analytical tensile stiffness `F'_{NH}(λ)` for `λ > 1`. -/
noncomputable def neoHookeanForceDeriv
    (maxIsometricForce bulkModulus maxStress nu stretch : ℝ) : ℝ :=
  maxIsometricForce * (bulkModulus / maxStress) *
    ((nondimLameMu nu * (stretch ^ 2 + 1) + nondimLameLambda nu * (1 - Real.log stretch)) /
      stretch ^ 2)

theorem neoHookeanForceDeriv_def
    (maxIsometricForce bulkModulus maxStress nu stretch : ℝ) :
    neoHookeanForceDeriv maxIsometricForce bulkModulus maxStress nu stretch =
      maxIsometricForce * (bulkModulus / maxStress) *
        ((nondimLameMu nu * (stretch ^ 2 + 1) + nondimLameLambda nu * (1 - Real.log stretch)) /
          stretch ^ 2) := rfl

/-- Exact derivative of `neoHookeanForce` on `(1, ∞)`. -/
theorem hasDerivAt_neoHookeanForce_of_one_lt
    (maxIsometricForce bulkModulus maxStress nu : ℝ) {stretch : ℝ} (h1 : 1 < stretch) :
    HasDerivAt (neoHookeanForce maxIsometricForce bulkModulus maxStress nu)
      (neoHookeanForceDeriv maxIsometricForce bulkModulus maxStress nu stretch) stretch := by
  have hstr_pos : 0 < stretch := lt_trans zero_lt_one h1
  have hstr_ne : stretch ≠ 0 := ne_of_gt hstr_pos
  have hev : neoHookeanForce maxIsometricForce bulkModulus maxStress nu =ᶠ[nhds stretch]
      fun x ↦ maxIsometricForce * (bulkModulus / maxStress) *
        (nondimLameMu nu * x +
          (nondimLameLambda nu * Real.log x - nondimLameMu nu) / x) := by
    filter_upwards [eventually_gt_nhds h1] with x hx
    exact neoHookeanForce_of_one_le _ _ _ _ (le_of_lt hx)
  have hd_lin : HasDerivAt (fun x : ℝ ↦ nondimLameMu nu * x) (nondimLameMu nu) stretch := by
    simpa using (hasDerivAt_id stretch).const_mul (nondimLameMu nu)
  have hd_num : HasDerivAt (fun x : ℝ ↦ nondimLameLambda nu * Real.log x - nondimLameMu nu)
      (nondimLameLambda nu * stretch⁻¹) stretch := by
    simpa using ((Real.hasDerivAt_log hstr_ne).const_mul (nondimLameLambda nu)).sub_const
      (nondimLameMu nu)
  have hd_quot := hd_num.div (hasDerivAt_id stretch) hstr_ne
  have hd_sum := (hd_lin.add hd_quot).const_mul (maxIsometricForce * (bulkModulus / maxStress))
  dsimp only [id_eq] at hd_sum
  have hval : maxIsometricForce * (bulkModulus / maxStress) *
      (nondimLameMu nu +
        (nondimLameLambda nu * stretch⁻¹ * stretch -
          (nondimLameLambda nu * Real.log stretch - nondimLameMu nu) * 1) / stretch ^ 2) =
      neoHookeanForceDeriv maxIsometricForce bulkModulus maxStress nu stretch := by
    rw [neoHookeanForceDeriv]
    field_simp
    ring
  rw [hval] at hd_sum
  exact hd_sum.congr_of_eventuallyEq hev

/-- On the entire interval `(1, exp 1]` (which covers the physiological dip region `1 < λ < 1.35`),
the Neo-Hookean base material contributes strictly positive stiffness `F'_{NH}(λ) > 0`. -/
theorem neoHookeanForceDeriv_pos {maxIsometricForce bulkModulus maxStress nu stretch : ℝ}
    (hF : 0 < maxIsometricForce) (hκ : 0 < bulkModulus) (hσ : 0 < maxStress)
    (hnu0 : 0 < nu) (hnu1 : nu < 1 / 2) (h1 : 1 < stretch) (hexp : stretch ≤ Real.exp 1) :
    0 < neoHookeanForceDeriv maxIsometricForce bulkModulus maxStress nu stretch := by
  rw [neoHookeanForceDeriv]
  have hstr_pos : 0 < stretch := lt_trans zero_lt_one h1
  have hcoeff : 0 < maxIsometricForce * (bulkModulus / maxStress) :=
    mul_pos hF (div_pos hκ hσ)
  have hμ : 0 < nondimLameMu nu := nondimLameMu_pos (by linarith)
  have hlam : 0 < nondimLameLambda nu := nondimLameLambda_pos hnu0 hnu1
  have hlog : Real.log stretch ≤ 1 := by
    calc Real.log stretch ≤ Real.log (Real.exp 1) := Real.log_le_log hstr_pos hexp
      _ = 1 := Real.log_exp 1
  have hnum : 0 < nondimLameMu nu * (stretch ^ 2 + 1) +
      nondimLameLambda nu * (1 - Real.log stretch) := by
    have h1_pos : 0 < nondimLameMu nu * (stretch ^ 2 + 1) := by positivity
    have h2_nonneg : 0 ≤ nondimLameLambda nu * (1 - Real.log stretch) :=
      mul_nonneg (le_of_lt hlam) (by linarith)
    linarith
  exact mul_pos hcoeff (div_pos hnum (sq_pos_of_pos hstr_pos))

/-- Uniform positive stiffness lower bound for `neoHookeanForceDeriv` on `(1, λ_max]` whenever
`1 < λ_max < exp 1`. -/
theorem neoHookeanForceDeriv_ge_on_Ioc
    {maxIsometricForce bulkModulus maxStress nu : ℝ} (stretchMax : ℝ) {stretch : ℝ}
    (hF : 0 < maxIsometricForce) (hκ : 0 < bulkModulus) (hσ : 0 < maxStress)
    (hnu0 : 0 < nu) (hnu1 : nu < 1 / 2)
    (h1 : 1 < stretch) (hmax : stretch ≤ stretchMax) (hexp : stretchMax < Real.exp 1) :
    maxIsometricForce * (bulkModulus / maxStress) *
        ((2 * nondimLameMu nu + nondimLameLambda nu * (1 - Real.log stretchMax)) /
          stretchMax ^ 2) ≤
      neoHookeanForceDeriv maxIsometricForce bulkModulus maxStress nu stretch := by
  rw [neoHookeanForceDeriv]
  have hstr_pos : 0 < stretch := lt_trans zero_lt_one h1
  have hmax_pos : 0 < stretchMax := lt_of_lt_of_le hstr_pos hmax
  have hcoeff : 0 ≤ maxIsometricForce * (bulkModulus / maxStress) :=
    mul_nonneg (le_of_lt hF) (div_nonneg (le_of_lt hκ) (le_of_lt hσ))
  have hμ : 0 < nondimLameMu nu := nondimLameMu_pos (by linarith)
  have hlam : 0 < nondimLameLambda nu := nondimLameLambda_pos hnu0 hnu1
  have hlog_le : Real.log stretch ≤ Real.log stretchMax := Real.log_le_log hstr_pos hmax
  have hlog_max : Real.log stretchMax < 1 := by
    calc Real.log stretchMax < Real.log (Real.exp 1) := Real.log_lt_log hmax_pos hexp
      _ = 1 := Real.log_exp 1
  have hnum_le : 2 * nondimLameMu nu + nondimLameLambda nu * (1 - Real.log stretchMax) ≤
      nondimLameMu nu * (stretch ^ 2 + 1) + nondimLameLambda nu * (1 - Real.log stretch) := by
    have hsq : (2 : ℝ) ≤ stretch ^ 2 + 1 := by nlinarith
    have hμ_le : 2 * nondimLameMu nu ≤ nondimLameMu nu * (stretch ^ 2 + 1) := by nlinarith
    have hlam_le : nondimLameLambda nu * (1 - Real.log stretchMax) ≤
        nondimLameLambda nu * (1 - Real.log stretch) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hlam)
    linarith
  have hnum_nonneg : 0 ≤ 2 * nondimLameMu nu + nondimLameLambda nu * (1 - Real.log stretchMax) := by
    have h1_pos : 0 < 2 * nondimLameMu nu := by positivity
    have h2_nonneg : 0 ≤ nondimLameLambda nu * (1 - Real.log stretchMax) :=
      mul_nonneg (le_of_lt hlam) (by linarith)
    linarith
  have hden_le : stretch ^ 2 ≤ stretchMax ^ 2 := by nlinarith
  have hquot : (2 * nondimLameMu nu + nondimLameLambda nu * (1 - Real.log stretchMax)) /
      stretchMax ^ 2 ≤
      (nondimLameMu nu * (stretch ^ 2 + 1) + nondimLameLambda nu * (1 - Real.log stretch)) /
        stretch ^ 2 :=
    div_le_div₀ (le_trans hnum_nonneg hnum_le) hnum_le (sq_pos_of_pos hstr_pos) hden_le
  exact mul_le_mul_of_nonneg_left hquot hcoeff

/-! ### 3. Stabilized Force-Length Model and Dip-Region Convexification -/

/-- Total muscle force `F(λ, ε̇) = (1 - χ_{BM}) F_{Hill}(λ, ε̇) + χ_{BM} F_{NH}(λ)` combining
Hill's force with passive Neo-Hookean base-material fraction `χ_{BM}` (equation `(3.3)`). -/
noncomputable def stabilizedForce (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction stretch strainRate : ℝ) : ℝ :=
  (1 - baseFraction) * hillForce p stretch strainRate +
    baseFraction * neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu stretch

theorem stabilizedForce_def (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction stretch strainRate : ℝ) :
    stabilizedForce p bulkModulus maxStress nu baseFraction stretch strainRate =
      (1 - baseFraction) * hillForce p stretch strainRate +
        baseFraction * neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu stretch := rfl

/-- Under compression (`λ < 1`), the Neo-Hookean base material contributes no force, so the
stabilized force reduces to `(1 - χ_{BM}) F_{Hill}(λ, ε̇)`. -/
theorem stabilizedForce_eq_scaled_hillForce_of_lt_one (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction : ℝ) {stretch : ℝ} (strainRate : ℝ)
    (h : stretch < 1) :
    stabilizedForce p bulkModulus maxStress nu baseFraction stretch strainRate =
      (1 - baseFraction) * hillForce p stretch strainRate := by
  rw [stabilizedForce, neoHookeanForce_of_lt_one _ _ _ _ h, mul_zero, add_zero]

/-- Isometric tangent stiffness
`∂_λ F(λ, 0) = (1 - χ_{BM}) ∂_λ F_{Hill}(λ, 0) + χ_{BM} F'_{NH}(λ)` of the stabilized model. -/
noncomputable def stabilizedIsometricStiffness (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction hillStiffness stretch : ℝ) : ℝ :=
  (1 - baseFraction) * hillStiffness +
    baseFraction * neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu stretch

theorem stabilizedIsometricStiffness_def (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction hillStiffness stretch : ℝ) :
    stabilizedIsometricStiffness p bulkModulus maxStress nu baseFraction hillStiffness stretch =
      (1 - baseFraction) * hillStiffness +
        baseFraction *
          neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu stretch := rfl

private lemma hasDerivAt_hillForce_zero_strainRate (p : HillMuscleParams)
    {faDeriv fpDeriv stretch : ℝ}
    (hFA : HasDerivAt p.forceActive faDeriv stretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv stretch)
    (hFV0 : p.forceVelocity 0 = 1) :
    HasDerivAt (fun s ↦ hillForce p s 0) (p.maxIsometricForce * (faDeriv + fpDeriv)) stretch := by
  have hfun : (fun s ↦ hillForce p s 0) =
      fun s ↦ p.maxIsometricForce * (p.forceActive s + p.forcePassive s) := by
    ext s
    simp [hillForce_def, hFV0]
  rw [hfun]
  exact (hFA.add hFP).const_mul p.maxIsometricForce

/-- Under tension (`λ > 1`), `stabilizedIsometricStiffness` is the exact isometric stretch
derivative `∂_λ F(λ, 0)` of `stabilizedForce`. -/
theorem hasDerivAt_stabilizedForce_of_one_lt (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction : ℝ) {faDeriv fpDeriv stretch : ℝ}
    (h1 : 1 < stretch)
    (hFA : HasDerivAt p.forceActive faDeriv stretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv stretch)
    (hFV0 : p.forceVelocity 0 = 1) :
    HasDerivAt (fun s ↦ stabilizedForce p bulkModulus maxStress nu baseFraction s 0)
      (stabilizedIsometricStiffness p bulkModulus maxStress nu baseFraction
        (p.maxIsometricForce * (faDeriv + fpDeriv)) stretch) stretch := by
  have hHill := (hasDerivAt_hillForce_zero_strainRate p hFA hFP hFV0).const_mul (1 - baseFraction)
  have hNH := (hasDerivAt_neoHookeanForce_of_one_lt p.maxIsometricForce bulkModulus maxStress nu
    h1).const_mul baseFraction
  exact hHill.add hNH

/-- **Dip-elimination theorem**: if the Hill isometric stiffness satisfies `∂_λ F_{Hill}(λ, 0) ≥ -S`
(`S ≥ 0`) and `F'_{NH}(λ) ≥ K > 0`, then choosing any base-material fraction
`χ_{BM} ∈ (S / (S + K), 1)` makes the total isometric stiffness strictly positive
(`∂_λ F(λ, 0) > 0`), eliminating the descending-limb dip instability. -/
theorem stabilizedIsometricStiffness_pos_of_fraction_gt (p : HillMuscleParams)
    {bulkModulus maxStress nu baseFraction hillStiffness stretch dipSlope nhLower : ℝ}
    (hS : 0 ≤ dipSlope) (hK : 0 < nhLower)
    (hHill : -dipSlope ≤ hillStiffness)
    (hNH : nhLower ≤ neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu stretch)
    (hfrac_lo : dipSlope / (dipSlope + nhLower) < baseFraction)
    (hfrac_hi : baseFraction < 1) :
    0 < stabilizedIsometricStiffness p bulkModulus maxStress nu baseFraction hillStiffness
      stretch := by
  rw [stabilizedIsometricStiffness]
  have h1m : 0 < 1 - baseFraction := by linarith
  have hSK_pos : 0 < dipSlope + nhLower := by linarith
  have hfrac_pos : 0 < baseFraction := lt_of_le_of_lt (div_nonneg hS (le_of_lt hSK_pos)) hfrac_lo
  have hcross : dipSlope < baseFraction * (dipSlope + nhLower) :=
    (div_lt_iff₀ hSK_pos).mp hfrac_lo
  have hterm1 : (1 - baseFraction) * (-dipSlope) ≤ (1 - baseFraction) * hillStiffness :=
    mul_le_mul_of_nonneg_left hHill (le_of_lt h1m)
  have hterm2 : baseFraction * nhLower ≤
      baseFraction * neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu stretch :=
    mul_le_mul_of_nonneg_left hNH (le_of_lt hfrac_pos)
  linarith

/-- Physiological parameter check (`κ = 10⁶` Pa, `σ₀ = 200` kPa, `ν = 0.499`, `χ_{BM} = 0.0015`):
throughout the dip region `1 < λ ≤ 1.35`, whenever `F_A` and `F_P` have derivatives satisfying
`F_A'(λ) + F_P'(λ) ≥ -1.33` and `F_V(0) = 1`, `stabilizedIsometricStiffness` is the exact
isometric stretch derivative of `stabilizedForce` and is strictly positive. -/
theorem benchmarkStabilizedStiffness_pos_on_dip (p : HillMuscleParams)
    {stretch faDeriv fpDeriv : ℝ}
    (hFA : HasDerivAt p.forceActive faDeriv stretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv stretch)
    (hFV0 : p.forceVelocity 0 = 1)
    (h1 : 1 < stretch) (hmax : stretch ≤ 1.35)
    (hHill : -1.33 ≤ faDeriv + fpDeriv) :
    HasDerivAt (fun s ↦ stabilizedForce p 1000000 200000 0.499 0.0015 s 0)
        (stabilizedIsometricStiffness p 1000000 200000 0.499 0.0015
          (p.maxIsometricForce * (faDeriv + fpDeriv)) stretch) stretch ∧
      0 < stabilizedIsometricStiffness p 1000000 200000 0.499 0.0015
        (p.maxIsometricForce * (faDeriv + fpDeriv)) stretch := by
  refine ⟨hasDerivAt_stabilizedForce_of_one_lt p 1000000 200000 0.499 0.0015 h1 hFA hFP hFV0, ?_⟩
  rw [stabilizedIsometricStiffness, neoHookeanForceDeriv]
  have hF : 0 < p.maxIsometricForce := p.maxIsometricForce_pos
  have hstr_pos : 0 < stretch := lt_trans zero_lt_one h1
  have hlog_le : Real.log stretch ≤ 0.35 := by
    calc Real.log stretch ≤ stretch - 1 := Real.log_le_sub_one_of_pos hstr_pos
      _ ≤ 0.35 := by linarith
  have hμ : 0 < nondimLameMu 0.499 := nondimLameMu_physiological_pos
  have hlam : (498 : ℝ) < nondimLameLambda 0.499 :=
    four_hundred_ninety_eight_lt_nondimLameLambda_physiological
  have hsq_pos : 0 < stretch ^ 2 := sq_pos_of_pos hstr_pos
  have hsq_le : stretch ^ 2 ≤ (1.35 : ℝ) ^ 2 := by nlinarith
  have hnum : (498 : ℝ) * 0.65 ≤
      nondimLameMu 0.499 * (stretch ^ 2 + 1) +
        nondimLameLambda 0.499 * (1 - Real.log stretch) := by
    have hμ_pos : 0 < nondimLameMu 0.499 * (stretch ^ 2 + 1) := by positivity
    nlinarith
  have hquot : (498 : ℝ) * 0.65 / (1.35 : ℝ) ^ 2 ≤
      (nondimLameMu 0.499 * (stretch ^ 2 + 1) +
        nondimLameLambda 0.499 * (1 - Real.log stretch)) / stretch ^ 2 :=
    div_le_div₀ (le_trans (by norm_num) hnum) hnum hsq_pos hsq_le
  have hnh : 1.33 * p.maxIsometricForce ≤
      0.0015 * (p.maxIsometricForce * (1000000 / 200000) *
        ((nondimLameMu 0.499 * (stretch ^ 2 + 1) +
          nondimLameLambda 0.499 * (1 - Real.log stretch)) / stretch ^ 2)) := by
    have hcoeff_nonneg : 0 ≤ 0.0015 * p.maxIsometricForce * (1000000 / 200000) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hquot hcoeff_nonneg
    have hnum_cmp : 1.33 * p.maxIsometricForce ≤
        0.0015 * p.maxIsometricForce * (1000000 / 200000) *
          ((498 : ℝ) * 0.65 / (1.35 : ℝ) ^ 2) := by
      nlinarith
    linarith
  have hHill_force : -1.33 * p.maxIsometricForce ≤ p.maxIsometricForce * (faDeriv + fpDeriv) := by
    nlinarith
  have hhill_scaled : (1 - (0.0015 : ℝ)) * (-1.33 * p.maxIsometricForce) ≤
      (1 - (0.0015 : ℝ)) * (p.maxIsometricForce * (faDeriv + fpDeriv)) :=
    mul_le_mul_of_nonneg_left hHill_force (by norm_num)
  linarith

/-- Package the stabilized force `(3.3)` as a `HillMuscleParams` instance by rescaling `F_A` by
`(1 - χ_{BM})` and adding `(χ_{BM} / F₀) F_{NH}(λ)` to the passive force curve `F_P(λ)`. -/
noncomputable def stabilizedHillMuscleParams (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction : ℝ) : HillMuscleParams where
  numSegments := p.numSegments
  totalMass := p.totalMass
  optLength := p.optLength
  maxIsometricForce := p.maxIsometricForce
  maxStrainRate := p.maxStrainRate
  overallStretch := p.overallStretch
  forceActive := fun stretch ↦ (1 - baseFraction) * p.forceActive stretch
  forcePassive := fun stretch ↦ (1 - baseFraction) * p.forcePassive stretch +
    (baseFraction / p.maxIsometricForce) *
      neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu stretch
  forceVelocity := p.forceVelocity
  two_le_numSegments := p.two_le_numSegments
  totalMass_pos := p.totalMass_pos
  optLength_pos := p.optLength_pos
  maxIsometricForce_pos := p.maxIsometricForce_pos
  maxStrainRate_pos := p.maxStrainRate_pos
  overallStretch_pos := p.overallStretch_pos

/-- The Hill force of `stabilizedHillMuscleParams` coincides identically with `stabilizedForce`
(equation `(3.3)`). -/
theorem hillForce_stabilizedHillMuscleParams (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction stretch strainRate : ℝ) :
    hillForce (stabilizedHillMuscleParams p bulkModulus maxStress nu baseFraction)
      stretch strainRate =
      stabilizedForce p bulkModulus maxStress nu baseFraction stretch strainRate := by
  rw [hillForce_def, stabilizedHillMuscleParams, stabilizedForce, hillForce_def]
  have hF : p.maxIsometricForce ≠ 0 := ne_of_gt p.maxIsometricForce_pos
  field_simp
  ring

/-- Derivative of the active force-length curve of `stabilizedHillMuscleParams`. -/
theorem hasDerivAt_stabilizedHillMuscleParams_forceActive (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction : ℝ) {faDeriv stretch : ℝ}
    (hFA : HasDerivAt p.forceActive faDeriv stretch) :
    HasDerivAt (stabilizedHillMuscleParams p bulkModulus maxStress nu baseFraction).forceActive
      ((1 - baseFraction) * faDeriv) stretch :=
  hFA.const_mul (1 - baseFraction)

/-- Derivative of the passive force-length curve of `stabilizedHillMuscleParams` under tension
(`λ > 1`). -/
theorem hasDerivAt_stabilizedHillMuscleParams_forcePassive_of_one_lt (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction : ℝ) {fpDeriv stretch : ℝ}
    (h1 : 1 < stretch)
    (hFP : HasDerivAt p.forcePassive fpDeriv stretch) :
    HasDerivAt (stabilizedHillMuscleParams p bulkModulus maxStress nu baseFraction).forcePassive
      ((1 - baseFraction) * fpDeriv +
        (baseFraction / p.maxIsometricForce) *
          neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu stretch) stretch :=
  (hFP.const_mul (1 - baseFraction)).add
    ((hasDerivAt_neoHookeanForce_of_one_lt p.maxIsometricForce bulkModulus maxStress nu
      h1).const_mul (baseFraction / p.maxIsometricForce))

/-- The total isometric stiffness of `stabilizedHillMuscleParams` equals
`stabilizedIsometricStiffness`. -/
theorem stabilizedHillMuscleParams_stiffness_eq (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction faDeriv fpDeriv stretch : ℝ) :
    p.maxIsometricForce *
        (((1 - baseFraction) * faDeriv) +
          ((1 - baseFraction) * fpDeriv +
            (baseFraction / p.maxIsometricForce) *
              neoHookeanForceDeriv p.maxIsometricForce bulkModulus maxStress nu stretch)) =
      stabilizedIsometricStiffness p bulkModulus maxStress nu baseFraction
        (p.maxIsometricForce * (faDeriv + fpDeriv)) stretch := by
  rw [stabilizedIsometricStiffness]
  have hF : p.maxIsometricForce ≠ 0 := ne_of_gt p.maxIsometricForce_pos
  field_simp
  ring

/-- Stabilized multi-body ODE acceleration `(3.5)` for isometric contractions. -/
noncomputable def stabilizedIsometricAcc (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction : ℝ)
    (u v : Fin (p.numSegments - 1) → ℝ) (i : Fin (p.numSegments - 1)) : ℝ :=
  ((1 - baseFraction) *
      (hillForce p (segmentStretch p u ⟨i.1 + 1, by omega⟩)
          (segmentStrainRate p v ⟨i.1 + 1, by omega⟩) -
        hillForce p (segmentStretch p u ⟨i.1, by omega⟩)
          (segmentStrainRate p v ⟨i.1, by omega⟩)) +
    baseFraction *
      (neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu
          (segmentStretch p u ⟨i.1 + 1, by omega⟩) -
        neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu
          (segmentStretch p u ⟨i.1, by omega⟩))) / p.segmentMass

/-- `isometricHillAcc` of `stabilizedHillMuscleParams` equals `stabilizedIsometricAcc`
(equation `(3.5)`). -/
theorem isometricHillAcc_stabilizedHillMuscleParams (p : HillMuscleParams)
    (bulkModulus maxStress nu baseFraction : ℝ)
    (u v : Fin (p.numSegments - 1) → ℝ) (i : Fin (p.numSegments - 1)) :
    isometricHillAcc (stabilizedHillMuscleParams p bulkModulus maxStress nu baseFraction) u v i =
      stabilizedIsometricAcc p bulkModulus maxStress nu baseFraction u v i := by
  erw [isometricHillAcc_def]
  rw [stabilizedIsometricAcc,
    hillForce_stabilizedHillMuscleParams, hillForce_stabilizedHillMuscleParams,
    stabilizedForce, stabilizedForce]
  change (((1 - baseFraction) *
        hillForce p (segmentStretch p u ⟨i.1 + 1, by omega⟩)
          (segmentStrainRate p v ⟨i.1 + 1, by omega⟩) +
      baseFraction *
        neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu
          (segmentStretch p u ⟨i.1 + 1, by omega⟩)) -
    ((1 - baseFraction) *
        hillForce p (segmentStretch p u ⟨i.1, by omega⟩)
          (segmentStrainRate p v ⟨i.1, by omega⟩) +
      baseFraction *
        neoHookeanForce p.maxIsometricForce bulkModulus maxStress nu
          (segmentStretch p u ⟨i.1, by omega⟩))) / p.segmentMass = _
  ring

/-! ### 4. Concrete Physiological Benchmark Witnesses -/

/-- Exact derivative of the Gaussian active force-length curve `benchmarkActiveFL`. -/
theorem hasDerivAt_benchmarkActiveFL (stretch : ℝ) :
    HasDerivAt benchmarkActiveFL
      (-2 * ((stretch - 1) / 0.35 ^ 2) * Real.exp (-((stretch - 1) / 0.35) ^ 2)) stretch := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - 1) / 0.35) (1 / 0.35) stretch :=
    ((hasDerivAt_id stretch).sub_const 1).div_const 0.35
  have hsq : HasDerivAt (fun s : ℝ ↦ -((s - 1) / 0.35) ^ 2)
      (-(2 * ((stretch - 1) / 0.35) ^ (2 - 1) * (1 / 0.35))) stretch :=
    (hlin.pow 2).neg
  refine hsq.exp.congr_deriv ?_
  norm_num; ring

/-- Exact derivative of the exponential passive force-length curve `benchmarkPassiveFL`. -/
theorem hasDerivAt_benchmarkPassiveFL (stretch : ℝ) :
    HasDerivAt benchmarkPassiveFL (0.08 * Real.exp (4 * (stretch - 1))) stretch := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 4 * (s - 1)) (4 * 1) stretch :=
    ((hasDerivAt_id stretch).sub_const 1).const_mul 4
  refine (hlin.exp.const_mul 0.02).congr_deriv ?_
  ring

/-- At zero strain rate, `benchmarkForceVelocity 0 = 1`. -/
@[simp]
theorem benchmarkForceVelocity_zero : benchmarkForceVelocity 0 = 1 := by
  rw [benchmarkForceVelocity_def]; norm_num

/-- On the ascending limb (`λ = 0.85`), the exact isometric derivative `∂_λ F(0.85, 0)` of
`benchmarkHillMuscleParams` is strictly positive. -/
theorem benchmarkHillMuscleParams_ascending_stiffness_pos :
    HasDerivAt (fun s ↦ hillForce benchmarkHillMuscleParams s 0)
        (benchmarkHillMuscleParams.maxIsometricForce *
          (-2 * (((0.85 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((0.85 : ℝ) - 1) / 0.35) ^ 2) +
            0.08 * Real.exp (4 * ((0.85 : ℝ) - 1)))) 0.85 ∧
      0 < benchmarkHillMuscleParams.maxIsometricForce *
        (-2 * (((0.85 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((0.85 : ℝ) - 1) / 0.35) ^ 2) +
          0.08 * Real.exp (4 * ((0.85 : ℝ) - 1))) := by
  refine ⟨hasDerivAt_hillForce_zero_strainRate benchmarkHillMuscleParams
    (hasDerivAt_benchmarkActiveFL 0.85) (hasDerivAt_benchmarkPassiveFL 0.85)
    benchmarkForceVelocity_zero, ?_⟩
  have hfa : 0 < -2 * (((0.85 : ℝ) - 1) / 0.35 ^ 2) *
      Real.exp (-(((0.85 : ℝ) - 1) / 0.35) ^ 2) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  have hfp : 0 < 0.08 * Real.exp (4 * ((0.85 : ℝ) - 1)) := by positivity
  exact mul_pos benchmarkHillMuscleParams.maxIsometricForce_pos (add_pos hfa hfp)

/-- On the descending-limb dip region (`λ = 1.15 = benchmarkHillMuscleParams.overallStretch`),
the exact isometric derivative `∂_λ F(1.15, 0)` of `benchmarkHillMuscleParams` is strictly
negative. -/
theorem benchmarkHillMuscleParams_dip_stiffness_neg :
    HasDerivAt (fun s ↦ hillForce benchmarkHillMuscleParams s 0)
        (benchmarkHillMuscleParams.maxIsometricForce *
          (-2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) +
            0.08 * Real.exp (4 * ((1.15 : ℝ) - 1)))) 1.15 ∧
      benchmarkHillMuscleParams.maxIsometricForce *
        (-2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) +
          0.08 * Real.exp (4 * ((1.15 : ℝ) - 1))) < 0 := by
  refine ⟨hasDerivAt_hillForce_zero_strainRate benchmarkHillMuscleParams
    (hasDerivAt_benchmarkActiveFL 1.15) (hasDerivAt_benchmarkPassiveFL 1.15)
    benchmarkForceVelocity_zero, ?_⟩
  have hexp_fa_ge : (40 / 49 : ℝ) ≤ Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) := by
    have h := Real.add_one_le_exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2)
    linarith [show (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) + 1 = (40 / 49 : ℝ) by norm_num]
  have hfa_le : -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) *
      Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) ≤ -(4800 / 2401 : ℝ) := by
    rw [show -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) = -(120 / 49 : ℝ) by norm_num]; nlinarith
  have hexp_fp_le : Real.exp (4 * ((1.15 : ℝ) - 1)) ≤ 5 / 2 := by
    have hneg : (2 / 5 : ℝ) ≤ Real.exp (-(4 * ((1.15 : ℝ) - 1))) := by
      have h := Real.add_one_le_exp (-(4 * ((1.15 : ℝ) - 1)))
      linarith [show -(4 * ((1.15 : ℝ) - 1)) + 1 = (2 / 5 : ℝ) by norm_num]
    have hprod : Real.exp (-(4 * ((1.15 : ℝ) - 1))) * Real.exp (4 * ((1.15 : ℝ) - 1)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (4 * ((1.15 : ℝ) - 1))]
  exact mul_neg_of_pos_of_neg benchmarkHillMuscleParams.maxIsometricForce_pos (by linarith)

/-- With the physiological Neo-Hookean base-material parameters (`κ = 10⁶` Pa, `σ₀ = 200` kPa,
`ν = 0.499`, `χ_{BM} = 0.0015`), the stabilized isometric stiffness of `benchmarkHillMuscleParams`
at `λ = 1.15` is strictly positive, eliminating the dip instability verified in
`benchmarkHillMuscleParams_dip_stiffness_neg`. -/
theorem benchmarkHillMuscleParams_stabilized_stiffness_pos :
    HasDerivAt
        (fun s ↦ stabilizedForce benchmarkHillMuscleParams 1000000 200000 0.499 0.0015 s 0)
        (stabilizedIsometricStiffness benchmarkHillMuscleParams 1000000 200000 0.499 0.0015
          (benchmarkHillMuscleParams.maxIsometricForce *
            (-2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) +
              0.08 * Real.exp (4 * ((1.15 : ℝ) - 1)))) 1.15)
        1.15 ∧
      0 < stabilizedIsometricStiffness benchmarkHillMuscleParams 1000000 200000 0.499 0.0015
        (benchmarkHillMuscleParams.maxIsometricForce *
          (-2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) * Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) +
            0.08 * Real.exp (4 * ((1.15 : ℝ) - 1)))) 1.15 := by
  refine ⟨hasDerivAt_stabilizedForce_of_one_lt benchmarkHillMuscleParams 1000000 200000 0.499
    0.0015 (by norm_num) (hasDerivAt_benchmarkActiveFL 1.15) (hasDerivAt_benchmarkPassiveFL 1.15)
    benchmarkForceVelocity_zero, ?_⟩
  rw [stabilizedIsometricStiffness, neoHookeanForceDeriv]
  have hexp_fa_le : Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) ≤ 49 / 58 := by
    have hpos_arg : (58 / 49 : ℝ) ≤ Real.exp ((((1.15 : ℝ) - 1) / 0.35) ^ 2) := by
      have h := Real.add_one_le_exp ((((1.15 : ℝ) - 1) / 0.35) ^ 2)
      linarith [show ((((1.15 : ℝ) - 1) / 0.35) ^ 2) + 1 = (58 / 49 : ℝ) by norm_num]
    have hprod : Real.exp ((((1.15 : ℝ) - 1) / 0.35) ^ 2) *
        Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(((1.15 : ℝ) - 1) / 0.35) ^ 2)]
  have hfa_ge : -(60 / 29 : ℝ) ≤ -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) *
      Real.exp (-(((1.15 : ℝ) - 1) / 0.35) ^ 2) := by
    rw [show -2 * (((1.15 : ℝ) - 1) / 0.35 ^ 2) = -(120 / 49 : ℝ) by norm_num]; nlinarith
  have hfp_pos : 0 < 0.08 * Real.exp (4 * ((1.15 : ℝ) - 1)) := by positivity
  have hlog_le : Real.log (1.15 : ℝ) ≤ 0.15 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.15)]
  have hnum : (498 : ℝ) * 0.85 ≤
      nondimLameMu 0.499 * ((1.15 : ℝ) ^ 2 + 1) +
        nondimLameLambda 0.499 * (1 - Real.log 1.15) := by
    have hμ_pos : 0 < nondimLameMu 0.499 * ((1.15 : ℝ) ^ 2 + 1) :=
      mul_pos nondimLameMu_physiological_pos (by positivity)
    nlinarith [four_hundred_ninety_eight_lt_nondimLameLambda_physiological]
  rw [show benchmarkHillMuscleParams.maxIsometricForce = 525 from rfl]
  have hquot := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (1.15 : ℝ) ^ 2)
  nlinarith

end Papers.arxiv_2601_05275

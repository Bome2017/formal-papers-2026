module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspar Robert, Gianluca Bianchin, "Direct
   Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback",
   arXiv:2608.08979, https://arxiv.org/abs/2608.08979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08979/README.md.
-/

public import Papers.arxiv_2608_08979.ConstantDisturbance

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Heuristic Extensions and Intended-Domain Plant Witness

Formalization of Section 5 of
*Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback*
(`arXiv:2608.08979`), together with a concrete non-degenerate 2D linear-quadratic plant witness
verifying joint non-vacuity of the main assumptions:

* One-point residual direct search (Algorithm 5.1).
* Three-point direct search (Algorithm 5.2).
* Non-degenerate 2D contractive plant witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting
  `IsContractivePlant`, `TauCeti.HasLipschitzGrad`, `L_{Ψ,y}`-Lipschitzness, and all hypotheses
  of Theorem 4.14 (`two_point_fo_diminishing_constant_d_complexity`) at non-zero `(u₀, w₀)`.

## Main declarations

* `Papers.arxiv_2608_08979.onePointResidualPair`,
  `Papers.arxiv_2608_08979.onePointResidualIterate`: Algorithm 5.1.
* `Papers.arxiv_2608_08979.threePointDSBlock`,
  `Papers.arxiv_2608_08979.threePointDSIterate`: Algorithm 5.2.
* `Papers.arxiv_2608_08979.linear2DPlant_isContractive`,
  `Papers.arxiv_2608_08979.linear2DPlant_joint_nonvacuity`,
  `Papers.arxiv_2608_08979.linear2DPlant_hypotheses_inhabited`: concrete 2D witness.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2608_08979

/-! ### Heuristic Extensions (Section 5) -/

section Extensions

/-- Iterate pair `(u_t, u_t^+)` for one-point residual direct search. Because comparison
`Φ̃_{t+1}(u_t^+) ≤ Φ̃_t(u_{t-1}^+)` starts at `t = 0`, an initial previous probe `uPrev₀⁺`
(which can be taken as `u₀` when no earlier evaluation exists) parametrizes the `t = 0`
comparison. -/
def onePointResidualPair {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ uPrev₀Plus : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)
  | 0 => fun ω ↦ (u₀, u₀ + δ 0 • v 0 ω)
  | 1 => fun ω ↦
      let u_0_plus := u₀ + δ 0 • v 0 ω
      let u_1 := if Φtilde 1 ω u_0_plus ≤ Φtilde 0 ω uPrev₀Plus then u_0_plus else u₀
      (u_1, u_1 + δ 1 • v 1 ω)
  | k + 2 => fun ω ↦
      let prevPlus := (onePointResidualPair Φtilde u₀ uPrev₀Plus δ v k ω).2
      let cur := onePointResidualPair Φtilde u₀ uPrev₀Plus δ v (k + 1) ω
      let u_next := if Φtilde (k + 2) ω cur.2 ≤ Φtilde (k + 1) ω prevPlus then cur.2 else cur.1
      (u_next, u_next + δ (k + 2) • v (k + 2) ω)

@[simp, grind =]
theorem onePointResidualPair_zero {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ uPrev₀Plus : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    onePointResidualPair Φtilde u₀ uPrev₀Plus δ v 0 ω = (u₀, u₀ + δ 0 • v 0 ω) := rfl

@[simp, grind =]
theorem onePointResidualPair_succ {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ uPrev₀Plus : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    onePointResidualPair Φtilde u₀ uPrev₀Plus δ v (t + 1) ω =
      let cur := onePointResidualPair Φtilde u₀ uPrev₀Plus δ v t ω
      let prevPlus := if t = 0 then uPrev₀Plus else
        (onePointResidualPair Φtilde u₀ uPrev₀Plus δ v (t - 1) ω).2
      let u_next := if Φtilde (t + 1) ω cur.2 ≤ Φtilde t ω prevPlus then cur.2 else cur.1
      (u_next, u_next + δ (t + 1) • v (t + 1) ω) := by
  rcases t with _ | k <;> rfl

/-- Main decision sequence `u_t` for one-point residual direct search. -/
def onePointResidualIterate {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ uPrev₀Plus : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  (onePointResidualPair Φtilde u₀ uPrev₀Plus δ v t ω).1

theorem onePointResidualIterate_def {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ uPrev₀Plus : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    onePointResidualIterate Φtilde u₀ uPrev₀Plus δ v t ω =
      (onePointResidualPair Φtilde u₀ uPrev₀Plus δ v t ω).1 := rfl

/-- Three-step accepted iterate `u_{3k}` of online three-point direct search:
at step `k` (`t = 3k`), evaluates `Φ̃_{3k}(u_{3k})`, `Φ̃_{3k+1}(u_{3k} + δ_{3k} v_k)`, and
`Φ̃_{3k+2}(u_{3k} - δ_{3k} v_k)`, selecting the point minimizing the oracle value. -/
def threePointDSBlock {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) : ℕ → Ω → EuclideanSpace ℝ (Fin p)
  | 0 => fun _ ↦ u₀
  | k + 1 => fun ω ↦
      let u_t := threePointDSBlock Φtilde u₀ δ v k ω
      let u_p := u_t + δ (3 * k) • v k ω
      let u_m := u_t - δ (3 * k) • v k ω
      let y₀ := Φtilde (3 * k) ω u_t
      let y₁ := Φtilde (3 * k + 1) ω u_p
      let y₂ := Φtilde (3 * k + 2) ω u_m
      if y₁ ≤ min y₀ y₂ then u_p else if y₂ ≤ min y₀ y₁ then u_m else u_t

@[simp, grind =]
theorem threePointDSBlock_zero {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    threePointDSBlock Φtilde u₀ δ v 0 ω = u₀ := rfl

@[simp, grind =]
theorem threePointDSBlock_succ {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    threePointDSBlock Φtilde u₀ δ v (k + 1) ω =
      let u_t := threePointDSBlock Φtilde u₀ δ v k ω
      let u_p := u_t + δ (3 * k) • v k ω
      let u_m := u_t - δ (3 * k) • v k ω
      let y₀ := Φtilde (3 * k) ω u_t
      let y₁ := Φtilde (3 * k + 1) ω u_p
      let y₂ := Φtilde (3 * k + 2) ω u_m
      if y₁ ≤ min y₀ y₂ then u_p else if y₂ ≤ min y₀ y₁ then u_m else u_t := rfl

/-- Full iterate sequence `u_t` (`t : ℕ`) of online three-point direct search. -/
def threePointDSIterate {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  let u_b := threePointDSBlock Φtilde u₀ δ v (t / 3) ω
  let k := t / 3
  if t % 3 = 0 then u_b
  else if t % 3 = 1 then u_b + δ (3 * k) • v k ω
  else u_b - δ (3 * k) • v k ω

theorem threePointDSIterate_def {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    threePointDSIterate Φtilde u₀ δ v t ω =
      let u_b := threePointDSBlock Φtilde u₀ δ v (t / 3) ω
      let k := t / 3
      if t % 3 = 0 then u_b
      else if t % 3 = 1 then u_b + δ (3 * k) • v k ω
      else u_b - δ (3 * k) • v k ω := rfl

@[simp, grind =]
theorem threePointDSIterate_zero {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    threePointDSIterate Φtilde u₀ δ v 0 ω = u₀ := by
  simp [threePointDSIterate]

@[simp, grind =]
theorem threePointDSIterate_three_mul {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    threePointDSIterate Φtilde u₀ δ v (3 * k) ω = threePointDSBlock Φtilde u₀ δ v k ω := by
  simp [threePointDSIterate]

@[simp, grind =]
theorem threePointDSIterate_three_mul_add_one {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    threePointDSIterate Φtilde u₀ δ v (3 * k + 1) ω =
      threePointDSBlock Φtilde u₀ δ v k ω + δ (3 * k) • v k ω := by
  have hmod : (3 * k + 1) % 3 = 1 := by omega
  have hdiv : (3 * k + 1) / 3 = k := by omega
  simp [threePointDSIterate, hmod, hdiv]

@[simp, grind =]
theorem threePointDSIterate_three_mul_add_two {Ω : Type*} {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    threePointDSIterate Φtilde u₀ δ v (3 * k + 2) ω =
      threePointDSBlock Φtilde u₀ δ v k ω - δ (3 * k) • v k ω := by
  have hmod : (3 * k + 2) % 3 = 2 := by omega
  have hdiv : (3 * k + 2) / 3 = k := by omega
  simp [threePointDSIterate, hmod, hdiv]

end Extensions

/-! ### Non-Degenerate 2D Intended-Domain Plant Witness -/

section Witness2D

/-- Non-degenerate 2D linear contractive plant `f x u w = (1/2 : ℝ) • x + u + w`. -/
def linear2DPlantF (x u w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • x + u + w

theorem linear2DPlantF_def (x u w : EuclideanSpace ℝ (Fin 2)) :
    linear2DPlantF x u w = (1 / 2 : ℝ) • x + u + w := rfl

/-- Non-degenerate 2D linear output map `h x w = x + w`. -/
def linear2DPlantH (x w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + w

theorem linear2DPlantH_def (x w : EuclideanSpace ℝ (Fin 2)) :
    linear2DPlantH x w = x + w := rfl

/-- Smooth quadratic-linear terminal cost `Ψ u y = ‖u‖^2 / 2 + √(1 + ‖y‖^2)` on `ℝ^2 × ℝ^2`,
whose steady-state reduced objective `(1/2) ‖u‖^2 + √(1 + ‖2u + 3w₀‖^2)` is non-trivial, bounded
below by `1`, globally `1`-Lipschitz in `y`, and `L`-smooth in `u`. -/
def linear2DTerminalCost (u y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖u‖ ^ 2 / 2 + √(1 + ‖y‖ ^ 2)

theorem linear2DTerminalCost_def (u y : EuclideanSpace ℝ (Fin 2)) :
    linear2DTerminalCost u y = ‖u‖ ^ 2 / 2 + √(1 + ‖y‖ ^ 2) := rfl

private lemma smooth_sqrt_one_add_norm_sq {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ √(1 + ‖L z + c‖ ^ 2)
    HasFDerivAt g
      ((1 / √(1 + ‖L u + c‖ ^ 2)) • (innerSL ℝ (L u + c)).comp L) u := by
  intro g
  have hL : HasFDerivAt (fun z ↦ L z + c) L u := L.hasFDerivAt.add_const c
  have hnorm : HasFDerivAt (fun z ↦ ‖L z + c‖ ^ 2) (2 • (innerSL ℝ (L u + c)).comp L) u :=
    hL.norm_sq
  have hpos : 0 < 1 + ‖L u + c‖ ^ 2 := by positivity
  have hadd : HasFDerivAt (fun z ↦ 1 + ‖L z + c‖ ^ 2) (2 • (innerSL ℝ (L u + c)).comp L) u :=
    hnorm.const_add 1
  have hsqrt := hadd.sqrt hpos.ne'
  refine hsqrt.congr_fderiv ?_
  ext x
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, nsmul_eq_mul,
    innerSL_apply_apply]
  ring

private lemma lipschitz_grad_sqrt_one_add_norm_sq (u₁ u₂ c : EuclideanSpace ℝ (Fin 2)) :
    let a₁ := (2 : ℝ) • u₁ + c
    let a₂ := (2 : ℝ) • u₂ + c
    ‖(2 / √(1 + ‖a₁‖ ^ 2)) • a₁ - (2 / √(1 + ‖a₂‖ ^ 2)) • a₂‖ ≤ 8 * ‖u₁ - u₂‖ := by
  intro a₁ a₂
  let r₁ := √(1 + ‖a₁‖ ^ 2)
  let r₂ := √(1 + ‖a₂‖ ^ 2)
  have hr1_ge : 1 ≤ r₁ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖a₁‖])
  have hr2_ge : 1 ≤ r₂ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖a₂‖])
  have hr1_pos : 0 < r₁ := by linarith
  have hr2_pos : 0 < r₂ := by linarith
  have ha2_le : ‖a₂‖ ≤ r₂ := by
    have h := Real.sqrt_le_sqrt (by linarith : ‖a₂‖ ^ 2 ≤ 1 + ‖a₂‖ ^ 2)
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  have hr_diff : |r₂ - r₁| ≤ ‖a₁ - a₂‖ := by
    have hr1_sq : r₁ ^ 2 = 1 + ‖a₁‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hr2_sq : r₂ ^ 2 = 1 + ‖a₂‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hident : (r₂ - r₁) * (r₂ + r₁) = (‖a₂‖ - ‖a₁‖) * (‖a₂‖ + ‖a₁‖) := by linarith
    have ha1_le : ‖a₁‖ ≤ r₁ := by
      have h := Real.sqrt_le_sqrt (by linarith : ‖a₁‖ ^ 2 ≤ 1 + ‖a₁‖ ^ 2)
      rwa [Real.sqrt_sq (norm_nonneg _)] at h
    have hdenom : 0 < r₂ + r₁ := by linarith
    have habs : |r₂ - r₁| * (r₂ + r₁) = |‖a₂‖ - ‖a₁‖| * (‖a₂‖ + ‖a₁‖) := by
      have hc := congrArg abs hident
      rwa [abs_mul, abs_mul, abs_of_pos hdenom,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hc
    calc
      |r₂ - r₁| = |‖a₂‖ - ‖a₁‖| * (‖a₂‖ + ‖a₁‖) / (r₂ + r₁) :=
        eq_div_of_mul_eq hdenom.ne' habs
      _ ≤ |‖a₂‖ - ‖a₁‖| * (r₂ + r₁) / (r₂ + r₁) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add ha2_le ha1_le) (abs_nonneg _)) hdenom.le
      _ = |‖a₂‖ - ‖a₁‖| := mul_div_cancel_right₀ _ hdenom.ne'
      _ ≤ ‖a₂ - a₁‖ := abs_norm_sub_norm_le a₂ a₁
      _ = ‖a₁ - a₂‖ := norm_sub_rev a₂ a₁
  have hdecomp : (2 / r₁) • a₁ - (2 / r₂) • a₂ =
      (2 / r₁) • (a₁ - a₂) + ((2 * (r₂ - r₁)) / (r₁ * r₂)) • a₂ := by
    have hcoeff : (2 / r₁) - (2 / r₂) = (2 * (r₂ - r₁)) / (r₁ * r₂) := by
      field_simp
    calc
      (2 / r₁) • a₁ - (2 / r₂) • a₂
          = (2 / r₁) • (a₁ - a₂) + ((2 / r₁) - (2 / r₂)) • a₂ := by
            rw [smul_sub, sub_smul]
            abel
      _ = (2 / r₁) • (a₁ - a₂) + ((2 * (r₂ - r₁)) / (r₁ * r₂)) • a₂ := by
            rw [hcoeff]
  have h1 : ‖(2 / r₁) • (a₁ - a₂)‖ ≤ 2 * ‖a₁ - a₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hdiv : 2 / r₁ ≤ 2 := div_le_self (by norm_num) hr1_ge
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have h2 : ‖((2 * (r₂ - r₁)) / (r₁ * r₂)) • a₂‖ ≤ 2 * ‖a₁ - a₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (mul_pos hr1_pos hr2_pos)]
    calc
      2 * |r₂ - r₁| / (r₁ * r₂) * ‖a₂‖
          = (2 * |r₂ - r₁| / r₁) * (‖a₂‖ / r₂) := by ring
      _ ≤ (2 * ‖a₁ - a₂‖ / 1) * 1 := by
          gcongr
          exact (div_le_one hr2_pos).mpr ha2_le
      _ = 2 * ‖a₁ - a₂‖ := by ring
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [← hdecomp] at htri
  have ha_diff : ‖a₁ - a₂‖ = 2 * ‖u₁ - u₂‖ := by
    have heq : a₁ - a₂ = (2 : ℝ) • (u₁ - u₂) := by
      dsimp only [a₁, a₂]
      rw [smul_sub]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- Non-degenerate 2D witness verifying that `linear2DPlantF` and `linear2DPlantH` satisfy
`IsContractivePlant` with nontrivial constants `(1/2, 1, 1, 1, 1)`. -/
theorem linear2DPlant_isContractive :
    IsContractivePlant linear2DPlantF linear2DPlantH (1 / 2) 1 1 1 1 where
  Lfx_pos := by norm_num
  Lfx_lt_one := by norm_num
  Lfu_nonneg := by norm_num
  Lfw_nonneg := by norm_num
  Lhx_nonneg := by norm_num
  Lhw_nonneg := by norm_num
  lip_f_x := fun x₁ x₂ u w ↦ by
    have heq : linear2DPlantF x₁ u w - linear2DPlantF x₂ u w = (1 / 2 : ℝ) • (x₁ - x₂) := by
      dsimp only [linear2DPlantF]; rw [smul_sub]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  lip_f_u := fun x u₁ u₂ w ↦ by
    have heq : linear2DPlantF x u₁ w - linear2DPlantF x u₂ w = u₁ - u₂ := by
      dsimp only [linear2DPlantF]; abel
    rw [heq, one_mul]
  lip_f_w := fun x u w₁ w₂ ↦ by
    have heq : linear2DPlantF x u w₁ - linear2DPlantF x u w₂ = w₁ - w₂ := by
      dsimp only [linear2DPlantF]; abel
    rw [heq, one_mul]
  lip_h_x := fun x₁ x₂ w ↦ by
    have heq : linear2DPlantH x₁ w - linear2DPlantH x₂ w = x₁ - x₂ := by
      dsimp only [linear2DPlantH]; abel
    rw [heq, one_mul]
  lip_h_w := fun x w₁ w₂ ↦ by
    have heq : linear2DPlantH x w₁ - linear2DPlantH x w₂ = w₁ - w₂ := by
      dsimp only [linear2DPlantH]; abel
    rw [heq, one_mul]

/-- Closed-form steady-state map of the 2D linear plant: `x_ss(u, w) = 2 • (u + w)`. -/
theorem linear2DPlant_steadyStateMap (u w : EuclideanSpace ℝ (Fin 2)) :
    steadyStateMap linear2DPlant_isContractive u w = (2 : ℝ) • (u + w) := by
  refine steadyStateMap_unique linear2DPlant_isContractive ?_
  dsimp only [linear2DPlantF]
  module

/-- Non-degenerate joint intended-domain instantiation of
`two_point_fo_diminishing_constant_d_complexity` on `canonicalSearchMeasure 2` (`p = 2`). -/
theorem linear2DPlant_joint_nonvacuity {ε : ℝ} (hε : 0 < ε)
    (hgain : 16 * constDistCb (1 / 2) 1 1 1 * (√2 + 1) * √(2 * Real.pi * 2) ≤ ε)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (u₀ x₀ w₀ : EuclideanSpace ℝ (Fin 2))
    (hT_gap : 2 * Real.pi * 2 * (√2 + 1) ^ 2 *
      (4 * (linear2DTerminalCost u₀
        (steadyStateOutput linear2DPlant_isContractive u₀ w₀) - 1) + 9) ^ 2 / ε ^ 2 ≤ (T : ℝ))
    (hT_log : 8 * Real.pi * 2 * (√2 + 1) ^ 2 * 9 ^ 2 / ε ^ 2 *
      (Real.log (2 * (√2 + 1) * √(2 * Real.pi * 2) * 9 / ε)) ^ 2 ≤ (T : ℝ))
    (hT_trans : (8 * (√2 + 1) * √(2 * Real.pi * 2) *
        constDistC0 (1 / 2) 1 1 1 ‖x₀ - steadyStateMap linear2DPlant_isContractive u₀ w₀‖ /
        ((1 - √(constDistRho (1 / 2))) * ε)) ^ 2 ≤ (T : ℝ)) :
    let gradΦ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
      u + (2 / √(1 + ‖(2 : ℝ) • u + (3 : ℝ) • w₀‖ ^ 2)) • ((2 : ℝ) • u + (3 : ℝ) • w₀)
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ (feedbackInput linear2DPlantF linear2DPlantH linear2DTerminalCost
          (fun _ ↦ w₀) x₀ u₀ diminishingRatio
          (fun k (ω : ℕ → EuclideanSpace ℝ (Fin 2)) ↦ ω k) t ω)‖
          ∂canonicalSearchMeasure 2) ≤ ε := by
  let gradΦ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
    u + (2 / √(1 + ‖(2 : ℝ) • u + (3 : ℝ) • w₀‖ ^ 2)) • ((2 : ℝ) • u + (3 : ℝ) • w₀)
  have hΨ_cont : Continuous (Function.uncurry linear2DTerminalCost) := by
    change Continuous fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖q.1‖ ^ 2 / 2 + √(1 + ‖q.2‖ ^ 2)
    fun_prop
  have hΨ_lip : ∀ u y₁ y₂,
      |linear2DTerminalCost u y₁ - linear2DTerminalCost u y₂| ≤ 1 * ‖y₁ - y₂‖ := by
    intro u y₁ y₂
    dsimp only [linear2DTerminalCost]
    rw [add_sub_add_left_eq_sub, one_mul]
    let r₁ := √(1 + ‖y₁‖ ^ 2)
    let r₂ := √(1 + ‖y₂‖ ^ 2)
    have hr1_ge : 1 ≤ r₁ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖y₁‖])
    have hr2_ge : 1 ≤ r₂ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖y₂‖])
    have h1_le : ‖y₁‖ ≤ r₁ := by
      have h := Real.sqrt_le_sqrt (by linarith : ‖y₁‖ ^ 2 ≤ 1 + ‖y₁‖ ^ 2)
      rwa [Real.sqrt_sq (norm_nonneg _)] at h
    have h2_le : ‖y₂‖ ≤ r₂ := by
      have h := Real.sqrt_le_sqrt (by linarith : ‖y₂‖ ^ 2 ≤ 1 + ‖y₂‖ ^ 2)
      rwa [Real.sqrt_sq (norm_nonneg _)] at h
    have hr1_sq : r₁ ^ 2 = 1 + ‖y₁‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hr2_sq : r₂ ^ 2 = 1 + ‖y₂‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hident : (r₁ - r₂) * (r₁ + r₂) = (‖y₁‖ - ‖y₂‖) * (‖y₁‖ + ‖y₂‖) := by linarith
    have hdenom : 0 < r₁ + r₂ := by linarith
    have habs : |r₁ - r₂| * (r₁ + r₂) = |‖y₁‖ - ‖y₂‖| * (‖y₁‖ + ‖y₂‖) := by
      have hc := congrArg abs hident
      rwa [abs_mul, abs_mul, abs_of_pos hdenom,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hc
    have hsum_le : ‖y₁‖ + ‖y₂‖ ≤ r₁ + r₂ := add_le_add h1_le h2_le
    calc
      |r₁ - r₂| = |‖y₁‖ - ‖y₂‖| * (‖y₁‖ + ‖y₂‖) / (r₁ + r₂) :=
        eq_div_of_mul_eq hdenom.ne' habs
      _ ≤ |‖y₁‖ - ‖y₂‖| * (r₁ + r₂) / (r₁ + r₂) := by
        gcongr
      _ = |‖y₁‖ - ‖y₂‖| := mul_div_cancel_right₀ _ hdenom.ne'
      _ ≤ ‖y₁ - y₂‖ := abs_norm_sub_norm_le y₁ y₂
  have hyss_eq : ∀ u, steadyStateOutput linear2DPlant_isContractive u w₀ =
      (2 : ℝ) • u + (3 : ℝ) • w₀ := fun u ↦ by
    rw [steadyStateOutput_def, linear2DPlant_steadyStateMap, linear2DPlantH, smul_add]
    have h3 : (2 : ℝ) • w₀ + w₀ = (3 : ℝ) • w₀ := by module
    rw [add_assoc, h3]
  have hSmooth : TauCeti.HasLipschitzGrad 9
      (fun u ↦ linear2DTerminalCost u (steadyStateOutput linear2DPlant_isContractive u w₀))
      gradΦ := by
    have heq_fn : (fun u ↦ linear2DTerminalCost u
        (steadyStateOutput linear2DPlant_isContractive u w₀)) =
        fun u ↦ ‖u‖ ^ 2 / 2 + √(1 + ‖(2 : ℝ) • u + (3 : ℝ) • w₀‖ ^ 2) := by
      ext u
      rw [linear2DTerminalCost, hyss_eq]
    rw [heq_fn]
    refine ⟨by norm_num, fun u ↦ ?_, fun u₁ u₂ ↦ ?_⟩
    · have hf1 :=
        (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt u
      let L2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      have hf2 := smooth_sqrt_one_add_norm_sq L2 ((3 : ℝ) • w₀) u
      have hL2 : ∀ z, L2 z = (2 : ℝ) • z := fun _ ↦ rfl
      have hf2' : HasFDerivAt (fun z ↦ √(1 + ‖(2 : ℝ) • z + (3 : ℝ) • w₀‖ ^ 2))
          ((1 / √(1 + ‖(2 : ℝ) • u + (3 : ℝ) • w₀‖ ^ 2)) •
            (innerSL ℝ ((2 : ℝ) • u + (3 : ℝ) • w₀)).comp L2) u := by
        simpa only [hL2] using hf2
      have hadd := hf1.add hf2'
      refine hadd.congr_fderiv ?_
      ext x
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, id_eq,
        innerSL_apply_apply, hL2, smul_eq_mul, real_inner_smul_right, inner_add_left,
        real_inner_smul_left, gradΦ]
      ring
    · have heq_grad : gradΦ u₁ - gradΦ u₂ = (u₁ - u₂) +
          ((2 / √(1 + ‖(2 : ℝ) • u₁ + (3 : ℝ) • w₀‖ ^ 2)) • ((2 : ℝ) • u₁ + (3 : ℝ) • w₀) -
            (2 / √(1 + ‖(2 : ℝ) • u₂ + (3 : ℝ) • w₀‖ ^ 2)) •
              ((2 : ℝ) • u₂ + (3 : ℝ) • w₀)) := by
        dsimp only [gradΦ]
        abel
      rw [heq_grad]
      have hlip2 := lipschitz_grad_sqrt_one_add_norm_sq u₁ u₂ ((3 : ℝ) • w₀)
      exact (norm_add_le _ _).trans (by linarith)
  have hLow : ∀ u,
      1 ≤ linear2DTerminalCost u (steadyStateOutput linear2DPlant_isContractive u w₀) :=
    fun u ↦ by
      dsimp only [linear2DTerminalCost]
      have h1 : 1 ≤ √(1 + ‖steadyStateOutput linear2DPlant_isContractive u w₀‖ ^ 2) :=
        Real.one_le_sqrt.mpr
          (by linarith [sq_nonneg ‖steadyStateOutput linear2DPlant_isContractive u w₀‖])
      linarith [sq_nonneg ‖u‖]
  exact two_point_fo_diminishing_constant_d_complexity linear2DPlant_isContractive hΨ_cont
    zero_le_one hΨ_lip w₀ gradΦ hSmooth hLow x₀ u₀
    (fun k ↦ measurable_pi_apply k) (iIndepFun_canonicalSearchMeasure 2)
    (hasLaw_canonicalSearchMeasure 2) hε hgain hTeven hT hT_gap hT_log hT_trans

/-- Explicit existential confirmation that the hypotheses of `linear2DPlant_joint_nonvacuity` are
jointly consistent and satisfied at a non-zero initial state and disturbance. -/
theorem linear2DPlant_hypotheses_inhabited :
    ∃ (ε : ℝ) (T : ℕ) (u₀ x₀ w₀ : EuclideanSpace ℝ (Fin 2)),
      0 < ε ∧ u₀ ≠ 0 ∧ w₀ ≠ 0 ∧
      16 * constDistCb (1 / 2) 1 1 1 * (√2 + 1) * √(2 * Real.pi * 2) ≤ ε ∧
      Even T ∧ 2 ≤ T ∧
      2 * Real.pi * 2 * (√2 + 1) ^ 2 *
        (4 * (linear2DTerminalCost u₀
          (steadyStateOutput linear2DPlant_isContractive u₀ w₀) - 1) + 9) ^ 2 / ε ^ 2 ≤ (T : ℝ) ∧
      8 * Real.pi * 2 * (√2 + 1) ^ 2 * 9 ^ 2 / ε ^ 2 *
        (Real.log (2 * (√2 + 1) * √(2 * Real.pi * 2) * 9 / ε)) ^ 2 ≤ (T : ℝ) ∧
      (8 * (√2 + 1) * √(2 * Real.pi * 2) *
          constDistC0 (1 / 2) 1 1 1 ‖x₀ - steadyStateMap linear2DPlant_isContractive u₀ w₀‖ /
          ((1 - √(constDistRho (1 / 2))) * ε)) ^ 2 ≤ (T : ℝ) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let ε : ℝ := 16 * constDistCb (1 / 2) 1 1 1 * (√2 + 1) * √(2 * Real.pi * 2) + 1
  have hcb_nn : 0 ≤ constDistCb (1 / 2) 1 1 1 :=
    constDistCb_nonneg linear2DPlant_isContractive zero_le_one
  have hε : 0 < ε := by
    dsimp only [ε]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcb_nn) (by positivity)) (by positivity))
      zero_lt_one
  let bound : ℝ := max 2 (max
    (2 * Real.pi * 2 * (√2 + 1) ^ 2 *
      (4 * (linear2DTerminalCost u₀
        (steadyStateOutput linear2DPlant_isContractive u₀ w₀) - 1) + 9) ^ 2 / ε ^ 2)
    (max
      (8 * Real.pi * 2 * (√2 + 1) ^ 2 * 9 ^ 2 / ε ^ 2 *
        (Real.log (2 * (√2 + 1) * √(2 * Real.pi * 2) * 9 / ε)) ^ 2)
      ((8 * (√2 + 1) * √(2 * Real.pi * 2) *
          constDistC0 (1 / 2) 1 1 1 ‖(0 : EuclideanSpace ℝ (Fin 2)) -
            steadyStateMap linear2DPlant_isContractive u₀ w₀‖ /
          ((1 - √(constDistRho (1 / 2))) * ε)) ^ 2)))
  obtain ⟨N, hN⟩ := exists_nat_ge bound
  refine ⟨ε, 2 * N, u₀, 0, w₀, hε, ?_, ?_, ?_, even_two_mul N, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [u₀] at h0'
  · intro h0
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    simp [w₀] at h0'
  · dsimp only [ε]; linarith
  · have h2 : (2 : ℝ) ≤ N := (le_max_left _ _).trans hN
    have hN2 : 2 ≤ N := by exact_mod_cast h2
    omega
  · have h1 : _ ≤ (N : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    exact h1.trans (by exact_mod_cast (by omega : N ≤ 2 * N))
  · have h1 : _ ≤ (N : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hN
    exact h1.trans (by exact_mod_cast (by omega : N ≤ 2 * N))
  · have h1 : _ ≤ (N : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hN
    exact h1.trans (by exact_mod_cast (by omega : N ≤ 2 * N))

end Witness2D

end Papers.arxiv_2608_08979

end

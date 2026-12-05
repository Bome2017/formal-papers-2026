module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.ContinuousTuring
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SplittingSchemes
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Jury Monotonicity and Second-Order Continuous Asymptotics

Third Jury positivity monotonicity (`prop:J3_monotonicity`) and second-order asymptotic expansions
of `G_{h_t}^{D-S}(μ)`, `J₁(μ)`, and `J₂(μ)` as `h_t → 0` (`prop:continuous_interpretation`)
(`arXiv:2606.23211`, Section `\ref{sec:discrete_turing}`).

## Main declarations

* `modalAmpMatrix_det`, `prop_J3_monotonicity`, `prop_J3_monotonicity_of_stable`.
* `diffSecondCoeff`, `reactionSecondOrder`, `reactionSecondOrder_def`, `modalSecondOrder`,
  `modalSecondOrder_def`, `modalTraceSecondOrder`, `modalTraceSecondOrder_def`,
  `modalTraceSecondOrder_eq_trace_modalSecondOrder`, `modalAmpMatrix_entry_isBigO`,
  `modalAmpMatrix_continuous_interpretation`, `juryOne_continuous_interpretation`,
  `juryTwo_continuous_interpretation`, `juryTwo_continuous_interpretation_order_two`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{prop:J3_monotonicity}` and `\label{prop:continuous_interpretation}`
  (`\eqref{eq:reaction_expansion}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Asymptotics Filter Matrix
open scoped Topology

/-! ### 1. Monotonicity / Preservation of the Third Jury Condition (`prop:J3_monotonicity`) -/

/-- Determinant of the modal amplification matrix `G_{h_t}^{D-S}(μ) = B_{h_t}^D(μ) A_{h_t}^S`. -/
theorem modalAmpMatrix_det (d : DiffusionScheme) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).det =
      diffFactor d h_t Dᵤ μ * diffFactor d h_t Dᵥ μ *
        (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).det := by
  rw [modalAmpMatrix_eq_diff_mul_reaction, Matrix.det_mul, diffMatrix_def, Matrix.det_diagonal,
    Fin.prod_univ_two]
  rfl

/-- Under homogeneous stability `0 < J₃(A^S)` (`J₃(0) > 0`), the third Jury condition
`0 < J₃(G_{h_t}^{D-S}(μ))` holds for every nonnegative mode `μ ≥ 0` across all `IE-S` and
`EX-S` schemes. -/
theorem prop_J3_monotonicity (d : DiffusionScheme) (s : ReactionScheme)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ} (hh : 0 ≤ h_t) (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hμ : 0 ≤ μ)
    (hJ3 : 0 < juryThree (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) :
    0 < juryThree (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  rw [juryThree_def, modalAmpMatrix_det]
  rw [juryThree_def] at hJ3
  obtain ⟨hbu_pos, hbu_le⟩ := diffFactor_pos_and_le_one d hh hDu hμ
  obtain ⟨hbv_pos, hbv_le⟩ := diffFactor_pos_and_le_one d hh hDv hμ
  have hprod_pos : 0 < diffFactor d h_t Dᵤ μ * diffFactor d h_t Dᵥ μ :=
    mul_pos hbu_pos hbv_pos
  have hprod_le : diffFactor d h_t Dᵤ μ * diffFactor d h_t Dᵥ μ ≤ 1 := by
    nlinarith
  set detA := (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).det
  by_cases hdet : 0 ≤ detA
  · have hle : diffFactor d h_t Dᵤ μ * diffFactor d h_t Dᵥ μ * detA ≤ detA := by
      nlinarith
    linarith
  · push Not at hdet
    have hneg : diffFactor d h_t Dᵤ μ * diffFactor d h_t Dᵥ μ * detA < 0 :=
      mul_neg_of_pos_of_neg hprod_pos hdet
    linarith

/-- Full homogeneous stability `IsStableOnMode (A^S)` rules out third-Jury violations on every
mode `μ ≥ 0`. -/
theorem prop_J3_monotonicity_of_stable (d : DiffusionScheme) (s : ReactionScheme)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ} (hh : 0 ≤ h_t) (hDu : 0 ≤ Dᵤ) (hDv : 0 ≤ Dᵥ) (hμ : 0 ≤ μ)
    (hstab : IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) :
    0 < juryThree (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) :=
  prop_J3_monotonicity d s hh hDu hDv hμ ((isStableOnMode_iff_jury _).mp hstab).2.2

/-! ### 2. Second-Order Asymptotic Expansions (`prop:continuous_interpretation`) -/

/-- Second-order diffusive coefficient `α = 1` for `IE` and `α = 1/2` for `EX`. -/
def diffSecondCoeff : DiffusionScheme → ℝ
  | .ie => 1
  | .ex => 1 / 2

@[simp, grind =] theorem diffSecondCoeff_ie : diffSecondCoeff .ie = 1 := rfl
@[simp, grind =] theorem diffSecondCoeff_ex : diffSecondCoeff .ex = 1 / 2 := rfl

/-- Second-order reaction coefficient matrix `M^S` in `A_{h_t}^S = I + h_t J* + h_t^2 M^S +
O(h_t^3)`. -/
def reactionSecondOrder (s : ReactionScheme) (fᵤ fᵥ gᵤ gᵥ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  match s.reactionClass with
  | .ee => 0
  | .ase => Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then fᵥ * gᵤ else fᵥ * gᵥ)
      else (if j = 0 then gᵤ * gᵥ else gᵥ ^ 2)
  | .se => Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then fᵤ ^ 2 else fᵤ * fᵥ)
      else (if j = 0 then fᵤ * gᵤ else fᵥ * gᵤ)
  | .evse => Matrix.of fun i j ↦
      if i = 0 then 0 else (if j = 0 then fᵤ * gᵤ else fᵥ * gᵤ)
  | .evase => Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then fᵥ * gᵤ else fᵥ * gᵥ) else 0

/-- Definitional unfolding of `reactionSecondOrder`. -/
theorem reactionSecondOrder_def (s : ReactionScheme) (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder s fᵤ fᵥ gᵤ gᵥ =
      match s.reactionClass with
      | .ee => 0
      | .ase => Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then fᵥ * gᵤ else fᵥ * gᵥ)
          else (if j = 0 then gᵤ * gᵥ else gᵥ ^ 2)
      | .se => Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then fᵤ ^ 2 else fᵤ * fᵥ)
          else (if j = 0 then fᵤ * gᵤ else fᵥ * gᵤ)
      | .evse => Matrix.of fun i j ↦
          if i = 0 then 0 else (if j = 0 then fᵤ * gᵤ else fᵥ * gᵤ)
      | .evase => Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then fᵥ * gᵤ else fᵥ * gᵥ) else 0 := rfl

@[simp, grind =] theorem reactionSecondOrder_pe_eq (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .pe fᵤ fᵥ gᵤ gᵥ = reactionSecondOrder .se fᵤ fᵥ gᵤ gᵥ := rfl
@[simp, grind =] theorem reactionSecondOrder_ape_eq (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .ape fᵤ fᵥ gᵤ gᵥ = reactionSecondOrder .ase fᵤ fᵥ gᵤ gᵥ := rfl
@[simp, grind =] theorem reactionSecondOrder_evpe_eq (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .evpe fᵤ fᵥ gᵤ gᵥ = reactionSecondOrder .evse fᵤ fᵥ gᵤ gᵥ := rfl
@[simp, grind =] theorem reactionSecondOrder_evape_eq (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .evape fᵤ fᵥ gᵤ gᵥ = reactionSecondOrder .evase fᵤ fᵥ gᵤ gᵥ := rfl

@[simp, grind =] theorem reactionSecondOrder_ee_apply (fᵤ fᵥ gᵤ gᵥ : ℝ) (i j : Fin 2) :
    reactionSecondOrder .ee fᵤ fᵥ gᵤ gᵥ i j = 0 := rfl

@[simp, grind =] theorem reactionSecondOrder_ase_zero_zero (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .ase fᵤ fᵥ gᵤ gᵥ 0 0 = fᵥ * gᵤ := rfl
@[simp, grind =] theorem reactionSecondOrder_ase_zero_one (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .ase fᵤ fᵥ gᵤ gᵥ 0 1 = fᵥ * gᵥ := rfl
@[simp, grind =] theorem reactionSecondOrder_ase_one_zero (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .ase fᵤ fᵥ gᵤ gᵥ 1 0 = gᵤ * gᵥ := rfl
@[simp, grind =] theorem reactionSecondOrder_ase_one_one (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .ase fᵤ fᵥ gᵤ gᵥ 1 1 = gᵥ ^ 2 := rfl

@[simp, grind =] theorem reactionSecondOrder_se_zero_zero (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .se fᵤ fᵥ gᵤ gᵥ 0 0 = fᵤ ^ 2 := rfl
@[simp, grind =] theorem reactionSecondOrder_se_zero_one (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .se fᵤ fᵥ gᵤ gᵥ 0 1 = fᵤ * fᵥ := rfl
@[simp, grind =] theorem reactionSecondOrder_se_one_zero (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .se fᵤ fᵥ gᵤ gᵥ 1 0 = fᵤ * gᵤ := rfl
@[simp, grind =] theorem reactionSecondOrder_se_one_one (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .se fᵤ fᵥ gᵤ gᵥ 1 1 = fᵥ * gᵤ := rfl

@[simp, grind =] theorem reactionSecondOrder_evse_zero_apply (fᵤ fᵥ gᵤ gᵥ : ℝ) (j : Fin 2) :
    reactionSecondOrder .evse fᵤ fᵥ gᵤ gᵥ 0 j = 0 := rfl
@[simp, grind =] theorem reactionSecondOrder_evse_one_zero (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .evse fᵤ fᵥ gᵤ gᵥ 1 0 = fᵤ * gᵤ := rfl
@[simp, grind =] theorem reactionSecondOrder_evse_one_one (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .evse fᵤ fᵥ gᵤ gᵥ 1 1 = fᵥ * gᵤ := rfl

@[simp, grind =] theorem reactionSecondOrder_evase_zero_zero (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .evase fᵤ fᵥ gᵤ gᵥ 0 0 = fᵥ * gᵤ := rfl
@[simp, grind =] theorem reactionSecondOrder_evase_zero_one (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    reactionSecondOrder .evase fᵤ fᵥ gᵤ gᵥ 0 1 = fᵥ * gᵥ := rfl
@[simp, grind =] theorem reactionSecondOrder_evase_one_apply (fᵤ fᵥ gᵤ gᵥ : ℝ) (j : Fin 2) :
    reactionSecondOrder .evase fᵤ fᵥ gᵤ gᵥ 1 j = 0 := rfl

/-- Second-order modal matrix `G₂(μ) = M^S - μ D J* + α μ^2 D^2`. -/
def modalSecondOrder (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  reactionSecondOrder s fᵤ fᵥ gᵤ gᵥ -
    μ • (diffusionMatrix Dᵤ Dᵥ * reactionJacobian0 fᵤ fᵥ gᵤ gᵥ) +
    (diffSecondCoeff d * μ ^ 2) • (diffusionMatrix Dᵤ Dᵥ ^ 2)

/-- Definitional unfolding of `modalSecondOrder`. -/
theorem modalSecondOrder_def (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    modalSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      reactionSecondOrder s fᵤ fᵥ gᵤ gᵥ -
        μ • (diffusionMatrix Dᵤ Dᵥ * reactionJacobian0 fᵤ fᵥ gᵤ gᵥ) +
        (diffSecondCoeff d * μ ^ 2) • (diffusionMatrix Dᵤ Dᵥ ^ 2) := rfl

/-- Second-order trace scalar `S = tr(M^S) - μ (Dᵤ fᵤ + Dᵥ gᵥ) + α μ^2 (Dᵤ^2 + Dᵥ^2)` matching
the quadratic trace term in the continuous interpretation expansion. -/
def modalTraceSecondOrder (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) : ℝ :=
  (reactionSecondOrder s fᵤ fᵥ gᵤ gᵥ).trace - μ * (Dᵤ * fᵤ + Dᵥ * gᵥ) +
    diffSecondCoeff d * μ ^ 2 * (Dᵤ ^ 2 + Dᵥ ^ 2)

/-- Definitional unfolding of `modalTraceSecondOrder`. -/
theorem modalTraceSecondOrder_def (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    modalTraceSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      (reactionSecondOrder s fᵤ fᵥ gᵤ gᵥ).trace - μ * (Dᵤ * fᵤ + Dᵥ * gᵥ) +
        diffSecondCoeff d * μ ^ 2 * (Dᵤ ^ 2 + Dᵥ ^ 2) := rfl

/-- Trace identity relating `modalSecondOrder` and `modalTraceSecondOrder`. -/
theorem modalTraceSecondOrder_eq_trace_modalSecondOrder (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (modalSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace =
      modalTraceSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ := by
  rw [modalSecondOrder_def, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, modalTraceSecondOrder_def]
  have htr1 : (diffusionMatrix Dᵤ Dᵥ * reactionJacobian0 fᵤ fᵥ gᵤ gᵥ).trace =
      Dᵤ * fᵤ + Dᵥ * gᵥ := by
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp
  have htr2 : (diffusionMatrix Dᵤ Dᵥ ^ 2).trace = Dᵤ ^ 2 + Dᵥ ^ 2 := by
    rw [sq (diffusionMatrix Dᵤ Dᵥ), Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [← sq]
  rw [htr1, htr2]; simp only [smul_eq_mul]

private lemma isBigO_pow_four_pow_three : (fun h : ℝ ↦ h ^ 4) =O[𝓝 (0 : ℝ)] (fun h ↦ h ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, show h ^ 4 = h * h ^ 3 by ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hh.le

private lemma quadPoly_isBigO_one (c₀ c₁ c₂ : ℝ) :
    (fun h : ℝ ↦ c₀ + c₁ * h + c₂ * h ^ 2) =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|c₀| + |c₁| + |c₂|, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  have h1 : |h| ≤ 1 := hh.le
  have h2 : |h ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  calc |c₀ + c₁ * h + c₂ * h ^ 2|
      ≤ |c₀ + c₁ * h| + |c₂ * h ^ 2| := abs_add_le _ _
    _ ≤ (|c₀| + |c₁ * h|) + |c₂ * h ^ 2| := by linarith [abs_add_le c₀ (c₁ * h)]
    _ = |c₀| + |c₁| * |h| + |c₂| * |h ^ 2| := by rw [abs_mul, abs_mul]
    _ ≤ |c₀| + |c₁| * 1 + |c₂| * 1 := by
        gcongr
    _ = |c₀| + |c₁| + |c₂| := by ring

private lemma mul_quadratic_isBigO_pow_three {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : (fun h ↦ f h - (f₀ + f₁ * h + f₂ * h ^ 2)) =O[𝓝 0] (fun h ↦ h ^ 3))
    (hg : (fun h ↦ g h - (g₀ + g₁ * h + g₂ * h ^ 2)) =O[𝓝 0] (fun h ↦ h ^ 3)) :
    (fun h ↦ f h * g h - (f₀ * g₀ + (f₀ * g₁ + f₁ * g₀) * h +
      (f₀ * g₂ + f₁ * g₁ + f₂ * g₀) * h ^ 2)) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  let Rf : ℝ → ℝ := fun h ↦ f h - (f₀ + f₁ * h + f₂ * h ^ 2)
  let Rg : ℝ → ℝ := fun h ↦ g h - (g₀ + g₁ * h + g₂ * h ^ 2)
  have heq : (fun h ↦ f h * g h - (f₀ * g₀ + (f₀ * g₁ + f₁ * g₀) * h +
      (f₀ * g₂ + f₁ * g₁ + f₂ * g₀) * h ^ 2)) =
      fun h ↦ (f₁ * g₂ + f₂ * g₁) * h ^ 3 + (f₂ * g₂) * h ^ 4 +
        Rf h * (g₀ + g₁ * h + g₂ * h ^ 2) + (f₀ + f₁ * h + f₂ * h ^ 2) * Rg h + Rf h * Rg h := by
    ext h; dsimp [Rf, Rg]; ring
  rw [heq]
  have h1 : (fun h : ℝ ↦ (f₁ * g₂ + f₂ * g₁) * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
    (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
  have h2 : (fun h : ℝ ↦ (f₂ * g₂) * h ^ 4) =O[𝓝 0] (fun h ↦ h ^ 3) :=
    isBigO_pow_four_pow_three.const_mul_left _
  have h3 : (fun h : ℝ ↦ Rf h * (g₀ + g₁ * h + g₂ * h ^ 2)) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    have hmul := hf.mul (quadPoly_isBigO_one g₀ g₁ g₂)
    simpa [one_mul, mul_one] using hmul
  have h4 : (fun h : ℝ ↦ (f₀ + f₁ * h + f₂ * h ^ 2) * Rg h) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    have hmul := (quadPoly_isBigO_one f₀ f₁ f₂).mul hg
    simpa [one_mul, mul_one] using hmul
  have h5 : (fun h : ℝ ↦ Rf h * Rg h) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    have hp3 : (fun h : ℝ ↦ h ^ 3) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hh.le
    have hg0 : Rg =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := hg.trans hp3
    have hmul := hf.mul hg0
    simpa [one_mul, mul_one] using hmul
  exact (((h1.add h2).add h3).add h4).add h5

private lemma sub_inv_quadratic_isBigO_pow_three (a : ℝ) :
    (fun h : ℝ ↦ (1 - a * h)⁻¹ - (1 + a * h + a ^ 2 * h ^ 2)) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * |a ^ 3|, ?_⟩
  by_cases ha : a = 0
  · filter_upwards with h
    subst ha; simp
  · have hpos : (0 : ℝ) < (2 * |a|)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two (abs_pos.mpr ha))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hah : |a * h| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |a| * |h| ≤ |a| * (2 * |a|)⁻¹ :=
            mul_le_mul_of_nonneg_left hh.le (abs_nonneg _)
        _ = 1 / 2 := by field_simp [abs_ne_zero.mpr ha]
    have hden : 1 / 2 ≤ |1 - a * h| := by
      have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (a * h)
      rw [abs_one] at htri
      linarith
    have hne : 1 - a * h ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at hden; linarith
    have hid : (1 - a * h)⁻¹ - (1 + a * h + a ^ 2 * h ^ 2) = a ^ 3 * h ^ 3 / (1 - a * h) := by
      field_simp [hne]; ring
    rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul]
    have hinv : |1 - a * h|⁻¹ ≤ 2 := by
      calc |1 - a * h|⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
        _ = 2 := by norm_num
    rw [div_eq_mul_inv]
    calc |a ^ 3| * |h ^ 3| * |1 - a * h|⁻¹
        ≤ |a ^ 3| * |h ^ 3| * 2 := by gcongr
      _ = 2 * |a ^ 3| * |h ^ 3| := by ring

private lemma diffFactor_isBigO_pow_three (d : DiffusionScheme) (D μ : ℝ) :
    (fun h_t : ℝ ↦ diffFactor d h_t D μ -
      (1 + (-(D * μ)) * h_t + (diffSecondCoeff d * D ^ 2 * μ ^ 2) * h_t ^ 2)) =O[𝓝 0]
      (fun h_t ↦ h_t ^ 3) := by
  cases d with
  | ie =>
    have h := sub_inv_quadratic_isBigO_pow_three (-(D * μ))
    convert h using 1
    ext h_t
    simp only [diffFactor_ie, diffSecondCoeff_ie]
    ring_nf
  | ex =>
    have hexp := Real.exp_sub_sum_range_isBigO_pow 3
    have htend : Tendsto (fun h_t : ℝ ↦ -(D * μ) * h_t) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun h_t : ℝ ↦ -(D * μ) * h_t) := continuous_const.mul continuous_id
      simpa using hc.tendsto 0
    rw [Asymptotics.isBigO_iff] at hexp ⊢
    obtain ⟨C, hC⟩ := hexp
    refine ⟨C * |-(D * μ)| ^ 3, ?_⟩
    have hC' := htend.eventually hC
    filter_upwards [hC'] with h_t hh
    have hsum : ∑ i ∈ Finset.range 3, (-(D * μ) * h_t) ^ i / (Nat.factorial i : ℝ) =
        1 + (-(D * μ)) * h_t + (diffSecondCoeff .ex * D ^ 2 * μ ^ 2) * h_t ^ 2 := by
      simp [Finset.sum_range_succ, Nat.factorial, diffSecondCoeff_ex]; ring
    have heq : diffFactor .ex h_t D μ -
        (1 + (-(D * μ)) * h_t + (diffSecondCoeff .ex * D ^ 2 * μ ^ 2) * h_t ^ 2) =
        Real.exp (-(D * μ) * h_t) -
          ∑ i ∈ Finset.range 3, (-(D * μ) * h_t) ^ i / (Nat.factorial i : ℝ) := by
      rw [hsum, diffFactor_ex, show -h_t * D * μ = -(D * μ) * h_t by ring]
    rw [heq]
    calc ‖Real.exp (-(D * μ) * h_t) -
            ∑ i ∈ Finset.range 3, (-(D * μ) * h_t) ^ i / (Nat.factorial i : ℝ)‖
        ≤ C * ‖(-(D * μ) * h_t) ^ 3‖ := hh
      _ = C * |-(D * μ)| ^ 3 * ‖h_t ^ 3‖ := by
        simp only [Real.norm_eq_abs, abs_pow, abs_mul, mul_pow]; ring

private lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma reactionJacobian_entry_isBigO_pow_three (s : ReactionScheme)
    (fᵤ fᵥ gᵤ gᵥ : ℝ) (i j : Fin 2) :
    (fun h_t : ℝ ↦ reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ i j -
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) +
        (reactionJacobian0 fᵤ fᵥ gᵤ gᵥ i j) * h_t +
        (reactionSecondOrder s fᵤ fᵥ gᵤ gᵥ i j) * h_t ^ 2)) =O[𝓝 0] (fun h_t ↦ h_t ^ 3) := by
  cases s with
  | ee =>
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      · simp; ring_nf; exact isBigO_zero _ _
  | evse | evpe =>
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      · simp; ring_nf; exact isBigO_zero _ _
  | evase | evape =>
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      · simp; ring_nf; exact isBigO_zero _ _
  | ase | ape =>
    have hinv := sub_inv_quadratic_isBigO_pow_three gᵥ
    have h1 : (fun h : ℝ ↦ h) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      simpa using quadPoly_isBigO_one 0 1 0
    have h2 : (fun h : ℝ ↦ h ^ 2) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      simpa using quadPoly_isBigO_one 0 0 1
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · have h00 : (fun h : ℝ ↦ (1 + h * fᵤ + h ^ 2 * fᵥ * gᵤ / (1 - h * gᵥ)) -
          (1 + fᵤ * h + (fᵥ * gᵤ) * h ^ 2)) =
          fun h ↦ (fᵥ * gᵤ) * (h ^ 2 * ((1 - gᵥ * h)⁻¹ - (1 + gᵥ * h + gᵥ ^ 2 * h ^ 2)) +
            gᵥ * h ^ 3 + gᵥ ^ 2 * h ^ 4) := by
        ext h; ring
      simp only [reactionJacobian_ape_eq, reactionJacobian_ase_zero_zero, Matrix.one_apply_eq,
        reactionJacobian0_zero_zero, reactionSecondOrder_ape_eq, reactionSecondOrder_ase_zero_zero]
      rw [h00]
      have ha : (fun h : ℝ ↦ h ^ 2 * ((1 - gᵥ * h)⁻¹ - (1 + gᵥ * h + gᵥ ^ 2 * h ^ 2))) =O[𝓝 0]
          (fun h ↦ h ^ 3) := by
        simpa [one_mul] using h2.mul hinv
      have hb : (fun h : ℝ ↦ gᵥ * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
      have hc : (fun h : ℝ ↦ gᵥ ^ 2 * h ^ 4) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        isBigO_pow_four_pow_three.const_mul_left _
      exact ((ha.add hb).add hc).const_mul_left _
    · have h01 : (fun h : ℝ ↦ h * fᵥ / (1 - h * gᵥ) - (0 + fᵥ * h + fᵥ * gᵥ * h ^ 2)) =
          fun h ↦ fᵥ * (h * ((1 - gᵥ * h)⁻¹ - (1 + gᵥ * h + gᵥ ^ 2 * h ^ 2)) +
            gᵥ ^ 2 * h ^ 3) := by
        ext h; ring
      simp only [reactionJacobian_ape_eq, reactionJacobian_ase_zero_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        reactionJacobian0_zero_one, reactionSecondOrder_ape_eq, reactionSecondOrder_ase_zero_one]
      rw [h01]
      have ha : (fun h : ℝ ↦ h * ((1 - gᵥ * h)⁻¹ - (1 + gᵥ * h + gᵥ ^ 2 * h ^ 2))) =O[𝓝 0]
          (fun h ↦ h ^ 3) := by
        simpa [one_mul] using h1.mul hinv
      have hb : (fun h : ℝ ↦ gᵥ ^ 2 * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
      exact (ha.add hb).const_mul_left _
    · have h10 : (fun h : ℝ ↦ h * gᵤ / (1 - h * gᵥ) - (0 + gᵤ * h + gᵤ * gᵥ * h ^ 2)) =
          fun h ↦ gᵤ * (h * ((1 - gᵥ * h)⁻¹ - (1 + gᵥ * h + gᵥ ^ 2 * h ^ 2)) +
            gᵥ ^ 2 * h ^ 3) := by
        ext h; ring
      simp only [reactionJacobian_ape_eq, reactionJacobian_ase_one_zero,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        reactionJacobian0_one_zero, reactionSecondOrder_ape_eq, reactionSecondOrder_ase_one_zero]
      rw [h10]
      have ha : (fun h : ℝ ↦ h * ((1 - gᵥ * h)⁻¹ - (1 + gᵥ * h + gᵥ ^ 2 * h ^ 2))) =O[𝓝 0]
          (fun h ↦ h ^ 3) := by
        simpa [one_mul] using h1.mul hinv
      have hb : (fun h : ℝ ↦ gᵥ ^ 2 * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
      exact (ha.add hb).const_mul_left _
    · simp only [reactionJacobian_ape_eq, reactionJacobian_ase_one_one, Matrix.one_apply_eq,
        reactionJacobian0_one_one, reactionSecondOrder_ape_eq, reactionSecondOrder_ase_one_one]
      convert hinv using 1
      ext h; ring
  | se | pe =>
    have hinv := sub_inv_quadratic_isBigO_pow_three fᵤ
    have h1 : (fun h : ℝ ↦ h) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      simpa using quadPoly_isBigO_one 0 1 0
    have h2 : (fun h : ℝ ↦ h ^ 2) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
      simpa using quadPoly_isBigO_one 0 0 1
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · simp only [reactionJacobian_pe_eq, reactionJacobian_se_zero_zero, Matrix.one_apply_eq,
        reactionJacobian0_zero_zero, reactionSecondOrder_pe_eq, reactionSecondOrder_se_zero_zero]
      convert hinv using 1
      ext h; ring
    · have h01 : (fun h : ℝ ↦ h * fᵥ / (1 - h * fᵤ) - (0 + fᵥ * h + fᵤ * fᵥ * h ^ 2)) =
          fun h ↦ fᵥ * (h * ((1 - fᵤ * h)⁻¹ - (1 + fᵤ * h + fᵤ ^ 2 * h ^ 2)) +
            fᵤ ^ 2 * h ^ 3) := by
        ext h; ring
      simp only [reactionJacobian_pe_eq, reactionJacobian_se_zero_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        reactionJacobian0_zero_one, reactionSecondOrder_pe_eq, reactionSecondOrder_se_zero_one]
      rw [h01]
      have ha : (fun h : ℝ ↦ h * ((1 - fᵤ * h)⁻¹ - (1 + fᵤ * h + fᵤ ^ 2 * h ^ 2))) =O[𝓝 0]
          (fun h ↦ h ^ 3) := by
        simpa [one_mul] using h1.mul hinv
      have hb : (fun h : ℝ ↦ fᵤ ^ 2 * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
      exact (ha.add hb).const_mul_left _
    · have h10 : (fun h : ℝ ↦ h * gᵤ / (1 - h * fᵤ) - (0 + gᵤ * h + fᵤ * gᵤ * h ^ 2)) =
          fun h ↦ gᵤ * (h * ((1 - fᵤ * h)⁻¹ - (1 + fᵤ * h + fᵤ ^ 2 * h ^ 2)) +
            fᵤ ^ 2 * h ^ 3) := by
        ext h; ring
      simp only [reactionJacobian_pe_eq, reactionJacobian_se_one_zero,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        reactionJacobian0_one_zero, reactionSecondOrder_pe_eq, reactionSecondOrder_se_one_zero]
      rw [h10]
      have ha : (fun h : ℝ ↦ h * ((1 - fᵤ * h)⁻¹ - (1 + fᵤ * h + fᵤ ^ 2 * h ^ 2))) =O[𝓝 0]
          (fun h ↦ h ^ 3) := by
        simpa [one_mul] using h1.mul hinv
      have hb : (fun h : ℝ ↦ fᵤ ^ 2 * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
      exact (ha.add hb).const_mul_left _
    · have h11 : (fun h : ℝ ↦ (1 + h * gᵥ + h ^ 2 * gᵤ * fᵥ / (1 - h * fᵤ)) -
          (1 + gᵥ * h + (fᵥ * gᵤ) * h ^ 2)) =
          fun h ↦ (fᵥ * gᵤ) * (h ^ 2 * ((1 - fᵤ * h)⁻¹ - (1 + fᵤ * h + fᵤ ^ 2 * h ^ 2)) +
            fᵤ * h ^ 3 + fᵤ ^ 2 * h ^ 4) := by
        ext h; ring
      simp only [reactionJacobian_pe_eq, reactionJacobian_se_one_one, Matrix.one_apply_eq,
        reactionJacobian0_one_one, reactionSecondOrder_pe_eq, reactionSecondOrder_se_one_one]
      rw [h11]
      have ha : (fun h : ℝ ↦ h ^ 2 * ((1 - fᵤ * h)⁻¹ - (1 + fᵤ * h + fᵤ ^ 2 * h ^ 2))) =O[𝓝 0]
          (fun h ↦ h ^ 3) := by
        simpa [one_mul] using h2.mul hinv
      have hb : (fun h : ℝ ↦ fᵤ * h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
      have hc : (fun h : ℝ ↦ fᵤ ^ 2 * h ^ 4) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        isBigO_pow_four_pow_three.const_mul_left _
      exact ((ha.add hb).add hc).const_mul_left _

private lemma modalSecondOrder_entry (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) (i j : Fin 2) :
    modalSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ i j =
      reactionSecondOrder s fᵤ fᵥ gᵤ gᵥ i j -
        (if i = 0 then Dᵤ else Dᵥ) * μ * reactionJacobian0 fᵤ fᵥ gᵤ gᵥ i j +
        diffSecondCoeff d * (if i = 0 then Dᵤ else Dᵥ) ^ 2 * μ ^ 2 *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
  rw [modalSecondOrder_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, sq (diffusionMatrix Dᵤ Dᵥ)]
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Entrywise second-order asymptotic expansion of
`G_{h_t}^{D-S}(μ) = I + h_t J(μ) + h_t^2 G₂(μ) + O(h_t^3)` as `h_t → 0`. -/
theorem modalAmpMatrix_entry_isBigO (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) (i j : Fin 2) :
    (fun h_t : ℝ ↦ modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ i j -
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) + h_t • contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ +
        h_t ^ 2 • modalSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) i j) =O[𝓝 0] (fun h_t ↦ h_t ^ 3) := by
  have hb := diffFactor_isBigO_pow_three d (if i = 0 then Dᵤ else Dᵥ) μ
  have ha := reactionJacobian_entry_isBigO_pow_three s fᵤ fᵥ gᵤ gᵥ i j
  have hmul := mul_quadratic_isBigO_pow_three hb ha
  convert hmul using 1
  ext h_t
  rw [modalAmpMatrix_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, modalSecondOrder_entry]
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;> simp <;> ring

/-- Matrix-level second-order expansion `G_{h_t}^{D-S}(μ) = I + h_t J(μ) + h_t^2 G₂(μ) + O(h_t^3)`
as `h_t → 0` in the Frobenius norm. -/
theorem modalAmpMatrix_continuous_interpretation (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (open scoped Matrix.Norms.Frobenius in
      (fun h_t : ℝ ↦ modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ -
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + h_t • contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ +
          h_t ^ 2 • modalSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)) =O[𝓝 0]
        (fun h_t ↦ h_t ^ 3)) := by
  open scoped Matrix.Norms.Frobenius in
  rw [Asymptotics.isBigO_iff]
  have h00 := (Asymptotics.isBigO_iff).mp (modalAmpMatrix_entry_isBigO d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 0 0)
  have h01 := (Asymptotics.isBigO_iff).mp (modalAmpMatrix_entry_isBigO d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 0 1)
  have h10 := (Asymptotics.isBigO_iff).mp (modalAmpMatrix_entry_isBigO d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 1 0)
  have h11 := (Asymptotics.isBigO_iff).mp (modalAmpMatrix_entry_isBigO d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 1 1)
  obtain ⟨c00, hc00⟩ := h00
  obtain ⟨c01, hc01⟩ := h01
  obtain ⟨c10, hc10⟩ := h10
  obtain ⟨c11, hc11⟩ := h11
  let C := max (max c00 c01) (max c10 c11)
  refine ⟨2 * max C 0, ?_⟩
  filter_upwards [hc00, hc01, hc10, hc11] with h_t h0 h1 h2 h3
  set E := modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ -
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) + h_t • contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ +
      h_t ^ 2 • modalSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)
  have hbound : ∀ a b : Fin 2, ‖E a b‖ ≤ max C 0 * ‖h_t ^ 3‖ := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact h0.trans (mul_le_mul_of_nonneg_right ((le_max_left c00 c01 |>.trans
        (le_max_left _ _)).trans (le_max_left C 0)) (norm_nonneg _))
    · exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right c00 c01 |>.trans
        (le_max_left _ _)).trans (le_max_left C 0)) (norm_nonneg _))
    · exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_left c10 c11 |>.trans
        (le_max_right _ _)).trans (le_max_left C 0)) (norm_nonneg _))
    · exact h3.trans (mul_le_mul_of_nonneg_right ((le_max_right c10 c11 |>.trans
        (le_max_right _ _)).trans (le_max_left C 0)) (norm_nonneg _))
  rw [Matrix.frobenius_norm_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two] at hbound ⊢
  set R := max C 0 * ‖h_t ^ 3‖
  have hR : 0 ≤ R := mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hsq : ∀ x : ℝ, ‖x‖ ≤ R → ‖x‖ ^ (2 : ℝ) ≤ R ^ 2 := by
    intro x hx
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hsum_le : ‖E 0 0‖ ^ (2 : ℝ) + ‖E 0 1‖ ^ (2 : ℝ) +
      (‖E 1 0‖ ^ (2 : ℝ) + ‖E 1 1‖ ^ (2 : ℝ)) ≤ 4 * R ^ 2 := by
    have b00 := hsq (E 0 0) (hbound 0 0)
    have b01 := hsq (E 0 1) (hbound 0 1)
    have b10 := hsq (E 1 0) (hbound 1 0)
    have b11 := hsq (E 1 1) (hbound 1 1)
    linarith
  have h4R : (4 * R ^ 2) ^ (1 / 2 : ℝ) = 2 * R := by
    rw [show 4 * R ^ 2 = (2 * R) ^ (2 : ℕ) by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  calc (‖E 0 0‖ ^ (2 : ℝ) + ‖E 0 1‖ ^ (2 : ℝ) +
        (‖E 1 0‖ ^ (2 : ℝ) + ‖E 1 1‖ ^ (2 : ℝ))) ^ (1 / 2 : ℝ)
      ≤ (4 * R ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsum_le (by norm_num)
    _ = 2 * R := h4R
    _ = 2 * max C 0 * ‖h_t ^ 3‖ := by dsimp [R]; ring

private lemma modal_trace_isBigO_pow_three (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (fun h_t : ℝ ↦ (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace -
      (2 + (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace * h_t +
        modalTraceSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ * h_t ^ 2)) =O[𝓝 0]
      (fun h_t ↦ h_t ^ 3) := by
  have h00 := modalAmpMatrix_entry_isBigO d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 0 0
  have h11 := modalAmpMatrix_entry_isBigO d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ 1 1
  convert h00.add h11 using 1
  ext h_t
  rw [← modalTraceSecondOrder_eq_trace_modalSecondOrder, Matrix.trace_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.trace_fin_two,
    smul_eq_mul]
  ring

private lemma modal_det_isBigO_pow_three (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (fun h_t : ℝ ↦ (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).det -
      (1 + (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace * h_t +
        (modalTraceSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ +
          turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) * h_t ^ 2)) =O[𝓝 0] (fun h_t ↦ h_t ^ 3) := by
  have hentry : ∀ i j : Fin 2,
      (fun h_t : ℝ ↦ modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ i j -
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) +
          (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ i j) * h_t +
          (modalSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ i j) * h_t ^ 2)) =O[𝓝 0]
        (fun h_t ↦ h_t ^ 3) := by
    intro i j
    convert modalAmpMatrix_entry_isBigO d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ i j using 1
    ext h_t
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdiag := mul_quadratic_isBigO_pow_three (hentry 0 0) (hentry 1 1)
  have hoff := mul_quadratic_isBigO_pow_three (hentry 0 1) (hentry 1 0)
  convert hdiag.sub hoff using 1
  ext h_t
  rw [← modalTraceSecondOrder_eq_trace_modalSecondOrder, Matrix.det_fin_two,
    ← det_contModalMatrix, Matrix.det_fin_two]
  simp only [Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.trace_fin_two]
  ring

/-- Second-order expansion of the first Jury quantity:
`J₁(G_{h_t}^{D-S}(μ)) = h_t^2 * h(μ) + O(h_t^3)` as `h_t → 0`. -/
theorem juryOne_continuous_interpretation (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (fun h_t : ℝ ↦ juryOne (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) -
      h_t ^ 2 * turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) =O[𝓝 0] (fun h_t ↦ h_t ^ 3) := by
  have htr := modal_trace_isBigO_pow_three d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ
  have hdet := modal_det_isBigO_pow_three d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ
  convert hdet.sub htr using 1
  ext h_t; rw [juryOne_def]; ring

/-- Third-order expansion of the second Jury quantity:
`J₂(G_{h_t}^{D-S}(μ)) = 4 + 2 h_t tr(J(μ)) + h_t^2 (2 S + h(μ)) + O(h_t^3)` as `h_t → 0`. -/
theorem juryTwo_continuous_interpretation (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (fun h_t : ℝ ↦ juryTwo (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) -
      (4 + 2 * h_t * (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace +
        h_t ^ 2 * (2 * modalTraceSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ +
          turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ))) =O[𝓝 0] (fun h_t ↦ h_t ^ 3) := by
  have htr := modal_trace_isBigO_pow_three d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ
  have hdet := modal_det_isBigO_pow_three d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ
  convert htr.add hdet using 1
  ext h_t; rw [juryTwo_def]; ring

/-- Second-order expansion of the second Jury quantity:
`J₂(G_{h_t}^{D-S}(μ)) = 4 + 2 h_t tr(J(μ)) + O(h_t^2)` as `h_t → 0`. -/
theorem juryTwo_continuous_interpretation_order_two (d : DiffusionScheme) (s : ReactionScheme)
    (Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    (fun h_t : ℝ ↦ juryTwo (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) -
      (4 + 2 * h_t * (contModalMatrix Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace)) =O[𝓝 0]
      (fun h_t ↦ h_t ^ 2) := by
  have h3 := juryTwo_continuous_interpretation d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ
  have hp : (fun h : ℝ ↦ h ^ 3) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, show h ^ 3 = h * h ^ 2 by ring, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hh.le
  have hterm : (fun h_t : ℝ ↦ h_t ^ 2 * (2 * modalTraceSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ +
      turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)) =O[𝓝 0] (fun h_t ↦ h_t ^ 2) := by
    simpa [mul_comm] using
      (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left
        (2 * modalTraceSecondOrder d s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ + turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)
  have hadd := (h3.trans hp).add hterm
  convert hadd using 1
  ext h_t; ring

end Papers.arxiv_2606_23211
